#!/usr/bin/env python3
"""Iterative keep-going census: build, sorry the proof of every declaration with its own error, rebuild.

Usage (in the worktree root): census.py OUTDIR [TARGET] [MAX_ITERS] [MAX_SECONDS]
       DRY_LOG=<build log> census.py OUTDIR   (apply the edits for one given log, no build)

For Lean 4.35 and the current layout of the library. Only proofs are replaced,
never statements:
- theorem/lemma/example: the proof after the statement's top-level `:=`, `|` alternatives or `where`
  (structure-instance proof) becomes `:= sorry`; `where` auxiliaries after the proof keep their statements,
  and an error inside one sorries only that auxiliary's proof.
- def/abbrev/instance/opaque: only the innermost `by` block that contains the error becomes `by sorry`
  (a proof field of a structure instance, an anonymous-constructor proof); an error in data is not sorried
  and is reported STUCK.
An error outside every declaration (`variable`, `omit`, `open`, `attribute`, imports) or inside a statement is
reported STUCK. Only files under ./ConsensusLean/ of the current directory are edited.
Writes OUTDIR/iter-N.log, OUTDIR/sorried.tsv (module, declaration, line, iteration, layer) and OUTDIR/summary.txt.
"""
import os, re, subprocess, sys, time

out = sys.argv[1]
target = sys.argv[2] if len(sys.argv) > 2 else 'ConsensusLean'
max_iters = int(sys.argv[3]) if len(sys.argv) > 3 else 6
max_secs = int(sys.argv[4]) if len(sys.argv) > 4 else 3600
dry_log = os.environ.get('DRY_LOG')
if target != 'ConsensusLean' and not target.startswith('ConsensusLean.'):
    sys.exit(f'refusing target {target}: only ConsensusLean library targets')
root = os.path.realpath('.')
lib_root = os.path.join(root, 'ConsensusLean') + os.sep
if not os.path.isfile(os.path.join(root, 'lakefile.toml')) or not os.path.isdir(lib_root):
    sys.exit(f'{root} is not a checkout of this repository')
os.makedirs(out, exist_ok=True)

ERR = re.compile(r'^error: ([^:\s]+\.lean):(\d+):(\d+): (.*)')
MSG = {}  # (file, line) -> first error message line
FULL = {}  # (file, line, col) -> full text of the first error at that position
KW = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|nonrec|scoped|local|meta)\s+)*'
                r'(theorem|lemma|def|abbrev|instance|example|opaque|structure|class|inductive|axiom)\b\s*([^\s:({\[⦃]*)')
CONT = re.compile(r'^(\||termination_by|decreasing_by|where\b|\s|$)')
OPEN, CLOSE = '([{⟨⦃', ')]}⟩⦄'
PROOF_KINDS = ('theorem', 'lemma', 'example')
DEF_KINDS = ('def', 'abbrev', 'instance', 'opaque')


def code(text, i=0):
    """Yield (index, char, depth) for code characters of text from i, skipping comments and strings."""
    depth, n = 0, len(text)
    while i < n:
        if text.startswith('--', i):
            j = text.find('\n', i); i = n if j < 0 else j; continue
        if text.startswith('/-', i):
            d, i = 1, i + 2
            while i < n and d:
                if text.startswith('/-', i): d, i = d + 1, i + 2
                elif text.startswith('-/', i): d, i = d - 1, i + 2
                else: i += 1
            continue
        c = text[i]
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            i += 1; continue
        if c in OPEN: depth += 1
        elif c in CLOSE: depth -= 1
        yield i, c, depth
        i += 1


def word_at(text, i, w):
    e = i + len(w)
    return (text.startswith(w, i) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_'.")) and
            (e >= len(text) or not (text[e].isalnum() or text[e] in "_'")))


def proof_start(text, start):
    """Offset of the top-level `:=`, `|` alternative or `where` that ends the statement beginning at start."""
    for i, c, depth in code(text, start):
        if depth != 0 or c in CLOSE:
            continue
        if text.startswith(':=', i):
            seg = text[text.rfind('\n', 0, i) + 1:i]
            if not re.search(r'(^|[\s(])(let|have)\s+[^:=]*$', seg):
                return i
        if c == '|' and text[:i].rstrip(' ').endswith('\n') and not re.search(r'\bmatch\b', text[start:i]):
            return i
        if word_at(text, i, 'where'):
            return i
    return None


def line_indent(text, i):
    s = text.rfind('\n', 0, i) + 1
    return len(text[s:]) - len(text[s:].lstrip(' '))


def by_block(text, pos, lo):
    """(start, end) of the innermost `by` block in text[lo:] containing offset pos, or None."""
    best = None
    for b, c, _ in code(text, lo):
        if b > pos:
            break
        if c != 'b' or not word_at(text, b, 'by'):
            continue
        base, end = line_indent(text, b), len(text)
        inline = text[b + 2:].split('\n', 1)[0].strip() != ''
        for i, c2, d in code(text, b + 2):
            if d < 0 and c2 in CLOSE or inline and c2 == ',' and d == 0:
                end = i; break
            if c2 == '\n':
                rest = text[i + 1:]
                nxt = next((l for l in rest.split('\n') if l.strip()), None)
                if nxt is None or len(nxt) - len(nxt.lstrip(' ')) <= base:
                    end = i; break
        while end > b and text[end - 1] in ' \n':
            end -= 1
        if b <= pos < max(end, b + 2):
            best = (b, end)
    return best


def decl_at(lines, ln):
    """(start, end, kind, name) of the column-0 declaration whose lines contain 0-based line ln, or None."""
    s = ln
    while s >= 0 and not KW.match(lines[s]):
        s -= 1
    if s < 0:
        return None
    e = s + 1
    while e < len(lines) and CONT.match(lines[e]):
        e += 1
    while e > s + 1 and not lines[e - 1].strip():
        e -= 1
    if ln >= e:
        return None
    m = KW.match(lines[s])
    return s, e, m.group(1), (m.group(2) or f'{m.group(1)}@{s + 1}')


def layer(f):
    parts = f[:-5].split('/')
    for name in ('Spec', 'Statements', 'Lemmas', 'Proofs'):
        if name in parts:
            return name
    return 'other'


def plan(f, text, errs):
    """Edits (start, end, replacement, label, line) for the errors (line, col) of file f, and stuck reasons."""
    lines = text.split('\n')
    offs = [0]
    for l in lines:
        offs.append(offs[-1] + len(l) + 1)
    acts, stuck = {}, []
    for ln, col in sorted(errs):
        d = decl_at(lines, ln - 1)
        if d is None:
            stuck.append((f, ln, f'outside every declaration: {lines[ln - 1].strip()[:60]}')); continue
        s, e, kind, name = d
        if kind not in PROOF_KINDS + DEF_KINDS:
            stuck.append((f, ln, f'statement-level: {kind} {name}')); continue
        ds, de = offs[s], offs[e] - 1
        dt = text[ds:de]
        pos = offs[ln - 1] + col - ds
        p = proof_start(dt, KW.match(dt).end())
        if p is None:
            stuck.append((f, ln, f'{name}: could not find the proof start')); continue
        if pos < p:
            stuck.append((f, ln, f'statement-level: {kind} {name} (error in its statement)')); continue
        # `where` auxiliaries after a `:=`/`|` proof: lines from a column-0 `where`
        wl = None
        if not dt.startswith('where', p):
            m = re.search(r'\nwhere\b', dt[p:])
            wl = p + m.start() + 1 if m else None
        if wl is not None and pos >= wl:
            heads = [m.start() for m in re.finditer(r'(?m)^  (?=[^\s|-])', dt) if m.start() > wl]
            a = max((h for h in heads if h <= pos), default=None)
            if a is None:
                stuck.append((f, ln, f'{name}: error on its `where` line')); continue
            ae = min((h for h in heads if h > a), default=len(dt))
            at = dt[a:ae].rstrip()
            aname = at.split()[0]
            ap = proof_start(at, len(at) - len(at.lstrip()) + len(aname))
            if ap is None or a + ap > pos:
                stuck.append((f, ln, f'statement-level: {name}.{aname} (error in its `where` statement)')); continue
            st, en, rep, label = a + len(at[:ap].rstrip()), a + len(at), ' := sorry', f'{name}.{aname} [where]'
        elif kind in PROOF_KINDS:
            en = wl - 1 if wl is not None else len(dt)
            st, rep, label = len(dt[:p].rstrip()), ' := sorry', name
        else:
            bb = by_block(dt, pos, p)
            if bb is None:
                stuck.append((f, ln, f'{kind} {name}: error in its body outside every `by` block (data, not sorried)')); continue
            (st, en), rep, label = bb, 'by sorry', f'{name} [{kind} by-block]'
        if dt[st:en].strip() == rep.strip():
            stuck.append((f, ln, f'{label}: error remains after its proof was sorried')); continue
        acts.setdefault((ds + st, ds + en), (rep, label, s + 1, (ln, col)))
    kept = []
    for (st, en), v in sorted(acts.items(), key=lambda kv: (kv[0][0], -kv[0][1])):
        if kept and st < kept[-1][1]:
            continue
        kept.append((st, en) + v)
    return kept, stuck


def parse(logtext):
    errs, unparsed = {}, []
    cur = None
    for l in logtext.splitlines():
        m = ERR.match(l)
        if cur is not None:
            if m or re.match(r'^(error|warning|info|trace):|^[✔✖⚠ℹ] ', l) or l.startswith('Some required') or len(cur) >= 40:
                cur = None
            else:
                cur.append(l)
        if m:
            k = (m.group(1), int(m.group(2)), int(m.group(3)))
            if k not in FULL:
                FULL[k] = cur = [l[len('error: '):]]
            errs.setdefault(m.group(1), set()).add((int(m.group(2)), int(m.group(3))))
            MSG.setdefault((m.group(1), int(m.group(2))), m.group(4)[:160])
        elif l.startswith('error:') and l not in ('error: build failed',) and not l.startswith('error: Lean exited'):
            unparsed.append(l[:200])
    return errs, unparsed


def apply(errs, it, rows, stuck):
    progress = False
    for f, es in sorted(errs.items()):
        rp = os.path.realpath(f)
        if not rp.startswith(lib_root):
            stuck.extend((f, ln, 'file outside ./ConsensusLean of this worktree: not edited') for ln, _ in es); continue
        text = open(rp).read()
        kept, st = plan(f, text, es)
        stuck.extend(st)
        for s, e, rep, label, line, (eln, ecol) in sorted(kept, reverse=True):
            text = text[:s] + rep + text[e:]
            rows.append((os.path.relpath(rp, root)[:-5].replace('/', '.'), label, line, it, layer(os.path.relpath(rp, root))))
            FIRST.append((rows[-1][0], label, it, '\n'.join(FULL.get((f, eln, ecol), [f'{f}:{eln}:{ecol}: (message not captured)']))))
            progress = True
        open(rp, 'w').write(text)
    return progress


rows, stuck, unparsed_all, t0 = [], [], [], time.time()
FIRST = []  # (module, declaration, iteration, first Lean error of that declaration)
it, rc, clean = 0, None, False
if dry_log:
    errs, unparsed = parse(open(dry_log).read())
    unparsed_all += unparsed
    apply(errs, 1, rows, stuck)
else:
    for it in range(1, max_iters + 2):
        if os.environ.get('DISK_BASE_MB'):
            st = os.statvfs(root); used = (st.f_blocks - st.f_bfree) * st.f_frsize // 2**20
            added, stop_at = used - int(os.environ['DISK_BASE_MB']), int(os.environ.get('DISK_STOP_MB', '5120'))
            print(f'iter {it}: disk added {added} MiB (stop at {stop_at})', flush=True)
            if added >= stop_at:
                print(f'STOP: disk guard, {added} MiB added since setup', flush=True); break
        if os.environ.get('GUARD_CMD'):
            g = subprocess.run([os.environ['GUARD_CMD']], capture_output=True, text=True)
            print(f'iter {it}: {g.stdout.strip()}', flush=True)
            if g.returncode != 0:
                print('STOP: footprint guard', flush=True); break
        t = time.time()
        r = subprocess.run(['lake', 'build', target], capture_output=True, text=True)
        rc, logtext = r.returncode, r.stdout + r.stderr
        open(f'{out}/iter-{it}.log', 'w').write(logtext)
        errs, unparsed = parse(logtext)
        unparsed_all += [(it, u) for u in unparsed]
        print(f'iter {it}: build exit {rc}, {int(time.time() - t)}s, error files {len(errs)}, unparsed errors {len(unparsed)}', flush=True)
        if rc == 0:
            clean = True; break
        if not errs:
            print('STOP: the build failed without positioned errors (see unparsed errors)', flush=True); break
        spec = sorted(f for f in errs if layer(f) == 'Spec')
        if os.environ.get('STOP_ON_SPEC') == '1' and spec:
            print(f'STOP: Spec files fail to compile: {spec}', flush=True)
            stuck.extend((f, ln, 'Spec file fails to compile') for f in spec for ln, _ in sorted(errs[f])); break
        if it > max_iters or time.time() - t0 > max_secs:
            print(f'STOP: budget reached with {len(errs)} error files left', flush=True); break
        if not apply(errs, it, rows, stuck):
            print('STOP: no progress possible', flush=True); break

with open(f'{out}/first-errors.txt', 'w') as fh:
    for m, label, i, msg in FIRST:
        fh.write(f'== {m} :: {label} (iter {i})\n{msg}\n\n')
with open(f'{out}/sorried.tsv', 'w') as fh:
    for row in rows:
        fh.write('\t'.join(map(str, row)) + '\n')
mods = sorted({m for m, *_ in rows})
with open(f'{out}/summary.txt', 'w') as fh:
    fh.write(f'iterations (builds) {it}; final build exit {rc}; elapsed {int(time.time() - t0)}s\n')
    if not clean and not dry_log:
        fh.write('NOT CLEAN: modules importing a still-failing module were never compiled; counts are a lower bound\n')
    for lay in ('Lemmas', 'Proofs', 'Spec', 'Statements', 'other'):
        rr = [x for x in rows if x[4] == lay]
        if rr:
            fh.write(f'{lay}: modules {len({x[0] for x in rr})}, declarations {len(rr)} '
                     f'(def by-blocks {sum("by-block]" in x[1] for x in rr)}, where auxiliaries {sum("[where]" in x[1] for x in rr)})\n')
    fh.write(f'total: modules sorried {len(mods)}, declarations {len(rows)}\n')
    for m in mods:
        fh.write(f'{m}: ' + ', '.join(f'{n} (iter {i})' for mm, n, _, i, _ in rows if mm == m) + '\n')
    for f, ln, why in dict.fromkeys(stuck):
        fh.write(f'STUCK {f}:{ln}: {why} | {MSG.get((f, ln), "")}\n')
    for u in unparsed_all:
        fh.write(f'UNPARSED {u}\n')
print(open(f'{out}/summary.txt').read())
sys.exit(0 if clean or dry_log else 2)
