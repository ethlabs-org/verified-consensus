#!/usr/bin/env python3
"""The cited-names checks of scripts/check.sh step 12; they need no build and run in milliseconds.

names <index.lean> <doc.md>...
    Every token `Consensus.<...>` anywhere in the docs (prose, inline code and fenced code alike; the token runs to
    the next space or punctuation mark of `TOKEN_END`, trailing dots dropped; a closing `'`, `!` or `?` stays part
    of it) is a cited name: it must be a plain name (identifier characters only; anything else, e.g.
    `Consensus.«x»`, fails rather than being truncated) and be listed in the index as a line `example := ``Name`.
    The index may hold only `module`, `[public] import M`, those lines and comments (nested block comments and line
    comments), so every listed line is elaborated as written: no string literal, `#guard_msgs`, `#exit`, `open` or
    `namespace` can hide or redirect one. The index is built by `lake test`, and a resolved name literal ``Name
    fails unless Name is a declaration (`@Name` would also accept a field of a constant), so a cited name is checked
    to exist (as FLT's and Carleson's `checkdecls` check their blueprints). A missing doc or index, or no doc,
    fails.

tex <index.lean> <paper.tex>...
    A LaTeX paper leaves out namespaces, so here a cited name is any `\\texttt{...}` and, outside math, any other word
    with a capital after a lowercase letter, in any font (`FrameOK`; not the words of `TEX_WORDS`). Comments are
    dropped, `\\_` is `_`, and `\\allowbreak`, `\\-` and white space inside a name vanish. Each must be one of
    * an end or a beginning of a name listed in the index, at a dot (`AC.PoolCap` and `Consensus.Goldilocks` for
      `Consensus.Goldilocks.AC.PoolCap`),
    * an axiom of `AXIOMS`,
    * with a `/` or a file ending: a tracked path of the repository, or an end of one, or a folder or module on one
      (`Statements/Correct`).
    So the name of a deleted declaration fails: it cannot stay in the index, which the build elaborates. A predicate of
    the paper that no Lean declaration has is set in math ($\\mathsf{JointRet}$). `\\verb`, `\\lstinline` and `\\path` fail,
    since this check does not read them. A missing paper or index, or no paper, fails.

Each failure prints `FAIL[docs] ...`; the exit status is 1 on any failure.
"""
import re, subprocess, sys
from pathlib import Path

COMPONENT = r"[\w'!?₀-₉ₐ-ₜ]+"  # \w is Unicode in Python 3
NAME = r"Consensus(?:\." + COMPONENT + r")+"
TOKEN_END = "`,;:()[]{}|*\"<>"
# A token starts after anything but a letter or digit (also after `'`, `.` of `_root_.`, `_` of `_emphasis_`).
TOKEN = re.compile(r"(?<![^\W_])Consensus\.[^\s" + re.escape(TOKEN_END) + r"]*")
INDEX_LINE = re.compile(r"module|(public )?import \S+|example := ``(" + NAME + r")")

AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TEX_WORDS = {"ePBS"}
TEX_COMMENT = re.compile(r"(?<!\\)((?:\\\\)*)%.*\n?")
TEX_MATH = re.compile(r"(?<!\\)\$\$?[^$]*(?<!\\)\$\$?|\\\[.*?\\\]|\\\(.*?\\\)", re.S)
TEX_TT = re.compile(r"\\texttt\s*\{((?:[^{}\\]|\\.|\{\})*)\}", re.S)
TEX_WORD = re.compile(r"(?<![\w\\])(?=[\w.]*[a-z][A-Z])[^\W\d][\w.]*")

def strip_comments(src):  # as scripts/check-boundaries.py: nested block comments and line comments become blanks
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; out.append("  "); continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; out.append("  "); continue
        if not depth and src.startswith("--", i):
            while i < n and src[i] != "\n":
                i += 1
            continue
        out.append(src[i] if not depth or src[i] == "\n" else " "); i += 1
    return "".join(out)

def read(path, what, fails):
    try:
        return Path(path).read_text(encoding="utf-8")
    except OSError as e:
        fails.append(f"FAIL[docs] cannot read {what} {path}: {e.strerror}")
        return None

def index_names(index, fails):
    listed = set()
    src = read(index, "name index", fails)
    if src is not None:
        for k, line in enumerate(strip_comments(src).splitlines(), 1):
            line = line.strip()
            if not line:
                continue
            m = INDEX_LINE.fullmatch(line)
            if not m:
                fails.append(f"FAIL[docs] {index}:{k}: not a `module`, `import` or `example := ``Name` line: {line[:60]}")
            elif m.group(2):
                listed.add(m.group(2))
    return listed

def names(index, docs):
    fails = []
    listed = index_names(index, fails)
    if not docs:
        fails.append("FAIL[docs] no doc files given")
    total = 0
    for d in docs:
        text = read(d, "doc", fails)
        if text is None:
            continue
        cited = set()
        for tok in (t.rstrip(".") for t in TOKEN.findall(text)):
            if re.fullmatch(NAME, tok):
                cited.add(tok)
            else:
                fails.append(f"FAIL[docs] {d}: `{tok}` is not a plain name (identifier characters only)")
        total += len(cited)
        for n in sorted(cited - listed):
            fails.append(f"FAIL[docs] {d} cites `{n}`, which {index} does not list (example := ``{n})")
    if not fails:
        print(f"  {total} names cited in {len(docs)} docs, all listed in {index}")
    return fails

def paths():  # every suffix, at a `/`, of a tracked or new file, of its module and of its folders
    out = subprocess.run(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                         capture_output=True, text=True, check=True).stdout
    known = set()
    for f in filter(None, out.split("\0")):
        parts = f.split("/")
        for j in range(1, len(parts) + 1):
            for i in range(j):
                known.add("/".join(parts[i:j]))
        for i in range(len(parts)):
            known.add("/".join(parts[i:]).removesuffix(".lean"))
    return known

def tex(index, papers):
    fails = []
    listed = index_names(index, fails)
    ends = AXIOMS | {".".join(p[i:]) for p in (n.split(".") for n in listed) for i in range(len(p))} \
                  | {".".join(p[:i]) for p in (n.split(".") for n in listed) for i in range(1, len(p))}
    known = paths()
    if not papers:
        fails.append("FAIL[docs] no papers given")
    total = 0
    for d in papers:
        text = read(d, "paper", fails)
        if text is None:
            continue
        text = TEX_COMMENT.sub(lambda m: m.group(1) + "\n", text)
        for m in re.finditer(r"\\(verb|lstinline|path)(?![A-Za-z])", text):
            fails.append(f"FAIL[docs] {d}: \\{m.group(1)} is not read by this check: use \\texttt")
        if text.count("\\texttt") != len(TEX_TT.findall(text)):
            fails.append(f"FAIL[docs] {d}: a \\texttt whose argument is not a plain name")
        prose = TEX_TT.sub(" ", TEX_MATH.sub(" ", text)).replace("\\_", "_").replace("\\allowbreak", "")
        cited = {re.sub(r"\\allowbreak(?![A-Za-z])|\\-|\{\}|\s", "", t).replace("\\_", "_") for t in TEX_TT.findall(text)}
        cited |= {w.rstrip("._") for w in TEX_WORD.findall(re.sub(r"\\[A-Za-z@]+", " ", prose))} - TEX_WORDS
        total += len(cited)
        for t in sorted(cited):
            if "/" in t or t.endswith((".lean", ".md", ".tex")):
                if t.rstrip("/") not in known:
                    fails.append(f"FAIL[docs] {d} cites the path `{t}`, which is not in the repository")
            elif t not in ends:
                fails.append(f"FAIL[docs] {d} cites `{t}`, but {index} lists no such name (example := ``Consensus.….{t})")
    if not fails:
        print(f"  {total} names and paths cited in {len(papers)} papers, all found")
    return fails

def main(argv):
    if len(argv) >= 2 and argv[0] in ("names", "tex"):
        fails = {"names": names, "tex": tex}[argv[0]](argv[1], argv[2:])
    else:
        print(__doc__, file=sys.stderr)
        return 2
    for f in fails:
        print(f)
    return 1 if fails else 0

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
