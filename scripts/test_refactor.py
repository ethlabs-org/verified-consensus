#!/usr/bin/env python3
"""Self-test of scripts/Refactor.lean on a throwaway package. Each operation must write exactly the expected text, and list
the declarations named here among what it leaves; the results of `param` and `premise` must build. The cases are places where a tool goes wrong that works on
the text, applies an argument at the wrong place, or edits where a person has to decide."""
from pathlib import Path
import itertools
import os
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent.parent

# Text between ⟦ and ⟧ is in the expected result only; text between ⟪ and ⟫ is in the source only.
PARAM = '''module
public section

/-! Text about a Service stays, and so does its    layout. -/
namespace Net
abbrev Time := Nat

/-- A `Service 0`. -/
structure Service (start : Time)⟦ (arr : Time)⟧ (hold : Time := 0) : Prop where
  late : start ≤ start + hold

/-- Another structure of the same name. -/
structure Other.Service (start : Time) : Prop where
  pos : 0 ≤ start

/-- It passes `Service` on. -/
def Both (a b : Time)⟦ (arr : Time)⟧ : Prop := Service a⟦ arr⟧ ∧ Service b⟦ arr⟧ -- Service a

⟦variable {arr : Time}

⟧theorem Service.both {a : Time} (h : Service a⟦ arr⟧) : Both a a⟦ arr⟧ := ⟨h, h⟩

theorem Both.left {a b : Time} (h : Both a b⟦ arr⟧) : -- the first
    Service a⟦ arr⟧ := h.1

theorem named (h : Service (hold := 1) 3⟦ arr⟧) : Service 3⟦ arr⟧ 1 := h
theorem other (h : Other.Service 1) : 0 ≤ 1 := h.pos
theorem supplied : Service 0⟦ 7⟧ := ⟨Nat.le_refl 0⟩
theorem inside : True := by
  have _h : Service 0⟦ 7⟧ := supplied
  trivial
end Net

namespace Net.Later
⟦variable {arr : Time}

⟧theorem again {a : Time} (h : Service a⟦ arr⟧) : Service a⟦ arr⟧ := h
end Net.Later
'''
PREMISE = '''module
public section

theorem low {n m : Nat}⟦ (h : 0 < n)⟧ : n + m = m + n := Nat.add_comm n m
theorem pass (k : Nat)⟦ (h : 0 < k)⟧ : k + 1 = 1 + k := low⟦ (h := h)⟧
theorem pass_twice (b : Nat) (_ : b = b)⟦ (h : 0 < b)⟧ : b + 1 = 1 + b ∧ True :=⟪ ⟫⟦
    ⟧⟨pass⟦ (h := h)⟧ b, trivial⟩
theorem has (k : Nat) (pos : 0 < k) : k + 2 = 2 + k := Eq.trans ⟦(⟧low⟦ (h := pos))⟧ rfl
theorem number : 5 + 1 = 1 + 5 := low⟦ (h := (by decide))⟧
theorem value (f : Nat → Nat) : f 0 + 1 = 1 + f 0 := low
theorem number' : 5 + 1 = 1 + 5 := low⟦ (h := (Nat.succ_pos 4))⟧
theorem function : ∀ k : Nat, k + 3 = 3 + k := fun _ => low
theorem function' : ∀ k : Nat, k + 1 = 1 + k := pass
theorem bullet (firstOfTwoNumbers secondOfTwoNumbers : Nat)⟦ (h : 0 < firstOfTwoNumbers)⟧ : True := by
  · have _step : firstOfTwoNumbers + secondOfTwoNumbers = _ := Eq.trans ⟦(⟧low⟦ (h := h))⟧⟪ ⟫⟦
      ⟧(Eq.refl (_ + _))
    trivial
theorem words (number : Nat)⟦ (h : 0 < number)⟧ : number + 1 = 1 + number := low⟦ (h := h)⟧⟪ ⟫⟦
    ⟧-- a  comment  with  blanks  stays  as  it  is
theorem quoted (n : Nat)⟦ (h : 0 < n)⟧ : n + 1 = 1 + n ∧⟪ ⟫⟦
    ⟧"a  string  with  many  blanks  stays  as  it  is,  too" ≠ "" := ⟨low⟦ (h := h)⟧, by decide⟩
'''
PLACE = '''module
public section
namespace Place

def Sits (a b : Nat)⟦ (arr : Nat)⟧ (c : Nat := 0) : Prop := a ≤ b + c

⟦variable {arr : Nat}

⟧theorem one_named (_h : Sits (a := 1) 2⟦ arr⟧ 3) : True := trivial
theorem second_named (_h : Sits (b := 2) 1⟦ arr⟧ 3) : True := trivial
theorem both_named (_h : Sits⟦ arr⟧ (a := 1) (b := 2) 3) : True := trivial
-- a named argument does not take the place of an earlier one that it determines
def Late (a : Nat) (h : 0 < a) (k : Nat)⟦ (arr : Nat)⟧ : Prop := Sits a k⟦ arr⟧ ∧ 0 < a
theorem late (p : 0 < 7) (_h : Late (h := p) 7 5⟦ arr⟧) : True := trivial
-- a value is one argument
theorem same : Sits 0 0⟦ (1 + 2)⟧ = Sits 0 0⟦ (1 + 2)⟧ := rfl
theorem same_fun : (Sits 0 0⟦ (id 3)⟧ ∧ True) = (Sits 0 0⟦ (id 3)⟧ ∧ True) := rfl
theorem same_atom : Sits 0 0⟦ (3 : Nat).succ⟧ = Sits 0 0⟦ (3 : Nat).succ⟧ := rfl
theorem written_out (_h : @Sits 1 2 0) : True := trivial
theorem has_local (h : Sits 1 2⟦ arr⟧) : True := by
  have taken := h
  trivial
end Place
'''
BASE = '''module
public section
namespace Rules
structure Rule where
  size : Nat
structure Setup where
  rule : Rule
end Rules
'''
STOCK = '''module
public import Fix.Base
public section
namespace Rules
class Rule.Stock (r : Rule) : Prop where
  size_eq : r.size = 3
instance : (Setup.mk ⟨3⟩).rule.Stock := ⟨rfl⟩
end Rules
'''
INSTANCE = '''module
⟦public import Fix.Stock
⟧public import Fix.Base
public section
namespace Rules

theorem counts {r : Rule}⟦ [r.Stock]⟧ : r = r := rfl
theorem same {s : Setup}⟦ [s.rule.Stock]⟧ (t : Setup) : s.rule = s.rule ∧ t = t := ⟨counts, rfl⟩
variable (s : Setup)
theorem both⟦ [s.rule.Stock]⟧ : s.rule = s.rule ∧ s = s := same s
structure Checked where
  rule : Rule
  fine : rule = rule
def checked (s : Setup)⟦ [s.rule.Stock]⟧ : Checked := ⟨s.rule, (both s).1⟩
theorem concrete : (Setup.mk ⟨3⟩).rule = ⟨3⟩ := (counts (r := (Setup.mk ⟨3⟩).rule)).trans rfl
private theorem hidden⟦ [s.rule.Stock]⟧ : s = s := (both s).2
theorem shown⟦ [s.rule.Stock]⟧ : s = s := hidden s
theorem two (a b : Setup) : a.rule = a.rule ∧ b.rule = b.rule := ⟨counts, counts⟩
theorem other (n : Nat) : n = n := rfl
end Rules
'''
CONCRETE = '''module
public import Fix.Instance
⟦import Fix.Stock
⟧import Fix.Base
public section
theorem concrete_too : (Rules.Setup.mk ⟨3⟩).rule = ⟨3⟩ := (Rules.both (Rules.Setup.mk ⟨3⟩)).1.trans rfl
'''
USER = '''module
public import Fix.Instance
public import Fix.Stock
public section
theorem elsewhere (s : Rules.Setup)⟦ [s.rule.Stock]⟧ : s.rule = s.rule := (Rules.both s).1
theorem has_it (s : Rules.Setup) [s.rule.Stock] : s = s := (Rules.both s).2
'''
DROP = '''module
public section

theorem clean (n : Nat)⟪ (_same : n = n)⟫ (hn : 0 < n) : n ≠ 0 := Nat.ne_of_gt hn
theorem feeds (n : Nat)⟪ (hs : n = n)⟫ (hn : 0 < n) : n ≠ 0 := clean n⟪ hs⟫ hn
theorem feeds_twice (n : Nat) (⟪hs ⟫hn : n = n) (h0 : 0 < n) : n ≠ 0 ∧ n = n := ⟨feeds n⟪ hs⟫ h0, hn⟩
theorem still_used (n : Nat) (hs : n = n) (hn : 0 < n) : n ≠ 0 ∧ n = n := ⟨clean n⟪ hs⟫ hn, hs⟩
theorem local_fact (n : Nat) (hn : 0 < n) : n ≠ 0 := by
  have only_fed : n = n := rfl
  exact clean n⟪ only_fed⟫ hn
theorem Nat.dotted (n : Nat)⟪ (_a : n = n)⟫ (b : 0 < n) : 0 < n := b
theorem dots (n : Nat) (h : 0 < n) : 0 < n := n.dotted⟪ rfl⟫ h
theorem by_name (n : Nat) (h : 0 < n) : 0 < n := Nat.dotted (b := h)⟪ (_a := rfl)⟫ n
theorem eq_of (n : Nat)⟪ (_b : n = n)⟫ : n = n := rfl
theorem nested (n : Nat) (hn : 0 < n) : n ≠ 0 := clean n⟪ (eq_of n rfl)⟫ hn
theorem loses {k : Nat} (n : Nat)⟪ (_hk : k = k)⟫ : n = n := rfl
theorem unknown (n : Nat) : n = n := loses n⟪ (rfl : 3 = 3)⟫
theorem half_taken (n : Nat) (hs : n = n)⟪ (hu : n = n)⟫ (hn : 0 < n) : ∀ m : Nat, m = m → n ≠ 0 :=
  have both := And.intro hs hn; fun _ _ => clean n⟪ hu⟫ both.2
theorem unapplied : ∀ n : Nat, n = n → 0 < n → n ≠ 0 := clean
'''

RECORD = '''module
public section

structure Held (n : Nat)⟪ (cm : Nat → Nat)⟫ : Prop where
  pos : 0 < n
  used : cm 0 = cm 0
structure Wraps (n : Nat)⟪ (cm : Nat → Nat)⟫ : Prop where
  held : Held n⟪ cm⟫
theorem Held.twice⟪ {cm : Nat → Nat}⟫ {n : Nat} (h : Held n⟪ cm⟫) : 0 < n ∧ True := ⟨h.pos, trivial⟩
theorem through {n : Nat}⟪ {cm : Nat → Nat}⟫ (h : Wraps n⟪ cm⟫) : 0 < n := (h.held.twice⟪ (cm := cm)⟫).1
theorem inferred {n : Nat}⟪ {cm : Nat → Nat}⟫ (h : Held n⟪ cm⟫) : 0 < n := by
  have _again := h.used
  exact h.pos
theorem named {n : Nat}⟪ {cm : Nat → Nat}⟫ (h : Held n⟪ cm⟫) : cm 0 = cm 0 := h.used
structure Around {n : Nat}⟪ {cm : Nat → Nat}⟫ (h : Held n⟪ cm⟫) : Prop where
  pos : 0 < n
theorem around {n : Nat}⟪ {cm : Nat → Nat}⟫ (h : Held n⟪ cm⟫) : Around⟪ (cm := cm)⟫ h := ⟨h.pos⟩
theorem kept {n : Nat} {cm : Nat → Nat} (h : Held n⟪ cm⟫) (_two : cm 1 = 2) : 0 < n := h.pos
theorem made (cm : Nat → Nat) : Held 1⟪ cm⟫ := ⟨Nat.one_pos, rfl⟩⟪

variable {vm : Nat → Nat}⟫
theorem from_variable {n : Nat} (h : Wraps n⟪ vm⟫) : 0 < n := through h
'''


def before(t): return re.sub(r'⟦.*?⟧', '', t, flags=re.S).replace('⟪', '').replace('⟫', '')
def after(t): return re.sub(r'⟪.*?⟫', '', t, flags=re.S).replace('⟦', '').replace('⟧', '')


failures = 0


def expect(what, ok, detail=''):
    global failures
    print(f"  {'ok  ' if ok else 'FAIL'}  {what}")
    if not ok:
        failures += 1
        print(detail)


def main():
    with tempfile.TemporaryDirectory(prefix='refactor-test-') as d:
        d = Path(d)
        env = dict(os.environ, LAKE_ARTIFACT_CACHE='false', LAKE_CACHE_DIR=str(d / 'cache'))

        def run(*cmd):
            r = subprocess.run(cmd, cwd=d, env=env, capture_output=True, text=True)
            return r.returncode, r.stdout + r.stderr

        def tool(*args): return run('lake', 'env', 'lean', '--run', str(ROOT / 'scripts/Refactor.lean'), *args, '--lib=Fix')

        (d / 'lean-toolchain').write_text((ROOT / 'lean-toolchain').read_text())
        (d / 'lakefile.toml').write_text('name = "fixture"\n[[lean_lib]]\nname = "Fix"\nglobs = ["Fix.+"]\n')
        (d / 'Fix').mkdir()
        cases = {'Param': PARAM, 'Premise': PREMISE, 'Base': BASE, 'Stock': STOCK, 'Instance': INSTANCE, 'User': USER, 'Concrete': CONCRETE,
                 'Drop': DROP, 'Record': RECORD, 'Place': PLACE}
        files = {n: d / 'Fix' / f'{n}.lean' for n in cases}

        def restore():
            for n, f in files.items(): f.write_text(before(cases[n]))

        def written(n, out, *more):
            """The operation changed its own files as expected, and no other."""
            for m, f in files.items():
                want = after(cases[m]) if m in (n, *more) else before(cases[m])
                got = f.read_text()
                expect(f'{n}: text of {m}.lean', got == want, f'--- expected\n{want}\n--- got\n{got}\n--- output\n{out}')

        def left(n, out, why, *names):
            # the list is the indented lines after its heading
            rest = iter(out.split('\n'))
            any(l.startswith(why) for l in rest)
            got = {l.split(': ', 1)[1].split(' ')[0] for l in itertools.takewhile(lambda l: l.startswith('  '), rest)}
            expect(f'{n}: lists "{why}": {", ".join(names) or "nothing"}', got == set(names), out)

        def refuses(what, why, *args):
            rc, out = tool(*args)
            expect(f'it refuses {what}, and edits nothing', rc != 0 and why in out
                   and all(f.read_text() == before(cases[n]) for n, f in files.items()), out)

        restore()
        rc, out = run('lake', 'build', 'Fix')
        expect('the sources build', rc == 0, out)

        refuses('a binder that does not exist', 'does not end an explicit binder', 'param', 'Place.Sits@none', 'arr', 'Nat')
        refuses('a place inside a binder', 'does not end an explicit binder', 'param', 'Place.Sits@a', 'arr', 'Nat')
        refuses('a parameter with a name in use', 'the name `taken` is in use', 'param', 'Place.Sits', 'taken', 'Nat')
        refuses('a premise with a name in use', 'the name `b` is in use', 'premise', 'b', 'low:0 < n')
        refuses('sorry as a value', 'contains `sorry`', 'param', 'Place.Sits', 'arr', 'Nat', '--value=Place.has_local:sorry')
        refuses('admit as a common term', 'contains `sorry`', 'premise', 'h', 'low:0 < n', '--else=(by admit)')
        refuses('a value with a comment', 'contains a comment', 'param', 'Place.Sits', 'arr', 'Nat', '--value=Place.same:1 --')
        refuses('two names', 'is not a name', 'param', 'Place.Sits', 'arr more', 'Nat')
        blocked = files['User'].with_suffix('.lean.refactor-new')
        blocked.mkdir()
        refuses('to write when one file cannot be written', 'nothing is edited', 'premise', '[]', 'Rules.counts:r.Stock')
        expect('it removes what it staged', list(blocked.parent.glob('*.refactor-new')) == [blocked])
        blocked.rmdir()

        rc, out = tool('param', 'Place.Sits', 'arr', 'Nat', '--dry')
        expect('--dry lists the file', out.endswith('in 1 files:\n  Fix/Place.lean\n'), out)
        rc, out = tool('param', 'Place.Sits', 'arr', 'Nat', '--value=Place.same:1 + 2', '--value=Place.same_fun:id 3',
                       '--value=Place.same_atom:(3 : Nat).succ')
        written('Place', out)
        expect('it lists the file', out.endswith('in 1 files:\n  Fix/Place.lean\n'), out)
        left('Place', out, 'arguments in an unclear order', 'Place.written_out')
        files['Place'].write_text(files['Place'].read_text().replace('@Sits 1 2 0', '@Sits 1 2 arr 0'))
        rc, out = run('lake', 'build', 'Fix.Place')
        expect('Place: the result builds once the listed theorem is repaired', rc == 0, out)
        restore()
        run('lake', 'build', 'Fix')

        param = ['param', 'Net.Service@start', 'arr', 'Time']
        rc, out = tool(*param, '--dry')
        expect('--dry writes nothing', rc == 0 and all(f.read_text() == before(cases[n]) for n, f in files.items()), out)
        left('Param', out, 'supplies it', 'Net.supplied')
        left('Param', out, 'uses it only in the proof', 'Net.inside')
        left('Param', out, 'builds the structure', 'Net.supplied')
        rc, out = tool(*param, '--value=Net.supplied:7', '--value=Net.inside:7')
        written('Param', out)
        left('Param', out, 'supplies it')
        rc, out = tool(*param)
        expect('it refuses sources that are newer than the build', rc != 0 and 'not built from the present sources' in out, out)
        rc, out = run('lake', 'build', 'Fix.Param')
        expect('Param: the result builds', rc == 0, out)
        restore()
        run('lake', 'build', 'Fix')

        rc, out = tool('premise', 'h', 'low:0 < n', '--else=by decide', "--value=number':Nat.succ_pos 4")
        written('Premise', out)
        left('Premise', out, 'about a particular object', 'value', 'function')
        left('Premise', out, 'needs it for several objects, or not in the proof term', "function'")
        text = files['Premise'].read_text().replace('f 0 := low', 'f 0 := Nat.add_comm _ _').replace(
            'fun _ => low', 'fun _ => Nat.add_comm _ _').replace('+ k := pass\n', '+ k := fun _ => Nat.add_comm _ _\n')
        files['Premise'].write_text(text)
        rc, out = run('lake', 'build', 'Fix.Premise')
        expect('Premise: the result builds once the listed theorems are repaired', rc == 0, out)
        restore()
        run('lake', 'build', 'Fix')

        rc, out = tool('premise', '[]', 'Rules.counts:r.Stock')
        written('Instance', out, 'User', 'Concrete')
        left('Instance', out, 'needs it for several objects', 'Rules.two')
        text = files['Instance'].read_text().replace('⟨counts, counts⟩', '⟨rfl, rfl⟩')
        files['Instance'].write_text(text)
        rc, out = run('lake', 'build', 'Fix.User', 'Fix.Concrete')
        expect('Instance: the result builds once the listed theorem is repaired', rc == 0, out)
        restore()
        run('lake', 'build', 'Fix')

        rc, out = tool('drop', 'clean@_same', 'Nat.dotted@_a', 'loses@_hk', 'eq_of@_b')
        written('Drop', out)
        left('Drop', out, 'a fact only fed a dropped argument', 'local_fact')
        left('Drop', out, 'may need an implicit argument by name', 'unknown')
        left('Drop', out, 'passed without its arguments', 'unapplied')
        restore()

        rc, out = tool('drop', 'Held@cm')
        written('Record', out)
        left('Record', out, 'the proof still names a dropped parameter', 'Held', 'named')
        left('Record', out, 'the statement still names a parameter', 'kept')
        text = files['Record'].read_text().replace('used : cm 0 = cm 0', 'used : ∃ cm : Nat → Nat, cm 0 = cm 0').replace(
            ': cm 0 = cm 0 := h.used', ': ∃ cm : Nat → Nat, cm 0 = cm 0 := h.used').replace('⟨Nat.one_pos, rfl⟩', '⟨Nat.one_pos, cm, rfl⟩')
        files['Record'].write_text(text)
        rc, out = run('lake', 'build', 'Fix.Record')
        expect('Record: the result builds once the listed declarations are repaired', rc == 0, out)
    print(f'refactor self-test: {failures} failures')
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
