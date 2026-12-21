"""Join the prototype parts into standalone files, since prototypes/ is not a Lake library.

Usage, from the repository root: python3 prototypes/assemble.py <output folder>
Then check each file with `lake lean <file>`. RealAll needs the two AC Spec modules built, and
ChainAll the modules that Chain.lean imports.
"""
import pathlib, re, sys

here = pathlib.Path(__file__).parent
out = pathlib.Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
OPTS = "".join(f"set_option linter.{o} false\n" for o in (
    "all", "style.longLine", "unusedSectionVars", "unusedDecidableInType", "deprecated"))
OPENS = "open Relation Consensus\nopen scoped Classical\n"


def read(name):
    return re.sub(r"(?m)^#print.*\n", "", (here / name).read_text())


def body(text, start="namespace Proto.Kernel"):
    return text[text.index(start):]


kernel, run, real, chain = map(read, ("Kernel.lean", "RunKernel.lean", "RealAC.lean", "Chain.lean"))
imports = lambda t: "".join(l + "\n" for l in t.split("\n") if l.startswith("import "))
axioms = lambda *names: "".join(f"#print axioms {n}\n" for n in names)

(out / "Accountability.lean").write_text((here / "Accountability.lean").read_text())
(out / "Core.lean").write_text((here / "Core.lean").read_text())
(out / "RunAll.lean").write_text(imports(kernel) + OPTS + body(kernel) + body(run) + axioms(
    "Proto.Kernel.Run.UpdateStep.adopts", "Proto.Kernel.Run.SlotStep.voteLine",
    "Proto.Kernel.IsResult.extends", "Proto.Kernel.lock_to_tip"))
(out / "RealAll.lean").write_text(imports(real) + OPTS + body(kernel) + OPENS
    + body(real, "namespace Proto.Stock") + axioms("Proto.Stock.next_vote", "Proto.Epbs.next_vote"))
tree = body(real, "namespace Proto.Epbs")
tree = tree[:tree.index("/-- A non-equivocator whose")] + "end Proto.Epbs\n"
(out / "ChainAll.lean").write_text(imports(chain) + OPTS + OPENS + body(kernel) + body(run) + tree
    + body(chain, "/-! ## Stock -/") + axioms("Proto.StockRun.later", "Proto.EpbsRun.step"))
