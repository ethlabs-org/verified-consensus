# Design prototypes

Standalone Lean files that test repository designs. Nothing in the library imports them, and they are
not a Lake target. They were checked against `ac245c2c94` with no `sorry` and only the standard axioms.

| File | What it shows |
|---|---|
| `Accountability.lean` | Accountable safety once, for vote power that depends on the chain; the stock and rotating-set rules satisfy its one condition. |
| `Kernel.lean` | Walk, locks, unlocking, veto, record and confirmation over any candidate tree. |
| `RealAC.lean` | The unmodified stock and ePBS vote walks and unlock rules as instances of `Kernel.lean`. |
| `RunKernel.lean` | The slot induction and the adoption argument over a data-only run. |
| `Chain.lean` | "A later update adopts the proposal" for the real stock and ePBS runs, from `RunKernel.lean`. |
| `Core.lean` | A protocol-blind core, and a simulation theorem that carries every claim from a general machine to a plain one. |

To check them: `python3 prototypes/assemble.py <folder>`, then `lake lean <folder>/<file>`.
