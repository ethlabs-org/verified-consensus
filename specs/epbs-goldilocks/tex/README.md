# ePBS Goldilocks specification

`spec.tex` defines the status-refined available chain. The node composition and finality gadget are included directly from the Goldilocks specification. `claims.tex` states the guarantees and their run restrictions.

Build: `latexmk -pdf spec.tex` and `latexmk -pdf claims.tex`; each builds standalone. Both take their packages and
notation from `../../goldilocks/tex/shared/preamble.tex`. The `tex` workflow compiles them when `specs/**` changes.

Run `python3 flatten.py spec.tex` from this directory to read the specification with shared sections expanded.
