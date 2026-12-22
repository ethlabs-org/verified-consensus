# Fixtures for the comparator-config glue of scripts/check.sh (step 9).
`names.txt` stands in for the theorem names that `challenge_ok` reads from the challenge; config-good.json
passes, every other config must be rejected (config-multi: two JSON objects; config-empty with names-empty.txt).
`challenge-{import,fewer,twice,rename,weaker,extra,hidden}.lean` (header-only, never built) are rejected by
`challenge_ok`: an import besides the statements modules, a statement without a theorem, a statement stated
twice in place of another, a theorem named after another protocol, a theorem whose statement is not a closed
statement of the modules, an extra declaration, a declaration between two comments on one line.
