# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is
stated in `FHSolution` exactly as in `FHChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound`
and `Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../FHChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions (a verbatim copy of `FockHypersurfaces/Defs.lean`) and the 14 main statements with `sorry`. Generated. |
| `statements.lean` | The statements, copied verbatim from the project by `../scripts/extract_statements.py`. Generated. |
| `../FHSolution.lean` | Imports the project. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/extract_statements.py
python3 scripts/make_challenge.py
scripts/run_comparator     # or: lake comparator --config comparator/config.json
```

`lake comparator` needs `bubblewrap`. `scripts/run_comparator` adds what our machine needs: a memory limit, locks shared with other projects, and `scripts/bwrap-pkgs`, because there `.lake/packages` is a symlink to a directory outside the project.
