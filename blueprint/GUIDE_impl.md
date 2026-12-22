# Guide for implementers
Replace the `sorry`s of your files by proofs, following `blueprint/Mxx_*.md`. Statements are frozen at tag `scaffold-reviewed`
(`python3 scripts/check_statements.py scaffold-reviewed .` must report no change). You may add helper lemmas (private, or with a docstring) and
split files. If a frozen statement is false or unprovable, stop on it and report precisely; never weaken it.
No sorry left in what you report as done, no axiom, admit, native_decide, `maxHeartbeats` above 800000, no linter suppression
(`set_option linter…`, `have _ := h`, `_h`): fix the code. Search Mathlib and `.lake/packages/TauCeti` first (it has the Levi form, `∂̄`, Montel, Weyl, polar
coordinates, Hausdorff measure). The finished siblings MR1340337, MR1655834 (one-variable versions; Apache-2.0, read only) may be copied with a provenance line.
Record deviations in "Implementation notes" at the end of the module document; mistakes of the *paper* there too, tagged NOTEBOOK.

Mechanics. Work only in your own worktree and branch. **Only one Lean process of this project runs at a time** (the scripts take the lock).
Iterate with `scripts/lcheckfile FockHypersurfaces/X.lean` (seconds; imports must be built) and build with `scripts/lcheck X` at the end of a file. Never plain `lake build`,
never `lake update/clean/cache`; never modify `.lake/packages`, `Defs.lean` or siblings. Keep each command under a minute: test hard lemmas alone in `scratch/`
(gitignored), split long proofs. Commit often (a usage limit may interrupt you), stage files by name, do not push. Commit messages end with
`Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`. Lines ≤ 100, files ≤ 1500 lines, proofs ≤ 100 lines.
Final report: per declaration proved / not proved (why), statement problems, last check output.
The shared packages are mounted read-only in `scripts/lbuild` and `scripts/llean`. Some Tau Ceti modules are **not prebuilt** (check that the `.olean` exists under `.lake/packages/TauCeti/.lake/build/lib/lean`):
do not import those, and never try to build them there; prove what you need, or copy it into the project with a provenance line (Apache 2.0). `ContDiffBump` cannot be shown to be circled: use `exists_isCutoff`.
