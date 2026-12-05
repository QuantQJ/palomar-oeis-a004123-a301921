# Verification record

| | |
|---|---|
| Lean | 4.35.0 (`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`), official release, arm64 macOS |
| Mathlib | `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`; its dependencies as pinned in `lake-manifest.json` |
| Command | `lake build`, after deleting the project's build directory |
| Result | `Build completed successfully (9059 jobs).`, exit code 0, 2026-12-05 |

All 8 project modules (`OeisA004123A301921.C4Common`, `OeisA004123A301921.A004123`, `OeisA004123A301921.A301921`, `OeisA004123A301921`, `Challenge`, `Solution`, `Statements`, `Verify`) were compiled from
source in that run. Mathlib and its dependencies were taken from prebuilt object files at the pinned
revisions.

## Files

- `build.log`: full output of the command; `build_exit.txt`: its exit code. The warnings are linter
  and deprecation messages and `declaration uses sorry` for `Challenge.lean`.
- `axioms.txt`: every `depends on axioms` line of `build.log`. The lines of `Verify.lean`
  (`Verify.Bala_general`, `Verify.Bala_generalTotient`, `Verify.A004123_exists`, `Verify.A004123_periodic`, `Verify.A301921_exists`, `Verify.A301921_periodic`, `Verify.solution_general`, `Verify.solution_a004123_exists`, `Verify.solution_a004123_periodic`, `Verify.solution_a301921_exists`, `Verify.solution_a301921_periodic`, `OeisA004123A301921.general`, `OeisA004123A301921.a004123_exists`, `OeisA004123A301921.a004123_periodic`, `OeisA004123A301921.a301921_exists`, `OeisA004123A301921.a301921_periodic`)
  show `propext`, `Classical.choice`, `Quot.sound` only; the last 5 of them are the theorems of
  `Solution.lean`. The other lines are printed by the proof modules about their own theorems and show
  the same three axioms.
- `grep.txt`: word search for `sorry`, `axiom`, `native_decide`, `admit` in all `.lean` files.
  Every hit is inside a comment or docstring except `Challenge.lean:86`, `Challenge.lean:91`, `Challenge.lean:101`, `Challenge.lean:107`, `Challenge.lean:117`, the placeholder proofs of
  the Challenge theorems, which are required there.
- `port.py`: the script that produced the ported proof files from the source repository
  (arguments used: `<source checkout> . OeisA004123A301921 C4Common=C4Common A004123=A004123 A301921=A301921`).
- `port_check.py`, `port_check.txt`: with the same arguments, undoes the mechanical edits of
  `PORTING.md` and compares each ported file with its source in QuantQJ/oeis-proofs at commit
  `68a3540e7bf787f7332b67f20e4e9f3a7b86cc0a`, byte for byte (no difference); checks the `module`
  header and the length of every `.lean` file and the size of `Challenge.lean`; repeats the keyword
  search with comments removed (the only keyword found is the `sorry` of `Challenge.lean`).
- `PrintChallenge.lean`, `PrintSolution.lean`, `statement_Challenge.txt`, `statement_Solution.txt`:
  the definitions and the types of the theorems, printed fully elaborated (`pp.all`) from `Challenge`
  and from `Solution` with `lake env lean verification/PrintChallenge.lean` and the same for
  `PrintSolution.lean`. The two outputs are identical byte for byte.

## Not done

- Comparator (`lake comparator`, or Palomar's workflow) was not run. The comparison of the two
  printouts above is a weaker substitute: it shows that the statements and the definitions elaborate
  to the same terms in both modules, and `Verify.lean` shows the axioms.
- No independent kernel (con-ron, con-leche, NanoDa) was run.
- The workflow `.github/workflows/palomar-preflight.yml` has not been run.
