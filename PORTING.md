# Port to Lean's module system

Source: https://github.com/QuantQJ/oeis-proofs at commit
`68a3540e7bf787f7332b67f20e4e9f3a7b86cc0a`, directory `lean-verified`, Lean `v4.35.0`, Mathlib `v4.35.0`
(revision `56a005855ea17e0b0958f73ec801ae140b0a1679`). Lean and Mathlib versions are unchanged here.

## What was copied

| Source file | Lines in source | File here |
|---|---|---|
| `lean-verified/Proofs/C4Common.lean` | 216 | `OeisA004123A301921/C4Common.lean` |
| `lean-verified/Proofs/A004123.lean` | 98 | `OeisA004123A301921/A004123.lean` |
| `lean-verified/Proofs/A301921.lean` | 162 | `OeisA004123A301921/A301921.lean` |

`Proofs/A301921.lean` imports `Proofs/A004123.lean`, which imports `Proofs/C4Common.lean`, which
imports only Mathlib; this is the whole import closure of the source files. No other file of the source repository is included.

## Mechanical changes (by script, `verification/port.py`)

1. The leading comment of the file stays first. After it, a line `module` and a blank line are
   inserted.
2. Every `import X` becomes `public import X`.
3. A blank line and the line `@[expose] public section` are inserted after the last import.
4. Because the files have new module names, the imports `Proofs.C4Common` and `Proofs.A004123` are
   written `OeisA004123A301921.C4Common` and `OeisA004123A301921.A004123`.

Nothing else differs. Undoing these edits gives back the source files byte for byte
(`verification/port_check.py`, `verification/port_check.txt`). No declaration, statement, proof,
attribute, option, comment or docstring was edited, and no `private` modifier was added or removed.

## Non-mechanical changes

None in the ported files. The mechanical port compiled without further edits.

## Things a reader should know

- `@[expose] public section` makes every declaration of a file public and exposes every definition
  body, including helpers that a hand-written port might keep private. This was chosen because it
  changes no declaration.
- The header comment of a ported file is that of the source. It describes the source file and may
  mention results or files that are not part of this repository.
- The ported files also contain theorems that are not compared declarations of this repository
  (for example the statements of earlier Lean proofs by others that are credited in `README.md`).
  They are kept because the files are copied whole.
- The `#print axioms` commands of the source are kept; their output is in `verification/build.log`.
- The source project's Lake configuration is replaced by the `lakefile.toml` of this repository;
  `lake-manifest.json` pins the same Mathlib revision and the same revisions of Mathlib's
  dependencies.

## New files (not in the source repository)

`Challenge.lean`, `Solution.lean`, `Statements.lean`, `Verify.lean`, `OeisA004123A301921.lean`, `comparator.json`,
`formalization.yaml`, `lakefile.toml`, `README.md`, `PORTING.md`, `.github/workflows/palomar-preflight.yml`,
`verification/`. The definitions and statements in `Challenge.lean`, `Solution.lean` and `Statements.lean`
are taken from `lean-verified/Statements.lean` of the source repository (namespace changed, docstrings
extended); the proofs of equality of definitions in `Solution.lean` and `Verify.lean` follow
`lean-verified/Verify.lean`. `LICENSE` is the Apache-2.0 text, as in the source repository.
