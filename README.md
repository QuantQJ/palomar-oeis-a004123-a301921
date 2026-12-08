# Period lambda(k) modulo k for sequences with e.g.f. G(exp(x) - 1): OEIS A004123 and A301921

Lean 4 / Mathlib proof of a congruence for integer sequences whose exponential generating
function is G(exp(x) - 1) with G a power series with integer coefficients, and of its application
to [A004123](https://oeis.org/A004123) and [A301921](https://oeis.org/A301921).

Let lambda(k) be the exponent of the group of units of Z/kZ (the Carmichael function A002322; it
divides phi(k)) and e(k) the largest exponent in the prime factorization of k (A051903).

- `OeisA004123A301921.general`: if a(n) = n! [x^n] G(exp(x) - 1) with G integral, then
  a(n + lambda(k)) == a(n) (mod k) for every k >= 1 and every n >= e(k).
- `a004123_periodic`: for A004123 (offset 1, e.g.f. 1/(3 - 2 exp(x)) with offset 0),
  a(n + lambda(k)) == a(n) and a(n + phi(k)) == a(n) (mod k) for n >= 1 with n - 1 >= e(k).
- `a301921_periodic`: for A301921 (e.g.f. the continued fraction
  1/(1 - v/(1 - v^2/(1 - v^3/...))), v = exp(x) - 1), a(n + lambda(k)) == a(n) and
  a(n + phi(k)) == a(n) (mod k) for n >= e(k).
- `a004123_exists`, `a301921_exists`: integer sequences with these generating functions exist;
  for A301921 the continued fraction is read as the coefficientwise limit of its convergents.

Both entries have a conjecture of Peter Bala (A004123: Jul 08 2022; A301921: Aug 19 2025): "Let k
be a positive integer. The sequence obtained by reducing a(n) modulo k is eventually periodic
with the period dividing phi(k) = A000010(k)", and in A004123: "More generally, we conjecture
that the same property holds for integer sequences having an e.g.f. of the form G(exp(x) - 1),
where G(x) is an integral power series."

A004123 is taken from the e.g.f. line of its entry; that this sequence counts generalized weak
orders (the name line) is not proved here. Nothing is proved about whether lambda(k) or the
starting point e(k) is best possible. For the Fubini numbers A000670 the period lambda(k) is in
B. Schreyer, *Rigged Horse Numbers and their Modular Periodicity*,
[arXiv:2409.03799](https://arxiv.org/abs/2409.03799).

## Files

- `Challenge.lean`: the definitions and the statements, with `sorry` in place of the proofs. Imports only Mathlib.
- `Solution.lean`: the same text with the proofs, which use `OeisA004123A301921/C4Common.lean`, `OeisA004123A301921/A004123.lean`, `OeisA004123A301921/A301921.lean`.
- `OeisA004123A301921/C4Common.lean`, `OeisA004123A301921/A004123.lean`, `OeisA004123A301921/A301921.lean`: the proof, ported to Lean's module system from `lean-verified/Proofs/C4Common.lean`, `lean-verified/Proofs/A004123.lean`, `lean-verified/Proofs/A301921.lean` of
  [QuantQJ/oeis-proofs](https://github.com/QuantQJ/oeis-proofs/tree/68a3540e7bf787f7332b67f20e4e9f3a7b86cc0a/lean-verified) with no change to statements or proofs
  (`PORTING.md`).
- `Statements.lean`: the claims as `Prop`s, importing only Mathlib, with no proofs.
- `Verify.lean`: proves the `Prop`s of `Statements.lean` from the proof and from `Solution.lean`, and prints the axioms.
- `comparator.json`, `formalization.yaml`: Palomar registry metadata. `formalization.yaml` lists the
  differences between the Lean statements and the wording of the OEIS entry (`fidelity.divergences`).
- `verification/`: record of the local build and checks.

## Earlier Lean proofs by others for the same entries

The statements with the period phi(k) were proved in Lean earlier by other people (read on
2026-12-05; those proofs were not compiled here):

- [the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/blob/9da5f2c715485633674da12432b82cb49c05dda5/D5/S1/Recurrence/Periodic/IntegralEgfTotientPeriod.lean)
  (commits of 10 September 2026): for every integral G and every modulus m > 0,
  a(n + phi(m)) == a(n) (mod m) for all n >= m; and the case of A004123.
- [thatnealpatel/proofs](https://github.com/thatnealpatel/proofs/blob/ca5529056d56fe48c7c8065bd95cced24f7d8c73/Proofs/Enumerative/A004123BalaModEventually.lean)
  (21 October 2026): for A004123, for every k >= 1 there is N with a(n + phi(k)) == a(n) (mod k)
  for n >= N.
- [lefttosolve.com/p/oeis-a004123](https://lefttosolve.com/p/oeis-a004123), credited there to
  pattie7703, 2026-11-28 ([pull request 18578](https://github.com/lefttosolve2/open-math-agents/pull/18578)): the same
  for A004123 and for every sequence Sum_j Stirling2(n,j) j! g(j), g integral.
- [lefttosolve.com/p/oeis-a301921](https://lefttosolve.com/p/oeis-a301921), credited there to
  pattie7703, 2026-11-28 ([pull request 18760](https://github.com/lefttosolve2/open-math-agents/pull/18760)): the same
  for A301921.

How this repository differs: the period is lambda(k), a divisor of phi(k), instead of phi(k), and
the congruence is proved from the explicit starting point e(k) (the largest exponent in the
factorization of k) instead of "for n >= N" or "for n >= k". The phi(k) congruences from the same
starting point follow and are part of `a004123_periodic` and `a301921_periodic`.

## Building

Lean 4.35.0 (`lean-toolchain`), Mathlib v4.35.0 (`lake-manifest.json`, revision
56a005855ea17e0b0958f73ec801ae140b0a1679); no other dependency.

    lake exe cache get
    lake build

Axioms of `OeisA004123A301921.general`, `OeisA004123A301921.a004123_exists`, `OeisA004123A301921.a004123_periodic`, `OeisA004123A301921.a301921_exists`, `OeisA004123A301921.a301921_periodic`: `propext`, `Classical.choice`, `Quot.sound`.

## How this was made

The Lean proof was written by AI coding agents directed by the author, James Campbell Ross Stuart Kerr, and compiled
locally. It has not been reviewed by a third party, and no written proof of the statement is an
approved comment of the OEIS entry.

## Feedback

- If you know an earlier statement, proof or formalization of a result here, please [open an issue](https://github.com/QuantQJ/palomar-oeis-a004123-a301921/issues/new) with the reference.
- Reports of an error, a gap in a proof, or a statement that does not say what this README claims are welcome the same way.

## Licence

Apache-2.0 (`LICENSE`).
