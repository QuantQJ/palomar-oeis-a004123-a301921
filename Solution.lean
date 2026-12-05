module

public import Mathlib
public import OeisA004123A301921.A301921

/-!
# Period lambda(k) modulo k for sequences with e.g.f. G(exp(x) - 1): OEIS A004123 and A301921

Two entries of the OEIS carry the same conjecture of Peter Bala.

OEIS A004123 (https://oeis.org/A004123, by N. J. A. Sloane; offset 1; "Number of generalized weak
orders on n points"; 1, 2, 10, 74, 730, ...; "E.g.f. for sequence with offset 0:
1/(3-2*exp(x))"), comment of Peter Bala, Jul 08 2022:

> Conjecture: Let k be a positive integer. The sequence obtained by reducing a(n) modulo k is
> eventually periodic with the period dividing phi(k) = A000010(k). [...] More generally, we
> conjecture that the same property holds for integer sequences having an e.g.f. of the form
> G(exp(x) - 1), where G(x) is an integral power series.

OEIS A301921 (https://oeis.org/A301921, by Ilya Gutkovskiy, Jun 19 2018; offset 0; "Expansion of
e.g.f. 1/(1 - (exp(x) - 1)/(1 - (exp(x) - 1)^2/(1 - (exp(x) - 1)^3/(1 - ...)))), a continued
fraction"), comment of Peter Bala, Aug 19 2025: the same conjecture for this sequence.

This file states the property with the period lambda(k) in place of phi(k) and with an explicit
starting point. lambda(k) is the exponent of the group of units of Z/kZ (the Carmichael function
A002322), a divisor of phi(k). Let e(k) be the largest exponent in the prime factorization of k
(A051903).

* `general`: if G has integer coefficients and a(n) = n! [x^n] G(exp(x) - 1), then
  a(n + lambda(k)) == a(n) (mod k) for every k >= 1 and every n >= e(k).
* `a004123_exists`, `a004123_periodic`: for A004123, a(n + lambda(k)) == a(n) and
  a(n + phi(k)) == a(n) (mod k) for n >= 1 with n - 1 >= e(k); a sequence with the e.g.f. of the
  entry exists.
* `a301921_exists`, `a301921_periodic`: for A301921, a(n + lambda(k)) == a(n) and
  a(n + phi(k)) == a(n) (mod k) for n >= e(k); the continued fraction is read as the
  coefficientwise limit of its convergents, and this limit exists with integer values n! [x^n].

A004123 is taken from the e.g.f. line of its entry, not from its name line.

This file is `Challenge.lean` with the proofs filled in. The proofs are `OEISCommon.egf_periodic`
(module `OeisA004123A301921.C4Common`), `A004123.periodic`, `A004123.periodic_totient` (module
`OeisA004123A301921.A004123`) and `A301921.exists_limit`, `A301921.periodic`,
`A301921.periodic_totient` (module `OeisA004123A301921.A301921`). Those modules have their own
copies of `lam` and `cfQ` with the same text; `lam` agrees by unfolding and the two copies of the
recursive definition `cfQ` are shown equal by induction.
-/

@[expose] public section

namespace OeisA004123A301921

open PowerSeries

/-- lambda(k): the exponent of the group of units of Z/kZ, i.e. the least m >= 1 with u^m = 1 for
every unit u modulo k. This is the Carmichael function A002322(k); it divides phi(k). -/
noncomputable def lam (k : ℕ) : ℕ := Monoid.exponent (ZMod k)ˣ

/-- The sequence a (offset 1) is A004123 in the sense of the entry's formula line "E.g.f. for
sequence with offset 0: 1/(3-2*exp(x))": there is a power series F over ℚ with
F*(3 - 2*exp(x)) = 1 and a(n) = (n-1)! [x^(n-1)] F for n >= 1. The value a(0) is not constrained.
This is not the name line ("Number of generalized weak orders on n points"). -/
def IsA004123 (a : ℕ → ℤ) : Prop :=
  ∃ F : ℚ⟦X⟧, F * (3 - 2 * exp ℚ) = 1 ∧
    ∀ n, 1 ≤ n → (a n : ℚ) = ((n - 1).factorial : ℚ) * coeff (n - 1) F

/-- Convergents of the continued fraction of the name line of A301921, over ℚ:
`cfQ v d m = 1/(1 - v^m/(1 - v^(m+1)/( ... /(1 - v^(m+d-1)))))` (d levels; `cfQ v 0 m = 1`).
`⁻¹` is the inverse of a power series (its constant term is 1 here when v has constant term 0
and m >= 1). -/
noncomputable def cfQ (v : ℚ⟦X⟧) : ℕ → ℕ → ℚ⟦X⟧
  | 0, _ => 1
  | d + 1, m => (1 - v ^ m * cfQ v d (m + 1))⁻¹

/-- The sequence a (offset 0) is A301921 in the sense of its name line, "Expansion of e.g.f.
1/(1 - (exp(x) - 1)/(1 - (exp(x) - 1)^2/(1 - (exp(x) - 1)^3/(1 - ...)))), a continued fraction",
the infinite continued fraction being read as the coefficientwise limit of its convergents: for
every n, a(n) = n! [x^n] (convergent with d levels) for all sufficiently large d. -/
def IsA301921 (a : ℕ → ℤ) : Prop :=
  ∀ n, ∃ d0, ∀ d, d0 ≤ d →
    (a n : ℚ) = (n.factorial : ℚ) * coeff n (cfQ (exp ℚ - 1) d 1)

/-- **Period lambda(k) for e.g.f. G(exp(x) - 1).** Second part of the comment of Peter Bala
(Jul 08 2022) in OEIS A004123: "More generally, we conjecture that the same property holds for
integer sequences having an e.g.f. of the form G(exp(x) - 1), where G(x) is an integral power
series." Statement: if G has integer coefficients and a(n) = n! [x^n] G(exp(x) - 1) for all n
(`G.map (Int.castRingHom ℚ)` is G with its coefficients in ℚ, `subst` is substitution of power
series), then for every k >= 1 (`[NeZero k]`), a(n + lambda(k)) == a(n) (mod k) for all n at
least the largest exponent in the prime factorization of k. -/
theorem general (G : ℤ⟦X⟧) (a : ℕ → ℤ)
    (ha : ∀ n, (a n : ℚ) = (n.factorial : ℚ) *
      coeff n ((G.map (Int.castRingHom ℚ)).subst (exp ℚ - 1)))
    (k : ℕ) [NeZero k] (n : ℕ) (hn : ∀ p, k.factorization p ≤ n) :
    a (n + lam k) ≡ a n [ZMOD k] := by
  exact OEISCommon.egf_periodic G a ha k n hn

/-- An integer sequence with the e.g.f. of A004123 exists, so that `a004123_periodic` is not
vacuous. -/
theorem a004123_exists : ∃ a : ℕ → ℤ, IsA004123 a := by
  refine ⟨fun n => ∑ i ∈ Finset.range (n - 1 + 1),
      PowerSeries.coeff i A004123.G * OEISCommon.D i (n - 1),
    A004123.comp A004123.G, ?_, ?_⟩
  · rw [mul_comm]
    exact A004123.comp_G
  · intro n _
    rw [A004123.comp_apply]
    exact (OEISCommon.egf_coeff A004123.G (n - 1) (n - 1) le_rfl).symm

/-- **A004123.** First part of the comment of Peter Bala (Jul 08 2022) in OEIS A004123:
"Conjecture: Let k be a positive integer. The sequence obtained by reducing a(n) modulo k is
eventually periodic with the period dividing phi(k) = A000010(k)." Statement: for k >= 1,
a(n + lambda(k)) == a(n) (mod k) and a(n + phi(k)) == a(n) (mod k) for all n >= 1 such that n - 1
is at least the largest exponent in the prime factorization of k. -/
theorem a004123_periodic (a : ℕ → ℤ) (ha : IsA004123 a) (k : ℕ) [NeZero k] (n : ℕ)
    (hn1 : 1 ≤ n) (hn : ∀ p, k.factorization p ≤ n - 1) :
    a (n + lam k) ≡ a n [ZMOD k] ∧ a (n + Nat.totient k) ≡ a n [ZMOD k] := by
  obtain ⟨F, hF, ha⟩ := ha
  exact ⟨A004123.periodic F hF a ha k n hn1 hn, A004123.periodic_totient F hF a ha k n hn1 hn⟩

/-- The limit of the convergents exists coefficientwise and n! times its coefficients are
integers: there is an integer sequence a with `IsA301921 a`, so that `a301921_periodic` is not
vacuous. -/
theorem a301921_exists : ∃ a : ℕ → ℤ, IsA301921 a := by
  have hcf : cfQ = A301921.cfQ := by
    funext v d
    induction d with
    | zero => funext m; rw [cfQ, A301921.cfQ]
    | succ d ih => funext m; rw [cfQ, A301921.cfQ, ih]
  unfold IsA301921
  rw [hcf]
  exact A301921.exists_limit

/-- **A301921.** Comment of Peter Bala (Aug 19 2025) in OEIS A301921: "Conjecture: Let k be a
positive integer. The sequence obtained by reducing a(n) modulo k is eventually periodic with the
period dividing phi(k) = A000010(k)." Statement: for k >= 1, a(n + lambda(k)) == a(n) (mod k) and
a(n + phi(k)) == a(n) (mod k) for all n at least the largest exponent in the prime factorization
of k. -/
theorem a301921_periodic (a : ℕ → ℤ) (ha : IsA301921 a) (k : ℕ) [NeZero k] (n : ℕ)
    (hn : ∀ p, k.factorization p ≤ n) :
    a (n + lam k) ≡ a n [ZMOD k] ∧ a (n + Nat.totient k) ≡ a n [ZMOD k] := by
  have hcf : cfQ = A301921.cfQ := by
    funext v d
    induction d with
    | zero => funext m; rw [cfQ, A301921.cfQ]
    | succ d ih => funext m; rw [cfQ, A301921.cfQ, ih]
  unfold IsA301921 at ha
  rw [hcf] at ha
  exact ⟨A301921.periodic a ha k n hn, A301921.periodic_totient a ha k n hn⟩

end OeisA004123A301921
