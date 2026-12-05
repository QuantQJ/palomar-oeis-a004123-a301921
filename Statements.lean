module

public import Mathlib

/-!
# Statements

The claims of this repository, isolated from their proofs. This file imports only Mathlib and
contains no proofs. `Verify.lean` proves the six statements below from the proof modules, and
`General`, `A004123Exists`, `A004123Periodic`, `A301921Exists`, `A301921Periodic` from
`Solution.lean`, and prints the axioms used.

`GeneralTotient` is the general statement with the period phi(k) of the entry; it follows from
`General` because lam(k) divides phi(k). It is not a compared declaration of `comparator.json`.

"Entries" means the pages https://oeis.org/A004123 and https://oeis.org/A301921 as read on
2026-12-05.
-/

@[expose] public section

namespace Statements

namespace Bala

open PowerSeries

/-- The exponent of the group of units of Z/kZ, i.e. the Carmichael function A002322(k).  It
divides phi(k). -/
noncomputable def lam (k : ℕ) : ℕ := Monoid.exponent (ZMod k)ˣ

/-- Second part of the comment of Peter Bala (Jul 08 2022) in A004123: "More generally,
we conjecture that the same property holds for integer sequences having an e.g.f. of the form
G(exp(x) - 1), where G(x) is an integral power series."  Statement: if G has integer coefficients
and a(n) = n! [x^n] G(exp(x)-1), then for every k >= 1, a(n + lam(k)) == a(n) (mod k) for all n
at least the largest exponent in the prime factorization of k. -/
def General : Prop :=
  ∀ (G : ℤ⟦X⟧) (a : ℕ → ℤ),
    (∀ n, (a n : ℚ) = (n.factorial : ℚ) *
      coeff n ((G.map (Int.castRingHom ℚ)).subst (exp ℚ - 1))) →
    ∀ (k : ℕ) [NeZero k] (n : ℕ), (∀ p, k.factorization p ≤ n) →
      a (n + lam k) ≡ a n [ZMOD k]

/-- The same with the period phi(k) of the entry. -/
def GeneralTotient : Prop :=
  ∀ (G : ℤ⟦X⟧) (a : ℕ → ℤ),
    (∀ n, (a n : ℚ) = (n.factorial : ℚ) *
      coeff n ((G.map (Int.castRingHom ℚ)).subst (exp ℚ - 1))) →
    ∀ (k : ℕ) [NeZero k] (n : ℕ), (∀ p, k.factorization p ≤ n) →
      a (n + Nat.totient k) ≡ a n [ZMOD k]

/-- The sequence a (offset 1) is A004123 in the sense of the entry's formula line "E.g.f. for
sequence with offset 0: 1/(3-2*exp(x))": F*(3 - 2*exp(x)) = 1 and a(n) = (n-1)! [x^(n-1)] F for
n >= 1.  This is NOT the name line ("Number of generalized weak orders on n points"). -/
def IsA004123 (a : ℕ → ℤ) : Prop :=
  ∃ F : ℚ⟦X⟧, F * (3 - 2 * exp ℚ) = 1 ∧
    ∀ n, 1 ≤ n → (a n : ℚ) = ((n - 1).factorial : ℚ) * coeff (n - 1) F

/-- An integer sequence with the e.g.f. of A004123 exists. -/
def A004123Exists : Prop := ∃ a : ℕ → ℤ, IsA004123 a

/-- First part of the comment of Peter Bala (Jul 08 2022) in A004123: "Conjecture: Let k
be a positive integer. The sequence obtained by reducing a(n) modulo k is eventually periodic
with the period dividing phi(k) = A000010(k)."  Statement: for k >= 1,
a(n + lam(k)) == a(n) (mod k) and a(n + phi(k)) == a(n) (mod k) for all n >= 1 such that n - 1 is
at least the largest exponent in the prime factorization of k. -/
def A004123Periodic : Prop :=
  ∀ a : ℕ → ℤ, IsA004123 a →
    ∀ (k : ℕ) [NeZero k] (n : ℕ), 1 ≤ n → (∀ p, k.factorization p ≤ n - 1) →
      a (n + lam k) ≡ a n [ZMOD k] ∧ a (n + Nat.totient k) ≡ a n [ZMOD k]

/-- Convergents of the continued fraction of the name line of A301921, over ℚ:
`cfQ v d m = 1/(1 - v^m/(1 - v^(m+1)/( ... /(1 - v^(m+d-1)))))` (d levels). -/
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

/-- The limit exists and has integer values: there is an integer sequence a with
`IsA301921 a`. -/
def A301921Exists : Prop := ∃ a : ℕ → ℤ, IsA301921 a

/-- Comment of Peter Bala (Aug 19 2025) in A301921: "Conjecture: Let k be a positive
integer. The sequence obtained by reducing a(n) modulo k is eventually periodic with the period
dividing phi(k) = A000010(k)."  Statement: for k >= 1, a(n + lam(k)) == a(n) (mod k) and
a(n + phi(k)) == a(n) (mod k) for all n at least the largest exponent in the prime factorization
of k. -/
def A301921Periodic : Prop :=
  ∀ a : ℕ → ℤ, IsA301921 a →
    ∀ (k : ℕ) [NeZero k] (n : ℕ), (∀ p, k.factorization p ≤ n) →
      a (n + lam k) ≡ a n [ZMOD k] ∧ a (n + Nat.totient k) ≡ a n [ZMOD k]

end Bala

end Statements
