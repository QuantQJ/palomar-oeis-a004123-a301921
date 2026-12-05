module

public import Statements
public import Solution
public import OeisA004123A301921.A301921

/-!
# Verify

Proves the statements of `Statements.lean` from the proof modules and from `Solution.lean`, proves
that the recursive definition `cfQ` of `Statements.lean` agrees with the copies used there, and
prints the axioms. The copies of `lam`, `IsA004123` and `IsA301921` agree by unfolding.
-/

@[expose] public section

namespace Verify

/-! ## Bridges -/

theorem cfQ_eq : Statements.Bala.cfQ = A301921.cfQ := by
  funext v d
  induction d with
  | zero => funext m; rw [Statements.Bala.cfQ, A301921.cfQ]
  | succ d ih => funext m; rw [Statements.Bala.cfQ, A301921.cfQ, ih]

theorem solution_cfQ_eq : Statements.Bala.cfQ = OeisA004123A301921.cfQ := by
  funext v d
  induction d with
  | zero => funext m; rw [Statements.Bala.cfQ, OeisA004123A301921.cfQ]
  | succ d ih => funext m; rw [Statements.Bala.cfQ, OeisA004123A301921.cfQ, ih]

/-! ## The statements, from the proof modules -/

theorem Bala_general : Statements.Bala.General := by
  intro G a ha k _ n hn
  exact OEISCommon.egf_periodic G a ha k n hn

theorem Bala_generalTotient : Statements.Bala.GeneralTotient := by
  intro G a ha k _ n hn
  exact OEISCommon.egf_periodic_totient G a ha k n hn

theorem A004123_exists : Statements.Bala.A004123Exists := by
  refine ⟨fun n => ∑ i ∈ Finset.range (n - 1 + 1),
      PowerSeries.coeff i A004123.G * OEISCommon.D i (n - 1),
    A004123.comp A004123.G, ?_, ?_⟩
  · rw [mul_comm]
    exact A004123.comp_G
  · intro n _
    rw [A004123.comp_apply]
    exact (OEISCommon.egf_coeff A004123.G (n - 1) (n - 1) le_rfl).symm

theorem A004123_periodic : Statements.Bala.A004123Periodic := by
  rintro a ⟨F, hF, ha⟩ k _ n hn1 hn
  exact ⟨A004123.periodic F hF a ha k n hn1 hn, A004123.periodic_totient F hF a ha k n hn1 hn⟩

theorem A301921_exists : Statements.Bala.A301921Exists := by
  unfold Statements.Bala.A301921Exists Statements.Bala.IsA301921
  rw [cfQ_eq]
  exact A301921.exists_limit

theorem A301921_periodic : Statements.Bala.A301921Periodic := by
  intro a ha k _ n hn
  unfold Statements.Bala.IsA301921 at ha
  rw [cfQ_eq] at ha
  exact ⟨A301921.periodic a ha k n hn, A301921.periodic_totient a ha k n hn⟩

/-! ## The theorems of `Solution.lean` have the types recorded in `Statements.lean` -/

theorem solution_general : Statements.Bala.General := by
  intro G a ha k _ n hn
  exact OeisA004123A301921.general G a ha k n hn

theorem solution_a004123_exists : Statements.Bala.A004123Exists := by
  obtain ⟨a, F, hF, ha⟩ := OeisA004123A301921.a004123_exists
  exact ⟨a, F, hF, ha⟩

theorem solution_a004123_periodic : Statements.Bala.A004123Periodic := by
  rintro a ⟨F, hF, ha⟩ k _ n hn1 hn
  exact OeisA004123A301921.a004123_periodic a ⟨F, hF, ha⟩ k n hn1 hn

theorem solution_a301921_exists : Statements.Bala.A301921Exists := by
  unfold Statements.Bala.A301921Exists Statements.Bala.IsA301921
  rw [solution_cfQ_eq]
  exact OeisA004123A301921.a301921_exists

theorem solution_a301921_periodic : Statements.Bala.A301921Periodic := by
  intro a ha k _ n hn
  unfold Statements.Bala.IsA301921 at ha
  rw [solution_cfQ_eq] at ha
  exact OeisA004123A301921.a301921_periodic a ha k n hn

end Verify

#print axioms Verify.Bala_general
#print axioms Verify.Bala_generalTotient
#print axioms Verify.A004123_exists
#print axioms Verify.A004123_periodic
#print axioms Verify.A301921_exists
#print axioms Verify.A301921_periodic
#print axioms Verify.solution_general
#print axioms Verify.solution_a004123_exists
#print axioms Verify.solution_a004123_periodic
#print axioms Verify.solution_a301921_exists
#print axioms Verify.solution_a301921_periodic
#print axioms OeisA004123A301921.general
#print axioms OeisA004123A301921.a004123_exists
#print axioms OeisA004123A301921.a004123_periodic
#print axioms OeisA004123A301921.a301921_exists
#print axioms OeisA004123A301921.a301921_periodic
