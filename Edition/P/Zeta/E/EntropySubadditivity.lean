/- Reading edition
Shows a constant random variable has zero entropy and that the entropy of a finite family
of local random variables viewed jointly is at most the sum of their entropies.
-/

module
public import P.Zeta.S.ShearCarryIndicators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

open AuxiliaryTheory.PrimeCoordinates.Locality in
private theorem entropy_const_eq_zero {Γ : Type} (c₀ : Γ) : H (fun _ : SampleDomain => c₀) = 0 := by
  unfold H
  apply finsum_eq_zero_of_forall_eq_zero
  intro c
  by_cases hc : c₀ = c
  · rw [prob_eq_one (fun _ => hc)]
    simp
  · rw [prob_eq_zero (fun _ => hc)]
    simp

open AuxiliaryTheory.PrimeCoordinates.Locality in
theorem entropy_pi_le_sum {ι Γ : Type} [Fintype ι] [DecidableEq ι] [Fintype Γ] (Λ : ι → SampleDomain → Γ) (h : ∀ i, Loc (Λ i)) :
    H (fun o i => Λ i o) ≤ ∑ i, H (Λ i) := by
  classical
  have hF : Loc (fun o i => Λ i o) := Loc.stack h
  let M : Finset ι → SampleDomain → ι → Option Γ := fun s o i => if i ∈ s then some (Λ i o) else none
  have hM : ∀ s, Loc (M s) := fun s =>
    Loc.comp hF (fun x i => if i ∈ s then some (x i) else none)
  have key : ∀ s : Finset ι, H (M s) ≤ ∑ i ∈ s, H (Λ i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : M ∅ = fun _ => fun _ => none := by
        funext o i; simp [M]
      rw [this, entropy_const_eq_zero]
      simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      have hDetermined10 : determinedBy (M (insert i s)) (pair2 (M s) (Λ i)) := by
        intro ω ω' hOmegaEq2
        simp only [pair2, Prod.mk.injEq] at hOmegaEq2
        obtain ⟨h1, h2⟩ := hOmegaEq2
        funext j
        by_cases hj : j = i
        · subst hj; simp [M, h2]
        · have := congrFun h1 j
          simp [M, hj] at this ⊢
          split_ifs with hjs
          · simp [hjs] at this; rw [this]
          · rfl
      calc H (M (insert i s)) ≤ H (pair2 (M s) (Λ i)) := entropy_le_of_measurable (Loc.pair2 (hM s) (h i)) hDetermined10
        _ ≤ H (M s) + H (Λ i) := joint_entropy_le_add (hM s) (h i)
        _ ≤ H (Λ i) + ∑ x ∈ s, H (Λ x) := by linarith
  have hDetermined10 : determinedBy (fun o i => Λ i o) (M Finset.univ) := by
    intro ω ω' hOmegaEq2
    funext i
    have := congrFun hOmegaEq2 i
    simpa [M] using this
  calc H (fun o i => Λ i o) ≤ H (M Finset.univ) := entropy_le_of_measurable (hM _) hDetermined10
    _ ≤ ∑ i, H (Λ i) := key _

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry
