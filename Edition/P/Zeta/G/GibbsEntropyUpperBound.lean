/- Reading edition
Bounds the entropy of a finitely supported random variable by the average of any potential
plus the logarithm of the corresponding exponential partition sum.
-/

module
public import P.Auxiliary.F.FiniteUniformEntropyInequalities

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ZetaTheory.Filter.Variance

theorem entropy_le_gibbs_bound {Ω α : Type*} [Fintype Ω] [Nonempty Ω] (Y : Ω → α) (s : Finset α)
    (hs : ∀ ω, Y ω ∈ s) (Φ : α → ℝ) :
    AuxiliaryTheory.FiniteEntropy.H Y ≤ (∑ ω, Φ (Y ω)) / Fintype.card Ω + Real.log (∑ a ∈ s, Real.exp (-Φ a)) := by
  classical
  set N : ℝ := (Fintype.card Ω : ℝ) with hN
  have hNPos : 0 < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  set I := Finset.univ.image Y with hI
  set Z : ℝ := ∑ a ∈ s, Real.exp (-Φ a) with hDataZ
  have hIs : I ⊆ s := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    exact hs ω
  obtain ⟨pt⟩ := (inferInstance : Nonempty Ω)
  have hZPos : 0 < Z := Finset.sum_pos (fun a _ => Real.exp_pos _) ⟨Y pt, hs pt⟩
  have hpr : ∀ a, AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) = ((Finset.univ.filter fun ω => Y ω = a).card : ℝ) / N := by
    intro a
    unfold AuxiliaryTheory.FiniteEntropy.prob
    congr 3
  have hpPos : ∀ a ∈ I, 0 < AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) := by
    intro a ha
    obtain ⟨ω, -, rfl⟩ := Finset.mem_image.mp ha
    rw [hpr]
    apply div_pos _ hNPos
    exact_mod_cast Finset.card_pos.mpr ⟨ω, by simp⟩
  have hAvgPhiEq : (∑ ω, Φ (Y ω)) / N = ∑ a ∈ I, AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) * Φ a := by
    rw [Finset.sum_comp, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hpr, nsmul_eq_mul]
    field_simp
  have hSumProbEqOne : ∑ a ∈ I, AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) = 1 := by
    have h := Finset.card_eq_sum_card_image Y (Finset.univ : Finset Ω)
    simp_rw [hpr, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hNPos.ne', hN, Finset.card_univ.symm.trans h]
    push_cast
    rfl
  have hNegMulLogLe : ∀ a ∈ I, Real.negMulLog (AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a)) ≤
      AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) * Φ a + AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a)) := by
    intro a ha
    set p := AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a)
    have hp : 0 < p := hpPos a ha
    have hp' : p ≠ 0 := hp.ne'
    have hx : 0 < Real.exp (-Φ a) / (Z * p) := div_pos (Real.exp_pos _) (mul_pos hZPos hp)
    have hLogLeSubOne := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (Real.exp_pos _).ne' (mul_pos hZPos hp).ne', Real.log_exp,
      Real.log_mul hZPos.ne' hp.ne'] at hLogLeSubOne
    have h2 := mul_le_mul_of_nonneg_left hLogLeSubOne hp.le
    have h3 : p * (Real.exp (-Φ a) / (Z * p) - 1) = Real.exp (-Φ a) / Z - p := by
      field_simp
    rw [h3] at h2
    rw [Real.negMulLog]
    nlinarith [h2]
  have hSumExpLeZ : ∑ a ∈ I, Real.exp (-Φ a) ≤ Z :=
    Finset.sum_le_sum_of_subset_of_nonneg hIs (fun a _ _ => (Real.exp_pos _).le)
  have hH : AuxiliaryTheory.FiniteEntropy.H Y = ∑ a ∈ I, Real.negMulLog (AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a)) := by
    unfold AuxiliaryTheory.FiniteEntropy.H
    rfl
  rw [hH, hAvgPhiEq]
  calc ∑ a ∈ I, Real.negMulLog (AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a))
      ≤ ∑ a ∈ I, (AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) * Φ a + AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) * Real.log Z
        + (Real.exp (-Φ a) / Z - AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a))) := Finset.sum_le_sum hNegMulLogLe
    _ = ∑ a ∈ I, AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) * Φ a + Real.log Z
        + ((∑ a ∈ I, Real.exp (-Φ a)) / Z - 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        hSumProbEqOne, ← Finset.sum_div, one_mul]
    _ ≤ ∑ a ∈ I, AuxiliaryTheory.FiniteEntropy.prob (fun ω => Y ω = a) * Φ a + Real.log Z := by
      have : (∑ a ∈ I, Real.exp (-Φ a)) / Z ≤ 1 := (div_le_one hZPos).mpr hSumExpLeZ
      linarith

end ZetaTheory.Filter.Variance
