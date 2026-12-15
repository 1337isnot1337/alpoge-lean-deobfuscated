/- Reading edition
Shows Taylor-dominated families have a finite zero set near a center of controlled size,
plus small numeric bounds such as log(1/η) ≥ 1 and r⁻² ≥ 16 for 0 < η, r ≤ 1/4.
-/

import Mathlib
import P.AdditionalResults.T.TaylorDominanceStatements
import P.AdditionalResults.D.DominatedZeroCounting

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.A.DiskCovering

open Metric

theorem exists_finset_zeros_near {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ : ℝ) (zeta7 : ℂ) (hρ : 0 < ρ)
    (hAnalytic26 : ∀ a α, P a α → IsTaylorDominated μ κ ρ (fun z => c a z α) zeta7) (hθ : 0 < doubleLowerThreshold μ κ) :
    ∃ Z : Finset ℂ, zeta7 ∈ Z ∧ (∀ z ∈ Z, z ∈ ball zeta7 (doubleLowerThreshold μ κ * ρ)) ∧
      (Z.card : ℝ) ≤ 1 + (Fintype.card (Σ a, J a) : ℝ) * μ ∧
      ∀ a α z, P a α → z ∈ ball zeta7 (doubleLowerThreshold μ κ * ρ) → c a z α = 0 → z ∈ Z := by
  let zeroSets : (Σ a, J a) → Set ℂ := fun x =>
    {z | z ∈ ball zeta7 (doubleLowerThreshold μ κ * ρ) ∧ P x.1 x.2 ∧ c x.1 z x.2 = 0}
  have hEncardLe : ∀ x, (zeroSets x).encard ≤ μ := by
    intro x
    by_cases hP : P x.1 x.2
    · have hsub : zeroSets x ⊆ {z | z ∈ ball zeta7 (doubleLowerThreshold μ κ * ρ) ∧ (fun z => c x.1 z x.2) z = 0} :=
        fun z hz => ⟨hz.1, hz.2.2⟩
      refine (Set.encard_le_encard hsub).trans ?_
      exact zero_count_bound μ κ ρ _ zeta7 hρ (hAnalytic26 _ _ hP)
    · have : zeroSets x = ∅ := Set.eq_empty_of_forall_notMem fun z hz => hP hz.2.1
      rw [this, Set.encard_empty]
      simp
  have hfin : ∀ x, (zeroSets x).Finite := fun x => Set.finite_of_encard_le_coe (hEncardLe x)
  refine ⟨insert zeta7 (Finset.univ.biUnion fun x => (hfin x).toFinset), Finset.mem_insert_self _ _,
    ?_, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact mem_ball_self (mul_pos hθ hρ)
    · obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.1 hz
      exact ((hfin x).mem_toFinset.1 hx).1
  · have hcard : ∀ x, (hfin x).toFinset.card ≤ μ := by
      intro x
      have h := hEncardLe x
      rw [(hfin x).encard_eq_coe_toFinset_card] at h
      exact_mod_cast h
    have h1 := Finset.card_insert_le zeta7 (Finset.univ.biUnion fun x => (hfin x).toFinset)
    have h2 : (Finset.univ.biUnion fun x => (hfin x).toFinset).card ≤
        Fintype.card (Σ a, J a) * μ := by
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ x, (hfin x).toFinset.card ≤ ∑ _x : (Σ a, J a), μ := Finset.sum_le_sum fun x _ => hcard x
        _ = Fintype.card (Σ a, J a) * μ := by simp
    have h3 : (insert zeta7 (Finset.univ.biUnion fun x => (hfin x).toFinset)).card ≤
        1 + Fintype.card (Σ a, J a) * μ := by omega
    exact_mod_cast h3
  · intro a α z hP hz h0
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.2
      ⟨⟨a, α⟩, Finset.mem_univ _, (hfin _).mem_toFinset.2 ⟨hz, hP, h0⟩⟩)

theorem one_le_log_inv_eta {η : ℝ} (hη : 0 < η) (hEtaLe14 : η ≤ 1 / 4) : 1 ≤ Real.log (1 / η) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have h4 : 4 ≤ 1 / η := by
    rw [le_div_iff₀ hη]
    linarith
  linarith [Real.exp_one_lt_d9]

theorem sixteen_le_inv_sq {r : ℝ} (hr : 0 < r) (hRLe19 : r ≤ 1 / 4) : 16 ≤ r⁻¹ ^ 2 := by
  have h4 : 4 ≤ r⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hr]
    linarith
  nlinarith

end ModularUnlikelyIntersections.A.DiskCovering
