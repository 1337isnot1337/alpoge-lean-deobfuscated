/- Reading edition
Combines compactness and valuation gap estimates to bound the weighted logarithmic sum of
prime powers in congruences between integral tensors.
-/

module

public import P.Auxiliary.I.IntegralGridTensorApproximation
import P.Auxiliary.M.ModularApproximationAssembly

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {Input2 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Input2 v)] [∀ v, Fintype (Wo v)]

private theorem isCompact_finite_value_constraints (C : MinimalFlatLiouvilleData) (L : List (LabeledTensor EuclideanPlane)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  refine (C.closed.inter ?_).isCompact
  change IsClosed {G : Flat | ∀ l ∈ L, G.val l ≤ C.F.val l + δ}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ => isClosed_le (Flat.continuous_val2 l) continuous_const

omit [DecidableEq V] in
private theorem one_add_sum_norm_pos (y : V → EuclideanPlane) : 0 < 1 + ∑ u, ‖y u‖ := by positivity

private theorem normalized_label_norm_le_one (y : V → EuclideanPlane) (m : ℕ) (s : GridBoundary V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • SigmaTensorApproximation.stackedPositions y m s‖ ≤ 1 := by
  have hρ := one_add_sum_norm_pos y
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
  exact (grid_label_norm_le y s.1).trans (by gcongr; linarith)

private theorem scaled_error_absorption {M B φ D n₁ ν C σ γ a κ : ℝ} (hM : 0 < M) (hMLeB : M ≤ B) (hφ : φ * M ≤ D * B) (hPhiNonneg : 0 ≤ φ)
    (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ) (hγ : a + γ = (1 - κ) * σ) (hm : |C| * D * n₁ + σ ≤ γ * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hNuNonneg : 0 ≤ ν := zero_le_one.trans hν
  have hB : 0 ≤ B := hM.le.trans hMLeB
  have h1 : C * (φ * (ν * n₁)) ≤ |C| * (φ * (ν * n₁)) := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  have h2 := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ |C| * (ν * n₁))
  have h3 := mul_le_mul_of_nonneg_right (hMLeB.trans (le_mul_of_one_le_left hB hν)) hσ
  have h4 := mul_le_mul_of_nonneg_left hm (mul_nonneg hNuNonneg hB)
  have h5 : |C| * (φ * (ν * n₁)) + σ ≤ ν * B * γ := le_of_mul_le_mul_right (by linarith) hM
  rw [mul_right_comm (1 - κ), ← hγ]
  linarith

private theorem not_le_max_of_value_gap {A f importedHeightGapProof ε e e' : ℝ} (hA : 0 < A) (hε : 0 < ε) (hGap2 : 8 * ε ≤ importedHeightGapProof) (hf : importedHeightGapProof ≤ f)
    (he : e ≤ ε * A) (hOneLeE4 : e' ≤ ε * A) : ¬A * (f - 2 * ε) - e ≤ max (A * (f - importedHeightGapProof + ε) + e') 0 := by
  have h1 := mul_le_mul_of_nonneg_left hGap2 hA.le
  have h2 := mul_le_mul_of_nonneg_left hf hA.le
  have h3 := mul_pos hA hε
  rw [not_le, max_lt_iff]
  constructor <;> linarith

theorem prime_power_log_sum_le_height (C : MinimalFlatLiouvilleData) [Nonempty V] {T : (∀ v, Input2 v × Wo v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (y : V → EuclideanPlane) {ord : V → ℕ} {h : ℝ} (hh : HasSequentialBound T ord h) {spreadMargin c : ℝ} (hMarginPos : 0 < spreadMargin)
    (hSpreadGain : HasUniformSpreadGain T y (C.F.val (mkLabeled T y) - spreadMargin) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, Input2 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (mkLabeled (U ℓ) y) ≤ C.F.val (mkLabeled T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.halfSupportIntegral y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
    sum_nonneg fun ℓ _ => mul_nonneg (b ℓ).cast_nonneg (Real.log_natCast_nonneg ℓ)
  by_cases imported_bound_spec : ∀ ℓ ∈ S, U ℓ = 0
  · have := SigmaTensorApproximation.sum_log_prime_valuation_le_height hT h0 hh hS fun ℓ hℓ x => by simpa [imported_bound_spec ℓ hℓ] using (hU ℓ hℓ).2.1 x
    linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R]
  by_contra hcon
  have hg : 0 ≤ Flat.halfSupportIntegral y * Real.log 4 := mul_nonneg (halfSupport_nonneg y) (Real.log_nonneg (by norm_num))
  have hEtaPos : 0 < η := (mul_pos_iff_of_pos_left hκ.1).1 (hg.trans_lt hη)
  have hf : κ * η - Flat.halfSupportIntegral y * Real.log 4 ≤ C.F.val (mkLabeled T y) := by
    obtain ⟨ℓ, hℓ, hFailure⟩ := by simpa only [not_forall] using imported_bound_spec
    linarith [(hU ℓ hℓ).2.2 hFailure, C.F.nonneg2 (mkLabeled (U ℓ) y), mul_le_of_le_one_left hEtaPos.le hκ.2.le]
  obtain ⟨ε, hε, hEpsilonLe, hGap2⟩ : ∃ ε > 0, ε ≤ spreadMargin ∧ 8 * ε ≤ κ * η - Flat.halfSupportIntegral y * Real.log 4 :=
    ⟨min spreadMargin ((κ * η - Flat.halfSupportIntegral y * Real.log 4) / 8), lt_min hMarginPos (by linarith), min_le_left _ _,
      by linarith [min_le_right spreadMargin ((κ * η - Flat.halfSupportIntegral y * Real.log 4) / 8)]⟩
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.exists_finite_tests_for_lower_bound (mkLabeled T y) hε
  have hρ := one_add_sum_norm_pos y
  have hn₁ := SigmaTensorApproximation.one_le_logStateCount (Input2 := Input2) (Wo := Wo)
  have hd : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  obtain ⟨C₀, hC⟩ := C.liouville L δ (ε / (Fintype.card V ^ 2 * (1 + ∑ u, ‖y u‖) * SigmaTensorApproximation.logStateCount Input2 Wo)) hL hδ
    (by positivity)
  have hγ := sub_pos.2 (not_le.1 hcon)
  obtain ⟨m, hm⟩ := exists_nat_ge ((|C₀| * Fintype.card V ^ 2 * SigmaTensorApproximation.logStateCount Input2 Wo + ∑ ℓ ∈ S, b ℓ * Real.log ℓ) /
    ((1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀' hγ] at hm
  obtain ⟨r, hr2, hAdjusted, hcov⟩ := SigmaTensorApproximation.exists_finite_cover h0 y hR hc (isCompact_finite_value_constraints C L δ) (s := C.F.val (mkLabeled T y) - 2 * ε)
    (fun G hG => hSpreadGain G (by linarith [hiso G hG.1 hG.2])) (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hdvd, hν, hr, hNuEstimate⟩ := SigmaTensorApproximation.exists_log_le_linear (Flat.halfSupportIntegral (SigmaTensorApproximation.stackedPositions y m)) hε hAdjusted r
  obtain ⟨a, ha, hCoverAt⟩ := hcov ν hdvd
  obtain ⟨i₀, -⟩ := hCoverAt C.F ⟨C.mem, fun _ _ => le_add_of_nonneg_right hδ.le⟩
  have hM : (0 : ℝ) < m + 1 := by positivity
  have hMLeB : (m + 1 : ℝ) ≤ (m + 1) ^ Fintype.card V := le_self_pow₀ (by simp) Fintype.card_ne_zero
  have hOneLeNu : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hφ : (Fintype.card (GridBoundary V m) : ℝ) * (m + 1) ≤ Fintype.card V ^ 2 * (m + 1) ^ Fintype.card V := by
    exact_mod_cast grid_boundary_card_bound (V := V) m
  have hφ1 : (1 : ℝ) ≤ Fintype.card (GridBoundary V m) := by exact_mod_cast Fintype.card_pos
  set t : ℝ := ((m + 1) * (1 + ∑ u, ‖y u‖))⁻¹ with ht
  have htPos : 0 < t := by positivity
  obtain ⟨H, happ⟩ := SigmaTensorApproximation.exists_modularTensorApprox (C.of_le_const_level _ C.mem) hT h0 y hh hR hS hU hEtaPos.le ⟨hκ.1.le, hκ.2.le⟩
    (fun i => (ha i).1) htPos.le hNuEstimate (scaled_error_absorption (C := C₀) hM hMLeB hφ (by positivity) (by positivity) hOneLeNu hσ
      (add_sub_cancel _ _) (hm.trans (mul_le_mul_of_nonneg_left (by linarith) hγ.le)))
  have key := hC _ _ (t * ν * (m + 1) ^ Fintype.card V * (C.F.val (mkLabeled T y) - 2 * ε)) _ _ S
    (Integral.sigmaTensor fun i => by obtain ⟨u, θ, hθ, he⟩ := (ha i).1; exact he ▸ grid_pow_transform_integral hT hθ)
    ((IntRestricts.le_sigma_component a i₀).upper_companion.ne_zero_of_ne_zero (ha i₀).2) (normalized_label_norm_le_one y m)
    (one_le_mul_of_one_le_of_one_le hφ1 (one_le_mul_of_one_le_of_one_le hOneLeNu hn₁)) (SigmaTensorApproximation.val_sigmaTensor_eq a hr _) hS
    (fun G hG hGBound => by
      obtain ⟨i, hi⟩ := hCoverAt G ⟨hG, hGBound⟩
      refine le_trans ?_ (C.of_le_const_level G hG (mkLabeled (sigmaTensor a) (SigmaTensorApproximation.stackedPositions y m)) t htPos.le).ge
      rw [mul_assoc, mul_assoc, ← mul_assoc (ν : ℝ)]
      exact mul_le_mul_of_nonneg_left (hi.trans (G.val_le_pi a _ i)) htPos.le) happ
  refine not_le_max_of_value_gap (A := t * ν * (m + 1) ^ Fintype.card V) (by positivity) hε hGap2 hf ?_
    (e' := t * (Flat.halfSupportIntegral (SigmaTensorApproximation.stackedPositions y m) * Real.log (Fintype.card (Fin r)))) ?_ (key.trans_eq (by congr 1; ring))
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), ht]
    have := mul_le_mul_of_nonneg_right hφ (by positivity : 0 ≤ ε * ν * SigmaTensorApproximation.logStateCount Input2 Wo / (m + 1))
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_) <;> field_simp
  · have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
      rw [Fintype.card_fin]
      exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hr.trans ν.le_succ)
    have h2 := (mul_le_mul_of_nonneg_left h1 (halfSupport_nonneg _)).trans (hNuEstimate ν le_rfl)
    have h3 := le_mul_of_one_le_right (by positivity : 0 ≤ ε * ν) (le_trans (by simp) hMLeB)
    exact (mul_le_mul_of_nonneg_left (h2.trans h3) htPos.le).trans_eq (by ring)

end AuxiliaryTheory.PlanarValuation
