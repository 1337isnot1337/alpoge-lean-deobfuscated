/- Reading edition
Proves auxiliary compactness and real inequality lemmas, then combines sequential bounds
with congruent lifts of lower valuation to bound total weighted prime exponents by a
height plus logarithm term.
-/

module

public import P.Auxiliary.S.SequentialBoundsAndIntegralLiftsPart2
import P.Auxiliary.P.PrimeDivisibilityApproximationAssemblyPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {Wi2 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (Wi2 v)]
  [∀ v, Fintype (Wo v)]

private theorem isCompact_finite_value_constraints (C : MinimalFlatLiouvilleData) (L : List (LabeledTensor EuclideanPlane)) (δ : ℝ) :
    IsCompact {G ∈ C.K | ∀ l ∈ L, G.val l ≤ C.F.val l + δ} := by
  show IsCompact (C.K ∩ {G | ∀ l ∈ L, G.val l ≤ C.F.val l + δ})
  refine (C.closed.inter ?_).isCompact
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun l => isClosed_iInter fun _ =>
    isClosed_le (Flat.continuous_val2 l) continuous_const

private theorem normalized_label_norm_le_one (y : V → EuclideanPlane) (m : ℕ) (s : GridBoundary V m) :
    ‖(((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ • ApproximationBounds3.stackedPositions y m s‖ ≤ 1 := by
  have h : 0 < ((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖) := by positivity
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact (grid_label_norm_le y s.1).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private theorem combined_bound_le {M B φ D n₁ ν C σ a κ : ℝ} (hM : 0 < M) (hMLeB2 : M ≤ B)
    (hφ : φ * M ≤ D * B) (hPhiNonneg : 0 ≤ φ) (hn : 0 ≤ n₁) (hν : 1 ≤ ν) (hσ : 0 ≤ σ)
    (hm : |C| * D * n₁ + σ ≤ ((1 - κ) * σ - a) * M) :
    ν * B * a + C * (φ * (ν * n₁)) + σ ≤ (1 - κ) * (ν * B) * σ := by
  have hB : 0 ≤ B := hM.le.trans hMLeB2
  have hNuNonneg : 0 ≤ ν := by linarith
  refine le_of_mul_le_mul_right ?_ hM
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self C) hφ (mul_nonneg hPhiNonneg hM.le)
    (abs_nonneg C)) (mul_nonneg hNuNonneg hn), mul_le_mul_of_nonneg_left hm (mul_nonneg hNuNonneg hB),
    mul_le_mul_of_nonneg_left hMLeB2 hσ, mul_le_mul_of_nonneg_left hν (mul_nonneg hσ hB)]

private theorem not_le_max_of_bounds {t ν B D ϱ n φ M f w k ε V l : ℝ} (ht : t = (M * ϱ)⁻¹) (hM : 1 ≤ M)
    (hRhoLower3 : 0 < ϱ) (hn : 0 < n) (hD : 0 < D) (hν : 1 ≤ ν) (hB : 1 ≤ B) (hε : 0 < ε)
    (hg : 8 * ε ≤ k - w) (hf : k - w ≤ f) (hφ : φ * M ≤ D ^ 2 * B) (hL : V * l ≤ ε * ν) :
    ¬t * (ν * B * (f - 2 * ε)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) ≤
      max (t * (ν * B * (f + w - k + ε) + V * l)) 0 := by
  intro h
  have hTPos : 0 < t := ht ▸ inv_pos.2 (mul_pos (by linarith) hRhoLower3)
  have hA : 0 < t * (ν * B) := mul_pos hTPos (by nlinarith)
  have he : ε * (t * (ν * B)) - ε / (D ^ 2 * ϱ * n) * (φ * (ν * n)) =
      ε * ν * t / D ^ 2 * (D ^ 2 * B - φ * M) := by
    subst ht
    field_simp
  have := mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hε.le (by linarith : 0 ≤ ν)) hTPos.le)
    (sq_nonneg D)) (sub_nonneg.2 hφ)
  have := mul_le_mul_of_nonneg_left (hL.trans (le_mul_of_one_le_right (by nlinarith) hB)) hTPos.le
  rcases le_max_iff.1 h with h | h <;>
    nlinarith [mul_pos hA hε, mul_le_mul_of_nonneg_left hg hA.le,
      mul_le_mul_of_nonneg_left hf hA.le]

theorem prime_power_log_sum_le_height (C : MinimalFlatLiouvilleData) [Nonempty V] {T : (∀ v, Wi2 v × Wo v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) (y : V → EuclideanPlane) {ord : V → ℕ} {h : ℝ} (hh : HasSequentialBound T ord h)
    {epsilon4 c : ℝ} (hEpsilonPos : 0 < epsilon4) (hLowerBound18 : HasUniformSpreadGain T y (C.F.val (mkLabeled T y) - epsilon4) c) {R : ℕ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) (U : ℕ → (∀ v, Wi2 v × Wo v) → ℚ) (b : ℕ → ℕ) {η κ : ℝ}
    (hU : ∀ ℓ ∈ S, Integral (U ℓ) ∧ (∀ x, ∃ n : ℤ, T x - U ℓ x = ℓ ^ b ℓ * n) ∧
      (U ℓ ≠ 0 → C.F.val (mkLabeled (U ℓ) y) ≤ C.F.val (mkLabeled T y) - η))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.halfSupportIntegral y * Real.log 4 < κ * η) :
    (1 - κ) * ∑ ℓ ∈ S, b ℓ * Real.log ℓ ≤ h + Real.log R := by
  have hσ : 0 ≤ ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ := by positivity
  by_cases hZeroBelow : ∀ ℓ ∈ S, U ℓ = 0
  · linarith [mul_nonneg hκ.1.le hσ, Real.log_natCast_nonneg R,
      ApproximationBounds3.sum_log_prime_valuation_le_height hT h0 hh hS (b := b) fun ℓ hℓ x => by
        simpa [hZeroBelow ℓ hℓ] using (hU ℓ hℓ).2.1 x]
  push_neg at hZeroBelow
  obtain ⟨hUFirst, hUSecond, hU₀⟩ := hZeroBelow
  by_contra hlt
  push_neg at hlt
  have hV := mul_nonneg (halfSupport_nonneg y) (Real.log_pos (by norm_num : (1 : ℝ) < 4)).le
  have hEtaPos : 0 < η := pos_of_mul_pos_right (by linarith) hκ.1.le
  have hf : κ * η - Flat.halfSupportIntegral y * Real.log 4 ≤ C.F.val (mkLabeled T y) := by
    linarith [(hU hUFirst hUSecond).2.2 hU₀, C.F.toTensorValuation.nonneg2 (mkLabeled (U hUFirst) y),
      mul_le_mul_of_nonneg_right hκ.2.le hEtaPos.le]
  obtain ⟨ε, hε, hε'⟩ := exists_between
    (lt_min hEpsilonPos (div_pos (sub_pos.2 hη) (by norm_num : (0 : ℝ) < 8)))
  obtain ⟨hEpsLtLeft, hEpsLtRight⟩ := lt_min_iff.1 hε'
  obtain ⟨L, δ, hL, hδ, hiso⟩ := C.exists_finite_tests_for_lower_bound (mkLabeled T y) hε
  have hn₁ : 1 ≤ ApproximationBounds3.logStateCount Wi2 Wo := ApproximationBounds3.one_le_logStateCount
  obtain ⟨K₀, hK⟩ := C.liouville L δ
    (ε / ((Fintype.card V : ℝ) ^ 2 * (1 + ∑ u, ‖y u‖) * ApproximationBounds3.logStateCount Wi2 Wo)) hL hδ
    (div_pos hε (mul_pos (by positivity) (by linarith)))
  obtain ⟨m, hm⟩ := exists_nat_ge ((|K₀| * (Fintype.card V : ℝ) ^ 2 * ApproximationBounds3.logStateCount Wi2 Wo +
    ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ) /
      ((1 - κ) * ∑ ℓ ∈ S, (b ℓ : ℝ) * Real.log ℓ - (h + Real.log R)))
  rw [div_le_iff₀ (by linarith)] at hm
  obtain ⟨r, hIntervalEq, hAdjusted, hcov⟩ := ApproximationBounds3.exists_finite_cover h0 y hR hc (isCompact_finite_value_constraints C L δ)
    (fun G hG => hLowerBound18 G (by linarith [hiso G hG.1 hG.2])) (s := C.F.val (mkLabeled T y) - 2 * ε)
    (fun G hG => by linarith [hiso G hG.1 hG.2]) m
  obtain ⟨ν, hNuSpec, hNuAux4, hRVal, hLogLt⟩ :=
    ApproximationBounds3.exists_log_le_linear (Flat.halfSupportIntegral (ApproximationBounds3.stackedPositions y m)) hε hAdjusted r
  obtain ⟨a, ha, hCoverAt⟩ := hcov ν hNuSpec
  obtain ⟨i₀, -⟩ := hCoverAt C.F ⟨C.mem, fun l _ => by linarith⟩
  haveI : Nonempty (GridBoundary V m) := let v := Classical.arbitrary V
    ⟨⟨(fun _ => Fin.last m, v), fun ⟨q, hq⟩ =>
      Fin.castSucc_ne_last (q v) (by simpa [gridEmbedding] using congrFun hq v)⟩⟩
  obtain ⟨t, ht, hTEqInv⟩ : ∃ t : ℝ, 0 < t ∧ t = (((m : ℝ) + 1) * (1 + ∑ u, ‖y u‖))⁻¹ :=
    ⟨_, by positivity, rfl⟩
  have hOneLeNu : (1 : ℝ) ≤ ν := by exact_mod_cast hNuAux4
  have hM : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left m.cast_nonneg
  have hφ : (Fintype.card (GridBoundary V m) : ℝ) * ((m : ℝ) + 1) ≤
      (Fintype.card V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ Fintype.card V := by
    exact_mod_cast grid_boundary_card_bound m
  obtain ⟨H, hH⟩ := ApproximationBounds3.exists_modularTensorApprox (C.of_le_const_level _ C.mem) hT h0 y hh hR hS hU hEtaPos.le
    (Set.Ioo_subset_Icc_self hκ) (fun i => (ha i).1) ht.le hLogLt
    (combined_bound_le (C := K₀) (n₁ := ApproximationBounds3.logStateCount Wi2 Wo) (a := h + Real.log R) (by positivity)
      (le_self_pow₀ hM Fintype.card_pos.ne') hφ (by positivity) (by linarith) hOneLeNu hσ (by linarith))
  have h1 : Real.log (Fintype.card (Fin r)) ≤ Real.log (ν + 1) := by
    rw [Fintype.card_fin]
    exact Real.log_le_log (by exact_mod_cast i₀.pos) (by exact_mod_cast hRVal.trans ν.le_succ)
  refine not_le_max_of_bounds hTEqInv hM (by positivity) (by linarith) (by positivity) hOneLeNu (one_le_pow₀ hM)
    hε (by linarith) hf hφ ((mul_le_mul_of_nonneg_left h1 (halfSupport_nonneg _)).trans (hLogLt ν le_rfl))
    (hK _ _ _ _ H S (by exact Integral.sigmaTensor fun i =>
                let ⟨_, _, hθ, e⟩ := (ha i).1; e ▸ grid_pow_transform_integral hT hθ)
      (by exact (IntRestricts.le_sigma_component a i₀).upper_companion.ne_zero_of_ne_zero (ha i₀).2)
      (fun u => by rw [hTEqInv]; exact normalized_label_norm_le_one y m u)
      (by exact one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 Fintype.card_pos)
            (one_le_mul_of_one_le_of_one_le hOneLeNu hn₁))
      (ApproximationBounds3.val_sigmaTensor_eq a hRVal fun s => t • ApproximationBounds3.stackedPositions y m s) hS
      (fun G hG hGAdditional => ?_) hH)
  obtain ⟨i, hi⟩ := hCoverAt G ⟨hG, hGAdditional⟩
  exact (mul_le_mul_of_nonneg_left hi ht.le).trans
    ((C.of_le_const_level G hG _ t ht.le).symm.trans_le (G.toTensorValuation.val_le_pi a _ i))

end AuxiliaryTheory.PlanarValuation
