/- Reading edition
Defines a local multiplicity condition, bounds the spread penalty, and discretizes
positive multiplicities while controlling the increase in that penalty.
-/

import P.SurfaceInequalities.L.LocalSpreadWeightVolumeBounds
import P.SurfaceInequalities.A.AdmissibleRescalingSpreadBounds
import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces
import P.SurfaceInequalities.P.PlaceComparisonAndBudgetLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields NumberField Coordinates4 TangentFrame
open scoped Classical

def LocalMultiplicityData : Prop := ForallGeneratingCurveEmbeddings fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : GaloisEquivariantPlaneModel F K n) (X : Frame Qbar K)
  (l : FinitePlace F) (s : ℝ), 2 ≤ genus2 Qbar K → (∀ y, P.IsDefinedOver F y ↔ y ∈ Set.range j) → P.IsDefinedOver F X.x →
    HasModelWithSingularMass C (l.maximalIdeal.valuation F).valuationSubring s → ∃ (ν : ℕ) (m : ℕ → ℕ),
      ν ≤ dim (genus2 Qbar K) 2 ∧ (∀ i, 0 < m i) ∧ ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s ∧
        HasAdmissibleGenerators P X (genus2 Qbar K) l ν m

section

variable {F : Type} [Field F] {C : SmoothCurveData F} {O : ValuationSubring F} {g : ℕ} {s : ℝ}

theorem weighted_model_of_unweighted_model {ν : ℕ} (h : HasBoundedNodalModel C O ν) : HasModelWithSingularMass C O ν := by
  obtain ⟨𝒳, _, t, i, h⟩ := h
  refine ⟨ν, 𝒳, _, t, i, 1, h, fun _ => one_pos, fun y => ?_, fun k _ o T hT => ?_⟩
  · obtain ⟨U, θ, h1, h2⟩ := h.2.2.2.1 y
    exact ⟨U, θ, h1, h2, fun _ _ => .inl rfl⟩
  · have := (Set.encard_le_encard (s := T) fun p hp => hT p hp).trans (h.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    simpa using this

theorem bound_nonneg_of_model (h : HasModelWithSingularMass C O s) : 0 ≤ s := by
  obtain ⟨_, _, _, _, _, _, -, -, -, h⟩ := h
  simpa using h F (AlgebraicGeometry.Spec.map (CommRingCat.ofHom O.subtype)) ∅ (by simp)

theorem exists_spread_penalty_representation (hg : 2 ≤ g) (s : ℝ) : ∃ α, 0 ≤ α ∧ α ≤ 1 ∧ rescalingBound g s = (2 * g - 2) * (1 - α) + 3 * (α ^ 2 * s) := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold rescalingBound
  split_ifs with h
  · exact ⟨1, zero_le_one, le_rfl, by ring⟩
  · have hs : 0 < s := by linarith
    exact ⟨(2 * g - 2) / (6 * s), div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).2 (by linarith),
      by field_simp; ring⟩

theorem spread_penalty_nonneg (hg : 2 ≤ g) (hs : 0 ≤ s) : 0 ≤ rescalingBound g s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨α, -, h, e⟩ := exists_spread_penalty_representation hg s
  exact e ▸ add_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)

theorem spread_penalty_le_three_mul (hg : 2 ≤ g) (s : ℝ) : rescalingBound g s ≤ 3 * s := by
  have : (2 : ℝ) ≤ g := by exact_mod_cast hg
  unfold rescalingBound
  split_ifs with h
  · rfl
  · rw [sub_le_comm, le_div_iff₀ (by linarith)]
    nlinarith [sq_nonneg (2 * g - 2 - 6 * s)]

theorem exists_rescaling_with_spread_penalty_le (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) : ∃ J, ∀ (ν : ℕ) (m : ℕ → ℕ) (s : ℝ), ν ≤ dim g 2 → (∀ i, 0 < m i) →
    ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ s → ∃ κ : SpreadIndex g J, κ.ν = ν ∧ (∀ j < ν, κ.m j ≤ m j) ∧
      κ.rescalingBound ≤ rescalingBound g s + ε := by
  have g2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨J, hJBound⟩ := exists_nat_ge ((2 * g - 2 + 3 * dim g 2) / ε)
  refine ⟨J, fun ν m s hν hm hs => ?_⟩
  obtain ⟨α, a0, a1, e⟩ := exists_spread_penalty_representation hg s
  have hJSuccPos : (0 : ℝ) < J + 1 := by positivity
  have f1 := Nat.floor_le (mul_nonneg a0 hJSuccPos.le)
  have f2 := Nat.lt_floor_add_one (α * (J + 1))
  obtain ⟨κ, hNuEq, hMinM, hKappaRest⟩ : ∃ κ : SpreadIndex g J, κ.ν = ν ∧ (∀ j < ν, κ.m j = min (m j) (J + 1)) ∧
      κ.α * (J + 1) = ⌊α * (J + 1)⌋₊ := by
    refine ⟨(⟨ν, by omega⟩, fun j => ⟨min (m j - 1) J, by omega⟩, ⟨⌊α * (J + 1)⌋₊, ?_⟩), rfl, fun j hj => ?_,
      div_mul_cancel₀ _ hJSuccPos.ne'⟩
    · have : (⌊α * (J + 1)⌋₊ : ℝ) < J + 2 := by nlinarith
      exact_mod_cast this
    · have := hm j
      simp only [SpreadIndex.m, dif_pos (hj.trans_le hν)]
      omega
  refine ⟨κ, hNuEq, fun j hj => hMinM j hj ▸ min_le_left _ _, ?_⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / (J + 1) := ⟨_, rfl⟩
  have d0 : 0 < δ := hδ ▸ one_div_pos.2 hJSuccPos
  have hAlphaLe : κ.α ≤ α := le_of_mul_le_mul_right (hKappaRest ▸ f1) hJSuccPos
  have hAlphaDiffLe : α - κ.α ≤ δ := by rw [hδ, le_div_iff₀ hJSuccPos]; linarith
  have hInvSumLe : ∑ i ∈ Finset.range ν, (1 / κ.m i : ℝ) ≤ s + dim g 2 * δ := by
    refine (Finset.sum_le_sum (g := fun i => 1 / (m i : ℝ) + δ) fun i hi => ?_).trans ?_
    · rw [hMinM i (Finset.mem_range.1 hi)]
      rcases min_choice (m i) (J + 1) with h | h <;> rw [h]
      · linarith
      · rw [hδ, Nat.cast_succ]
        exact le_add_of_nonneg_left (by positivity)
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      exact add_le_add hs (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hν) d0.le)
  have hZLe : κ.z ≤ α ^ 2 * (s + dim g 2 * δ) :=
    mul_le_mul (pow_le_pow_left₀ κ.alpha_nonneg2 hAlphaLe 2) (hNuEq ▸ hInvSumLe) (by positivity) (by positivity)
  have hAlphaSqMulLe : α ^ 2 * (dim g 2 * δ) ≤ dim g 2 * δ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ a0 a1)
  have hDeltaErrLe : (2 * g - 2 + 3 * dim g 2) * δ ≤ ε := by
    rw [hδ, mul_one_div, div_le_iff₀' hJSuccPos]
    rw [div_le_iff₀ hε] at hJBound
    linarith
  have hScaledLe := mul_le_mul_of_nonneg_left hAlphaDiffLe (by linarith : (0 : ℝ) ≤ 2 * g - 2)
  rw [e, SpreadIndex.rescalingBound]
  linarith

end

section

variable {F K : Type} [Field F] [NumberField F] [Algebra F Qbar] [Field K] [Algebra Qbar K] {n g ν : ℕ} {P : GaloisEquivariantPlaneModel F K n}
  {X : Frame Qbar K} {l : FinitePlace F} {m m' : ℕ → ℕ}

theorem local_data_of_multiplicities_le (h : HasAdmissibleGenerators P X g l ν m) (hm : ∀ j < ν, m' j ≤ m j) : HasAdmissibleGenerators P X g l ν m' :=
  h.imp fun _ h => ⟨h.1, fun n₀ n₁ h₀ h₁ h₂ q v hv hq hq' => ⟨fun i i' k =>
    ((h.2 n₀ n₁ h₀ h₁ h₂ q v hv hq hq').wr i i' k).imp fun c hc => ⟨hc.1, fun j hj => (hc.2 j hj).trans (by
      by_cases e : j < ν <;> simp only [e, if_true, if_false, le_refl]
      exact pow_le_pow_of_le_one (v.nonneg _) ((hv.apply_up_lt_one_iff q).2 hq).le (hm j e))⟩,
    (h.2 n₀ n₁ h₀ h₁ h₂ q v hv hq hq').sq⟩⟩

theorem integral_decomp_of_reciprocal_sum_zero (J : ℕ) (h : HasAdmissibleGenerators P X g l ν m) (hm : ∀ i, 0 < m i)
    (hs : ∑ i ∈ Finset.range ν, (1 / m i : ℝ) ≤ 0) : SpreadPenaltyBound P X g l J 0 := by
  obtain rfl : ν = 0 := by_contra fun h0 => hs.not_gt (Finset.sum_pos
    (fun i _ => one_div_pos.2 (Nat.cast_pos.2 (hm i))) (Finset.nonempty_range_iff.2 h0))
  have : (J : ℝ) + 1 ≠ 0 := by positivity
  exact .inr ⟨(0, 0, .last _), local_data_of_multiplicities_le (ν := 0) h (by simp), by simp [SpreadIndex.rescalingBound, SpreadIndex.z, SpreadIndex.α, SpreadIndex.ν, this]⟩

end

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
