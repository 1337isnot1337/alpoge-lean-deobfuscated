/- Reading edition
Shows truncation commutes with modular actions and preserves support and grid bounds, then
uses dyadic refinement to give a lower bound on height near fixed projections with
logarithmic squared loss.
-/

module
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
public import P.AuxiliaryBounds.E.EventualBoxDefectLowerBound
public import P.AuxiliaryBounds.G.GeneratedApproximantsAndPolarCorrections
public import P.AuxiliaryBounds.S.SupportedLocalFixedDecomposition
public import P.AuxiliaryBounds.G.GridSupportAndHalving
public import P.AuxiliaryBounds.G.GridDiscretizationOfFinitePoints
import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.TruncationLemmas
open AuxiliaryTheory MetricCone CompleteCATZeroSpace

namespace HeightDescent2
open AuxiliaryTheory.PrimeCoordinates
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem mass_eq_one (h : Ext L) : mass2 (h.W.M.Sub Unit) = 1 := by
  rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass

theorem bounds_modular_action (h : Ext L) (g : finiteRenamingGroup CoordSlot) {y : h.W.M.F} {δ R : ℝ} (hy : GridBounded y δ R) :
    GridBounded (h.W.modularAction g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [EquivariantModel.actOn_step, EquivariantModel.actOn_step, h1 a]
  · rw [EquivariantModel.actOn_step, h2, map_top]
  · rw [EquivariantModel.actOn_step, h3 a ha, map_bot]

theorem modularAction_truncate (h : Ext L) (g : finiteRenamingGroup CoordSlot) (A : ℝ≥0) (y : h.W.M.F) :
    h.W.modularAction g (y.truncate2 A) = (h.W.modularAction g y).truncate2 A := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [EquivariantModel.actOn_step, Filtration2.step_truncate, Filtration2.step_truncate, EquivariantModel.actOn_step]
  split_ifs
  · exact map_top _
  · rfl
  · exact map_bot _

theorem supportedOn_truncate {h : Ext L} {K : Finset CoordSlot} {y : h.W.M.F} (hy : SupportedOn K y) (A : ℝ≥0) :
    SupportedOn K (y.truncate2 A) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  rw [EquivariantModel.smul_eq_actOn] at e ⊢
  rw [modularAction_truncate, e]

theorem supportedOn_add {h : Ext L} {K K' : Finset CoordSlot} {x x' : h.W.M.F} (hx : SupportedOn K x)
    (hx' : SupportedOn K' x') : SupportedOn (K ∪ K') (x ⊞₂ x') := by
  intro g I' hg hd
  have e := hx g I' hg (hd.mono_left Finset.subset_union_left)
  have e' := hx' g I' hg (hd.mono_left Finset.subset_union_right)
  rw [EquivariantModel.smul_eq_actOn] at e e' ⊢
  rw [EquivariantModel.actOn_add, e, e']

theorem le_mul_iff_ceil_le {δ : ℝ} (hδ : 0 < δ) (m : ℤ) (a : ℝ) : a ≤ δ * m ↔ δ * ⌈a / δ⌉ ≤ δ * m := by
  rw [mul_le_mul_iff_of_pos_left hδ, Int.cast_le, Int.ceil_le, div_le_iff₀ hδ, mul_comm]

theorem gridBounded_truncate {L' : Type} [CompleteValuedLattice L'] {w : Filtration2 L'} {δ R R' : ℝ} (hδ : 0 < δ) (hw : GridBounded w δ R') (n : ℤ) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * n) (hABound5 : (A : ℝ) ≤ R) : GridBounded (w.truncate2 A) δ R := by
  obtain ⟨h1, -, -⟩ := hw
  have e1 : ∀ a, a ≤ -(A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ -(A : ℝ) := fun a => by
    have e := le_mul_iff_ceil_le hδ (-n) a
    rw [hA]
    push_cast at e
    simpa only [mul_neg] using e
  have e2 : ∀ a, a ≤ (A : ℝ) ↔ δ * ⌈a / δ⌉ ≤ (A : ℝ) := fun a => by
    rw [hA]
    exact le_mul_iff_ceil_le hδ n a
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [Filtration2.step_truncate, Filtration2.step_truncate]
    by_cases hLeNegA : a ≤ -(A : ℝ)
    · rw [if_pos hLeNegA, if_pos ((e1 a).1 hLeNegA)]
    · rw [if_neg hLeNegA, if_neg (mt (e1 a).2 hLeNegA)]
      by_cases haLeA : a ≤ (A : ℝ)
      · rw [if_pos haLeA, if_pos ((e2 a).1 haLeA)]
        exact h1 a
      · rw [if_neg haLeA, if_neg (mt (e2 a).2 haLeA)]
  · rw [Filtration2.step_truncate, if_pos (by linarith)]
  · have hANonneg : (0 : ℝ) ≤ A := A.2
    rw [Filtration2.step_truncate, if_neg (by linarith), if_neg (by linarith)]

theorem truncate_eq_self_of_gridBounded {L' : Type} [CompleteValuedLattice L'] {y : Filtration2 L'} {δ R : ℝ} (hδ : 0 < δ) (hy : GridBounded y δ R) (A : ℝ≥0)
    (hA : (A : ℝ) = δ * ⌊R / δ⌋) : y.truncate2 A = y := by
  obtain ⟨h1, h2, h3⟩ := hy
  apply IsBoundedBy.truncate_eq_self
  refine ⟨?_, fun a ha => ?_⟩
  · have e : -(A : ℝ) = δ * ⌈-R / δ⌉ := by
      rw [hA, neg_div, Int.ceil_neg]
      push_cast
      ring
    rw [e, ← h1, h2]
  · have h4 : (⌊R / δ⌋ : ℝ) < a / δ := by
      rw [lt_div_iff₀ hδ, mul_comm, ← hA]
      exact ha
    have h5 : ⌊R / δ⌋ < ⌈a / δ⌉ := by exact_mod_cast h4.trans_le (Int.le_ceil _)
    have hFloorAddOneLeCeil : ⌊R / δ⌋ + 1 ≤ ⌈a / δ⌉ := Int.add_one_le_iff.mpr h5
    have hFloorAddOneLeCeilReal : (⌊R / δ⌋ : ℝ) + 1 ≤ ⌈a / δ⌉ := by exact_mod_cast hFloorAddOneLeCeil
    have h7 : R / δ < (⌊R / δ⌋ : ℝ) + 1 := Int.lt_floor_add_one _
    have hLtMulDelta := (div_lt_iff₀ hδ).1 (h7.trans_le hFloorAddOneLeCeilReal)
    rw [h1 a]
    exact h3 _ (by linarith [mul_comm (⌈a / δ⌉ : ℝ) δ])

theorem exists_iterated_box_norm_and_height_bound (h : LocalExpansionData L) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (basePoint6 v₀ : h.W.M.F) (R δ : ℝ) (J' K₀ I' : Finset CoordSlot), h.isFiniteBasic basePoint6 → GridBounded basePoint6 δ (R + 1) →
    PrimeCoordinates.SupportedOn J' basePoint6 → h.isFiniteBasic v₀ → GridBounded v₀ δ R → PrimeCoordinates.SupportedOn K₀ v₀ → Disjoint K₀ (J' ∪ I') →
    0 < δ → δ ≤ 1 → 1 ≤ R → ∀ j : ℕ, ∃ (v : h.W.M.F) (K : Finset CoordSlot), h.isFiniteBasic v ∧ GridBounded v (δ / 2 ^ j) R ∧
      PrimeCoordinates.SupportedOn K v ∧ Disjoint K (J' ∪ I') ∧ PrimeCoordinates.fixedProj v = PrimeCoordinates.fixedProj v₀ ∧
      norm2 v ^ 2 - norm2 (PrimeCoordinates.fixedProj v₀) ^ 2 = (norm2 v₀ ^ 2 - norm2 (PrimeCoordinates.fixedProj v₀) ^ 2) / 2 ^ j ∧
      h.negativeDegreeIntegral (basePoint6 ⊞₂ v) ≤ h.negativeDegreeIntegral (basePoint6 ⊞₂ v₀) +
        j * (c * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ)) := by
  obtain ⟨C₁, hC₁⟩ := exists_box_norm_and_height_bound h
  refine ⟨max C₁ 0, le_max_right _ _, ?_⟩
  intro basePoint6 v₀ R δ J' K₀ I' hAssignmentCondition hIndexCondition2 hFixAssignment hFiniteBasic4 hGridBounded4 hSupported9 hDisjointUnion3 hδ hδ1 hR j
  have hc₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  induction j with
  | zero => exact ⟨v₀, K₀, hFiniteBasic4, by simpa using hGridBounded4, hSupported9, hDisjointUnion3, rfl, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨v, K, hFamily, hvAux, hLevel, hValEq, hNonzero, hvSpec, hInitial⟩ := ih
    have hDeltaDyadicFactor : δ = ((2 ^ j : ℕ) : ℝ) * (δ / 2 ^ j) := by
      push_cast
      field_simp
    obtain ⟨v', K', hF', hM', hL', hD', hNextNonzero, hn', hNextInitial⟩ :=
      hC₁ basePoint6 v (R + 1) R δ (δ / 2 ^ j) (2 ^ j) J' K I' hAssignmentCondition hIndexCondition2 hFixAssignment hFamily hvAux hLevel hValEq
        Nat.one_le_two_pow hDeltaDyadicFactor (by positivity) hδ1 (by linarith) hR
    refine ⟨v', K', hF', by rw [pow_succ, ← div_div]; exact hM', hL', hD', hNextNonzero.trans hNonzero, ?_, ?_⟩
    · have e : norm2 v ^ 2 = norm2 (PrimeCoordinates.fixedProj v₀) ^ 2 +
          (norm2 v₀ ^ 2 - norm2 (PrimeCoordinates.fixedProj v₀) ^ 2) / 2 ^ j := by linarith
      rw [hn', hNonzero, e, pow_succ]
      ring
    · have hDyadicRatioEq : 2 * (R + 1 + R) / (δ / 2 ^ j) = 2 * (2 * R + 1) * 2 ^ j / δ := by
        rw [div_div_eq_mul_div]
        ring
      rw [hDyadicRatioEq] at hNextInitial
      have hpos : 0 < 2 * (2 * R + 1) * 2 ^ j / δ := by positivity
      have hLogDyadicRatioNonneg : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        apply Real.log_nonneg
        rw [le_div_iff₀ hδ]
        have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        nlinarith
      have hLogDyadicRatioLeSucc : Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          Real.log (2 * (2 * R + 1) * 2 ^ (j + 1) / δ) := by
        apply Real.log_le_log hpos
        gcongr
        · norm_num
        · omega
      have hP : 0 ≤ max C₁ 0 * (2 * R + 1) := mul_nonneg hc₁ (by linarith)
      have hC : C₁ * (R + 1 + R) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) ≤
          max C₁ 0 * (2 * R + 1) * Real.log (2 * (2 * R + 1) * 2 ^ j / δ) := by
        have e : R + 1 + R = 2 * R + 1 := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hLogDyadicRatioNonneg
      have h1 := mul_le_mul_of_nonneg_left hLogDyadicRatioLeSucc hP
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
      push_cast
      linarith

theorem exists_dyadic_refinement_count {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hDeltaLeThird : δ ≤ 1 / 3) : ∃ k : ℕ,
    (R / δ) ^ 2 ≤ 2 ^ k ∧ 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ∧
    (k : ℝ) * Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 20 * Real.log (2 * R / δ) ^ 2 := by
  have hSixLeTwoRDivDelta : 6 ≤ 2 * R / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  have hOneLeLogTwoRDivDelta : 1 ≤ Real.log (2 * R / δ) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 * R / δ) := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  generalize hℓ : Real.log (2 * R / δ) = ℓ at hOneLeLogTwoRDivDelta
  have hLogTwoLower := Real.log_two_gt_d9
  have hLogTwoUpper := Real.log_two_lt_d9
  refine ⟨⌈2 * ℓ / Real.log 2⌉₊, ?_⟩
  generalize hk : ⌈2 * ℓ / Real.log 2⌉₊ = k
  have hTwoEllLeKLogTwo : 2 * ℓ ≤ k * Real.log 2 := by
    have := Nat.le_ceil (2 * ℓ / Real.log 2)
    rw [hk, div_le_iff₀ (by linarith)] at this
    exact this
  have hkLeFourEll : (k : ℝ) ≤ 4 * ℓ := by
    have e := Nat.ceil_lt_add_one (show 0 ≤ 2 * ℓ / Real.log 2 by positivity)
    rw [hk] at e
    have e2 : 2 * ℓ / Real.log 2 ≤ 3 * ℓ := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have hkNonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hRDivDeltaPos : 0 < R / δ := by positivity
  have hRatioSqLePow : (R / δ) ^ 2 ≤ 2 ^ k := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have : Real.log (R / δ) ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log hRDivDeltaPos (by rw [mul_div_assoc]; linarith)
    push_cast
    linarith
  have hpos : 0 < 2 * (2 * R + 1) * 2 ^ k / δ := by positivity
  have hLogNonneg47 : 0 ≤ Real.log (2 * (2 * R + 1) * 2 ^ k / δ) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hδ]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  have hLogDyadicRatioLeFiveEll : Real.log (2 * (2 * R + 1) * 2 ^ k / δ) ≤ 5 * ℓ := by
    have e : 2 * (2 * R + 1) * 2 ^ k / δ ≤ 3 * 2 ^ k * (2 * R / δ) := by
      rw [div_le_iff₀ hδ]
      have hExpEqPow2 : 3 * 2 ^ k * (2 * R / δ) * δ = 6 * R * 2 ^ k := by
        rw [mul_assoc, div_mul_cancel₀ _ hδ.ne']
        ring
      rw [hExpEqPow2]
      have : (0 : ℝ) < 2 ^ k := by positivity
      nlinarith
    have e2 := Real.log_le_log hpos e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hℓ] at e2
    have h3 : Real.log 3 ≤ ℓ := by
      rw [← hℓ]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hkLogTwoLeThreeEll : (k : ℝ) * Real.log 2 ≤ 3 * ℓ := by nlinarith
    linarith
  refine ⟨hRatioSqLePow, hLogNonneg47, ?_⟩
  have := mul_le_mul hkLeFourEll hLogDyadicRatioLeFiveEll hLogNonneg47 (by linarith)
  linarith

theorem scaled_norm_le_three_halves {s p δ n₀ n R : ℝ} {k : ℕ} (hs : 0 < s) (hp : 0 ≤ p) (hps : p * s ≤ 1) (hδ : 0 < δ)
    (hDeltaMulSLeOne : δ * s ≤ 1) (hn₀ : 0 ≤ n₀) (hInitialLeR : n₀ ≤ R) (hn : 0 ≤ n) (hR : R ^ 2 ≤ 2 ^ k * δ ^ 2)
    (he : n ^ 2 - p ^ 2 = (n₀ ^ 2 - p ^ 2) / 2 ^ k) : s * n ≤ 3 / 2 := by
  have hX : (n₀ ^ 2 - p ^ 2) / 2 ^ k ≤ δ ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hsSqMulPSqLeOne : s ^ 2 * p ^ 2 ≤ 1 := by
    calc s ^ 2 * p ^ 2 = (p * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hp hs.le) hps
  have hsSqMulDeltaSqLeOne : s ^ 2 * δ ^ 2 ≤ 1 := by
    calc s ^ 2 * δ ^ 2 = (δ * s) ^ 2 := by ring
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hδ.le hs.le) hDeltaMulSLeOne
  have e : n ^ 2 ≤ p ^ 2 + δ ^ 2 := by linarith
  have e2 := mul_le_mul_of_nonneg_left e (sq_nonneg s)
  by_contra hc
  push_neg at hc
  have := mul_lt_mul'' hc hc (by norm_num) (by norm_num)
  nlinarith

end HeightDescent2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

set_option maxHeartbeats 800000 in
theorem exists_height_lower_bound : ∃ C : ℝ, ∀ (basePoint6 : h.W.M.F) (R s δ : ℝ) (J' I' : Finset CoordSlot), h.isFiniteBasic basePoint6 →
    GridBounded basePoint6 δ (R + 1) → PrimeCoordinates.SupportedOn J' basePoint6 → Disjoint J' I' → 1 ≤ R → 3 ≤ s → 0 < δ → δ ≤ 1 / s →
    (∀ u : h.W.M.F, h.isFiniteBasic u → GridBounded u δ (R + 1) → (∃ K : Finset CoordSlot, PrimeCoordinates.SupportedOn K u ∧ Disjoint K I') →
      h.negativeDegreeIntegral basePoint6 - 1 - s * dist u basePoint6 ≤ h.negativeDegreeIntegral u) →
    ∀ x : h.W.M.F, h.isFiniteBasic x → GridBounded x δ R → PrimeCoordinates.SupportedOn I' x → norm2 (PrimeCoordinates.fixedProj x) ≤ 1 / s →
      h.negativeDegreeIntegral basePoint6 - C - C * R * Real.log (2 * R / δ) ^ 2 ≤ h.negativeDegreeIntegral (basePoint6 ⊞₂ x) := by
  obtain ⟨c₁, hc₁, hC₁⟩ := HeightDescent2.exists_iterated_box_norm_and_height_bound h
  refine ⟨5 + 60 * c₁, ?_⟩
  intro basePoint6 R s δ J' I' hAssignmentCondition hIndexCondition2 hFixAssignment hJI hR hs hδ hDeltaMulSLeOne hMin x hxF hxAux hxI hx0
  have hm := HeightDescent2.mass_eq_one h.toExt
  have hs0 : 0 < s := by linarith
  have hDeltaMulSLeOne2 : δ * s ≤ 1 := (le_div_iff₀ hs0).1 hDeltaMulSLeOne
  have hDeltaLeThird : δ ≤ 1 / 3 := hDeltaMulSLeOne.trans (one_div_le_one_div_of_le (by norm_num) hs)
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨σ, swapSupports, hc, hSwapSpec⟩ := PrimeCoordinates.exists_disjoint_support_swaps (I := ∅) (I₁ := I') (Finset.disjoint_empty_left _) J'
  have hex := hc.swap_action 0
  have hSwapFixesCell : σ 0 • basePoint6 = basePoint6 := hFixAssignment (σ 0) (I' ∪ swapSupports 0) (PrimeCoordinates.isInvolutiveSwap.renaming hex).1
    (Finset.disjoint_union_right.mpr ⟨hJI, (hSwapSpec 0).symm⟩)
  have hModularActionFixesCell : h.W.modularAction (σ 0) basePoint6 = basePoint6 := by rw [← EquivariantModel.smul_eq_actOn]; exact hSwapFixesCell
  have hFiniteBasic4 : h.isFiniteBasic (h.W.modularAction (σ 0) x) := h.isFiniteBasic_modularAction (σ 0) hxF
  have hGridBounded4 : GridBounded (h.W.modularAction (σ 0) x) δ R := HeightDescent2.bounds_modular_action h.toExt (σ 0) hxAux
  have hSupported9 : PrimeCoordinates.SupportedOn (swapSupports 0) (h.W.modularAction (σ 0) x) := by
    have e := PrimeCoordinates.SupportedOn.swap_action (I := ∅) (by simpa using hxI) hex (Finset.disjoint_empty_left _)
    rw [Finset.empty_union, EquivariantModel.smul_eq_actOn] at e
    exact e
  have hDisjointUnion3 : Disjoint (swapSupports 0) (J' ∪ I') :=
    Finset.disjoint_union_right.mpr ⟨hSwapSpec 0, by simpa using hc.remove_basic_tensor 0⟩
  have hHeightSwapEq : h.negativeDegreeIntegral (basePoint6 ⊞₂ h.W.modularAction (σ 0) x) = h.negativeDegreeIntegral (basePoint6 ⊞₂ x) := by
    conv_lhs => rw [← hModularActionFixesCell, ← EquivariantModel.actOn_add]
    exact h.height_modularAction (σ 0) (h.is_finite_basic_box hAssignmentCondition hxF)
  have hp0 : PrimeCoordinates.fixedProj (h.W.modularAction (σ 0) x) = PrimeCoordinates.fixedProj x := by
    rw [← EquivariantModel.smul_eq_actOn]
    exact (PrimeCoordinates.fixed_proj_invariant_and_fixed (σ 0) x).1
  have hSwapNormLeR : norm2 (h.W.modularAction (σ 0) x) ≤ R := (PrimeCoordinates.IsBoundedBy.norm_le_of_boundedBy ⟨hGridBounded4.2.1, hGridBounded4.2.2⟩ hm).1
  have hp : norm2 (PrimeCoordinates.fixedProj (h.W.modularAction (σ 0) x)) ≤ 1 / s := by rw [hp0]; exact hx0
  generalize h.W.modularAction (σ 0) x = v₀ at hFiniteBasic4 hGridBounded4 hSupported9 hDisjointUnion3 hHeightSwapEq hSwapNormLeR hp
  obtain ⟨k, hRatioSqLePow, hLogNonneg47, hLogRatioBound⟩ := HeightDescent2.exists_dyadic_refinement_count hR hδ hDeltaLeThird
  obtain ⟨vector, labelSet, hAlgK, hVectorAux, hKLe, hLabelDisjoint, -, hUpper, hkAux⟩ :=
    hC₁ basePoint6 v₀ R δ J' (swapSupports 0) I' hAssignmentCondition hIndexCondition2 hFixAssignment hFiniteBasic4 hGridBounded4 hSupported9 hDisjointUnion3 hδ hδ1 hR k
  have hRSqLeTwoPowMulDeltaSq : R ^ 2 ≤ 2 ^ k * δ ^ 2 := by
    rw [div_pow, div_le_iff₀ (by positivity)] at hRatioSqLePow
    exact hRatioSqLePow
  have hsMulNormLeThreeHalves : s * norm2 vector ≤ 3 / 2 :=
    HeightDescent2.scaled_norm_le_three_halves hs0 (normOf_nonneg _) ((le_div_iff₀ hs0).1 hp) hδ hDeltaMulSLeOne2 (normOf_nonneg _) hSwapNormLeR
      (normOf_nonneg _) hRSqLeTwoPowMulDeltaSq hUpper
  obtain ⟨w, hStruct, hMAux, hFieldL, hwH, hVariance⟩ :=
    GridDiscretization.exists_gridBounded_approx h.toExt (R' := R + 1 + R + 2 * δ) hδ (h.is_finite_basic_box hAssignmentCondition hAlgK)
      (PrimeCoordinates.IsBoundedBy.box ⟨hIndexCondition2.2.1, hIndexCondition2.2.2⟩ ⟨hVectorAux.2.1, hVectorAux.2.2⟩) le_rfl (HeightDescent2.supportedOn_add hFixAssignment hKLe)
  have hFloorRatioNonneg : (0 : ℝ) ≤ (⌊(R + 1) / δ⌋ : ℤ) := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity)
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, (A : ℝ) = δ * (⌊(R + 1) / δ⌋ : ℤ) :=
    ⟨⟨δ * (⌊(R + 1) / δ⌋ : ℤ), mul_nonneg hδ.le hFloorRatioNonneg⟩, rfl⟩
  have hABound5 : (A : ℝ) ≤ R + 1 := by
    rw [hA]
    have := Int.floor_le ((R + 1) / δ)
    calc δ * (⌊(R + 1) / δ⌋ : ℝ) ≤ δ * ((R + 1) / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = R + 1 := by field_simp
  have hUnionDisjointI : Disjoint (J' ∪ labelSet) I' :=
    Finset.disjoint_union_left.mpr ⟨hJI, (Finset.disjoint_union_right.mp hLabelDisjoint).2⟩
  have hMinAtA := hMin (w.truncate2 A) (h.isFiniteBasic_truncate A hStruct) (HeightDescent2.gridBounded_truncate hδ hMAux _ A hA hABound5)
    ⟨J' ∪ labelSet, HeightDescent2.supportedOn_truncate hFieldL A, hUnionDisjointI⟩
  have huH : h.negativeDegreeIntegral (w.truncate2 A) ≤ h.negativeDegreeIntegral (basePoint6 ⊞₂ vector) := (h.height_truncate_le hStruct A).trans hwH
  have hud : dist (w.truncate2 A) basePoint6 ≤ 2 * δ + norm2 vector := by
    have e1 : dist (w.truncate2 A) (basePoint6.truncate2 A) ≤ dist w basePoint6 := by
      have := (Filtration2.lipschitz_truncate A).dist_le_mul w basePoint6
      simpa using this
    rw [HeightDescent2.truncate_eq_self_of_gridBounded hδ hIndexCondition2 A hA] at e1
    have e2 : dist (basePoint6 ⊞₂ vector) basePoint6 = norm2 vector := by rw [dist_comm]; exact dist_self_box basePoint6 vector
    calc dist (w.truncate2 A) basePoint6 ≤ dist w basePoint6 := e1
      _ ≤ dist w (basePoint6 ⊞₂ vector) + dist (basePoint6 ⊞₂ vector) basePoint6 := dist_triangle _ _ _
      _ ≤ 2 * δ + norm2 vector := add_le_add hVariance e2.le
  generalize dist (w.truncate2 A) basePoint6 = d at hud hMinAtA
  generalize h.negativeDegreeIntegral (w.truncate2 A) = DynamicalCorrespondence at hMinAtA huH
  generalize norm2 vector = normValue3 at hud hsMulNormLeThreeHalves
  generalize Real.log (2 * (2 * R + 1) * 2 ^ k / δ) = logFactor at hLogNonneg47 hLogRatioBound hkAux
  generalize Real.log (2 * R / δ) = ℓ at hLogRatioBound ⊢
  have hsMulDLeSevenHalves : s * d ≤ 7 / 2 := by
    have := mul_le_mul_of_nonneg_left hud hs0.le
    have e : s * (2 * δ + normValue3) = 2 * (δ * s) + s * normValue3 := by ring
    linarith
  have hP : c₁ * (2 * R + 1) ≤ c₁ * (3 * R) := mul_le_mul_of_nonneg_left (by linarith) hc₁
  have e2 := mul_le_mul_of_nonneg_left hLogRatioBound (mul_nonneg hc₁ (by linarith : (0 : ℝ) ≤ 2 * R + 1))
  have hExpEqPow2 := mul_le_mul_of_nonneg_right hP (by positivity : (0 : ℝ) ≤ 20 * ℓ ^ 2)
  have hkMulChannelEq : (k : ℝ) * (c₁ * (2 * R + 1) * logFactor) = c₁ * (2 * R + 1) * ((k : ℝ) * logFactor) := by ring
  have hRMulEllSqNonneg : 0 ≤ R * ℓ ^ 2 := by positivity
  linarith

end ZeroEstimates.Field.TruncationLemmas
