/- Reading edition
Field version of rational approximation showing height is translation invariant, grid
approximations exist, and approximate sums persist under reduction at most good primes
with field-dependent constants.
-/

module
public import P.AuxiliaryBounds.G.GaloisTwistedRationalApproximantFamilies
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.AuxiliaryBounds.F.FiltrationInterleavingAndDiscretization
public import P.AuxiliaryBounds.B.BoundedFiltrationsAndReductionBasics
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.F.FiltrationDiscretizationEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.BoundedFiltrationBasics

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxEstimates3

theorem height_translate2 (w : Setup2 L) (y : w.W.M.F) (c : ℝ) : w.negativeDegreeIntegral (y.translate2 c) = w.negativeDegreeIntegral y := by
  simp only [Ext.negativeDegreeIntegral, Filtration2.step_translate]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => w.normalizedDegreeScore (y.step a)) c]

theorem exists_grid_bounded_approx_of_is_rat (w : Setup2 L) {y : w.W.M.F} {R B δ : ℝ} (hy : w.IsRat y R B) (hδ : 0 < δ) :
    ∃ y', w.isFiniteBasic y' ∧ GridBounded y' δ (R + 2 * δ) ∧ w.negativeDegreeIntegral y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.mean2| ≤ 2 * δ ∧
      y.translate2 (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : mass2 (w.W.M.Sub Unit) = 1 := unit_mass_eq_one w
  obtain ⟨θ, hθ, hD⟩ := Ext.exists_dyadic_approx (h := w.toExt) hy.fin hδ
  have hdist : dist ((y.discretize δ θ hδ).translate2 (-θ)) y ≤ 2 * δ := by
    have h1 := Filtration2.dist_translate_self hm (y.discretize δ θ hδ) (-θ)
    have h2 := Filtration2.dist_discretize_le (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.discretize δ θ hδ).translate2 (-θ)) (y.discretize δ θ hδ) y
    rw [dist_comm (y.discretize δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.discretize δ θ hδ).translate2 (-θ), isFiniteBasic_translate w (Ext.isFiniteBasic_discretize (h := w.toExt) hδ hy.fin) _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [Filtration2.step_translate, Filtration2.step_discretize, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [Filtration2.step_translate, Filtration2.step_discretize, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : w.W.M.Sub Unit) = y.step (-R) := hy.range.1.symm
        _ ≤ _ := y.anti ?_
      have h := Int.ceil_lt_add_one (-(R + 2 * δ) / δ)
      have h' : δ * ⌈-(R + 2 * δ) / δ⌉ < δ * (-(R + 2 * δ) / δ + 1) := mul_lt_mul_of_pos_left h hδ
      rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
      linarith [hθ.2]
    · simp only [Filtration2.step_translate, Filtration2.step_discretize, sub_neg_eq_add, add_sub_cancel_right]
      apply hy.range.2
      have h := Int.le_ceil (a / δ)
      have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
      rw [mul_div_cancel₀ _ hδ.ne'] at h'
      linarith [hθ.1]
  · rw [height_translate2]; exact hD.trans hy.ht
  · exact ((PrimeCoordinates.dist_truncation_le hm _ hy.mean).2).trans hdist
  · intro a
    simp only [Filtration2.step_translate, Filtration2.step_discretize, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.ceil_lt_add_one (a / δ)
    have h' : δ * ⌈a / δ⌉ < δ * (a / δ + 1) := mul_lt_mul_of_pos_left h hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne', mul_one] at h'
    linarith [hθ.2]
  · intro a
    simp only [Filtration2.step_translate, Filtration2.step_discretize, sub_neg_eq_add, add_sub_cancel_right]
    apply y.anti
    have h := Int.le_ceil (a / δ)
    have h' : δ * (a / δ) ≤ δ * ⌈a / δ⌉ := mul_le_mul_of_nonneg_left h hδ.le
    rw [mul_div_cancel₀ _ hδ.ne'] at h'
    linarith [hθ.1]

theorem scaled_error_ratio_le_delta {S δ ρ B B' L c d Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hRhoPos : 0 < ρ)
    (hRhoLe11 : ρ ≤ 2 * S) (hB0 : 0 ≤ B) (hBPrimeNonneg4 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (hLPos11 : 0 ≤ L)
    (hL : L ≤ 3 * Real.log S) (hc0 : 0 ≤ c) (hc : c ≤ S) (hPowDvdPow : 0 ≤ d) (hd : d ≤ S) (hΛ : S ^ 10 ≤ Λ) :
    d * (B + B' + c * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hLogSLeS : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have hCRhoLe : c * ρ ≤ S * (2 * S) := mul_le_mul hc hRhoLe11 hRhoPos.le hS0.le
  have hCRhoLLe : c * ρ * L ≤ S * (2 * S) * (3 * S) :=
    mul_le_mul hCRhoLe (hL.trans (by linarith)) hLPos11 (by positivity)
  have hSLeCube : S ≤ S ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have hProductEqSixCube : S * (2 * S) * (3 * S) = 6 * S ^ 3 := by ring
  have hN : B + B' + c * ρ * L ≤ 8 * S ^ 3 := by linarith
  have hSumNonneg : 0 ≤ B + B' + c * ρ * L := by positivity
  have hDMulSumLe : d * (B + B' + c * ρ * L) ≤ S * (8 * S ^ 3) := mul_le_mul hd hN hSumNonneg hS0.le
  have hDMulSumNonneg : 0 ≤ d * (B + B' + c * ρ * L) := mul_nonneg hPowDvdPow hSumNonneg
  have a1 : 32 * ρ * (d * (B + B' + c * ρ * L)) ≤ 32 * (2 * S) * (S * (8 * S ^ 3)) :=
    mul_le_mul (by linarith) hDMulSumLe hDMulSumNonneg (by positivity)
  have h2 : (100 : ℝ) ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by norm_num) hS 2
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have a3 : 512 * S ^ 5 ≤ S ^ 7 := by
    calc 512 * S ^ 5 ≤ S ^ 2 * S ^ 5 := mul_le_mul_of_nonneg_right (by norm_num at h2; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have hS7Le : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  have hProductEqFifth : 32 * (2 * S) * (S * (8 * S ^ 3)) = 512 * S ^ 5 := by ring
  have hMulComm : d * (B + B' + c * ρ * L) * (32 * ρ) = 32 * ρ * (d * (B + B' + c * ρ * L)) := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  linarith

end AuxEstimates3

open AuxEstimates3 in
set_option maxHeartbeats 400000 in
theorem exists_rat_box_approx_and_dist_le (w : Setup2 L) (ω : PrimeWeights2) (hω : w.Support2 ω) {S δ : ℝ} (hS : 100 ≤ S)
    (hc : w.supportedSet ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ} (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S)
    (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : w.W.M.F} (hy : w.IsRat y R B) (hz : w.IsRat z R' B') :
    ∃ v, w.IsRat v (R + R' + δ) (B + B' + 10 * w.supportedSet * (R + R' + 1) * Real.log S) ∧ dist v (y ⊞₂ z) ≤ δ ∧
      IsInterleaved (R' + δ) v y ∧
      ω.ForMostGoodPrimes δ fun P => dist (w.reduce2 P v) (w.reduce2 P y ⊞₂ w.reduce2 P z) ≤ δ ∧
        dist y z ≤ dist (w.reduce2 P y) (w.reduce2 P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : mass2 (w.W.M.Sub Unit) = 1 := unit_mass_eq_one w
  have hRNonneg : 0 ≤ R := hy.range.radius_nonneg2 hm
  have hRPrimeNonneg : 0 ≤ R' := hz.range.radius_nonneg2 hm
  have hB0 : 0 ≤ B := (Ext.height_nonneg30 (h := w.toExt) hy.fin).trans hy.ht
  have hBPrimeNonneg4 : 0 ≤ B' := (Ext.height_nonneg30 (h := w.toExt) hz.fin).trans hz.ht
  have hc0 : 0 ≤ w.supportedSet := le_trans (by norm_num) w.reduction8.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.reduction8.filtrationScore_le_genericInner
  obtain ⟨hMainBound, hRhoLe11, hTailBound⟩ := radius_log_arith_bounds hS hδ hδ₁ hRNonneg hRPrimeNonneg hR hR'
  have hPowDvdPow : 0 < δ / 40 := by positivity
  obtain ⟨y', hYPrimeFin, my, hYPrimeAux, hYBound, hYSplit, ly, uy⟩ := exists_grid_bounded_approx_of_is_rat w hy hPowDvdPow
  obtain ⟨z', hZPrimeFin, mz, hZPrimeAux, hZBound, hZSplit, lz, uz⟩ := exists_grid_bounded_approx_of_is_rat w hz hPowDvdPow
  have hRLeMax := le_max_left R R'
  have hRPrimeLeMax := le_max_right R R'
  generalize hRhoDef : max R R' + 2 * (δ / 40) = ρ at hMainBound hRhoLe11 hTailBound
  have hyWindow : GridBounded y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have hzWindow : GridBounded z' (δ / 40) ρ := ⟨mz.1, top_le_iff.1 (mz.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => mz.2.2 a (by linarith)⟩
  have hyr : IsBoundedBy y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : IsBoundedBy z' (R' + 2 * (δ / 40)) := ⟨mz.2.1, mz.2.2⟩
  have hDeltaLeRho : δ / 40 ≤ ρ := by linarith
  have hRhoPos3 : 0 < ρ := lt_of_lt_of_le hPowDvdPow hDeltaLeRho
  have fb : w.isFiniteBasic (y' ⊞₂ z') := Ext.is_finite_basic_box (h := w.toExt) hYPrimeFin hZPrimeFin
  have key : ∀ s : Finset (Place2 L), w.negativeDegreeIntegral (y' ⊞₂ z') + ∑ q ∈ s, w.logPrimeWeight q * w.reductionDefectTerm q y' z' ρ ≤
      B + B' + w.supportedSet * ρ * Real.log (2 * ρ / (δ / 40)) := by
    intro s
    have k := w.reduction8.box y' z' (δ / 40) ρ hPowDvdPow hDeltaLeRho hYPrimeFin hZPrimeFin hyWindow hzWindow (emptyPointData w) s
      (by intro _ _ _ hq; simp [emptyPointData] at hq)
    simp only [adjustedD_empty_eq_height2] at k
    linarith
  have hD0 := Ext.height_nonneg30 (h := w.toExt) fb
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLPos11 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ hPowDvdPow]; linarith)
  have hRhoLog : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left hTailBound hRhoPos3.le).trans (mul_le_mul_of_nonneg_right hMainBound (by positivity))
  have hRhoLogBound : w.supportedSet * ρ * Real.log (2 * ρ / (δ / 40)) ≤ w.supportedSet * ((R + R' + 1) * (3 * Real.log S)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hRhoLog hc0
  have hMeanZero : (y ⊞₂ z).mean2 = 0 := by rw [Filtration2.degree_box, hy.mean, hz.mean]; ring
  have hDistSum : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := MetricCone.dist_box_eq_of_compatible y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').center2 (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((PrimeCoordinates.dist_truncation_le hm (y' ⊞₂ z') hMeanZero).1).trans hDistSum
  have hMeanBound : |(y' ⊞₂ z').mean2| ≤ 4 * (δ / 40) := by
    rw [Filtration2.degree_box]; have := abs_add_le y'.mean2 z'.mean2; linarith
  have hzUpper : z' ≤ Filtration2.const (R' + 2 * (δ / 40)) := le_const_of_boundedBy hzr
  have hzLower : Filtration2.const (-(R' + 2 * (δ / 40))) ≤ z' := const_neg_le_of_boundedBy hzr
  have hCentered : (y' ⊞₂ z').center2 = (y' ⊞₂ z').translate2 (-(y' ⊞₂ z').mean2) := rfl
  have hMeanAbs := abs_le.1 hMeanBound
  have hlo : y.translate2 (-(R' + δ)) ≤ (y' ⊞₂ z').center2 := by
    rw [hCentered]; intro a
    have h1 : y'.translate2 (-(R' + 2 * (δ / 40))) ≤ y' ⊞₂ z' := by
      rw [← Filtration2.box_const]; exact Filtration2.box_mono le_rfl hzLower
    have e1 := h1 (a + (y' ⊞₂ z').mean2)
    have e2 := ly (a + (y' ⊞₂ z').mean2 + (R' + 2 * (δ / 40)))
    simp only [Filtration2.step_translate, sub_neg_eq_add] at e1 e2 ⊢
    calc y.step (a + (R' + δ))
        ≤ y.step (a + (y' ⊞₂ z').mean2 + (R' + 2 * (δ / 40)) + 2 * (δ / 40)) := y.anti (by linarith)
      _ ≤ y'.step (a + (y' ⊞₂ z').mean2 + (R' + 2 * (δ / 40))) := e2
      _ ≤ (y' ⊞₂ z').step (a + (y' ⊞₂ z').mean2) := e1
  have hhi : (y' ⊞₂ z').center2 ≤ y.translate2 (R' + δ) := by
    rw [hCentered]; intro a
    have h1 : y' ⊞₂ z' ≤ y'.translate2 (R' + 2 * (δ / 40)) := by
      rw [← Filtration2.box_const]; exact Filtration2.box_mono le_rfl hzUpper
    have e1 := h1 (a + (y' ⊞₂ z').mean2)
    have e2 := uy (a + (y' ⊞₂ z').mean2 - (R' + 2 * (δ / 40)))
    simp only [Filtration2.step_translate, sub_neg_eq_add] at e1 e2 ⊢
    calc (y' ⊞₂ z').step (a + (y' ⊞₂ z').mean2)
        ≤ y'.step (a + (y' ⊞₂ z').mean2 - (R' + 2 * (δ / 40))) := e1
      _ ≤ y.step (a + (y' ⊞₂ z').mean2 - (R' + 2 * (δ / 40))) := e2
      _ ≤ y.step (a - (R' + δ)) := y.anti (by linarith)
  refine ⟨(y' ⊞₂ z').center2, ?_, by linarith, fun a => ⟨?_, ?_⟩, ?_⟩
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    refine (Ext.IsRat.center2 (h := w.toExt) fb (hyr.box hzr)).mono ?_ ?_
    · linarith
    · have hLogTermNonneg : 0 ≤ w.supportedSet * ((R + R' + 1) * Real.log S) := by positivity
      linarith
  · have h := hlo a
    simp only [Filtration2.step_translate, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [Filtration2.step_translate] at h
    exact h
  have hThresholdPos : 0 < δ ^ 2 / (32 * ρ) := by positivity
  set f : Nat.Primes → ℝ := fun P => if hP : P ∈ w.SubFamily then w.reductionDefectTerm (w.primePoint P hP) y' z' ρ else 0 with hf
  have hFNonneg : ∀ P, 0 ≤ f P := by
    intro P
    simp only [hf]
    split_ifs with hP
    · exact (reduction_defect_bounds w _ hYPrimeFin hZPrimeFin hRhoPos3).1
    · exact le_rfl
  have hSp : ∀ P ∈ ω.S, P ∈ w.SubFamily := fun P hP => hω (Finset.mem_coe.2 hP)
  have hfP : ∀ P (hP : P ∈ w.SubFamily), f P = w.reductionDefectTerm (w.primePoint P hP) y' z' ρ := by
    intro P hP; simp only [hf, dif_pos hP]
  have hcard0 : (0 : ℝ) < Fintype.card w.D := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 w.b.index_nonempty
    exact_mod_cast this
  let s : Finset (Place2 L) := ω.S.attach.image fun P => w.primePoint P.1 (hSp P.1 P.2)
  have hinj : ∀ a ∈ ω.S.attach, ∀ b ∈ ω.S.attach,
      w.primePoint a.1 (hSp a.1 a.2) = w.primePoint b.1 (hSp b.1 b.2) → a = b :=
    fun a _ b _ hab => Subtype.ext (congrArg (fun q : Place2 L => q.1.P) hab)
  have hWeightedSumEq : ∑ P ∈ ω.S, f P * Real.log P =
      (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.logPrimeWeight q * w.reductionDefectTerm q y' z' ρ := by
    calc ∑ P ∈ ω.S, f P * Real.log P = ∑ P ∈ ω.S.attach, f P.1 * Real.log P.1 :=
          (Finset.sum_attach ω.S (fun P => f P * Real.log P)).symm
      _ = ∑ P ∈ ω.S.attach, (Fintype.card w.D : ℝ) *
            (w.logPrimeWeight (w.primePoint P.1 (hSp P.1 P.2)) * w.reductionDefectTerm (w.primePoint P.1 (hSp P.1 P.2)) y' z' ρ) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hfP P.1 (hSp P.1 P.2)]
          have hw : w.logPrimeWeight (w.primePoint P.1 (hSp P.1 P.2)) = Real.log ((P.1 : ℕ) : ℝ) / Fintype.card w.D := rfl
          rw [hw]
          field_simp
      _ = (Fintype.card w.D : ℝ) * ∑ q ∈ s, w.logPrimeWeight q * w.reductionDefectTerm q y' z' ρ := by
          rw [Finset.sum_image hinj, Finset.mul_sum]
  have hWeightedSumLe : ∑ P ∈ ω.S, f P * Real.log P ≤
      (Fintype.card w.D : ℝ) * (B + B' + w.supportedSet * ρ * Real.log (2 * ρ / (δ / 40))) := by
    rw [hWeightedSumEq]
    have k := key s
    exact mul_le_mul_of_nonneg_left (by linarith) hcard0.le
  have hAuxBound := ω.forMost_lt_of_weighted_log_sum f hFNonneg hThresholdPos hWeightedSumLe
  have hε := scaled_error_ratio_le_delta hS hδ hRhoPos3 hRhoLe11 hB0 hBPrimeNonneg4 hB hB' hLPos11 hTailBound hc0 hc hcard0.le (hdc.trans hc) hΛ
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hAuxBound hε fun P hPMem hP => ?_
  have hSpPrime := hSp P hPMem
  have hP' : f P < δ ^ 2 / (32 * ρ) := hP
  rw [hfP P hSpPrime] at hP'
  obtain ⟨-, hb1, hb2⟩ := reduction_defect_bounds w (w.primePoint P hSpPrime) hYPrimeFin hZPrimeFin hRhoPos3
  simp only [prime_reduction_eq_reduce_filtration w hSpPrime]
  have hfK : 8 * ρ * w.reductionDefectTerm (w.primePoint P hSpPrime) y' z' ρ < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have hYReduceDist : dist (w.restrictValue (w.primePoint P hSpPrime) y') (w.restrictValue (w.primePoint P hSpPrime) y) ≤ 2 * (δ / 40) :=
    (LocalExpansionData.lipschitz_reduce (h := w.toLocalExpansionData) (p := w.primePoint P hSpPrime) y' y).trans hYBound
  have hZReduceDist : dist (w.restrictValue (w.primePoint P hSpPrime) z') (w.restrictValue (w.primePoint P hSpPrime) z) ≤ 2 * (δ / 40) :=
    (LocalExpansionData.lipschitz_reduce (h := w.toLocalExpansionData) (p := w.primePoint P hSpPrime) z' z).trans hZBound
  constructor
  · have h1 : dist (w.restrictValue (w.primePoint P hSpPrime) (y' ⊞₂ z').center2) (w.restrictValue (w.primePoint P hSpPrime) (y' ⊞₂ z')) ≤
        8 * (δ / 40) := by
      refine (LocalExpansionData.lipschitz_reduce (h := w.toLocalExpansionData) (p := w.primePoint P hSpPrime) _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').center2 (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (w.restrictValue (w.primePoint P hSpPrime) (y' ⊞₂ z'))
        (w.restrictValue (w.primePoint P hSpPrime) y' ⊞₂ w.restrictValue (w.primePoint P hSpPrime) z') < δ / 2 := by
      have hsq : dist (w.restrictValue (w.primePoint P hSpPrime) (y' ⊞₂ z'))
          (w.restrictValue (w.primePoint P hSpPrime) y' ⊞₂ w.restrictValue (w.primePoint P hSpPrime) z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := MetricCone.dist_box_eq_of_compatible (w.restrictValue (w.primePoint P hSpPrime) y') (w.restrictValue (w.primePoint P hSpPrime) z')
      (w.restrictValue (w.primePoint P hSpPrime) y) (w.restrictValue (w.primePoint P hSpPrime) z)
    have := dist_triangle4 (w.restrictValue (w.primePoint P hSpPrime) (y' ⊞₂ z').center2) (w.restrictValue (w.primePoint P hSpPrime) (y' ⊞₂ z'))
      (w.restrictValue (w.primePoint P hSpPrime) y' ⊞₂ w.restrictValue (w.primePoint P hSpPrime) z')
      (w.restrictValue (w.primePoint P hSpPrime) y ⊞₂ w.restrictValue (w.primePoint P hSpPrime) z)
    have hPairReduceDist : dist (w.restrictValue (w.primePoint P hSpPrime) y' ⊞₂ w.restrictValue (w.primePoint P hSpPrime) z')
        (w.restrictValue (w.primePoint P hSpPrime) y ⊞₂ w.restrictValue (w.primePoint P hSpPrime) z) ≤
        dist (w.restrictValue (w.primePoint P hSpPrime) y') (w.restrictValue (w.primePoint P hSpPrime) y) +
          dist (w.restrictValue (w.primePoint P hSpPrime) z') (w.restrictValue (w.primePoint P hSpPrime) z) := h3
    show dist (w.restrictValue (w.primePoint P hSpPrime) (y' ⊞₂ z').center2)
      (w.restrictValue (w.primePoint P hSpPrime) y ⊞₂ w.restrictValue (w.primePoint P hSpPrime) z) ≤ δ
    linarith
  · have hD := dist_nonneg (x := w.restrictValue (w.primePoint P hSpPrime) y') (y := w.restrictValue (w.primePoint P hSpPrime) z')
    have hsq : dist y' z' ^ 2 < (dist (w.restrictValue (w.primePoint P hSpPrime) y') (w.restrictValue (w.primePoint P hSpPrime) z') + δ / 2) ^ 2 := by
      nlinarith [hb2]
    have hle : dist y' z' < dist (w.restrictValue (w.primePoint P hSpPrime) y') (w.restrictValue (w.primePoint P hSpPrime) z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (w.restrictValue (w.primePoint P hSpPrime) y') (w.restrictValue (w.primePoint P hSpPrime) y)
      (w.restrictValue (w.primePoint P hSpPrime) z) (w.restrictValue (w.primePoint P hSpPrime) z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have hZDistComm := dist_comm (w.restrictValue (w.primePoint P hSpPrime) z) (w.restrictValue (w.primePoint P hSpPrime) z')
    show dist y z ≤ dist (w.restrictValue (w.primePoint P hSpPrime) y) (w.restrictValue (w.primePoint P hSpPrime) z) + δ
    linarith

end ZeroEstimates.Field.Quantitative2
