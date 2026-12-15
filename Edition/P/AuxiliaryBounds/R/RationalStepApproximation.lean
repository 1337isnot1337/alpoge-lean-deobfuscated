/- Reading edition
Shows step functions are bounded by constants, degree is translation invariant, and
rational elements admit grid approximations and approximate sums compatible with reduction
at most good primes.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.AuxiliaryBounds.F.FiltrationInterleavingAndDiscretization
import P.Auxiliary.F.FiltrationDiscretizationEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {A : ArithmeticModel} {d : DegreeTheory A}

namespace RationalApprox

theorem le_const_of_isBoundedBy {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} {R : ℝ} (h : IsBoundedBy x R) : x ≤ Filtration2.const R := by
  intro a
  rw [Filtration2.step_const]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem neg_const_le_of_isBoundedBy {L : Type} [CompleteValuedLattice L] {x : Filtration2 L} {R : ℝ} (h : IsBoundedBy x R) : Filtration2.const (-R) ≤ x := by
  intro a
  rw [Filtration2.step_const]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem dist_translate_eq (y : A.M.F) (c : ℝ) : d.D (y.translate2 c) = d.D y := by
  simp only [DegreeTheory.D, Filtration2.step_translate]
  rw [MeasureTheory.integral_sub_right_eq_self (fun a => d.deg (y.step a)) c]

theorem exists_grid_rat_below (hA : d.DegreeEstimates 2000) {y : A.M.F} {R B δ : ℝ} (hy : IsRat d y R B) (hδ : 0 < δ) :
    ∃ y', A.isFiniteBasic y' ∧ GridBounded y' δ (R + 2 * δ) ∧ d.D y' ≤ B ∧ dist y' y ≤ 2 * δ ∧ |y'.mean2| ≤ 2 * δ ∧
      y.translate2 (-(2 * δ)) ≤ y' ∧ y' ≤ y := by
  have hm : mass2 (A.M.Sub Unit) = 1 := mass_sub_eq_one A
  obtain ⟨θ, hθ, hD⟩ := d.exists_dyadic_approx hy.fin hδ
  have hdist : dist ((y.discretize δ θ hδ).translate2 (-θ)) y ≤ 2 * δ := by
    have h1 := Filtration2.dist_translate_self hm (y.discretize δ θ hδ) (-θ)
    have h2 := Filtration2.dist_discretize_le (θ := θ) hδ y
    rw [hm, Real.sqrt_one, mul_one] at h2
    have h3 := dist_triangle ((y.discretize δ θ hδ).translate2 (-θ)) (y.discretize δ θ hδ) y
    rw [dist_comm (y.discretize δ θ hδ) y] at h3
    rw [h1, abs_neg, abs_of_nonneg hθ.1] at h3
    linarith [hθ.2]
  refine ⟨(y.discretize δ θ hδ).translate2 (-θ), (hy.fin.discretize θ hδ).translate2 _,
    ?_, ?_, hdist, ?_, ?_, ?_⟩
  · refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
    · simp only [Filtration2.step_translate, Filtration2.step_discretize, sub_neg_eq_add, add_sub_cancel_right]
      rw [mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
    · simp only [Filtration2.step_translate, Filtration2.step_discretize, sub_neg_eq_add, add_sub_cancel_right]
      refine top_le_iff.1 ?_
      calc (⊤ : A.M.Sub Unit) = y.step (-R) := hy.range.1.symm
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
  · rw [dist_translate_eq]; exact hD.trans hy.ht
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

theorem max_add_le_bounds {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (hSizePos2 : 0 ≤ R) (hRPrimeNonneg2 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have hMaxLeS : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans hSizePos2 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num


theorem error_ratio_le_delta {S δ ρ B B' L Λ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hRhoPos : 0 < ρ) (hRhoLeTwoS : ρ ≤ 2 * S)
    (hB0 : 0 ≤ B) (hBPrimeNonneg3 : 0 ≤ B') (hB : B ≤ S) (hB' : B' ≤ S) (hLPos11 : 0 ≤ L) (hL : L ≤ 3 * Real.log S)
    (hΛ : S ^ 10 ≤ Λ) : (B + B' + 2000 * ρ * L) / (δ ^ 2 / (32 * ρ) * Λ) ≤ δ := by
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have hLambdaPos : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hLogSLeS : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have hRhoL : ρ * L ≤ 2 * S * (3 * S) := mul_le_mul hRhoLeTwoS (hL.trans (by linarith)) hLPos11 (by positivity)
  have hSLeSq : S ≤ S ^ 2 := by nlinarith
  have hN : B + B' + 2000 * ρ * L ≤ 13000 * S ^ 2 := by nlinarith
  have h3 : 1 ≤ (S * δ) ^ 3 := one_le_pow₀ hSd
  have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
  have a1 : 32 * ρ * (B + B' + 2000 * ρ * L) ≤ 32 * (2 * S) * (13000 * S ^ 2) :=
    mul_le_mul (by linarith) hN (by positivity) (by positivity)
  have a3 : 832000 * S ^ 3 ≤ S ^ 7 := by
    calc 832000 * S ^ 3 ≤ S ^ 4 * S ^ 3 := mul_le_mul_of_nonneg_right (by norm_num at h4; linarith) (by positivity)
      _ = S ^ 7 := by ring
  have hS7Le : S ^ 7 ≤ δ ^ 3 * Λ := by
    calc S ^ 7 = S ^ 7 * 1 := by ring
      _ ≤ S ^ 7 * (S * δ) ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = S ^ 10 * δ ^ 3 := by ring
      _ ≤ Λ * δ ^ 3 := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = δ ^ 3 * Λ := by ring
  rw [div_le_iff₀ (by positivity)]
  rw [show δ * (δ ^ 2 / (32 * ρ) * Λ) = δ ^ 3 * Λ / (32 * ρ) by field_simp, le_div_iff₀ (by positivity)]
  nlinarith

end RationalApprox

open RationalApprox in
set_option maxHeartbeats 400000 in
theorem exists_rat_sum_approx (hA : d.DegreeEstimates 2000) (ω : PrimeWeights2) {S δ : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) {R R' B B' : ℝ}
    (hR : R ≤ S) (hR' : R' ≤ S) (hB : B ≤ S) (hB' : B' ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) {y z : A.M.F}
    (hy : IsRat d y R B) (hz : IsRat d z R' B') :
    ∃ w, IsRat d w (R + R' + δ) (B + B' + 10 ^ 4 * (R + R' + 1) * Real.log S) ∧ dist w (y ⊞₂ z) ≤ δ ∧
      IsInterleaved (R' + δ) w y ∧
      ω.ForMostGoodPrimes δ fun P => dist (A.restrictValue P w) (A.restrictValue P y ⊞₂ A.restrictValue P z) ≤ δ ∧
        dist y z ≤ dist (A.restrictValue P y) (A.restrictValue P z) + δ := by
  classical
  have hS0 : 0 < S := by linarith
  have hDeltaNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hm : mass2 (A.M.Sub Unit) = 1 := mass_sub_eq_one A
  have hSizePos2 : 0 ≤ R := hy.range.radius_nonneg2 hm
  have hRPrimeNonneg2 : 0 ≤ R' := hz.range.radius_nonneg2 hm
  have hB0 : 0 ≤ B := (d.D_nonneg hy.fin).trans hy.ht
  have hBPrimeNonneg3 : 0 ≤ B' := (d.D_nonneg hz.fin).trans hz.ht
  obtain ⟨hMainBound, hRhoLeTwoS, hTailBound⟩ := max_add_le_bounds hS hδ hδ₁ hSizePos2 hRPrimeNonneg2 hR hR'
  have hDeltaPos : 0 < δ / 40 := by positivity
  obtain ⟨y', hyPartition, my, hyDyadic, hyBound, hyCoeffs, ly, uy⟩ := exists_grid_rat_below hA hy hDeltaPos
  obtain ⟨z', hzPartition, hzMem, hzDomain, hzDist, hzSplit, hzLogDeriv, hzNum⟩ := exists_grid_rat_below hA hz hDeltaPos
  have hRLeMax := le_max_left R R'
  have hRPrimeLeMax := le_max_right R R'
  generalize hRhoDef : max R R' + 2 * (δ / 40) = ρ at hMainBound hRhoLeTwoS hTailBound
  have hyWindow : GridBounded y' (δ / 40) ρ := ⟨my.1, top_le_iff.1 (my.2.1.symm.trans_le (y'.anti (by linarith))),
    fun a ha => my.2.2 a (by linarith)⟩
  have hzWindow : GridBounded z' (δ / 40) ρ := ⟨hzMem.1, top_le_iff.1 (hzMem.2.1.symm.trans_le (z'.anti (by linarith))),
    fun a ha => hzMem.2.2 a (by linarith)⟩
  have hyr : IsBoundedBy y' (R + 2 * (δ / 40)) := ⟨my.2.1, my.2.2⟩
  have hzr : IsBoundedBy z' (R' + 2 * (δ / 40)) := ⟨hzMem.2.1, hzMem.2.2⟩
  have hDeltaLeRho : δ / 40 ≤ ρ := by linarith
  have hRhoPos3 : 0 < ρ := lt_of_lt_of_le hDeltaPos hDeltaLeRho
  have hBox := hA.box y' z' (δ / 40) ρ hDeltaPos hDeltaLeRho hyPartition hzPartition hyWindow hzWindow
  have hsum := d.summable_log_mul_map_vector hDeltaPos hyPartition hzPartition hyWindow hzWindow
  have hMapNonneg : ∀ P : Nat.Primes, 0 ≤ A.mapVector P y' z' := fun P => ArithmeticModel.map_vector_nonneg P y' z'
  have hLogPrimeNonneg : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hSumNonneg : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.mapVector ℓ y' z' :=
    tsum_nonneg fun ℓ => mul_nonneg (hLogPrimeNonneg ℓ) (hMapNonneg ℓ)
  have hD0 := d.D_nonneg (hyPartition.box hzPartition)
  have key : d.D (y' ⊞₂ z') + ∑' ℓ : Nat.Primes, Real.log ℓ * A.mapVector ℓ y' z' ≤
      B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    unfold DegreeTheory.boxDegreeDefect at hBox; linarith
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hLPos11 : 0 ≤ Real.log (2 * ρ / (δ / 40)) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaPos]; linarith)
  have hRhoLog : ρ * Real.log (2 * ρ / (δ / 40)) ≤ (R + R' + 1) * (3 * Real.log S) :=
    (mul_le_mul_of_nonneg_left hTailBound hRhoPos3.le).trans (mul_le_mul_of_nonneg_right hMainBound (by positivity))
  have hMeanZero : (y ⊞₂ z).mean2 = 0 := by rw [Filtration2.degree_box, hy.mean, hz.mean]; ring
  have hDistSum : dist (y' ⊞₂ z') (y ⊞₂ z) ≤ 4 * (δ / 40) := by
    have := MetricCone.dist_box_eq_of_compatible y' z' y z; linarith
  have hwq : dist (y' ⊞₂ z').center2 (y ⊞₂ z) ≤ 4 * (δ / 40) :=
    ((PrimeCoordinates.dist_truncation_le hm (y' ⊞₂ z') hMeanZero).1).trans hDistSum
  have hMeanBound : |(y' ⊞₂ z').mean2| ≤ 4 * (δ / 40) := by
    rw [Filtration2.degree_box]; have := abs_add_le y'.mean2 z'.mean2; linarith
  have hzUpper : z' ≤ Filtration2.const (R' + 2 * (δ / 40)) := le_const_of_isBoundedBy hzr
  have hzLower : Filtration2.const (-(R' + 2 * (δ / 40))) ≤ z' := neg_const_le_of_isBoundedBy hzr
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
  · refine (IsRat.center2 hA (hyPartition.box hzPartition) (hyr.box hzr)).mono ?_ ?_
    · linarith
    · nlinarith
  · have h := hlo a
    simp only [Filtration2.step_translate, sub_neg_eq_add] at h
    exact h
  · have h := hhi a
    simp only [Filtration2.step_translate] at h
    exact h
  have hEpsPos : 0 < δ ^ 2 / (32 * ρ) := by positivity
  have hWeightedSum : ∑ P ∈ ω.S, A.mapVector P y' z' * Real.log P ≤ B + B' + 2000 * ρ * Real.log (2 * ρ / (δ / 40)) := by
    have hs : Summable fun P : Nat.Primes => A.mapVector P y' z' * Real.log P :=
      hsum.congr fun P => mul_comm _ _
    calc ∑ P ∈ ω.S, A.mapVector P y' z' * Real.log P ≤ ∑' P : Nat.Primes, A.mapVector P y' z' * Real.log P :=
          hs.sum_le_tsum ω.S fun P _ => mul_nonneg (hMapNonneg P) (hLogPrimeNonneg P)
      _ = ∑' ℓ : Nat.Primes, Real.log ℓ * A.mapVector ℓ y' z' := tsum_congr fun P => mul_comm _ _
      _ ≤ _ := by linarith
  have hApplied := ω.forMost_lt_of_weighted_log_sum (fun P => A.mapVector P y' z') hMapNonneg hEpsPos hWeightedSum
  have hε := error_ratio_le_delta hS hδ hRhoPos3 hRhoLeTwoS hB0 hBPrimeNonneg3 hB hB' hLPos11 hTailBound hΛ
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hApplied hε fun P _ hP => ?_
  have hP' : A.mapVector P y' z' < δ ^ 2 / (32 * ρ) := hP
  have hb := d.reduce_dist_sq_and_inner_le hDeltaPos hyPartition hzPartition hyWindow hzWindow P
  have hfK : 8 * ρ * A.mapVector P y' z' < δ ^ 2 / 4 := by
    have h1 := mul_lt_mul_of_pos_left hP' (by positivity : (0 : ℝ) < 8 * ρ)
    have h2 : 8 * ρ * (δ ^ 2 / (32 * ρ)) = δ ^ 2 / 4 := by field_simp; ring
    linarith
  have hyReduceDist : dist (A.restrictValue P y') (A.restrictValue P y) ≤ 2 * (δ / 40) := (lipschitz_reduce P y' y).trans hyBound
  have hzReduceDist : dist (A.restrictValue P z') (A.restrictValue P z) ≤ 2 * (δ / 40) := (lipschitz_reduce P z' z).trans hzDist
  constructor
  · have h1 : dist (A.restrictValue P (y' ⊞₂ z').center2) (A.restrictValue P (y' ⊞₂ z')) ≤ 8 * (δ / 40) := by
      refine (lipschitz_reduce P _ _).trans ?_
      have := dist_triangle (y' ⊞₂ z').center2 (y ⊞₂ z) (y' ⊞₂ z')
      have := dist_comm (y ⊞₂ z) (y' ⊞₂ z')
      linarith
    have h2 : dist (A.restrictValue P (y' ⊞₂ z')) (A.restrictValue P y' ⊞₂ A.restrictValue P z') < δ / 2 := by
      have hsq : dist (A.restrictValue P (y' ⊞₂ z')) (A.restrictValue P y' ⊞₂ A.restrictValue P z') ^ 2 < (δ / 2) ^ 2 := by
        nlinarith [hb.1]
      exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have h3 := MetricCone.dist_box_eq_of_compatible (A.restrictValue P y') (A.restrictValue P z') (A.restrictValue P y) (A.restrictValue P z)
    have := dist_triangle4 (A.restrictValue P (y' ⊞₂ z').center2) (A.restrictValue P (y' ⊞₂ z')) (A.restrictValue P y' ⊞₂ A.restrictValue P z')
      (A.restrictValue P y ⊞₂ A.restrictValue P z)
    linarith
  · have e1 := MetricCone.dist_sq_eq_norm_sq_sub_inner y' z'
    have e2 := MetricCone.dist_sq_eq_norm_sq_sub_inner (A.restrictValue P y') (A.restrictValue P z')
    rw [ArithmeticModel.norm_reduce, ArithmeticModel.norm_reduce] at e2
    have hD := dist_nonneg (x := A.restrictValue P y') (y := A.restrictValue P z')
    have hsq : dist y' z' ^ 2 < (dist (A.restrictValue P y') (A.restrictValue P z') + δ / 2) ^ 2 := by
      nlinarith [hb.2]
    have hle : dist y' z' < dist (A.restrictValue P y') (A.restrictValue P z') + δ / 2 :=
      (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
    have t1 := dist_triangle4 y y' z' z
    have t2 := dist_triangle4 (A.restrictValue P y') (A.restrictValue P y) (A.restrictValue P z) (A.restrictValue P z')
    have c1 := dist_comm y y'
    have c2 := dist_comm z' z
    have hDistComm := dist_comm (A.restrictValue P z) (A.restrictValue P z')
    linarith

end ZeroEstimates
