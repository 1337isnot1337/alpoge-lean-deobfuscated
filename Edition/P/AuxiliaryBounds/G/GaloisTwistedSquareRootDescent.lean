/- Reading edition
Repeats the iterated square root descent with a Galois automorphism parameter, adding a
cardinality bound to propagate error and growth bounds from a base modulus to any target
modulus.
-/

module
public import P.AuxiliaryBounds.G.GaloisStepAndShrinkPackage
public import P.AuxiliaryBounds.I.IteratedSquareRootModulusDescent
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace ImportedChain
open ZeroEstimates.ImportedChain (profileMass profileMass_nonneg profileMass_le_two_mul IsAdmissibleScaledProfile sqrtStep one_le_sqrtStep sqrtStep_succ
  sqrtStep_zero exists_first_small_iterate pow_three_le_sqrtStep_succ sqrt_pow_six_mul_eq_pow_four sqrt_step_le_start)

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem HasBoundedCover.mono {w : Setup2 L} {ω : PrimeWeights2} {S l : ℝ} {e : ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q]
    {X X' E E' : ℝ} (h : HasBoundedCover w ω S l e β q X E) (hX : X ≤ X') (hE : E ≤ E') : HasBoundedCover w ω S l e β q X' E' := by
  obtain ⟨B, err, hH, hB, hErrBound⟩ := h
  exact ⟨B, err, hH, by linarith, by linarith⟩

namespace ProductCompatibility
variable {w : Setup2 L} {ω : PrimeWeights2} {S G xVal2 l : ℝ} {b sExponent K : ℕ} (hs : ProductCompatibility w ω S G xVal2 l b sExponent K)
include hs

theorem log_base_nonneg : 0 ≤ Real.log b := by
  exact le_trans zero_le_one hs.one_le_log_b

private theorem card_mul_le_of_le_fourth_root {x : ℝ} (hx : x ≤ S ^ (1 / 4 : ℝ)) :
    (Fintype.card w.D : ℝ) * x ≤ S := by
  have hS1 := hs.one_le_scale3
  have hq : S ^ (1 / 4 : ℝ) ≤ Real.sqrt S := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hd : (0 : ℝ) ≤ Fintype.card w.D := by positivity
  have h2 := Setup2.GrowthScale.card_mul_sqrt_le_half w hs.reg
  have h3 : (Fintype.card w.D : ℝ) * x ≤ (Fintype.card w.D : ℝ) * Real.sqrt S :=
    mul_le_mul_of_nonneg_left (hx.trans hq) hd
  linarith

theorem pow_four_mul_le_pow_six : ((b ^ 4 : ℕ) : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
  have h := hs.S_pow_le_b
  have h1 := hs.one_le_scale3
  have hS : S ^ 20 ≤ S ^ 42 := pow_le_pow_right₀ h1 (by norm_num)
  have hS0 : 0 ≤ S ^ 21 := by positivity
  have h2 : S ^ 42 ≤ (b : ℝ) ^ 2 := by
    have : S ^ 42 = (S ^ 21) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hS0 h 2
  have hBFourthNonneg : (0 : ℝ) ≤ (b : ℝ) ^ 4 := by positivity
  push_cast
  have : (b : ℝ) ^ 6 = (b : ℝ) ^ 4 * (b : ℝ) ^ 2 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (hS.trans h2) hBFourthNonneg

theorem covered_iterate_base [NeZero b] {β : L ≃ₐ[ℚ] L} {e₀ : ℝ → ℝ≥0} (he₀ : IsAdmissibleScaledProfile l e₀) {X₀ E₀ offsetBudget errorBudget : ℝ} {R : ℕ}
    (hSixLogB : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (hRootLe : S ^ (1 / 4 : ℝ) ≤ S)
    (hBudget4 : 2 * l * S ^ (1 / 4 : ℝ) + offsetBudget ≤ l * S) (hErrorLe9 : errorBudget ≤ S ^ (-(1 / 2) : ℝ))
    (hSPowLe3 : S ^ (-(1 / 2) : ℝ) ≤ 1) (hX : X₀ + 2 * R * hs.U ≤ offsetBudget) (hE : E₀ + R * (12 / S) ≤ errorBudget)
    (h0 : HasBoundedCover w ω S l e₀ β (b ^ 6) X₀ E₀) :
    ∀ r ≤ R, HasBoundedCover w ω S l ((reduceProfile K)^[r] e₀) β (b ^ 6) (X₀ + 2 * r * hs.U) (E₀ + r * (12 / S)) := by
  have hUNonneg3 : 0 ≤ hs.U := by
    unfold U; have := hs.l_pos2; have := hs.hLLarge; positivity
  have hb1 := hs.one_le_b
  have hLogPow3 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hLogBFourthEq : Real.log ((b ^ 4 : ℕ) : ℝ) = 4 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hlb := hs.log_base_nonneg
  have hSizeParams9 : w.SizeParams ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.isSizeParams_const (Nat.le_self_pow (by norm_num) b) (by rw [hLogPow3]; exact card_mul_le_of_le_fourth_root hs hSixLogB)
  have hSizeB4 : w.SizeParams ω S 1 (fun _ : Unit => b ^ 4) :=
    hs.isSizeParams_const (Nat.le_self_pow (by norm_num) b)
      (by rw [hLogBFourthEq]; exact card_mul_le_of_le_fourth_root hs (by linarith))
  intro r
  induction r with
  | zero => intro _; simpa using h0
  | succ r ih =>
    intro hr
    have hInduct8 := ih (by omega)
    have hShiftLift2 := he₀.iterate K r
    have hm := profileMass_le_two_mul hs.l_pos2 hShiftLift2
    have hm0 := profileMass_nonneg hs.l_pos2.le ((reduceProfile K)^[r] e₀)
    have hrR : (r : ℝ) + 1 ≤ R := by exact_mod_cast hr
    have hDoubleStepXBound : X₀ + 2 * r * hs.U + 2 * hs.U ≤ offsetBudget := by nlinarith
    have h12 : (0 : ℝ) ≤ 12 / S := by have := hs.one_le_scale3; positivity
    have hTwelveStepErrorBound : E₀ + r * (12 / S) + 12 / S ≤ errorBudget := by nlinarith
    have hEpos : (0 : ℝ) ≤ 2 / S := by have := hs.one_le_scale3; positivity
    have hFractionsSumEq : 2 / S + 10 / S = 12 / S := by ring
    have hPowerLowerBound : (0 : ℝ) ≤ 10 / S := by have := hs.one_le_scale3; positivity
    have hLogTermLe2 : profileMass l ((reduceProfile K)^[r] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm hSixLogB (by positivity) (by linarith [hs.l_pos2])]
    have h1 := hs.shrink_controlled_approx hShiftLift2 hSizeParams9 hSizeB4 hs.pow_four_mul_le_pow_six
      (by rw [hLogPow3]; nlinarith [hs.l_mul_S_le_G]) (by linarith) hInduct8
    have hIterateLogEstimate : profileMass l ((reduceProfile K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
        profileMass l ((reduceProfile K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) ≤ l * S := by
      have c := hs.linear_bound_le_U hShiftLift2 (x := 2 * Real.log b) (by linarith) (by linarith)
      have hmb : 0 ≤ profileMass l ((reduceProfile K)^[r] e₀) * (2 * Real.log b) := mul_nonneg hm0 (by linarith)
      have : profileMass l ((reduceProfile K)^[r] e₀) * (4 * Real.log b) + (X₀ + 2 * r * hs.U +
          profileMass l ((reduceProfile K)^[r] e₀) * (6 * Real.log b - 4 * Real.log b) + 2 * S ^ 45) =
          profileMass l ((reduceProfile K)^[r] e₀) * (6 * Real.log b) + (X₀ + 2 * r * hs.U) + 2 * S ^ 45 := by ring
      rw [this]; linarith
    have h2 := hs.step_controlled_approx (q := b ^ 6) (q₀ := b ^ 4) hShiftLift2 (Nat.pow_le_pow_right (by omega) (by norm_num))
      (by rw [hLogPow3]; exact hSixLogB)
      (by rw [hLogPow3, hLogBFourthEq]; exact hIterateLogEstimate)
      (by linarith) (sqrt_pow_six_mul_eq_pow_four b).symm h1
    rw [← Function.iterate_succ_apply' (reduceProfile K) r e₀] at h2
    refine h2.mono ?_ ?_
    · rw [hLogPow3, hLogBFourthEq]
      have c1 := hs.linear_bound_le_U hShiftLift2 (x := 6 * Real.log b - 4 * Real.log b) (by linarith) (by linarith)
      have c2 := hs.log_b_bound_le_U hShiftLift2
      push_cast
      linarith
    · push_cast; nlinarith

end ProductCompatibility

namespace ProductCompatibility
variable {w : Setup2 L} {ω : PrimeWeights2} {S G xVal2 l : ℝ} {b sExponent K : ℕ} (hs : ProductCompatibility w ω S G xVal2 l b sExponent K)
include hs

theorem covered_sqrt_descent [NeZero b] {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {i : ℕ} (hPowLe49 : ∀ j < i, b ^ 4 ≤ sqrtStep b q j)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) {e' : ℝ → ℝ≥0} (hOneLeE4 : IsAdmissibleScaledProfile l e') {X₁ E₁ offsetBudget errorBudget : ℝ}
    (hBudget4 : 2 * l * S ^ (1 / 4 : ℝ) + offsetBudget ≤ l * S) (hErrorLe9 : errorBudget ≤ S ^ (-(1 / 2) : ℝ))
    (hX : X₁ + i * hs.U ≤ offsetBudget) (hE : E₁ + i * (10 / S) ≤ errorBudget)
    (h0 : HasBoundedCover w ω S l e' β (sqrtStep b q i) X₁ E₁) :
    ∀ t ≤ i, HasBoundedCover w ω S l ((reduceProfile K)^[t] e') β (sqrtStep b q (i - t)) (X₁ + t * hs.U) (E₁ + t * (10 / S)) := by
  have hUNonneg3 : 0 ≤ hs.U := by
    unfold U; have := hs.l_pos2; have := hs.hLLarge; positivity
  have hPowerLowerBound : (0 : ℝ) ≤ 10 / S := by have := hs.one_le_scale3; positivity
  have hb1 := hs.one_le_b
  have hOneLeQ4 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hle := sqrt_step_le_start hb1 hPowLe49
  have hLogTermLeQuarterPow2 : ∀ j ≤ i, Real.log (sqrtStep b q j) ≤ S ^ (1 / 4 : ℝ) := fun j hj => by
    have h1 : (1 : ℝ) ≤ sqrtStep b q j := by exact_mod_cast one_le_sqrtStep hb1 hOneLeQ4 j
    exact le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle j hj)) hq
  intro t
  induction t with
  | zero => intro _; simpa using h0
  | succ t ih =>
    intro ht
    have hInduct8 := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, i - t = j + 1 := ⟨i - (t + 1), by omega⟩
    have hji : i - (t + 1) = j := by omega
    rw [hj] at hInduct8
    rw [hji]
    have hShiftLift2 := hOneLeE4.iterate K t
    have hm := profileMass_le_two_mul hs.l_pos2 hShiftLift2
    have hm0 := profileMass_nonneg hs.l_pos2.le ((reduceProfile K)^[t] e')
    have hTSuccLeI : (t : ℝ) + 1 ≤ i := by exact_mod_cast ht
    have hStepXBound : X₁ + t * hs.U + hs.U ≤ offsetBudget := by nlinarith
    have hTenStepErrorBound : E₁ + t * (10 / S) + 10 / S ≤ errorBudget := by nlinarith
    have hLogNextTermBound := hLogTermLeQuarterPow2 (j + 1) (by omega)
    have hLogNextTermNonneg : 0 ≤ Real.log (sqrtStep b q (j + 1)) := Real.log_nonneg (by
      exact_mod_cast one_le_sqrtStep hb1 hOneLeQ4 (j + 1))
    have hLogTermLe2 : profileMass l ((reduceProfile K)^[t] e') * Real.log (sqrtStep b q (j + 1)) ≤
        2 * l * S ^ (1 / 4 : ℝ) := by
      nlinarith [mul_le_mul hm hLogNextTermBound hLogNextTermNonneg (by linarith [hs.l_pos2])]
    have h2 := hs.step_controlled_approx (q := sqrtStep b q j) (q₀ := sqrtStep b q (j + 1)) hShiftLift2 (hPowLe49 j (by omega))
      (hLogTermLeQuarterPow2 j (by omega)) (by linarith) (by linarith) (sqrtStep_succ b q j) hInduct8
    rw [← Function.iterate_succ_apply' (reduceProfile K) t e'] at h2
    refine h2.mono ?_ ?_
    · have c2 := hs.log_b_bound_le_U hShiftLift2
      push_cast
      linarith
    · push_cast; linarith

theorem iterate_bound_of_nonneg_gain [NeZero b] {β : L ≃ₐ[ℚ] L} {e₀ : ℝ → ℝ≥0} (he₀ : IsAdmissibleScaledProfile l e₀) {X₀ E₀ : ℝ} {N : ℕ}
    (h0 : HasBoundedCover w ω S l e₀ β (b ^ 6) X₀ E₀) (q : ℕ) [NeZero q] (hbq : b ≤ q)
    (hq : Real.log q ≤ S ^ (1 / 4 : ℝ)) (hN : Real.log q < 2 ^ N * (2 * Real.log b) + 2 * Real.log b)
    (hSixLogB : 6 * Real.log b ≤ S ^ (1 / 4 : ℝ)) (hRootLe : S ^ (1 / 4 : ℝ) ≤ S)
    (hBudget4 : 2 * l * S ^ (1 / 4 : ℝ) + (X₀ + (2 * N + 1) * hs.U) ≤ l * S)
    (hErrorLe9 : E₀ + (12 * N + 2) / S ≤ S ^ (-(1 / 2) : ℝ)) (hSPowLe3 : S ^ (-(1 / 2) : ℝ) ≤ 1) :
    HasBoundedCover w ω S l ((reduceProfile K)^[N] e₀) β q (X₀ + (2 * N + 1) * hs.U) (E₀ + (12 * N + 2) / S) := by
  have hUNonneg3 : 0 ≤ hs.U := by
    unfold U; have := hs.l_pos2; have := hs.hLLarge; positivity
  have hS1 := hs.one_le_scale3
  have hS0 : 0 < S := by linarith
  have hb1 := hs.one_le_b
  have hOneLeQ4 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlb := hs.log_base_nonneg
  obtain ⟨i, hIndexBound, hIndexCond, hPowLe⟩ := exists_first_small_iterate hb1 hOneLeQ4 hN
  set R := N - i with hR
  have hCastRAddIEqN : (R : ℝ) + i = N := by
    have : R + i = N := by omega
    exact_mod_cast this
  have hRNonneg : (0 : ℝ) ≤ R := by positivity
  have hINonneg : (0 : ℝ) ≤ i := by positivity
  have hNodeEntropy := hs.covered_iterate_base he₀ (R := R) hSixLogB hRootLe hBudget4 hErrorLe9 hSPowLe3 (by nlinarith) (by
      have : (R : ℝ) * (12 / S) ≤ (12 * N + 2) / S := by
        rw [mul_div_assoc', div_le_div_iff_of_pos_right hS0]; nlinarith
      linarith) h0 R le_rfl
  have hle := sqrt_step_le_start hb1 hPowLe
  have hOneLeTerm : (1 : ℝ) ≤ sqrtStep b q i := by exact_mod_cast one_le_sqrtStep hb1 hOneLeQ4 i
  have hLogTermLeQuarterPow : Real.log (sqrtStep b q i) ≤ S ^ (1 / 4 : ℝ) :=
    le_trans (Real.log_le_log (by linarith) (by exact_mod_cast hle i le_rfl)) hq
  have hBLeTerm : b ≤ sqrtStep b q i := by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; simpa [sqrtStep_zero] using hbq
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have := pow_three_le_sqrtStep_succ (hPowLe j (by omega))
      exact le_trans (Nat.le_self_pow (by norm_num) b) this
  have hLogPow3 : Real.log ((b ^ 6 : ℕ) : ℝ) = 6 * Real.log b := by push_cast; rw [Real.log_pow]; norm_num
  have hSizeParams9 : w.SizeParams ω S 1 (fun _ : Unit => b ^ 6) :=
    hs.isSizeParams_const (Nat.le_self_pow (by norm_num) b) (by rw [hLogPow3]; exact card_mul_le_of_le_fourth_root hs hSixLogB)
  have hSizeW : w.SizeParams ω S 1 (fun _ : Unit => sqrtStep b q i) :=
    hs.isSizeParams_const hBLeTerm (card_mul_le_of_le_fourth_root hs hLogTermLeQuarterPow)
  have hTermMulSPowLeBSixth : (sqrtStep b q i : ℝ) * S ^ 20 ≤ ((b ^ 6 : ℕ) : ℝ) := by
    have h4 : (sqrtStep b q i : ℝ) ≤ ((b ^ 4 : ℕ) : ℝ) := by exact_mod_cast hIndexCond.le
    have := hs.pow_four_mul_le_pow_six
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  have hIterate := he₀.iterate K R
  have hm := profileMass_le_two_mul hs.l_pos2 hIterate
  have hm0 := profileMass_nonneg hs.l_pos2.le ((reduceProfile K)^[R] e₀)
  have hLogTermLe2 : profileMass l ((reduceProfile K)^[R] e₀) * (6 * Real.log b) ≤ 2 * l * S ^ (1 / 4 : ℝ) := by
    nlinarith [mul_le_mul hm hSixLogB (by positivity) (by linarith [hs.l_pos2])]
  have hXR : X₀ + 2 * R * hs.U + hs.U + i * hs.U ≤ X₀ + (2 * N + 1) * hs.U := by nlinarith
  have h12 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) ≤ (12 * N + 2) / S := by
    have e1 : (R : ℝ) * (12 / S) + 2 / S + i * (10 / S) = (12 * R + 2 + 10 * i) / S := by ring
    rw [e1, div_le_div_iff_of_pos_right hS0]; nlinarith
  have hRTwelveDivSNonneg : (0 : ℝ) ≤ (R : ℝ) * (12 / S) := by positivity
  have hITenDivSNonneg : (0 : ℝ) ≤ (i : ℝ) * (10 / S) := by positivity
  have hTwoDivSNonneg : (0 : ℝ) ≤ 2 / S := by positivity
  have hShiftLift2 := hs.shrink_controlled_approx hIterate hSizeParams9 hSizeW hTermMulSPowLeBSixth (by rw [hLogPow3]; nlinarith [hs.l_mul_S_le_G])
    (by linarith) hNodeEntropy
  have hLogTermNonneg : 0 ≤ Real.log (sqrtStep b q i) := Real.log_nonneg hOneLeTerm
  have hLogTermLeLogBSixth : Real.log (sqrtStep b q i) ≤ Real.log ((b ^ 6 : ℕ) : ℝ) := by
    have hBFourthLeBSixth : ((b ^ 4 : ℕ) : ℝ) ≤ ((b ^ 6 : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (by norm_num)
    exact Real.log_le_log (by linarith) (le_trans (by exact_mod_cast hIndexCond.le) hBFourthLeBSixth)
  have hLogDiffEstimate := hs.linear_bound_le_U hIterate (x := Real.log ((b ^ 6 : ℕ) : ℝ) - Real.log (sqrtStep b q i))
    (by linarith) (by rw [hLogPow3] at hLogTermLeLogBSixth ⊢; linarith)
  have hFormulaMono := hShiftLift2.mono (X' := X₀ + 2 * R * hs.U + hs.U) (E' := E₀ + R * (12 / S) + 2 / S) (by linarith) le_rfl
  have hIterateEstimate := hs.covered_sqrt_descent hPowLe hq hIterate (offsetBudget := X₀ + (2 * N + 1) * hs.U) (errorBudget := E₀ + (12 * N + 2) / S) hBudget4 hErrorLe9
    (by linarith) (by linarith) hFormulaMono i le_rfl
  rw [Nat.sub_self] at hIterateEstimate
  have hShiftSpec : HasBoundedCover w ω S l ((reduceProfile K)^[i] ((reduceProfile K)^[R] e₀)) β q (X₀ + 2 * R * hs.U + hs.U + i * hs.U)
      (E₀ + R * (12 / S) + 2 / S + i * (10 / S)) := hIterateEstimate
  rw [← Function.iterate_add_apply] at hShiftSpec
  have hIAddREqN : i + R = N := by omega
  rw [hIAddREqN] at hShiftSpec
  exact hShiftSpec.mono (by linarith) (by linarith)

end ProductCompatibility

end ImportedChain

end ZeroEstimates.Field.Quantitative2
