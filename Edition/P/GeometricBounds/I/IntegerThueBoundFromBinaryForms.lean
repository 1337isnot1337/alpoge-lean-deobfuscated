/- Reading edition
Combines a shear transformation with uniform binary form value bounds and absorbs the
resulting coefficient factors into a lifted growth function.
-/

import P.GeometricBounds.R.RadicalSizeMahlerEstimates
import P.GeometricBounds.B.BinaryFormRootDistanceProduct
import P.GeometricBounds.B.BinaryFormShiftNormalization
import P.GeometricBounds.G.GaloisDifferenceHeightBound
import P.GeometricBounds.I.IntegerPointEstimateReduction
import P.GeometricBounds.C.ComplexRootDistanceBound
import P.GeometricBounds.R.RootSeparationViaNonarchPlaces
import P.GeometricBounds.M.MonicSeparationReduction
import P.GeometricBounds.R.RationalApproximationLowerBound
import P.GeometricBounds.B.BinaryFormRadicalReduction
import P.GeometricBounds.U.UniformAbcToThueBound
import P.GeometricBounds.H.HomogenizedRootTransform
import P.GeometricBounds.N.NonarchimedeanRootBounds
import P.GeometricBounds.D.DiscriminantRootFormula
import P.GeometricBounds.F.FinitePlaceFactsForNumberFields
import P.GeometricBounds.H.HeightBaseChangeInvariance
import P.GeometricBounds.D.DifferentIdealDiscriminantBound
import P.GeometricBounds.G.GoodReductionFromMonicIntegrality
import P.GeometricBounds.U.UnramifiedFromSeparatedIntegralRoots
import P.GeometricBounds.R.RootHeightBoundFromValuations
import P.GeometricBounds.T.ThueToSuperellipticHeightBound
import P.AbelianHeights.R.RootDiscriminantBoundAssembly
import P.GeometricBounds.U.UniformArithmeticBoundReductions

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open NumberField Height Module Polynomial ArithmeticCore.V.Vojta
open ArithmeticModel

theorem self_le_growth11 (G : ℕ → ℕ) (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem two_pow_le_growth4 (G : ℕ → ℕ) (hG : Good G) (b : ℕ) : 2 ^ b ≤ G b :=
  ((Nat.pow_le_pow_left (by omega) b).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans
    (hG.2 b)

theorem square_le_growth2 (G : ℕ → ℕ) (hG : Good G) (b : ℕ) : b * b ≤ G b := by
  have h1 : b * b ≤ (b + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  exact (h1.trans (Nat.pow_le_pow_right (by omega) (by omega))).trans (hG.2 b)

theorem degree_products_le_growth (G : ℕ → ℕ) (hG : Good G) (g d : ℕ) (hdLe6 : d ≤ g) (hd : 3 ≤ d) :
    2 * d * (g + 1) ≤ G g ∧ (d + 2) ^ 3 * (6 * d) ≤ G g := by
  have h5 : (g + 2) ^ 5 ≤ G g :=
    (Nat.pow_le_pow_right (by omega) (by omega : 5 ≤ g + 2)).trans (hG.2 g)
  constructor
  · calc 2 * d * (g + 1) ≤ (g + 2) * (g + 2) * (g + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
      _ = (g + 2) ^ 3 := by ring
      _ ≤ (g + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h5
  · calc (d + 2) ^ 3 * (6 * d) ≤ (g + 2) ^ 3 * ((g + 2) * (g + 2)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 3) (by nlinarith)
      _ = (g + 2) ^ 5 := by ring
      _ ≤ G g := h5

theorem growth_mul_copy_sum_pow_le_lift (G G' : ℕ → ℕ) (hl : Lift G G') (g d : ℕ) (hdLe6 : d ≤ g)
    (hd : 3 ≤ d) : (G (G g) : ℝ) * ResidueVector d ^ (6 * d) ≤ G' g := by
  obtain ⟨hG, hDegBound⟩ := hl
  have hE := (degree_products_le_growth G hG g d hdLe6 hd).2
  have hPowEq : ResidueVector d ^ (6 * d) = ((2 ^ ((d + 2) ^ 3 * (6 * d)) : ℕ) : ℝ) := by
    unfold ResidueVector; push_cast; rw [← pow_mul]
  rw [hPowEq]
  have hA : 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G g) :=
    (Nat.pow_le_pow_right (by norm_num) hE).trans (two_pow_le_growth4 G hG _)
  have h3 : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G (G (G g)) :=
    (Nat.mul_le_mul_left _ hA).trans (square_le_growth2 G hG _)
  have hmono : Monotone (fun n => G^[n] g) := monotone_nat_of_le_succ fun n => by
    rw [Function.iterate_succ_apply']
    exact self_le_growth11 G hG _
  have hIterMono : G^[3] g ≤ G^[99] g := hmono (by norm_num)
  have hfin : G (G g) * 2 ^ ((d + 2) ^ 3 * (6 * d)) ≤ G' g := h3.trans (hIterMono.trans (hDegBound g))
  exact_mod_cast hfin

theorem thue_int_bound_mono {d : ℕ} {ε B B' : ℝ} (h : BinaryFormRadicalBoundWith d ε B) (hB : B ≤ B') :
    BinaryFormRadicalBoundWith d ε B' := by
  intro G L hG hsq hL x y H hxy hV0 hH
  have h1 := h G L hG hsq hL x y H hxy hV0 hH
  have hLNonneg33 : 0 ≤ L := (abs_nonneg _).trans (hL 0)
  have hHNonneg : 0 ≤ H := by rw [hH]; exact (abs_nonneg _).trans (le_max_left _ _)
  have hr : 0 ≤ radical3 (MvPolynomial.eval ![x, y] G) := by
    linarith [one_le_radical (MvPolynomial.eval ![x, y] G)]
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (mul_nonneg hHNonneg hLNonneg33) _
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_right _ hp
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hLNonneg33 _)
  exact mul_le_mul_of_nonneg_right hB hr

set_option maxHeartbeats 800000 in
theorem thue_int_bound_of_binary_form_bound (hsize : IntegerPolynomialSizeBounds2) (hShearEq : BinaryFormShearReduction) {d : ℕ} (hd : 3 ≤ d)
    {ε e constFactor2 : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hde : 2 * d * e ≤ ε) (hBAux16 : 0 ≤ constFactor2)
    (hEstimate44 : UniformBinaryFormValueBound d e constFactor2) : BinaryFormRadicalBoundWith d ε (constFactor2 * ResidueVector d ^ (6 * d)) := by
  intro G L hG hsq hL x y H hxy hV0 hH
  set V := MvPolynomial.eval ![x, y] G with hVDef
  obtain ⟨f, t, ht, hfNonneg, hfd, hD0, hShearLe, hfG⟩ := hShearEq d G L hG hsq hL
  have hcop : IsCoprime x (y - t * x) := by
    have := hxy.add_mul_left_right (-(t : ℤ))
    convert this using 1
    ring
  have hVEqEval : V = MvPolynomial.eval ![x, y - t * x] (f.homogenize d) := (hfG x y).symm
  have hT := hEstimate44 f hfd hD0 x (y - t * x) V hcop hVEqEval hV0
  obtain ⟨hSizeNonneg, -, -, hVSpec⟩ := hsize d f hfNonneg hfd
  have hS1 : 1 ≤ size f := one_le_size2 f hfNonneg
  set c := ResidueVector d with hc
  clear_value c
  set S := size f
  set D := f.discr
  set H1 : ℝ := max |(x : ℝ)| |((y - t * x : ℤ) : ℝ)| with hOneLeH
  have ht' : (t : ℝ) ≤ d := by exact_mod_cast ht
  have hYShiftCast : ((y - t * x : ℤ) : ℝ) = (y : ℝ) - t * x := by push_cast; ring
  have hxLeHOne : |(x : ℝ)| ≤ H1 := le_max_left _ _
  have hyShiftLeHOne : |((y - t * x : ℤ) : ℝ)| ≤ H1 := le_max_right _ _
  have hxH : |(x : ℝ)| ≤ H := hH ▸ le_max_left _ _
  have hyLeH : |(y : ℝ)| ≤ H := hH ▸ le_max_right _ _
  have hHOneNonneg : 0 ≤ H1 := (abs_nonneg _).trans hxLeHOne
  have hHLeHOne : H ≤ ((d : ℝ) + 1) * H1 := by
    rw [hH]
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · have : (y : ℝ) = ((y - t * x : ℤ) : ℝ) + t * x := by rw [hYShiftCast]; ring
      rw [this]
      calc |((y - t * x : ℤ) : ℝ) + t * x|
          ≤ |((y - t * x : ℤ) : ℝ)| + |(t : ℝ) * x| := abs_add_le _ _
        _ = |((y - t * x : ℤ) : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H1 + d * H1 := by gcongr
        _ = ((d : ℝ) + 1) * H1 := by ring
  have hHOneLeH : H1 ≤ ((d : ℝ) + 1) * H := by
    have hHNonneg : 0 ≤ H := (abs_nonneg _).trans hxH
    apply max_le
    · nlinarith [abs_nonneg (x : ℝ)]
    · rw [hYShiftCast]
      calc |(y : ℝ) - t * x| ≤ |(y : ℝ)| + |(t : ℝ) * x| := abs_sub _ _
        _ = |(y : ℝ)| + t * |(x : ℝ)| := by
          rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ t from Nat.cast_nonneg t)]
        _ ≤ H + d * H := by gcongr
        _ = ((d : ℝ) + 1) * H := by ring
  have hOneLeH2 : 1 ≤ H := by
    by_cases hx : x = 0
    · subst hx
      have hu : IsUnit y := isCoprime_zero_left.mp hxy
      rcases Int.isUnit_iff.mp hu with h | h <;> subst h <;> simp at hyLeH <;> linarith
    · have : (1 : ℝ) ≤ |(x : ℝ)| := by
        have := Int.one_le_abs hx
        exact_mod_cast this
      linarith
  have hGNeZero : G ≠ 0 := by
    rintro rfl
    exact hV0 (by simp [hVDef])
  have hOneLeL : 1 ≤ L := by
    obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hGNeZero
    have : (1 : ℝ) ≤ |(G.coeff s : ℝ)| := by
      have := Int.one_le_abs hs
      exact_mod_cast this
    exact this.trans (hL s)
  have hSLe : S ≤ c * L := hShearLe
  have hS0 : 0 ≤ S := by linarith
  have hc1 : 1 ≤ c := by rw [hc]; unfold ResidueVector; exact one_le_pow₀ (by norm_num)
  have hc0 : 0 ≤ c := by linarith
  have hMinBound : min (radical3 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by
    have hsq : √|(D : ℝ)| ≤ √c * S ^ (d - 1) := by
      calc √|(D : ℝ)| ≤ √(c * S ^ (2 * d - 2)) := Real.sqrt_le_sqrt hSizeNonneg
        _ = √c * S ^ (d - 1) := by
          rw [Real.sqrt_mul hc0]
          congr 1
          have : S ^ (2 * d - 2) = (S ^ (d - 1)) ^ 2 := by
            rw [← pow_mul]; congr 1; omega
          rw [this, Real.sqrt_sq (pow_nonneg hS0 _)]
    calc min (radical3 D) √|(D : ℝ)| * S ^ (d - 2) ≤ √c * S ^ (d - 1) * S ^ (d - 2) := by
          gcongr
          exact (min_le_right _ _).trans hsq
      _ = √c * S ^ (2 * d - 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ √c * (c * L) ^ (2 * d - 3) := by gcongr
      _ = √c * c ^ (2 * d - 3) * L ^ (2 * d - 3) := by rw [mul_pow]; ring
  set K : ℝ := c ^ 2 * c ^ (2 * d - 1) * ((d : ℝ) + 1) ^ d with hK
  have hK0 : 0 ≤ K := by positivity
  have hR : radical3 (V * D) ^ e ≤ K ^ e * (H * L) ^ ε := by
    have hRadProdLe : radical3 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := by
      have h1 := radical_mul_le V D
      have h2 := radical_le_abs V hV0
      have h3 := radical_le_abs D hD0
      have h4 := one_le_radical D
      calc radical3 (V * D) ≤ radical3 V * radical3 D := h1
        _ ≤ |(V : ℝ)| * |(D : ℝ)| := mul_le_mul h2 h3 (by linarith) (abs_nonneg _)
    have hAbsVLe : |(V : ℝ)| ≤ c * S * H1 ^ d := by
      have := hVSpec x (y - t * x)
      rw [← hVEqEval] at this
      simpa [hOneLeH] using this
    have hbound : radical3 (V * D) ≤ K * (H * L) ^ (2 * d) := by
      have hLNonneg33 : 0 ≤ L := by linarith
      calc radical3 (V * D) ≤ |(V : ℝ)| * |(D : ℝ)| := hRadProdLe
        _ ≤ (c * S * H1 ^ d) * (c * S ^ (2 * d - 2)) := by
          apply mul_le_mul hAbsVLe hSizeNonneg (abs_nonneg _); positivity
        _ = c ^ 2 * S ^ (2 * d - 1) * H1 ^ d := by
          have : S ^ (2 * d - 1) = S * S ^ (2 * d - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]; ring
        _ ≤ c ^ 2 * (c * L) ^ (2 * d - 1) * (((d : ℝ) + 1) * H) ^ d := by gcongr
        _ = K * (L ^ (2 * d - 1) * H ^ d) := by rw [hK, mul_pow, mul_pow]; ring
        _ ≤ K * (L ^ (2 * d) * H ^ (2 * d)) := by
          gcongr
          · omega
          · omega
        _ = K * (H * L) ^ (2 * d) := by rw [mul_pow]; ring
    have hr0 : 0 ≤ radical3 (V * D) := by linarith [one_le_radical (V * D)]
    have hHL : 1 ≤ H * L := by nlinarith
    have hHLNonneg : 0 ≤ H * L := by linarith
    calc radical3 (V * D) ^ e ≤ (K * (H * L) ^ (2 * d)) ^ e := Real.rpow_le_rpow hr0 hbound he0
      _ = K ^ e * (H * L) ^ ((2 * d : ℕ) * e) := by
        rw [Real.mul_rpow hK0 (pow_nonneg hHLNonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hHLNonneg]
      _ ≤ K ^ e * (H * L) ^ ε := by
        gcongr
        push_cast
        linarith
  have hRadNonneg : 0 ≤ radical3 V := by linarith [one_le_radical V]
  have hm0 : 0 ≤ min (radical3 D) √|(D : ℝ)| * S ^ (d - 2) := by
    have : 0 ≤ min (radical3 D) √|(D : ℝ)| :=
      le_min (by linarith [one_le_radical D]) (Real.sqrt_nonneg _)
    positivity
  have hRpowNonneg : 0 ≤ radical3 (V * D) ^ e :=
    Real.rpow_nonneg (by linarith [one_le_radical (V * D)]) _
  have hT' : H1 ^ (d - 2) ≤ constFactor2 * radical3 V * (min (radical3 D) √|(D : ℝ)| * S ^ (d - 2)) *
      radical3 (V * D) ^ e := by
    calc H1 ^ (d - 2) ≤ constFactor2 * radical3 V * min (radical3 D) √|(D : ℝ)| * S ^ (d - 2) * radical3 (V * D) ^ e := hT
      _ = constFactor2 * radical3 V * (min (radical3 D) √|(D : ℝ)| * S ^ (d - 2)) * radical3 (V * D) ^ e := by ring
  have hHNonneg : 0 ≤ H := by linarith
  have hdc : (d : ℝ) + 1 ≤ c := by
    have h1 : d + 1 < 2 ^ (d + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (d + 1) ≤ 2 ^ ((d + 2) ^ 3) :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _))
    have h3 : d + 1 ≤ 2 ^ ((d + 2) ^ 3) := by omega
    rw [hc]; unfold ResidueVector; exact_mod_cast h3
  have hK1 : 1 ≤ K := by
    rw [hK]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) (one_le_pow₀ hc1))
      (one_le_pow₀ (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]))
  have hPowLe : K ^ e ≤ K := by
    calc K ^ e ≤ K ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hK1 he1
      _ = K := Real.rpow_one K
  have hKc : K ≤ c ^ 2 * c ^ (2 * d - 1) * c ^ d := by rw [hK]; gcongr
  have hSqrtLe : √c ≤ c := by
    calc √c ≤ √(c ^ 2) := Real.sqrt_le_sqrt (by rw [sq]; exact le_mul_of_one_le_left hc0 hc1)
      _ = c := Real.sqrt_sq hc0
  have hconst : ((d : ℝ) + 1) ^ (d - 2) * constFactor2 * (√c * c ^ (2 * d - 3)) * K ^ e ≤
      constFactor2 * c ^ (6 * d) := by
    calc ((d : ℝ) + 1) ^ (d - 2) * constFactor2 * (√c * c ^ (2 * d - 3)) * K ^ e
        ≤ c ^ (d - 2) * constFactor2 * (c * c ^ (2 * d - 3)) * (c ^ 2 * c ^ (2 * d - 1) * c ^ d) := by
          gcongr
          exact hPowLe.trans hKc
      _ = constFactor2 * c ^ (6 * d - 3) := by
          rw [show 6 * d - 3 = (d - 2) + 1 + (2 * d - 3) + 2 + (2 * d - 1) + d by omega]
          simp only [pow_add, pow_one]
          ring
      _ ≤ constFactor2 * c ^ (6 * d) := by
          gcongr
          omega
  have hp : 0 ≤ (H * L) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have hKPowNonneg : 0 ≤ K ^ e := Real.rpow_nonneg hK0 _
  calc H ^ (d - 2) ≤ (((d : ℝ) + 1) * H1) ^ (d - 2) := pow_le_pow_left₀ hHNonneg hHLeHOne _
    _ = ((d : ℝ) + 1) ^ (d - 2) * H1 ^ (d - 2) := mul_pow _ _ _
    _ ≤ ((d : ℝ) + 1) ^ (d - 2) * (constFactor2 * radical3 V * (√c * c ^ (2 * d - 3) * L ^ (2 * d - 3)) *
        (K ^ e * (H * L) ^ ε)) := by
      gcongr ((d : ℝ) + 1) ^ (d - 2) * ?_
      exact hT'.trans (by gcongr)
    _ = (((d : ℝ) + 1) ^ (d - 2) * constFactor2 * (√c * c ^ (2 * d - 3)) * K ^ e) * radical3 V *
        L ^ (2 * d - 3) * (H * L) ^ ε := by ring
    _ ≤ constFactor2 * c ^ (6 * d) * radical3 V * L ^ (2 * d - 3) * (H * L) ^ ε := by
      apply mul_le_mul_of_nonneg_right _ hp
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by linarith) _)
      exact mul_le_mul_of_nonneg_right hconst hRadNonneg

theorem transfer_binary_form_to_thue_bound : BinaryFormValuesToThueBound := by
  intro hsize hShearEq G G' hlift hP g d hdLe6 hd
  have hB := growth_mul_copy_sum_pow_le_lift G G' hlift g d hdLe6 hd
  have hGrowth : 2 * d * (g + 1) ≤ G g := (degree_products_le_growth G hlift.1 g d hdLe6 hd).1
  have hdLe : d ≤ G g := by nlinarith
  have hT := hP (G g) d hdLe hd
  have he1 : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg (G g) : (0 : ℝ) ≤ G g)]
  have hde : 2 * (d : ℝ) * (1 / ((G g : ℕ) + 1 : ℝ)) ≤ 1 / ((g : ℝ) + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : (2 * d * (g + 1) : ℝ) ≤ G g := by exact_mod_cast hGrowth
    nlinarith
  exact thue_int_bound_mono
    (thue_int_bound_of_binary_form_bound hsize hShearEq hd (by positivity) he1 hde (by positivity) hT) hB

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
