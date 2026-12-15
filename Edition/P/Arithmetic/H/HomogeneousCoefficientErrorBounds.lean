/- Reading edition
Uses reduction identities and divisibility of coefficient differences to bound both error
terms by the size of the fifth power of a fourth root of two.
-/

import P.Arithmetic.F.FourthPowerDefectEstimates
import P.Arithmetic.M.MixedPowerSplitsAndCoefficientRigidity
import P.Arithmetic.C.CharacteristicTwoCoefficientExtraction

noncomputable section
namespace ArithmeticCore.GaussNorm
open ArithmeticCore.ValuationComplexes

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [HasAttainedConstantBound K t]
local notation "T" => encoding_of_combined_input K t

structure CoefficientReductionData (C : CurveData K t) (al p q k l r s j : nuUnitBall K t) : Prop where
  hAgreement2 : IsConstant al
  cp : IsConstant p
  countable_algebraicClosure_rat : IsConstant q
  replaceActivityBit : IsConstant k
  cl : IsConstant l
  powAct : IsConstant j
  h2 : al ^ 4 = 2
  one : ∀ (R : ReductionSystem K t) v, R.ρ v p = 1 ∧ R.ρ v q = 1 ∧ R.ρ v k = 1 ∧ R.ρ v l = 1 ∧ R.ρ v j = 1 ∧ R.ρ v C.x = R.T v ∧
    R.ρ v C.z = 1 ∧ R.ρ v al = 0
  inducedMap : HasLevel 2 r
  equalityExponent : HasLevel 2 s
  ha : C.x ^ 2 + k * T ^ 2 - al * p * C.z = al ^ 2 * r
  hc : C.z ^ 2 + l - al * q * (C.x * T) = al ^ 2 * s
  n1 : ∃ y y', HasLevel 3 y ∧ HasLevel 3 y' ∧ o153732 (j * C.x * C.z ^ 9 - (T ^ 7 * y + y')) ≤ o153732 (al ^ 13)
  nu_two2 : ∃ y y', HasLevel 3 y ∧ HasLevel 3 y' ∧ o153732 (j * C.x ^ 9 * C.z - (T ^ 7 * y + y')) ≤ o153732 (al ^ 13)
  hw : ∀ (L : List (ℕ × nuUnitBall K t)) (π S y₀ y₁ : nuUnitBall K t), (L.Forall fun q => HasLevel q.1 q.2) → IsConstant π → o153732 (2 : nuUnitBall K t) ≤ o153732 π →
    HasLevel 3 y₀ → HasLevel 3 y₁ → T ^ 4 * (C.x ^ 5 * C.z) - C.x * C.z ^ 5 = π * S + (T ^ 7 * y₀ + y₁) → ∃ R : ReductionSystem K t, R.SupportsList L ∧
      ∃ y y', R.Good 3 y ∧ R.Good 3 y' ∧ ∀ v, R.ρ v (j * S) = R.T v ^ 7 * y v + y' v
  mem_roots_map_of_eval_eq_zero : ∃ S, o153732 (S ^ 2 - T) < 1
  one_le_I_one : ∀ π g d d', IsConstant π → π ≠ 0 → r = π * g → IsConstant d → IsConstant d' → o153732 (g - (d * T ^ 2 + d' * C.z)) < 1 → o153732 g < 1
  three_le_two_pow_I_one : ∀ π g d d', IsConstant π → π ≠ 0 → s = π * g → IsConstant d → IsConstant d' → o153732 (g - (d * 1 + d' * (C.x * T))) < 1 → o153732 g < 1

namespace CoefficientReductionData
variable {C : CurveData K t} {al p q k l r s j : nuUnitBall K t} (N : CoefficientReductionData C al p q k l r s j)
include N
theorem alpha_ne_zero : al ≠ 0 := by rintro rfl; exact C.two_ne_zero2 (by simpa using N.h2.symm)
theorem nu_alpha_lt_one : o153732 al < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  exact (R.ker _).2 fun v => (N.one R v).2.2.2.2.2.2.2
theorem paired_cubic_reduction_identities {y m f g : nuUnitBall K t} (constantFamily2 : IsConstant y) (hy : o153732 (al ^ 7) < o153732 y) (hM : p ^ 2 * q ^ 2 - k * l = y * m)
    (hr : al ^ 2 * r = y * f) (hs : al ^ 2 * s = y * g) :
    (∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s ^ 3 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u') ∧
    ∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.T v * (R.ρ v m * R.T v ^ 4 +
      R.ρ v f * (R.T v ^ 2 + R.ρ v r ^ 3 + R.T v ^ 4 * R.ρ v r) + R.ρ v g * (R.T v ^ 4 + R.ρ v s)) =
        R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have := N.hAgreement2; have := N.cp; have := N.countable_algebraicClosure_rat; have := N.replaceActivityBit; have := N.cl; have := N.powAct; have := C.chainAction; have := C.mappedLift
  have lt : o153732 (al ^ 13) < o153732 (al ^ 6 * y) :=
    (congrArg o153732 (by ring)).trans_lt ((N.hAgreement2.pow 6).up (pow_ne_zero 6 N.alpha_ne_zero) hy)
  have key : ∀ {X S V y₀ y₁ : nuUnitBall K t}, X = al ^ 6 * y * S + al ^ 13 * V + (T ^ 7 * y₀ + y₁) → HasLevel 3 y₀ → HasLevel 3 y₁ →
      (∃ z z', HasLevel 3 z ∧ HasLevel 3 z' ∧ o153732 (j * X - (T ^ 7 * z + z')) ≤ o153732 (al ^ 13)) →
      ∃ u u', HasLevel 3 u ∧ HasLevel 3 u' ∧ ∀ (R : ReductionSystem K t) v, R.ρ v (j * S) = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
    rintro X S V y₀ y₁ rfl hStepAux5 g1 ⟨z, z', mappedLift, hzPrime4, h⟩
    exact C.exists_cubic_residue_decomposition (π := al ^ 6 * y) (y := z - j * y₀) (y' := z' - j * y₁) (by cn) (by gg) (by gg)
      (((congrArg o153732 (by ring)).trans_le (size_sub_le2 h (size_mul_le_left _ (j * V)))).trans_lt lt)
  obtain ⟨W, V, e⟩ := expand_a_mul_c_pow_nine N.h2 N.ha N.hc hM hr hs
  obtain ⟨W', V', e'⟩ := expand_a_pow_nine_mul_c N.h2 N.ha N.hc hM hr hs
  obtain ⟨u, u', hEq10, huPrime3, h⟩ := key e (by gg) (by gg) (by simpa only [mul_assoc] using N.n1)
  obtain ⟨w, w', exists_cubic_residue_decomposition, hwPrime2, h'⟩ := key e' (by gg) (by gg) (by simpa only [mul_assoc] using N.nu_two2)
  refine ⟨⟨u, u', hEq10, huPrime3, fun R v => ?_⟩, w, w', exists_cubic_residue_decomposition, hwPrime2, fun R v => ?_⟩
  · obtain ⟨b1, b2, -, first_construction_cost_le_size, first_size_le_two_pow_T, hFirstBound, hSecondBound, hBBound3⟩ := N.one R v
    have := h R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [b1, b2, first_construction_cost_le_size, first_size_le_two_pow_T, hFirstBound, hSecondBound, hBBound3] at this
    c2 (R.G v).two, this
  · obtain ⟨b1, b2, first_index_card_le_two_pow_T, -, first_size_le_two_pow_T, hFirstBound, hSecondBound, hBBound3⟩ := N.one R v
    have := h' R v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    rw [b1, b2, first_index_card_le_two_pow_T, first_size_le_two_pow_T, hFirstBound, hSecondBound, hBBound3] at this
    c2 (R.G v).two, this
theorem exists_reduction_with_cubic_decomposition (L : List (ℕ × nuUnitBall K t)) {y m f : nuUnitBall K t} (hL : L.Forall fun q => HasLevel q.1 q.2) (constantFamily2 : IsConstant y)
    (hM : k * q ^ 2 - l * p ^ 2 = y * m) (hr : al ^ 2 = y * f) : ∃ R : ReductionSystem K t, R.SupportsList L ∧
      ∃ z z', R.Good 3 z ∧ R.Good 3 z' ∧ ∀ v, R.T v * (R.ρ v m * R.T v ^ 4 + R.ρ v f * (R.T v ^ 4 * R.ρ v s +
        R.T v ^ 2 * R.ρ v r + R.T v ^ 4 * R.ρ v r ^ 2 + R.ρ v s ^ 2)) = R.T v ^ 7 * z v + z' v := by
  have := N.hAgreement2; have := N.cp; have := N.countable_algebraicClosure_rat; have := N.replaceActivityBit; have := N.cl; have := C.chainAction; have := C.mappedLift
  obtain ⟨W, e⟩ := expand_mixed_fifth_power_difference N.h2 N.ha N.hc hM hr
  obtain ⟨R, hR, z, z', mappedLift, hzPrime4, h⟩ := N.hw L _ _ _ _ hL (by cn)
    ((congrArg o153732 (by linear_combination al ^ 2 * hr - N.h2)).trans_le (size_mul_le_left (al ^ 2 * y) f)) (by gg) (by gg) e
  refine ⟨R, hR, z, z', mappedLift, hzPrime4, fun v => ?_⟩
  obtain ⟨b1, b2, -, -, first_size_le_two_pow_T, hFirstBound, hSecondBound, hBBound3⟩ := N.one R v
  have := h v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  rw [b1, b2, first_size_le_two_pow_T, hFirstBound, hSecondBound, hBBound3] at this
  c2 (R.G v).two, this
theorem nu_f_and_g_lt_one_of_residue_forms {R : ReductionSystem K t} (o : R.Good 1 fun _ => 1) (hSmul3 : R.Good 1 R.T) {π f g a b d : nuUnitBall K t} {i : ∀ v, R.κ v}
    (hProduct13 : IsConstant π) (h0 : π ≠ 0) (hr : r = π * f) (hs : s = π * g) (hAgreement2 : IsConstant a) (finalCost : IsConstant b) (cd : IsConstant d)
    (hi : ∀ v, i v ∈ (R.G v).C) (hf : R.Good 2 fun v => R.ρ v f) (hg : R.Good 2 fun v => R.ρ v g)
    (e1 : ∀ v, R.ρ v f = i v * R.T v ^ 2 + R.ρ v b) (e2 : ∀ v, R.ρ v g = R.ρ v a * R.T v ^ 2 + (i v + R.ρ v d)) :
    o153732 f < 1 ∧ o153732 g < 1 := by
  have hGrowthT2 : R.Good 1 fun v => R.T v := hSmul3
  obtain ⟨c, cc, hc⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 2) (k := 2) o hSmul3 hi 0 0
    (ReductionSystem.Good.congr (y := fun v => R.ρ v g + R.ρ v a * R.T v ^ 2 + R.ρ v d) (by prove_complexity_bound o) fun v => by c2 (R.G v).two, e2 v)
    (ReductionSystem.Good.congr (y := fun v => R.ρ v f + R.ρ v b) (by prove_complexity_bound o) fun v => by c2 (R.G v).two, e1 v)
  refine ⟨N.one_le_I_one π f c b hProduct13 h0 hr cc finalCost ((R.ker _).2 fun v => ?_),
    N.three_le_two_pow_I_one π g (c + d) a hProduct13 h0 hs (cc.add cd) hAgreement2 ((R.ker _).2 fun v => ?_)⟩
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.2.1, ← hc v]; linear_combination e1 v
  · simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat]
    rw [(N.one R v).2.2.2.2.2.1, ← hc v]; linear_combination e2 v
theorem size_alpha_seven_lt_size_alpha_two : o153732 (al ^ 7) < o153732 (al ^ 2) := (congrArg o153732 (by ring)).trans_lt
  ((N.hAgreement2.pow 2).val_mul_lt_of_lt_one (pow_ne_zero 2 N.alpha_ne_zero) ((size_mul_le_left al (al ^ 4)).trans_lt N.nu_alpha_lt_one))
theorem exists_constant_factor_alpha_sq : ∃ m, IsConstant m ∧ p ^ 2 * q ^ 2 - k * l = al ^ 2 * m := by
  have := N.cp; have := N.countable_algebraicClosure_rat; have := N.replaceActivityBit; have := N.cl
  have hProdEq4 : IsConstant (p ^ 2 * q ^ 2 - k * l) := by cn
  obtain ⟨m, hm, cm, -⟩ := (N.hAgreement2.pow 2).exists_factor_of_le (g := p ^ 2 * q ^ 2 - k * l) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := hProdEq4.exists_factor_of_le h.le
    have hMulEstimate := hProdEq4.hSteps ((congrArg o153732 hθ.symm).trans_lt h)
    obtain ⟨⟨u, u', hEq10, huPrime3, e⟩, -⟩ := N.paired_cubic_reduction_identities (f := θ * r) (g := θ * s) hProdEq4 (N.size_alpha_seven_lt_size_alpha_two.trans h) (mul_one _).symm
      (by linear_combination r * hθ) (by linear_combination s * hθ)
    obtain ⟨R, -, -, hu, hu'⟩ := C.red [(3, u), (3, u')] ⟨hEq10, huPrime3⟩
    have := e R R.root
    rw [map_mul, map_mul, R.z hMulEstimate, map_one] at this
    exact CharTwoValuedField.pow_five_not_seventh_split (R.reduced_theta_diff_mem_constants R.root) (hu.1 _) (hu'.1 _) (by linear_combination this))
  exact ⟨m, cm hProdEq4, hm⟩
theorem nu_r_and_s_lt_one [IsAlgClosed K] : o153732 r < 1 ∧ o153732 s < 1 := by
  have := N.cp; have := N.countable_algebraicClosure_rat; have := N.replaceActivityBit; have := N.cl
  have hCompatR2 : IsConstant (k * q ^ 2 - l * p ^ 2) := by cn
  obtain ⟨m, cm, hm⟩ := N.exists_constant_factor_alpha_sq
  obtain ⟨d, hd, cd, -⟩ := (N.hAgreement2.pow 2).exists_factor_of_le (g := k * q ^ 2 - l * p ^ 2) (le_of_not_gt fun h => by
    obtain ⟨θ, hθ, -⟩ := hCompatR2.exists_factor_of_le h.le
    obtain ⟨R, -, z, z', hz, hz', e⟩ := N.exists_reduction_with_cubic_decomposition [] trivial hCompatR2 (mul_one _).symm hθ
    have := e R.root
    rw [R.z (hCompatR2.hSteps ((congrArg o153732 hθ.symm).trans_lt h)), map_one] at this
    exact CharTwoValuedField.pow_five_not_seventh_split (R.reduced_theta_diff_mem_constants R.root) (hz.1 _) (hz'.1 _) (by linear_combination this))
  replace cd := cd hCompatR2
  obtain ⟨n, hContinuous2, hn⟩ := (cm.sub2 cd).root4 four_pos
  obtain rfl : m = n ^ 4 + d := by linear_combination -hn
  obtain ⟨⟨u, u', hEq10, huPrime3, e1⟩, w, w', exists_cubic_residue_decomposition, hwPrime2, e2⟩ := N.paired_cubic_reduction_identities (N.hAgreement2.pow 2) N.size_alpha_seven_lt_size_alpha_two hm rfl rfl
  obtain ⟨R, ⟨o, hSmul3, hr, hs, hu, hu', hw, hw'⟩, z, z', hz, hz', e3⟩ := N.exists_reduction_with_cubic_decomposition
    [(2, r), (2, s), (3, u), (3, u'), (3, w), (3, w')] ⟨N.inducedMap, N.equalityExponent, hEq10, huPrime3, exists_cubic_residue_decomposition, hwPrime2⟩ (N.hAgreement2.pow 2) hd (mul_one _).symm
  obtain ⟨S, hS⟩ := N.mem_roots_map_of_eval_eq_zero
  replace hr : R.Good 2 fun v => R.ρ v r := hr
  replace hs : R.Good 2 fun v => R.ρ v s := hs
  replace hu' : R.Good 3 fun v => R.ρ v u' := hu'
  replace hw : R.Good 3 fun v => R.ρ v w := hw
  have hGrowthT2 : R.Good 1 fun v => R.T v := hSmul3
  choose i hi a ha b hb f1 f2 hCombined3 hConstraint hSpec12 hWeight4 using fun v => CharTwoValuedField.quadratic_pair_and_sq_split_relations (S := R.ρ v S) (f := R.ρ v r) (g := R.ρ v s)
    (u := R.ρ v u) (u' := R.ρ v u') (v := R.ρ v w) (v' := R.ρ v w') (R.reduced_theta_diff_mem_constants v)
    (by have := R.z hS v; rwa [map_sub, map_pow, sub_eq_zero] at this) (hr.1 v) (hs.1 v) (ReductionSystem.constant_mem hContinuous2 v) (ReductionSystem.constant_mem cd v)
    (hu.1 v) (hu'.1 v) (hw.1 v) (hw'.1 v) (hz.1 v) (hz'.1 v)
    (by have := e1 R v; rwa [map_add, map_pow] at this) (by have := e2 R v; rwa [map_add, map_pow] at this)
    (by have := e3 v; rwa [map_one, one_mul] at this)
  obtain ⟨a', hAgreement2, hFactorEq2⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 6) (k := 9) o hSmul3 ha 1 2 (ReductionSystem.Good.congr (by prove_complexity_bound o) hCombined3)
    (ReductionSystem.Good.congr (by prove_complexity_bound o) hConstraint)
  obtain ⟨b', finalCost, hIdentity5⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 9) (k := 6) o hSmul3 hb 2 1 (ReductionSystem.Good.congr (by prove_complexity_bound o) hSpec12)
    (ReductionSystem.Good.congr (by prove_complexity_bound o) hWeight4)
  exact N.nu_f_and_g_lt_one_of_residue_forms o hSmul3 (d := d + a' ^ 2 + b' ^ 2) IsConstant.one2 one_ne_zero (one_mul _).symm (one_mul _).symm hAgreement2 finalCost (by cn) hi hr hs
    (fun v => by rw [← hIdentity5 v]; exact f1 v) fun v => by
      rw [map_add, map_add, map_pow, map_pow, ← hFactorEq2 v, ← hIdentity5 v]; linear_combination f2 v
theorem coefficient_bounds2 [IsAlgClosed K] : o153732 r ≤ o153732 (al ^ 5) ∧ o153732 s ≤ o153732 (al ^ 5) := by
  obtain ⟨m, cm, hm⟩ := N.exists_constant_factor_alpha_sq
  obtain ⟨r1, s1⟩ := N.nu_r_and_s_lt_one
  obtain ⟨one_le_y, -, e1⟩ := exists_constant_max_size r s
  obtain ⟨y, constantFamily2, e⟩ := exists_constant_max_size one_le_y m
  rw [e1] at e
  have b1 := ((le_max_left _ _).trans (le_max_left _ _)).trans e.ge
  have b2 := ((le_max_right _ _).trans (le_max_left _ _)).trans e.ge
  suffices h : o153732 y ≤ o153732 (al ^ 5) from ⟨b1.trans h, b2.trans h⟩
  refine le_of_not_gt fun h => ?_
  have hyPos := ne_zero_of_size_pos ((val_nonneg2 _).trans_lt h)
  obtain ⟨f, hf, -, restrictToGenericFiber⟩ := constantFamily2.exists_factor_of_le b1
  obtain ⟨g, hg, -, hPrimeIdentity⟩ := constantFamily2.exists_factor_of_le b2
  obtain ⟨n, hn, hContinuous2, -⟩ := constantFamily2.exists_factor_of_le ((le_max_right _ _).trans e.ge)
  replace hContinuous2 := hContinuous2 cm
  obtain ⟨⟨u, u', hEq10, huPrime3, e2⟩, -⟩ := N.paired_cubic_reduction_identities (m := n) (f := f) (g := g) ((N.hAgreement2.pow 2).mul constantFamily2)
    ((congrArg o153732 (by ring)).trans_lt ((N.hAgreement2.pow 2).up (pow_ne_zero 2 N.alpha_ne_zero) h)) (by rw [hm, hn, mul_assoc])
    (by linear_combination al ^ 2 * hf) (by linear_combination al ^ 2 * hg)
  obtain ⟨R, o, hSmul3, hr, hs, hu, hu'⟩ := C.red [(2, f), (2, g), (3, u), (3, u')] ⟨restrictToGenericFiber _ N.inducedMap, hPrimeIdentity _ N.equalityExponent, hEq10, huPrime3⟩
  replace hr : R.Good 2 fun v => R.ρ v f := hr
  replace hs : R.Good 2 fun v => R.ρ v g := hs
  replace hu : R.Good 3 fun v => R.ρ v u := hu
  replace hu' : R.Good 3 fun v => R.ρ v u' := hu'
  have hGrowthT2 : R.Good 1 fun v => R.T v := hSmul3
  have e3 : ∀ v, R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) =
      R.T v ^ 7 * R.ρ v u + R.ρ v u' := fun v => by
    have := e2 R v
    rw [R.z r1, R.z s1] at this
    linear_combination this
  choose i hi a ha b hb f1 f2 hCombined3 hConstraint using fun v => CharTwoValuedField.quadratic_pair_and_split_components (f := R.ρ v f) (g := R.ρ v g) (u := R.ρ v u)
    (u' := R.ρ v u') (R.reduced_theta_diff_mem_constants v) (hr.1 v) (hs.1 v) (ReductionSystem.constant_mem hContinuous2 v) (hu.1 v) (hu'.1 v) (e3 v)
  obtain ⟨a', hAgreement2, hFactorEq2⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 3) (k := 7) o hSmul3 ha 0 0 (hu.congr fun v => by linear_combination -hCombined3 v)
    (ReductionSystem.Good.congr (y := fun v => R.T v ^ 3 * (R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g) + R.ρ v u')
      (by prove_complexity_bound o) fun v => by c2 (R.G v).two, e3 v + R.T v ^ 7 * hCombined3 v)
  obtain ⟨b', finalCost, hIdentity5⟩ := ReductionSystem.exists_const_of_square_power_growth (j := 4) (k := 3) o hSmul3 hb 0 0
    (ReductionSystem.Good.congr (y := fun v => R.ρ v n * R.T v ^ 2 + R.ρ v f + R.T v ^ 2 * R.ρ v g + R.ρ v a' * R.T v ^ 4)
      (by prove_complexity_bound o) fun v => by c2 (R.G v).two, f1 v + R.T v ^ 2 * f2 v + R.T v ^ 4 * hFactorEq2 v)
    (hu'.congr fun v => by linear_combination -hConstraint v)
  obtain ⟨c1, finiteness_branch_of_auxiliary_results⟩ := N.nu_f_and_g_lt_one_of_residue_forms o hSmul3 constantFamily2 hyPos hf hg hAgreement2 finalCost hContinuous2 hi hr hs (fun v => by rw [← hIdentity5 v]; exact f1 v)
    fun v => by rw [← hFactorEq2 v]; exact f2 v
  have slotLabels := e3 R.root
  rw [R.z c1, R.z finiteness_branch_of_auxiliary_results] at slotLabels
  have z0 : (R.G R.root).H (R.T R.root) 3 0 := (CharTwoValuedField.H.constant_mem (zero_mem _)).mono (by decide)
  have widthFactor := R.size_lt_one _ hContinuous2 _ (CharTwoValuedField.seventh_pow_decomposition_unique (R.reduced_theta_diff_mem_constants R.root) (ReductionSystem.constant_mem hContinuous2 _) (hu.1 _) (hu'.1 _) z0 z0 (by linear_combination slotLabels)).1
  exact (max_lt (max_lt ((congrArg o153732 hf).trans_lt (constantFamily2.val_mul_lt_of_lt_one hyPos c1)) ((congrArg o153732 hg).trans_lt (constantFamily2.val_mul_lt_of_lt_one hyPos finiteness_branch_of_auxiliary_results)))
    ((congrArg o153732 hn).trans_lt (constantFamily2.val_mul_lt_of_lt_one hyPos widthFactor))).ne e.symm
end CoefficientReductionData

end ArithmeticCore.GaussNorm
