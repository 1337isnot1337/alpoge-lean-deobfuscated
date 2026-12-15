/- Reading edition
Develops linearity of Laurent coefficients at a place and computes residues of derivatives
and logarithmic derivatives, combining these to show the residue of a differential does
not depend on the chosen uniformizer.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem ne_zero_of_order_one4 (P : Place5 k F) {z : F} (hz : P.order3 z = 1) : z ≠ 0 := by
  intro h
  rw [h, P.valuation_order_zero] at hz
  exact absurd hz (by norm_num)

private theorem coeff_zpow_uniformizer (hU : laurentCoeffsOfExpansion) (P : Place5 k F) {z : F} (hz : P.order3 z = 1)
    (n i : ℤ) : P.laurentCoeff z i (z ^ n) = if i = n then 1 else 0 := by
  have h := hU k F P z (z ^ n) 0 n (max i n + 1) (fun j => if j = n then 1 else 0) hz
    (P.upperTail_zero2 0) (by omega) (by
      rw [mul_zero, add_zero, Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩) hn)
  by_cases hi : i < n
  · rw [h.1 i hi, ite_eq_right (by omega)]
  · exact h.2 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem laurent_coeff_zero2 (hU : laurentCoeffsOfExpansion) (P : Place5 k F) {z : F} (hz : P.order3 z = 1)
    (i : ℤ) : P.laurentCoeff z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (P.upperTail_zero2 0) le_rfl
    (by simp)).1 i (lt_add_one i)

private theorem coeff_eventually_zero_below (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff) (P : Place5 k F)
    {z : F} (hz : P.order3 z = 1) (f : F) : ∃ m : ℤ, ∀ i < m, P.laurentCoeff z i f = 0 := by
  by_cases hf : f = 0
  · exact ⟨0, fun i _ => hf ▸ laurent_coeff_zero2 hU P hz i⟩
  · exact ⟨P.order3 f, (hO k F P z f hz hf).1⟩

private theorem laurent_coeff_eq_alg_hom_coeff (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff) (P : Place5 k F) {z : F}
    (hz : P.order3 z = 1) {φ : F →ₐ[k] LaurentSeries k} (hφ : ∀ f, φ f = P.laurentExpansion z f) (f : F)
    (i : ℤ) : P.laurentCoeff z i f = (φ f).coeff i := by
  obtain ⟨m, hm⟩ := coeff_eventually_zero_below hU hO P hz f
  have hSupportPWO : (Function.support fun i => P.laurentCoeff z i f).IsPWO := by
    refine Set.IsWF.isPWO (BddBelow.isWF ⟨m, fun j hj => ?_⟩)
    by_contra h
    exact hj (hm j (not_le.mp h))
  rw [hφ, Place5.laurentExpansion, dite_eq_left hSupportPWO]

private theorem coeff_add6 (hH : laurentEmbedding) (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff) (P : Place5 k F)
    {z : F} (hz : P.order3 z = 1) (i : ℤ) (a b : F) :
    P.laurentCoeff z i (a + b) = P.laurentCoeff z i a + P.laurentCoeff z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [laurent_coeff_eq_alg_hom_coeff hU hO P hz hφ, map_add, HahnSeries.coeff_add]

private theorem coeff_sub3 (hH : laurentEmbedding) (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff) (P : Place5 k F)
    {z : F} (hz : P.order3 z = 1) (i : ℤ) (a b : F) :
    P.laurentCoeff z i (a - b) = P.laurentCoeff z i a - P.laurentCoeff z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [laurent_coeff_eq_alg_hom_coeff hU hO P hz hφ, map_sub, HahnSeries.coeff_sub]

private theorem coeff_const_mul (hH : laurentEmbedding) (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff)
    (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (i : ℤ) (c : k) (a : F) :
    P.laurentCoeff z i (algebraMap k F c * a) = c * P.laurentCoeff z i a := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [laurent_coeff_eq_alg_hom_coeff hU hO P hz hφ]
  rw [map_mul, AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem coeff_finset_sum (hH : laurentEmbedding) (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff)
    (P : Place5 k F) {z : F} (hz : P.order3 z = 1) (s : Finset ℤ) (c : ℤ → k) (w : ℤ → F) (i : ℤ) :
    P.laurentCoeff z i (∑ j ∈ s, algebraMap k F (c j) * w j) = ∑ j ∈ s, c j * P.laurentCoeff z i (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [laurent_coeff_zero2 hU P hz]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, coeff_add6 hH hU hO P hz,
      coeff_const_mul hH hU hO P hz, ih]

private theorem residue_eq_zero_of_integral (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff) (P : Place5 k F)
    {z : F} (hz : P.order3 z = 1) {g : F} (hg : P.OrderAtLeast3 0 g) : P.laurentCoeff z (-1) g = 0 := by
  by_cases hg0 : g = 0
  · rw [hg0]
    exact laurent_coeff_zero2 hU P hz (-1)
  · exact (hO k F P z g hz hg0).1 (-1) (by have := (P.upperTail_iff_of_ne_zero hg0).mp hg; omega)

private theorem derivation_mem_of_param_derivative_one (hD : derivationLaurentCoeffs) (P : Place5 k F) {z' : F} (hz' : P.order3 z' = 1)
    {D' : Derivation k F F} (hD' : D' z' = 1) {f : F} (hf : f ∈ P.R) : D' f ∈ P.R :=
  (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).1.mpr
    (by rw [Derivation.coe_restrictScalars, hD']; exact P.R.one_mem) f hf

private theorem residue_derivative_eq_zero2 (hU : laurentCoeffsOfExpansion) (hD : derivationLaurentCoeffs) (P : Place5 k F)
    {z' : F} (hz' : P.order3 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (y : F) :
    P.laurentCoeff z' (-1) (D' y) = 0 := by
  have h := (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).2 y (-1)
  simp only [Derivation.coe_restrictScalars, hD', Derivation.zero_apply,
    zero_add] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  rw [← zpow_zero z', coeff_zpow_uniformizer hU P hz']
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [hj]

private theorem residue_zpow_mul_deriv_eq_zero (hU : laurentCoeffsOfExpansion) (hD : derivationLaurentCoeffs) (P : Place5 k F)
    {z' : F} (hz' : P.order3 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (z : F) {i : ℤ}
    (hi : i ≠ -1) : P.laurentCoeff z' (-1) (z ^ i * D' z) = 0 := by
  have : CharZero k := (inferInstance : IsCurveFunctionField k F).charZero3
  have hCastNeK : ((i + 1 : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hCastNeF : ((i + 1 : ℤ) : F) ≠ 0 := by
    rw [← map_intCast (algebraMap k F)]
    exact (map_ne_zero _).mpr hCastNeK
  have key : z ^ i * D' z = D' ((((i + 1 : ℤ) : k)⁻¹) • z ^ (i + 1)) := by
    rw [D'.map_smul, Derivation.leibniz_zpow, add_sub_cancel_right, Algebra.smul_def, map_inv₀,
      map_intCast, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hCastNeF, one_mul]
  rw [key]
  exact residue_derivative_eq_zero2 hU hD P hz' hD' _

private theorem residue_logDeriv_uniformizer_eq_one (hH : laurentEmbedding) (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff)
    (hD : derivationLaurentCoeffs) (hM : OrderMul) (hMemIff34 : memRingIffUpperTail) (P : Place5 k F) {z' u : F}
    (hz' : P.order3 z' = 1) (hu0 : u ≠ 0) (hu : P.order3 u = 0) {D' : Derivation k F F}
    (hD' : D' z' = 1) : P.laurentCoeff z' (-1) ((z' * u) ^ (-1 : ℤ) * D' (z' * u)) = 1 := by
  have hUnifNe2 := ne_zero_of_order_one4 P hz'
  have huMem : u ∈ P.R := (hMemIff34 k F P u).mpr (Or.inr hu.ge)
  have hdu : P.OrderAtLeast3 0 (D' u) := (hMemIff34 k F P _).mp (derivation_mem_of_param_derivative_one hD P hz' hD' huMem)
  have hiu : P.OrderAtLeast3 0 u⁻¹ := Or.inr (by rw [P.valuation_order_inv hM hu0, hu]; norm_num)
  have hreg : P.OrderAtLeast3 0 (D' u * u⁻¹) := by
    have := P.bounded_mul67 hM hdu hiu
    rwa [zero_add] at this
  have heq : (z' * u) ^ (-1 : ℤ) * D' (z' * u) = z' ^ (-1 : ℤ) + D' u * u⁻¹ := by
    rw [Derivation.leibniz, hD', smul_eq_mul, smul_eq_mul, mul_one, zpow_neg_one, zpow_neg_one]
    field_simp
    ring
  rw [heq, coeff_add6 hH hU hO P hz', coeff_zpow_uniformizer hU P hz', ite_eq_left rfl,
    residue_eq_zero_of_integral hU hO P hz' hreg, add_zero]

private theorem residue_change_of_uniformizer (hH : laurentEmbedding) (hU : laurentCoeffsOfExpansion) (hO : laurentLeadingCoeff)
    (hD : derivationLaurentCoeffs) (hM : OrderMul) (hMemIff34 : memRingIffUpperTail) (P : Place5 k F) {z z' : F}
    (hz : P.order3 z = 1) (hz' : P.order3 z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1)
    (g : F) : P.laurentCoeff z (-1) g = P.laurentCoeff z' (-1) (g * D' z) := by
  obtain ⟨m, hm⟩ := coeff_eventually_zero_below hU hO P hz g
  obtain ⟨m', hmLe, hmNeg⟩ : ∃ m' : ℤ, m' ≤ m ∧ m' ≤ -1 :=
    ⟨min m (-1), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : F, s = ∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.laurentCoeff z i g) * z ^ i :=
    ⟨_, rfl⟩
  have hCoeffEq : ∀ i, P.laurentCoeff z i s = if i ∈ Finset.Ico m' 0 then P.laurentCoeff z i g else 0 := by
    intro i
    rw [hs, coeff_finset_sum hH hU hO P hz]
    simp only [coeff_zpow_uniformizer hU P hz, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hh : P.OrderAtLeast3 0 (g - s) := by
    by_cases h0 : g - s = 0
    · exact Or.inl h0
    right
    by_contra hlt
    push Not at hlt
    apply (hO k F P z (g - s) hz h0).2
    rw [coeff_sub3 hH hU hO P hz, hCoeffEq]
    by_cases hle : m' ≤ P.order3 (g - s)
    · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hle, hlt⟩), sub_self]
    · rw [ite_eq_right (fun hmem => hle (Finset.mem_Ico.mp hmem).1), hm _ (by omega), sub_zero]
  have hzMem : z ∈ P.R := (hMemIff34 k F P z).mpr (Or.inr (by rw [hz]; norm_num))
  have hDz : P.OrderAtLeast3 0 (D' z) := (hMemIff34 k F P _).mp (derivation_mem_of_param_derivative_one hD P hz' hD' hzMem)
  have hreg : P.OrderAtLeast3 0 ((g - s) * D' z) := by
    have := P.bounded_mul67 hM hh hDz
    rwa [zero_add] at this
  have hCoeffDelta : ∀ i, P.laurentCoeff z' (-1) (z ^ i * D' z) = if (-1 : ℤ) = i then 1 else 0 := by
    intro i
    by_cases hi : i = -1
    · subst hi
      rw [ite_eq_left rfl]
      have hzPrime := ne_zero_of_order_one4 P hz'
      have hUnifNe2 := ne_zero_of_order_one4 P hz
      have hu0 : z / z' ≠ 0 := div_ne_zero hUnifNe2 hzPrime
      have hu : P.order3 (z / z') = 0 := by rw [P.order_div9 hM hUnifNe2 hzPrime, hz, hz', sub_self]
      have hzu : z' * (z / z') = z := by field_simp
      have := residue_logDeriv_uniformizer_eq_one hH hU hO hD hM hMemIff34 P hz' hu0 hu hD'
      rwa [hzu] at this
    · rw [ite_eq_right (Ne.symm hi)]
      exact residue_zpow_mul_deriv_eq_zero hU hD P hz' hD' z hi
  have hR : g * D' z =
      (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.laurentCoeff z i g) * (z ^ i * D' z)) +
        (g - s) * D' z := by
    have hsum : (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.laurentCoeff z i g) * (z ^ i * D' z)) =
        s * D' z := by
      rw [hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  rw [hR, coeff_add6 hH hU hO P hz', coeff_finset_sum hH hU hO P hz',
    residue_eq_zero_of_integral hU hO P hz' hreg, add_zero]
  simp only [hCoeffDelta, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨hmNeg, by norm_num⟩)]

theorem residue_independent_of_uniformizer : ResidueWellDefinedStep := by
  intro hH hU hO hD hInt hFE hM _ hC hMemIff34 _ k F _ _ _ _ Φ P z z' f hz hz'
  have hnc : ∀ c : k, z' ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.valuation_order_zero] at hz'
      exact absurd hz' (by norm_num)
    · rw [hc, hC k F P c h0] at hz'
      exact absurd hz' (by norm_num)
  obtain ⟨D', hD'⟩ := hFE k F z' hnc
  have hΦ := hInt k F D' Φ.D z' hD'
  have hUnifNe2 : Φ.D z ≠ 0 := Φ.derivation_ne_zero_of_order_one3 hC hFE hInt P hz
  have hmul : Φ.D z = Φ.D z' * D' z := by
    conv_lhs => rw [hΦ]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hDz : D' z ≠ 0 := by
    intro h
    apply hUnifNe2
    rw [hmul, h, mul_zero]
  rw [residue_change_of_uniformizer hH hU hO hD hM hMemIff34 P hz hz' hD' (f / Φ.D z), hmul,
    div_mul_eq_mul_div, mul_div_mul_right _ _ hDz]

end ArithmeticCore.ValuedFunctionFields
