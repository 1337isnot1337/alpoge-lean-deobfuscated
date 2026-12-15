/- Reading edition
Combines vanishing of low Laurent coefficients, order formulas for powers and nonvanishing
of derivatives of uniformizers to compute residues of differentials at a place.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace ResidueOfDifferential

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem expansionCoeff_below_order (P : Place5 k F) (z f : F) {i : ℤ} (h : i < P.order3 f) :
    P.laurentCoeff z i f = 0 := by
  unfold Place5.laurentCoeff
  simp [h]

private theorem expansion_coeff_eq (P : Place5 k F) (z f : F) (i : ℤ) :
    (P.laurentExpansion z f).coeff i = P.laurentCoeff z i f := by
  have hs : (Function.support fun i => P.laurentCoeff z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.order3 f, ?_⟩).isPWO
    intro j hj
    by_contra hlt
    exact hj (expansionCoeff_below_order P z f (lt_of_not_ge hlt))
  unfold Place5.laurentExpansion
  simp only [hs, ↓reduceDIte]

variable [IsCurveFunctionField k F]

private theorem order_one14 (hC : orderConstZero) (P : Place5 k F) : P.order3 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private theorem order_inv11 (hC : orderConstZero) (hM : OrderMul) (P : Place5 k F) {a : F} (ha : a ≠ 0) :
    P.order3 a⁻¹ = -P.order3 a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, order_one14 hC] at h
  omega

private theorem order_pow19 (hC : orderConstZero) (hM : OrderMul) (P : Place5 k F) {a : F} (ha : a ≠ 0) :
    ∀ n : ℕ, P.order3 (a ^ n) = n * P.order3 a
  | 0 => by simp [order_one14 hC]
  | n + 1 => by
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, order_pow19 hC hM P ha n]
    push_cast
    ring

private theorem order_zpow2 (hC : orderConstZero) (hM : OrderMul) (P : Place5 k F) {a : F} (ha : a ≠ 0)
    (n : ℤ) : P.order3 (a ^ n) = n * P.order3 a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, order_pow19 hC hM P ha]
  | negSucc n =>
    rw [zpow_negSucc, order_inv11 hC hM P (pow_ne_zero _ ha), order_pow19 hC hM P ha, Int.negSucc_eq]
    push_cast
    ring

private theorem derivation_ne_zero_of_order_one2 (hH : laurentEmbedding) (hOrderLemma : derivationLaurentCoeffs) (Φ : Frame k F)
    (P : Place5 k F) {z : F} (hz : P.order3 z = 1) : Φ.D z ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  have hCoeffEq46 : ∀ (i : ℤ) (f : F), P.laurentCoeff z i f = (φ f).coeff i := fun i f => by
    rw [hφ, expansion_coeff_eq]
  have h1 := (hOrderLemma k F P z (Φ.D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 Φ.x 0
  simp only [Derivation.restrictScalars_apply, Φ.hD, h0, Derivation.zero_apply] at h1
  simp [hCoeffEq46] at h1

end ResidueOfDifferential

open ResidueOfDifferential in
theorem residue_exact_step : ResidueExactStep := by
  intro hH _ hOrderLemma _ _ hM hP _ hC hR k F _ _ _ _ Φ P g hg
  unfold Frame.residue4
  have hz : P.order3 P.uniformizer5 = 1 := by
    have h := hP k F P
    unfold Place5.uniformizer5
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  set z := P.uniformizer5
  have hZNeZero : z ≠ 0 := fun h => by
    rw [h, P.valuation_order_zero] at hz
    exact absurd hz (by norm_num)
  have hDz : Φ.D z ≠ 0 := derivation_ne_zero_of_order_one2 hH hOrderLemma Φ P hz
  obtain ⟨φ, hφ, hOrderProp⟩ := hH k F P z hz
  set m := P.order3 g
  have hZPowNeZero : z ^ m ≠ 0 := zpow_ne_zero m hZNeZero
  set u := g * (z ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg (inv_ne_zero hZPowNeZero)
  have hgu : g = u * z ^ m := by rw [hu, mul_assoc, inv_mul_cancel₀ hZPowNeZero, mul_one]
  have hOrderZero : P.order3 u = 0 := by
    rw [hu, hM k F P _ _ hg (inv_ne_zero hZPowNeZero), order_inv11 hC hM P hZPowNeZero, order_zpow2 hC hM P hZNeZero, hz]
    ring
  set Y := (Φ.D z)⁻¹ * Φ.D u / u with hYDef
  have hY : -1 < P.order3 Y := by
    let D' : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
    have hD' : ∀ f, D' f = (Φ.D z)⁻¹ * Φ.D f := fun f => rfl
    have hDzMem : D' z ∈ P.R := by
      rw [hD', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hUMem : u ∈ P.R := (hR k F P u).2 (Or.inr (by rw [hOrderZero]))
    have hdu : D' u ∈ P.R :=
      (hOrderLemma k F P z D' 0 hz (fun c => by simp [hD'])).1.2 hDzMem u hUMem
    rw [hD'] at hdu
    by_cases h0 : (Φ.D z)⁻¹ * Φ.D u = 0
    · rw [hYDef, h0, zero_div, P.valuation_order_zero]
      norm_num
    · rcases (hR k F P _).1 hdu with h | h
      · exact absurd h h0
      · rw [hYDef, div_eq_mul_inv, hM k F P _ _ h0 (inv_ne_zero hu0), order_inv11 hC hM P hu0, hOrderZero]
        omega
  have hX : Φ.D g / g / Φ.D z = Y + (m : F) * z⁻¹ := by
    rw [hYDef]
    conv_lhs => rw [hgu, Derivation.leibniz, Derivation.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    rw [zpow_sub_one₀ hZNeZero]
    field_simp
    ring
  have hCoeffEq46 : ∀ (i : ℤ) (f : F), P.laurentCoeff z i f = (φ f).coeff i := fun i f => by
    rw [hφ, expansion_coeff_eq]
  have hinv : (HahnSeries.single (1 : ℤ) (1 : k))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [hCoeffEq46, hX, map_add, map_mul, map_inv₀, hOrderProp, hinv, map_intCast, HahnSeries.coeff_add,
    ← hCoeffEq46, expansionCoeff_below_order P z Y hY, zero_add,
    ← map_intCast (HahnSeries.C : k →+* HahnSeries ℤ k), HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

end ArithmeticCore.ValuedFunctionFields
