/- Reading edition
Constructs a derivation fixing a transcendental generator using a square-zero extension
and finds a place where derivatives of integral elements have valuation below one.
-/

import P.Arithmetic.O.OcticFourTermFinitenessAssembly

noncomputable section

namespace ArithmeticCore.ExistsOcticWithUniqueSingularRoot

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth IntermediateField

namespace rational_field_derivation_exists
open Polynomial IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L]

def ratFuncEquiv2 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : RatFunc k ≃ₐ[k] L :=
  (RatFunc.algEquivOfTranscendental t ht).trans ((equivOfEq htop).trans topEquiv)

theorem rat_func_equiv_apply_X (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    ratFuncEquiv2 t ht htop RatFunc.X = t := by
  simp [ratFuncEquiv2, RatFunc.algEquivOfTranscendental_X]

theorem rat_func_equiv_apply_polynomial (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (q : k[X]) :
    ratFuncEquiv2 t ht htop (algebraMap k[X] (RatFunc k) q) = aeval t q := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap]
  have h := (Polynomial.aeval_algHom_apply (ratFuncEquiv2 t ht htop).toAlgHom RatFunc.X q).symm
  simpa [rat_func_equiv_apply_X] using h

theorem aeval_ne_zero_of_transcendental8 {t : L} (ht : Transcendental k t) {q : k[X]} (hq : q ≠ 0) :
    aeval t q ≠ 0 := fun h => ht ⟨q, hq, h⟩

def diagonalDualNumber (t : L) : TrivSqZeroExt L L := TrivSqZeroExt.inl t + TrivSqZeroExt.inr t

theorem aeval_diagonal_dual_number_fst (t : L) (q : k[X]) : (aeval (diagonalDualNumber t) q).fst = aeval t q := by
  have h := Polynomial.aeval_algHom_apply (TrivSqZeroExt.fstHom k L L) (diagonalDualNumber t) q
  simpa [diagonalDualNumber] using h.symm

theorem is_unit_aeval_diagonal_dual_number {t : L} (ht : Transcendental k t) (y : nonZeroDivisors k[X]) :
    IsUnit (aeval (diagonalDualNumber t) (y : k[X])) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, aeval_diagonal_dual_number_fst, isUnit_iff_ne_zero]
  exact aeval_ne_zero_of_transcendental8 ht (nonZeroDivisors.coe_ne_zero y)

def dualNumberLift2 (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : L →ₐ[k] TrivSqZeroExt L L :=
  (IsLocalization.liftAlgHom (M := nonZeroDivisors k[X]) (S := RatFunc k)
    (is_unit_aeval_diagonal_dual_number ht)).comp (ratFuncEquiv2 t ht htop).symm.toAlgHom

theorem dual_number_lift_fst (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) (x : L) :
    (dualNumberLift2 t ht htop x).fst = x := by
  have h : (TrivSqZeroExt.fstHom k L L).comp (IsLocalization.liftAlgHom
      (M := nonZeroDivisors k[X]) (S := RatFunc k) (is_unit_aeval_diagonal_dual_number ht)) =
      (ratFuncEquiv2 t ht htop).toAlgHom := by
    apply IsLocalization.algHom_ext (nonZeroDivisors k[X])
    apply Polynomial.algHom_ext
    change (IsLocalization.lift (is_unit_aeval_diagonal_dual_number ht) (algebraMap k[X] (RatFunc k) X)).fst =
      ratFuncEquiv2 t ht htop (algebraMap k[X] (RatFunc k) X)
    rw [IsLocalization.lift_eq, rat_func_equiv_apply_polynomial]
    exact aeval_diagonal_dual_number_fst (k := k) t X
  have h2 := congrArg (fun φ : RatFunc k →ₐ[k] L => φ ((ratFuncEquiv2 t ht htop).symm x)) h
  simpa [dualNumberLift2] using h2

theorem dual_number_lift_generator (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    dualNumberLift2 t ht htop t = diagonalDualNumber t := by
  have h : (ratFuncEquiv2 t ht htop).symm t = algebraMap k[X] (RatFunc k) X := by
    rw [AlgEquiv.symm_apply_eq, rat_func_equiv_apply_polynomial, aeval_X]
  change IsLocalization.lift (is_unit_aeval_diagonal_dual_number ht) ((ratFuncEquiv2 t ht htop).symm t) = _
  rw [h, IsLocalization.lift_eq]
  exact aeval_X _

def rationalFieldDerivation (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : Derivation k L L :=
  Derivation.mk' (((TrivSqZeroExt.sndHom L L).restrictScalars k).comp
    (dualNumberLift2 t ht htop).toLinearMap) (by
      intro a b
      simp [TrivSqZeroExt.snd_mul, dual_number_lift_fst, mul_comm])

theorem shift_derivation_generator (t : L) (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) : rationalFieldDerivation t ht htop t = t := by
  simp [rationalFieldDerivation, dual_number_lift_generator, diagonalDualNumber]

end rational_field_derivation_exists

namespace rational_field_derivation_exists
open Polynomial IntermediateField ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem eq_one_of_dim_order_zero10 {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, not_false_eq_true, dif_neg, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem place_algebra_map_eq_one2 {u : Valuation L Γ} (hu : IsGeometricValuation k u) {c : k} (hc : c ≠ 0) :
    u (algebraMap k L c) = 1 :=
  eq_one_of_dim_order_zero10 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem place_const_le_one4 {u : Valuation L Γ} (hu : IsGeometricValuation k u) (c : k) :
    u (algebraMap k L c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_algebra_map_eq_one2 hu hc).le

theorem valuation_aeval_le_one13 {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) (q : k[X]) : u (aeval z q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hk _) (pow_le_one' hz i)

theorem valuation_aeval_le_pow_of_degree_le {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : 1 ≤ u z) {q : k[X]} {m : ℕ} (hq : q.natDegree ≤ m) :
    u (aeval z q) ≤ u z ^ m := by
  rw [aeval_eq_sum_range]
  apply u.map_sum_le
  intro i hi
  rw [Finset.mem_range] at hi
  rw [Algebra.smul_def, map_mul, map_pow]
  calc u (algebraMap k L (q.coeff i)) * u z ^ i ≤ 1 * u z ^ m :=
        mul_le_mul' (hk _) (pow_le_pow_right₀ hz (by omega))
    _ = u z ^ m := one_mul _

theorem valuation_aeval_eq_pow_nat_degree {u : Valuation L Γ} (hu : IsGeometricValuation k u) {z : L} (hz : 1 < u z)
    {q : k[X]} (hq : q ≠ 0) : u (aeval z q) = u z ^ q.natDegree := by
  have hk := place_const_le_one4 (k := k) hu
  have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq
  have htop : u (aeval z (C q.leadingCoeff * X ^ q.natDegree)) = u z ^ q.natDegree := by
    rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, place_algebra_map_eq_one2 hu hlc, one_mul]
  rcases Nat.eq_zero_or_pos q.natDegree with h | h
  · rw [← htop, ← eraseLead_add_C_mul_X_pow q]
    rw [eraseLead_natDegree_lt_or_eraseLead_eq_zero q |>.resolve_left (by omega)]
    simp [h]
  · conv_lhs => rw [← eraseLead_add_C_mul_X_pow q]
    rw [map_add, u.map_add_eq_of_lt_right, htop]
    rw [htop]
    calc u (aeval z q.eraseLead) ≤ u z ^ (q.natDegree - 1) :=
          valuation_aeval_le_pow_of_degree_le hk hz.le (eraseLead_natDegree_le q)
      _ < u z ^ q.natDegree := pow_lt_pow_right₀ hz (by omega)

theorem coprime_denominator_valuation_one {u : Valuation L Γ} (hk : ∀ c : k, u (algebraMap k L c) ≤ 1)
    {z : L} (hz : u z ≤ 1) {a b : k[X]} (hab : IsCoprime a b)
    (hle : u (aeval z a) ≤ u (aeval z b)) : u (aeval z b) = 1 := by
  obtain ⟨r, s, h⟩ := hab
  have h1 : aeval z r * aeval z a + aeval z s * aeval z b = 1 := by
    simpa using congrArg (aeval z) h
  refine le_antisymm (valuation_aeval_le_one13 hk hz b) ?_
  by_contra hlt
  push_neg at hlt
  have : u (1 : L) < 1 := by
    rw [← h1]
    refine lt_of_le_of_lt (u.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one13 hk hz r))
        (lt_of_le_of_lt hle hlt)
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one13 hk hz s)) hlt
  simp at this

end rational_field_derivation_exists

namespace rational_field_derivation_exists
open Polynomial IntermediateField ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem rep {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) (g : L) :
    ∃ a b : k[X], IsCoprime a b ∧ b ≠ 0 ∧ g = aeval z a / aeval z b := by
  have hg : g ∈ k⟮z⟯ := by rw [htop]; trivial
  set r := (RatFunc.algEquivOfTranscendental z hz).symm ⟨g, hg⟩
  refine ⟨r.num, r.denom, RatFunc.isCoprime_num_denom _, RatFunc.denom_ne_zero _, ?_⟩
  rw [← RatFunc.algEquivOfTranscendental_apply z hz, AlgEquiv.apply_symm_apply]

theorem derivative_eq_zero_of_dvd_derivative {p : k[X]} (h : p ∣ derivative p) : derivative p = 0 := by
  by_contra hNonzero
  have h1 := natDegree_le_of_dvd h hNonzero
  have h2 : p.natDegree ≠ 0 := by
    intro h0
    exact hNonzero (by rw [eq_C_of_natDegree_eq_zero h0, derivative_C])
  exact absurd (natDegree_derivative_lt h2) (not_lt.mpr h1)

theorem valuation_deriv_le_deriv_generator (D : Derivation k L L) {u : Valuation L Γ}
    (hk : ∀ c : k, u (algebraMap k L c) ≤ 1) {z : L} (hzt : Transcendental k z)
    (hPowerAux : k⟮z⟯ = ⊤) (hz : u z ≤ 1) (g : L) (hg : u g ≤ 1) : u (D g) ≤ u (D z) := by
  obtain ⟨a, b, hab, hb, rfl⟩ := rep hzt hPowerAux g
  have hNonneg6 : aeval z b ≠ 0 := aeval_ne_zero_of_transcendental8 hzt hb
  have hle : u (aeval z a) ≤ u (aeval z b) := by
    have e : aeval z a = (aeval z a / aeval z b) * aeval z b := by field_simp
    rw [e, map_mul]
    exact mul_le_of_le_one_left' hg
  have hb1 := coprime_denominator_valuation_one hk hz hab hle
  have hA7 : u (aeval z a) ≤ 1 := hb1 ▸ hle
  rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval]
  simp only [smul_eq_mul]
  rw [map_mul, map_pow, map_inv₀, hb1, inv_one, one_pow, one_mul]
  refine le_trans (u.map_sub _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, hb1, one_mul]
    exact mul_le_of_le_one_left' (valuation_aeval_le_one13 hk hz _)
  · rw [map_mul, map_mul]
    calc u (aeval z a) * (u (aeval z (derivative b)) * u (D z)) ≤ 1 * (1 * u (D z)) :=
          mul_le_mul' hA7 (mul_le_mul' (valuation_aeval_le_one13 hk hz _) le_rfl)
      _ = u (D z) := by rw [one_mul, one_mul]

def intToLex3 : ℤ →+ ℝ ×ₗ ℤ where
  toFun n := toLex (0, n)
  map_zero' := rfl
  map_add' a b := by
    apply ofLex.injective
    ext <;> simp

def intValueGroupHom : WithZero (Multiplicative ℤ) →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative intToLex3)

theorem integer_value_embedding_strict_mono : StrictMono intValueGroupHom := by
  apply WithZero.map'_strictMono
  intro x y h
  change toLex ((0 : ℝ), Multiplicative.toAdd x) < toLex (0, Multiplicative.toAdd y)
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨rfl, h⟩

theorem dim_integer_value_embedding (y : WithZero (Multiplicative ℤ)) : size2 (intValueGroupHom y) = 0 := by
  induction y using WithZero.recZeroCoe with
  | zero => simp [size2, intValueGroupHom]
  | coe n => simp [size2, intValueGroupHom, intToLex3] <;> rfl

theorem exists_place_of_irreducible2 {z : L} (hz : Transcendental k z) (htop : k⟮z⟯ = ⊤) {π : k[X]}
    (hπ : Irreducible π) : ∃ u : Valuation L Γ, IsGeometricValuation k u ∧ (∀ q : k[X], u (aeval z q) ≤ 1) ∧
      u (aeval z π) < 1 ∧ ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
  let v : IsDedekindDomain.HeightOneSpectrum k[X] :=
    ⟨Ideal.span {π}, (Ideal.span_singleton_prime hπ.ne_zero).mpr hπ.prime,
      by simpa using hπ.ne_zero⟩
  let u : Valuation L Γ := ((v.valuation (RatFunc k)).comap
    (ratFuncEquiv2 z hz htop).symm.toAlgHom.toRingHom).map intValueGroupHom integer_value_embedding_strict_mono.monotone
  have hVal2 : ∀ q, u (aeval z q) = intValueGroupHom (v.intValuation q) := by
    intro q
    have h : (ratFuncEquiv2 z hz htop).symm (aeval z q) = algebraMap k[X] (RatFunc k) q := by
      rw [AlgEquiv.symm_apply_eq, rat_func_equiv_apply_polynomial]
    simp only [u, Valuation.map_apply, Valuation.comap_apply]
    erw [h, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hcop : ∀ q, IsCoprime q π → u (aeval z q) = 1 := by
    intro q hq
    rw [hVal2, IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr, map_one]
    intro hmem
    exact hπ.not_isUnit (hq.isUnit_of_dvd' (Ideal.mem_span_singleton.mp hmem) dvd_rfl)
  refine ⟨u, ⟨fun g => ?_, fun c => ?_⟩, fun q => ?_, ?_, hcop⟩
  · simp only [u, Valuation.map_apply]
    exact dim_integer_value_embedding _
  · by_cases hc : c = 0
    · simp [hc, secondaryOrder]
    · have h := hcop (C c) ⟨C c⁻¹, 0, by simp [← C_mul, inv_mul_cancel₀ hc]⟩
      rw [aeval_C] at h
      rw [h]
      simp [secondaryOrder] <;> rfl
  · rw [hVal2, ← map_one intValueGroupHom]
    exact integer_value_embedding_strict_mono.monotone (IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ _)
  · rw [hVal2, ← map_one intValueGroupHom]
    apply integer_value_embedding_strict_mono
    rw [IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact Ideal.mem_span_singleton_self π

end rational_field_derivation_exists

namespace rational_field_derivation_exists
open Polynomial IntermediateField ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem transcendental_of_curve_generator {t : L} (hc : IsCurveFunctionField k L) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t := by
  intro halg
  obtain ⟨⟨s, hs, _⟩, hk⟩ := hc
  obtain ⟨c, hc⟩ := hk t halg
  have hbot : k⟮t⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (hc ▸ IntermediateField.algebraMap_mem _ c)
  have hsb : s ∈ (⊥ : IntermediateField k L) := by rw [← hbot, htop]; trivial
  obtain ⟨c', hc'⟩ := IntermediateField.mem_bot.mp hsb
  exact hs (hc' ▸ isAlgebraic_algebraMap c')

theorem inverse_transcendental_generator {t : L} (ht : Transcendental k t) (htop : k⟮t⟯ = ⊤) :
    Transcendental k t⁻¹ ∧ k⟮t⁻¹⟯ = ⊤ := by
  refine ⟨fun h => ht (IsAlgebraic.inv_iff.mp h), ?_⟩
  rw [eq_top_iff, ← htop, adjoin_simple_le_iff]
  simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)

theorem exists_derivation_and_contracting_place (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (t : L)
    (hc : IsCurveFunctionField k L) (htop : k⟮t⟯ = ⊤) : ∃ (D : Derivation k L L) (u : Valuation L Γ),
      RegularDerivationWithConstantKernel D ∧ IsGeometricValuation k u ∧ ∀ g, u g ≤ 1 → u (D g) < 1 := by
  have ht := transcendental_of_curve_generator hc htop
  have hPos12 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  obtain ⟨hs, hstop⟩ := inverse_transcendental_generator ht htop
  set D := rationalFieldDerivation t ht htop with hD
  have hDNe : D t = t := shift_derivation_generator t ht htop
  have hDs : D t⁻¹ = -t⁻¹ := by
    rw [Derivation.leibniz_inv, hDNe, smul_eq_mul]
    field_simp
  obtain ⟨u0, hu0, -, hUnitAux9, -⟩ := exists_place_of_irreducible2 ht htop irreducible_X
  rw [aeval_X] at hUnitAux9
  refine ⟨D, u0, ⟨?_, ?_, ?_⟩, hu0, fun g hg => ?_⟩
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have hNonneg6 := aeval_ne_zero_of_transcendental8 ht hb
    rw [Derivation.leibniz_div, Derivation.map_aeval, Derivation.map_aeval, hDNe] at hg
    simp only [smul_eq_mul] at hg
    have h0 : (aeval t b * aeval t (derivative a) - aeval t a * aeval t (derivative b)) * t
        = 0 := by
      rcases mul_eq_zero.mp hg with h | h
      · simp [hNonneg6] at h
      · linear_combination h
    have h1 : aeval t (b * derivative a - a * derivative b) = 0 := by
      rw [map_sub, map_mul, map_mul]
      exact (mul_eq_zero.mp h0).resolve_right hPos12
    have h2 : b * derivative a - a * derivative b = 0 := by
      by_contra hNonzero
      exact aeval_ne_zero_of_transcendental8 ht hNonzero h1
    have hda : derivative a = 0 := derivative_eq_zero_of_dvd_derivative
      (hab.dvd_of_dvd_mul_left ⟨derivative b, by linear_combination h2⟩)
    have hdb : derivative b = 0 := derivative_eq_zero_of_dvd_derivative
      (hab.symm.dvd_of_dvd_mul_left ⟨derivative a, by linear_combination -h2⟩)
    rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hda),
      eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_derivative_eq_zero hdb)]
    exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
  · intro u hu g hg
    have hk := place_const_le_one4 (k := k) hu
    rcases le_or_gt (u t) 1 with h | h
    · have h' := valuation_deriv_le_deriv_generator D hk ht htop h g hg
      rw [hDNe] at h'
      exact le_trans h' h
    · have hs1 : u t⁻¹ ≤ 1 := by
        rw [map_inv₀]
        exact inv_le_one_of_one_le₀ h.le
      have h' := valuation_deriv_le_deriv_generator D hk hs hstop hs1 g hg
      rw [hDs, Valuation.map_neg] at h'
      exact le_trans h' hs1
  · intro g hg
    obtain ⟨a, b, hab, hb, rfl⟩ := rep ht htop g
    have hNonneg6 := aeval_ne_zero_of_transcendental8 ht hb
    have e : aeval t a = (aeval t a / aeval t b) * aeval t b := by field_simp
    by_cases hBounded3 : b.natDegree = 0
    · by_cases hDep2 : a.natDegree = 0
      · rw [eq_C_of_natDegree_eq_zero hDep2, eq_C_of_natDegree_eq_zero hBounded3]
        exact ⟨a.coeff 0 / b.coeff 0, by simp [map_div₀]⟩
      · exfalso
        obtain ⟨u, hu, -, hus, -⟩ := exists_place_of_irreducible2 hs hstop irreducible_X
        rw [aeval_X] at hus
        have hut : 1 < u t := by
          by_contra hle
          push_neg at hle
          have h3 : u (t * t⁻¹) < 1 := by
            rw [map_mul]
            exact lt_of_le_of_lt (mul_le_of_le_one_left' hle) hus
          simp [hPos12] at h3
        have ha0 : a ≠ 0 := by
          rintro rfl
          simp at hDep2
        have hua := valuation_aeval_eq_pow_nat_degree hu hut ha0
        have hb1 : b.coeff 0 ≠ 0 := fun h3 => hb (by rw [eq_C_of_natDegree_eq_zero hBounded3, h3, C_0])
        have hUpperBound7 : u (aeval t b) = 1 := by
          rw [eq_C_of_natDegree_eq_zero hBounded3, aeval_C]
          exact place_algebra_map_eq_one2 hu hb1
        have h4 : u (aeval t a) ≤ 1 := by
          rw [e, map_mul, hUpperBound7, mul_one]
          exact hg u hu
        rw [hua] at h4
        exact absurd h4 (not_le.mpr (one_lt_pow₀ hut hDep2))
    · exfalso
      have hbu : ¬ IsUnit b := fun h3 => hBounded3 (natDegree_eq_zero_of_isUnit h3)
      obtain ⟨π, hπ, hFactor24⟩ := WfDvdMonoid.exists_irreducible_factor hbu hb
      obtain ⟨u, hu, hle, hPiValue, hcop⟩ := exists_place_of_irreducible2 ht htop hπ
      have hua : u (aeval t a) = 1 := hcop a (hab.of_isCoprime_of_dvd_right hFactor24)
      have hUpperBound7 : u (aeval t b) < 1 := by
        obtain ⟨c, hc⟩ := hFactor24
        rw [hc, map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hle c)) hPiValue
      have h1 : u (aeval t a) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hg u hu)) hUpperBound7
      rw [hua] at h1
      exact lt_irrefl _ h1
  · have hk := place_const_le_one4 (k := k) hu0
    have h' := valuation_deriv_le_deriv_generator D hk ht htop hUnitAux9.le g hg
    rw [hDNe] at h'
    exact lt_of_le_of_lt h' hUnitAux9

end rational_field_derivation_exists

theorem rational_field_derivation_exists : RationalFieldDerivationExists := by
  intro k L _ _ _ _ t hc htop
  exact ArithmeticCore.ExistsOcticWithUniqueSingularRoot.rational_field_derivation_exists.exists_derivation_and_contracting_place k L t hc htop

end ArithmeticCore.ExistsOcticWithUniqueSingularRoot
