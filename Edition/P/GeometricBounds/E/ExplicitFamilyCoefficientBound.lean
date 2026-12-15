/- Reading edition
Collects place, logarithm and Laurent series order computations for an explicit family
indexed by t ≥ 13, then combines differential integrality and mass bounds to prove the
exceptional place coefficient lower bound.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace ExceptionalPlaceCoefficientLowerBound

lemma finite_place_int_cast_le_one11 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℤ) :
    w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_intCast_le_one (f := w) (by simp) (map_one w) (map_neg_eq_map w)
    (fun x y => w.add_le x y)

lemma place_eq_one_of_mul_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (m n : ℤ)
    (h : w ((m * n : ℤ) : F) = 1) : w (m : F) = 1 ∧ w (n : F) = 1 := by
  have hm := finite_place_int_cast_le_one11 w m
  have hn := finite_place_int_cast_le_one11 w n
  have h0 : 0 ≤ w (m : F) := apply_nonneg w _
  have h1 : 0 ≤ w (n : F) := apply_nonneg w _
  rw [Int.cast_mul, map_mul] at h
  constructor <;> nlinarith

lemma map_sextic_family3 {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] (f : Λ →+* Λ') (t : Λ) :
    (sexticFamily t).map f = sexticFamily (f t) := by
  simp [sexticFamily, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_sub]

lemma rat_infinite_place_mult_eq_one2 (v : InfinitePlace ℚ) : v.mult = 1 := by
  rw [Subsingleton.elim v Rat.infinitePlace]
  exact Rat.isReal_infinitePlace.mult_eq_one

lemma valuation_param_eq_one_of_ratio_lt_one2 {L : Type} [Field L] [Algebra ℚ L] (O : ValuationSubring L) (t : ℕ) (ht : 13 ≤ t)
    (a : ℚ) (ha : a = (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)))
    (hWitness : O.valuation (algebraMap ℚ L a) < 1) : O.valuation ((t : ℤ) : L) = 1 := by
  have hDenomNe : ((t : ℚ) ^ 2 - 1) ≠ 0 := by
    have : (13 : ℚ) ≤ t := by exact_mod_cast ht
    nlinarith
  have key : a * (4 * ((t : ℚ) ^ 2 - 1)) = 3 * (t : ℚ) ^ 2 + 6 * t - 1 := by
    rw [ha]; field_simp
  have hEqA : algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1)) = (t : L) * (3 * t + 6) - 1 := by
    have := congrArg (algebraMap ℚ L) key
    simp only [map_mul, map_sub, map_add, map_pow, map_natCast, map_ofNat, map_one] at this
    rw [this]; ring
  have hmem : ∀ n : ℤ, (n : L) ∈ O := fun n => intCast_mem O n
  have hValLeOne : O.valuation (t : L) ≤ 1 := (O.valuation_le_one_iff _).2 (by exact_mod_cast hmem t)
  rw [Int.cast_natCast]
  by_contra hNonzero
  have hValLtOne : O.valuation (t : L) < 1 := lt_of_le_of_ne hValLeOne hNonzero
  have hs : O.valuation (3 * (t : L) + 6) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : (3 * (t : L) + 6) = ((3 * (t : ℤ) + 6 : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have hq : O.valuation (4 * ((t : L) ^ 2 - 1)) ≤ 1 := (O.valuation_le_one_iff _).2 (by
    have : 4 * ((t : L) ^ 2 - 1) = ((4 * ((t : ℤ) ^ 2 - 1) : ℤ) : L) := by push_cast; ring
    rw [this]; exact hmem _)
  have h1 : O.valuation ((t : L) * (3 * t + 6)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hValLtOne
  have h2 : O.valuation ((t : L) * (3 * t + 6) - 1) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [Valuation.map_one]), Valuation.map_one]
  have h3 : O.valuation (algebraMap ℚ L a * (4 * ((t : L) ^ 2 - 1))) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hWitness
  rw [hEqA, h2] at h3
  exact lt_irrefl _ h3

lemma log_cubic_le_of_ge_thirteen {t : ℝ} (ht : 13 ≤ t) : 0 < (t + 1) * (3 * t - 1) * (t - 3) ∧
    Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log 6 + 3 * Real.log t := by
  have h0 : 0 < (t + 1) * (3 * t - 1) * (t - 3) := by
    apply mul_pos (mul_pos _ _) _ <;> linarith
  refine ⟨h0, ?_⟩
  have e1 : (t + 1) * (3 * t - 1) ≤ 6 * t ^ 2 := by nlinarith
  have e2 : (t + 1) * (3 * t - 1) * (t - 3) ≤ 6 * t ^ 3 := by
    have := mul_le_mul e1 (by linarith : t - 3 ≤ t) (by linarith) (by positivity)
    linarith [show 6 * t ^ 2 * t = 6 * t ^ 3 by ring]
  calc Real.log ((t + 1) * (3 * t - 1) * (t - 3)) ≤ Real.log (6 * t ^ 3) := Real.log_le_log h0 e2
    _ = Real.log 6 + 3 * Real.log t := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring

lemma false_of_incompatible_height_bounds3 {a ap K C0 B L height8 : ℝ} (hap : ap = max a 0) (hHeightNonneg23 : 0 ≤ height8)
    (hps : height8 ≤ K + 3 * L) (hStrictLt3 : C0 + ap * K + B < 3 * (1 - ap) * L)
    (hLowerBound43 : 3 * L - C0 ≤ a * height8 + B) : False := by
  have hApNonneg : 0 ≤ ap := hap ▸ le_max_right _ _
  have hBoundMul : a * height8 ≤ ap * (K + 3 * L) :=
    calc a * height8 ≤ ap * height8 := mul_le_mul_of_nonneg_right (hap ▸ le_max_left _ _) hHeightNonneg23
      _ ≤ ap * (K + 3 * L) := mul_le_mul_of_nonneg_left hps hApNonneg
  nlinarith


lemma algebraMap_eq_single_zero2 (q : ℚ) : algebraMap ℚ ℚ⸨X⸩ q = HahnSeries.single 0 q := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, PowerSeries.coe_C, HahnSeries.C_apply]

lemma derivative_shifted_variable_eq_one (q : ℚ) :
    LaurentSeries.derivative ℚ (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, algebraMap_eq_single_zero2]
  simp only [HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single, HahnSeries.coeff_one]
  rcases lt_trichotomy n 0 with h | h | h
  · have h2 : n + 1 ≠ 1 := by omega
    by_cases h0 : n + 1 = 0
    · simp [h0, h.ne]
    · simp [h0, h2, h.ne]
  · subst h; simp
  · have h1 : n + 1 ≠ 0 := by omega
    have h2 : n + 1 ≠ 1 := by omega
    simp [h1, h2, h.ne']

lemma order_eq_zero_of_coeff_zero {z : ℚ⸨X⸩} (h0 : z.coeff 0 ≠ 0) (hn : ∀ n < 0, z.coeff n = 0) :
    z ≠ 0 ∧ z.order = 0 := by
  have hz : z ≠ 0 := fun h => h0 (by rw [h]; rfl)
  refine ⟨hz, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_⟩
  by_contra hlt
  exact hz (HahnSeries.coeff_order_eq_zero.1 (hn _ (lt_of_not_ge hlt)))

lemma algebraMap_order_coeff {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q).order = 0 ∧ (algebraMap ℚ ℚ⸨X⸩ q).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q).coeff n = if n = 0 then q else 0 := by
    intro n; rw [algebraMap_eq_single_zero2, HahnSeries.coeff_single]; convert rfl
  have h := order_eq_zero_of_coeff_zero (z := algebraMap ℚ ℚ⸨X⸩ q) (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma shifted_variable_order_coeff {q : ℚ} (hq : q ≠ 0) : algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1 ≠ 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).order = 0 ∧
    (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff 0 = q := by
  have hc : ∀ n, (algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1).coeff n =
      (if n = 0 then q else 0) + if n = 1 then 1 else 0 := by
    intro n
    rw [algebraMap_eq_single_zero2, HahnSeries.coeff_add', Pi.add_apply, HahnSeries.coeff_single,
      HahnSeries.coeff_single]
    convert rfl
  have h := order_eq_zero_of_coeff_zero (z := algebraMap ℚ ℚ⸨X⸩ q + HahnSeries.single 1 1)
    (by rw [hc]; simpa using hq)
    (fun n hn => by rw [hc]; simp [hn.ne, show n ≠ 1 by omega])
  exact ⟨h.1, h.2, by rw [hc]; simp⟩

lemma mul_order_zero_coeff {u v : ℚ⸨X⸩} (hu : u ≠ 0) (hWitness : v ≠ 0) (hu0 : u.order = 0)
    (hvOrder : v.order = 0) :
    u * v ≠ 0 ∧ (u * v).order = 0 ∧ (u * v).coeff 0 = u.coeff 0 * v.coeff 0 := by
  have h : u.leadingCoeff * v.leadingCoeff ≠ 0 :=
    mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hu) (HahnSeries.leadingCoeff_ne_zero.2 hWitness)
  have hc := HahnSeries.coeff_mul_order_add_order u v
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hu0, hvOrder, add_zero] at hc
  exact ⟨mul_ne_zero hu hWitness, by rw [HahnSeries.order_mul_of_ne_zero h, hu0, hvOrder, add_zero], hc⟩

lemma div_order_zero_coeff {u v : ℚ⸨X⸩} (hu : u ≠ 0) (hWitness : v ≠ 0) (hu0 : u.order = 0)
    (hvOrder : v.order = 0) :
    u / v ≠ 0 ∧ (u / v).order = 0 ∧ (u / v).coeff 0 = u.coeff 0 / v.coeff 0 := by
  have hw : u / v ≠ 0 := div_ne_zero hu hWitness
  have e : u / v * v = u := div_mul_cancel₀ u hWitness
  have ho : (u / v).order = 0 := by
    have h : (u / v).leadingCoeff * v.leadingCoeff ≠ 0 :=
      mul_ne_zero (HahnSeries.leadingCoeff_ne_zero.2 hw) (HahnSeries.leadingCoeff_ne_zero.2 hWitness)
    have := HahnSeries.order_mul_of_ne_zero h
    rw [e, hu0, hvOrder, add_zero] at this
    exact this.symm
  have hc := (mul_order_zero_coeff hw hWitness ho hvOrder).2.2
  rw [e] at hc
  have hv1 : v.coeff 0 ≠ 0 := fun h => hWitness (HahnSeries.coeff_order_eq_zero.1 (by rw [hvOrder]; exact h))
  refine ⟨hw, ho, ?_⟩
  rw [hc, mul_div_cancel_right₀ _ hv1]

lemma discriminantMultiple_of_separable {G : ℚ[X]} (h : G.Separable) (r : ℚ) : ConstantInDerivativeIdeal r G := by
  obtain ⟨u, v, huv⟩ := h
  unfold ConstantInDerivativeIdeal
  rw [Ideal.mem_span_pair]
  exact ⟨C r * u, C r * v, by rw [mul_assoc, mul_assoc, ← mul_add, huv, mul_one]⟩

lemma isPluriform_of_low_degree (e : CurveArithmeticPrerequisites) (loc : IsPluriformOfLocalDifferentials) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ}
    (j : K →ₐ[ℚ] ℚ⸨X⸩) (hg : HasRiemannRochGenus ℚ K g) (hs : ∃ s, (j s).order = 1) (G p : ℚ[X]) (x y : K)
    (a : ℚ) (hjx : j x = algebraMap ℚ _ a + HahnSeries.single 1 1) (hy : y ≠ 0)
    (hyx : y ^ 2 = aeval x G) (hG : IsSplitEvenHyperellipticPolynomial 2 G) (hp : p.natDegree ≤ 1) :
    IsPluriform2 1 (regularOff2 j) (j (aeval x p / y)) := by
  apply loc ℚ K g j hg hs
  intro O hO
  obtain ⟨hLeibniz7, hD0⟩ := e.leibniz ℚ
  let _ : Algebra K ℚ⸨X⸩ := j.toRingHom.toAlgebra
  have : IsScalarTower ℚ K ℚ⸨X⸩ := ⟨fun r k m => by
    change j (r • k) * m = r • (j k * m)
    rw [Genus2.smul_eq_algebraMap_mul, Algebra.smul_def, map_mul, j.commutes, mul_assoc]⟩
  have hj : ∀ z, algebraMap K ℚ⸨X⸩ z = j z := fun z => rfl
  let D : Derivation ℚ K ℚ⸨X⸩ := hLeibniz7.compAlgebraMap K
  have hD : ∀ f, D f = LaurentSeries.derivative ℚ (j f) := fun f => hD0 (j f)
  have hsep := (e.reverse ℚ ℚ 2 G hG).1
  obtain ⟨a1, ha1Spec, hBSpec, hb1, u, hu, v, hWitness, -, -, h⟩ := e.baseData11 ℚ K ℚ⸨X⸩ D O 2 G p 1 x y hO
    (by rw [hG.2.2.1]) (by omega) (discriminantMultiple_of_separable hG.2.1 1) (discriminantMultiple_of_separable hsep 1) hy hyx
  have h' : j (aeval x p / y) = j a1 * LaurentSeries.derivative ℚ (j u) +
      j hBSpec * LaurentSeries.derivative ℚ (j v) := by
    rw [hD, hD, hD, hjx, derivative_shifted_variable_eq_one, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def] at h
    simpa [hj] using h
  rw [h']
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨a1, ha1Spec, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨hBSpec, hb1, v, hWitness, rfl⟩)

def derivationOfLeibniz {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a) :
    Derivation ℤ L L where
  toFun := d
  map_add' := d.map_add
  map_smul' n a := map_zsmul d n a
  map_one_eq_zero' := by
    have h := hd 1 1
    simp only [one_mul, mul_one] at h
    show d 1 = 0
    linear_combination -h
  leibniz' a b := by simp [hd, smul_eq_mul]

lemma valuation_bounds_of_leibniz {R : ℕ} (hRLogDivVarpiBound : ∀ (t : ℤ) (L : Type) [Field L] (D : Derivation ℤ L L)
      (O : ValuationSubring L) (x y : L), t % 12 = 1 → y ≠ 0 → y ^ 2 = aeval x (sexticFamily t) →
        HasLogDerivativeValuationBound O D x y (R * x / y * D x) ∧ (O.valuation t = 1 → HasLogDerivativeValuationBound O D x y (R / y * D x)))
    {L : Type} [Field L] (d : L →+ L) (hd : ∀ a b, d (a * b) = a * d b + b * d a)
    (O : ValuationSubring L)
    (t : ℤ) (x y : L) (ht : t % 12 = 1) (hy : y ≠ 0) (hyx : y ^ 2 = aeval x (sexticFamily t)) :
    (∃ u ∈ Subfield.closure {x, y}, O.valuation (R * x / y * d x) ≤ O.valuation (d u / u)) ∧
      (O.valuation t = 1 → ∃ u ∈ Subfield.closure {x, y},
        O.valuation (R / y * d x) ≤ O.valuation (d u / u)) :=
  hRLogDivVarpiBound t L (derivationOfLeibniz d hd) O x y ht hy hyx

lemma algHom_aeval_int {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L] (j : K →ₐ[ℚ] L) (x : K)
    (P : ℤ[X]) : j (aeval x P) = aeval (j x) P := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def]
  refine (Polynomial.hom_eval₂ P (algebraMap ℤ K) j.toRingHom x).trans ?_
  congr 1
  exact RingHom.ext_int _ _

lemma closure_pair_le_closure_regular_off (e : CurveArithmeticPrerequisites) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : HasRiemannRochGenus ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) :
    Subfield.closure {j x, j y} ≤ Subfield.closure (regularOff2 j : Set ℚ⸨X⸩) := by
  have key : ∀ f : K, j f ∈ Subfield.closure (regularOff2 j : Set ℚ⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (e.order_nonpos_and_gap_encard_eq ℚ K g j hg hs).2.2 f
    have h1 : j c ∈ regularOff2 j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regularOff2 j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have e1 : j f = j (c * f) / j c := by
      rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero j).2 hc0)]
    rw [e1]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  rw [Subfield.closure_le]
  rintro z (rfl | rfl)
  · exact key x
  · exact key y

lemma integral_form_of_log_derivative_bound (e : CurveArithmeticPrerequisites) {K : Type} [Field K] [Algebra ℚ K] {g : ℕ} (j : K →ₐ[ℚ] ℚ⸨X⸩)
    (hg : HasRiemannRochGenus ℚ K g) (hs : ∃ s, (j s).order = 1) (x y : K) (η : ℚ⸨X⸩)
    (v : AbsoluteValue ℚ ℝ)
    (h : ∀ O : ValuationSubring ℚ⸨X⸩, (∀ a, algebraMap ℚ ℚ⸨X⸩ a ∈ O ↔ v a ≤ 1) →
      ∃ u ∈ Subfield.closure {j x, j y},
        O.valuation η ≤ O.valuation (LaurentSeries.derivative ℚ u / u)) :
    IsIntegralForm2 1 (regularOff2 j) η v := by
  intro O hO
  obtain ⟨u, hu, hle⟩ := h O hO
  exact ⟨u, closure_pair_le_closure_regular_off e j hg hs x y hu, by rwa [pow_one]⟩

lemma valuation_rat_algebra_map_lt_one {O : ValuationSubring ℚ⸨X⸩} {v : AbsoluteValue ℚ ℝ}
    (hO : ∀ q, algebraMap ℚ ℚ⸨X⸩ q ∈ O ↔ v q ≤ 1) {q : ℚ} (hq : q ≠ 0) (h : v q < 1) :
    O.valuation (algebraMap ℚ ℚ⸨X⸩ q) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have h1 : O.valuation (algebraMap ℚ ℚ⸨X⸩ q⁻¹) ≤ 1 := by
    rw [map_inv₀, map_inv₀]
    exact inv_le_one_of_one_le₀ hc
  have h2 := (hO q⁻¹).1 ((O.valuation_le_one_iff _).1 h1)
  rw [map_inv₀] at h2
  have hWitness : 0 < v q := v.pos hq
  have := (inv_le_one₀ hWitness).1 h2
  linarith

end ExceptionalPlaceCoefficientLowerBound

theorem exceptional_coefficient_bound_holds : ExceptionalCoefficientReduction := by
  intro e loc regInput law two cof n hn a ha b B hF
  obtain ⟨R, hRBound, hRLogDivVarpiBound⟩ := e.compatibility3
  obtain ⟨c, t₀, hc0, hTBound⟩ := e.fieldData2
  obtain ⟨hLeibniz7, hD0⟩ := e.leibniz ℚ
  have hg2 : 2 ≤ 2 * n + 1 - n.gcd 4 := by
    have := Nat.gcd_le_left 4 hn
    omega
  set g := 2 * n + 1 - n.gcd 4 with hg
  set ap := max a 0 with hap
  have hapLt : ap < 1 := max_lt ha one_pos
  have hApNonneg : 0 ≤ ap := le_max_right _ _
  set K0 : ℝ := Real.log (small g) + Real.log 6 + Real.log n with hK0
  set C0 : ℝ := 5 + Real.log R + Real.log c + Real.log 8 + Real.log n with hCNonneg
  have hLogPos : 0 < Real.log 13 := Real.log_pos (by norm_num)
  have hden : 0 < 3 * (1 - ap) * Real.log 13 := by
    have : 0 < 1 - ap := by linarith
    positivity
  obtain ⟨j₁, hj₁⟩ := exists_nat_gt ((C0 + ap * K0 + B) / (3 * (1 - ap) * Real.log 13))
  obtain ⟨s, hsj⟩ : ∃ s : ℕ, s = j₁ + t₀ + 1 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = 13 ^ s := ⟨_, rfl⟩
  have hsLt : s < t := by rw [ht]; exact Nat.lt_pow_self (by norm_num)
  have htGe : 13 ≤ t := by rw [ht]; exact Nat.le_self_pow (by omega) 13
  have ht0Le : t₀ ≤ t := by omega
  have hLogT : Real.log t = s * Real.log 13 := by rw [ht]; push_cast; rw [Real.log_pow]
  have hStrictLt3 : C0 + ap * K0 + B < 3 * (1 - ap) * Real.log t := by
    rw [div_lt_iff₀ hden] at hj₁
    rw [hLogT]
    have : (j₁ : ℝ) ≤ s := by rw [hsj]; push_cast; linarith
    nlinarith
  have htMod : ((t : ℕ) : ℤ) % 12 = 1 := by
    have h := Int.ModEq.pow s (show (13 : ℤ) ≡ 1 [ZMOD 12] by decide)
    rw [one_pow] at h
    rw [ht]; push_cast; exact h
  set a' : ℚ := (3 * (t : ℚ) ^ 2 + 6 * t - 1) / (4 * ((t : ℚ) ^ 2 - 1)) with ha'
  obtain ⟨-, habs, hValBound, hSizeBound⟩ := e.rootData3 t a' htGe rfl
  have htQ : (13 : ℚ) ≤ t := by exact_mod_cast htGe
  have haNe : a' ≠ 0 := by
    rw [ha']
    exact div_ne_zero (ne_of_gt (by nlinarith)) (ne_of_gt (by nlinarith))
  have haSubNe : a' - 1 ≠ 0 := fun h => by rw [h, abs_zero] at hValBound; norm_num at hValBound
  obtain ⟨K, _, _, x, y, j, hDegBound, hyx, ⟨hjx, hyo, hyc, hbSq⟩, hMonicRel, hgen, hReduction⟩ :=
    cof n t a' hn htGe rfl
  have hs1 : ∃ s, (j s).order = 1 := ⟨x - algebraMap ℚ K a', by
    rw [map_sub, hjx, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyc
    exact hbSq hyc.symm
  have hJYNe : j y ≠ 0 := (map_ne_zero j).2 hy0
  set G : ℚ[X] := (sexticFamily (t : ℤ)).map (Int.castRingHom ℚ) with hG
  have hGEq : G = sexticFamily (t : ℚ) := by rw [hG, ExceptionalPlaceCoefficientLowerBound.map_sextic_family3]; simp
  have hGProp : IsSplitEvenHyperellipticPolynomial 2 G := by
    rw [hGEq]
    refine (e.extensionData ℚ (t : ℚ) (by norm_num)).1 ?_
    have h1 : (0 : ℚ) < t := by linarith
    have h2 : (0 : ℚ) < t + 1 := by linarith
    have h3 : (0 : ℚ) < 3 * t - 1 := by linarith
    have h4 : (0 : ℚ) < t - 3 := by linarith
    exact (mul_pos (mul_pos (mul_pos h1 h2) h3) h4).ne'
  have hYSqEval : y ^ 2 = aeval x G := by
    rw [hyx, hG, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]
  obtain ⟨hA, hSpec⟩ := e.scheme_geometric_inputs ℚ K g j (by omega) hgen hs1
  have htInt : (13 : ℤ) ≤ t := by exact_mod_cast htGe
  set M : ℤ := ((t : ℤ) + 1) * (3 * t - 1) * (t - 3) with hM
  have hMPos : 0 < M := mul_pos (mul_pos (by omega) (by omega)) (by omega)
  have hSmallPos : 0 < small g := Nat.factorial_pos _
  have hProdNe : (n : ℤ) * ((small g : ℤ) * M) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hn.ne') (mul_ne_zero (by exact_mod_cast hSmallPos.ne') hMPos.ne')
  obtain ⟨S, hS, hS0, hSBad⟩ := e.input_bound ℚ _ hProdNe
  have hS' : ∀ w ∉ S, HasSmoothIntegralModel g (regularOff2 j) w.1 := by
    intro w hw
    obtain ⟨hwn, hProdOne⟩ := ExceptionalPlaceCoefficientLowerBound.place_eq_one_of_mul_eq_one w n _ (hS w hw)
    obtain ⟨hSmallOne, hMOne⟩ := ExceptionalPlaceCoefficientLowerBound.place_eq_one_of_mul_eq_one w (small g) M hProdOne
    have h78Dvd : 78 ∣ small g := by
      unfold small
      refine Nat.dvd_factorial (by norm_num) ?_
      calc 78 ≤ 10 ^ 4 := by norm_num
        _ ≤ (4 * g + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    obtain ⟨q, hq⟩ : (78 : ℤ) ∣ (small g : ℤ) := by exact_mod_cast h78Dvd
    have hqOne := hSmallOne
    rw [hq] at hSmallOne
    have hSeventyEight := (ExceptionalPlaceCoefficientLowerBound.place_eq_one_of_mul_eq_one w 78 q hSmallOne).1
    have hSixThirteen := ExceptionalPlaceCoefficientLowerBound.place_eq_one_of_mul_eq_one w 6 13 (by norm_num at hSeventyEight ⊢; exact hSeventyEight)
    have htOne : w (((t : ℕ) : ℤ) : ℚ) = 1 := by
      have h13 := hSixThirteen.2
      rw [ht]; push_cast; rw [map_pow]; norm_num at h13; rw [h13, one_pow]
    have hProdValOne : w (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3)))
        = 1 := by
      have hProdEq : (6 * (n : ℚ) * ((t : ℚ) * ((t : ℚ) + 1) * (3 * (t : ℚ) - 1) * ((t : ℚ) - 3))) =
          ((6 : ℤ) : ℚ) * ((n : ℤ) : ℚ) * ((((t : ℕ) : ℤ) : ℚ) * ((M : ℤ) : ℚ)) := by
        rw [hM]; push_cast; ring
      rw [hProdEq, map_mul, map_mul, map_mul, hSixThirteen.1, hwn, htOne, hMOne]; norm_num
    rw [Int.cast_natCast] at hqOne
    exact hSpec w hqOne (hReduction w hProdValOne)
  have hFApplied := @hF ℚ ℚ _ _ _ _ (Algebra.id ℚ) (by simp) (regularOff2 j) S hA hS' 1 one_pos
  set sc : ℚ := (t : ℚ) / (c * n) with hScDef
  have hcPos : (0 : ℚ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hnPos : (0 : ℚ) < n := by exact_mod_cast hn
  have hScaleNe : sc ≠ 0 := (div_pos (by linarith) (mul_pos hcPos hnPos)).ne'
  set p0 : ℚ[X] := C sc * (X - 1) with hp0
  set θ := j (aeval x (C (R : ℚ)) / y) with hθ
  set θ' := j (aeval x (C (R : ℚ) * X) / y) with hInt2
  set theta := j (aeval x p0 / y) with hEta
  have hThetaEq : θ = algebraMap ℚ ℚ⸨X⸩ R / j y := by
    rw [hθ, map_div₀, aeval_C, AlgHom.commutes]
  have hThetaPrimeEq : θ' = algebraMap ℚ ℚ⸨X⸩ R * j x / j y := by
    rw [hInt2, map_div₀, map_mul, aeval_C, aeval_X, map_mul, AlgHom.commutes]
  have hEtaEq5 : theta = algebraMap ℚ ℚ⸨X⸩ sc *
      (algebraMap ℚ ℚ⸨X⸩ (a' - 1) + HahnSeries.single 1 1) / j y := by
    rw [hEta, hp0, map_div₀, map_mul, aeval_C, map_sub, aeval_X, map_one, map_mul,
      AlgHom.commutes, map_sub, map_one, hjx, (algebraMap ℚ ℚ⸨X⸩).map_sub a' 1,
      (algebraMap ℚ ℚ⸨X⸩).map_one]
    ring
  obtain ⟨hR1, hROrder, hRCoeff⟩ := ExceptionalPlaceCoefficientLowerBound.algebraMap_order_coeff (q := (R : ℚ)) (by exact_mod_cast hRBound)
  obtain ⟨hx1, hx2, hx3⟩ := ExceptionalPlaceCoefficientLowerBound.shifted_variable_order_coeff haNe
  obtain ⟨hzOrder, hz2, hz3⟩ := ExceptionalPlaceCoefficientLowerBound.shifted_variable_order_coeff haSubNe
  obtain ⟨hSupport, hSecondBound, hIterBound⟩ := ExceptionalPlaceCoefficientLowerBound.algebraMap_order_coeff hScaleNe
  have hThetaCoeff : θ.coeff 0 = R / hDegBound := by
    rw [hThetaEq, (ExceptionalPlaceCoefficientLowerBound.div_order_zero_coeff hR1 hJYNe hROrder hyo).2.2, hRCoeff, hyc]
  have hThetaCoeffZero : θ'.coeff 0 = R * a' / hDegBound := by
    obtain ⟨m1, hOrdZero2, hCoeffEq45⟩ := ExceptionalPlaceCoefficientLowerBound.mul_order_zero_coeff hR1 hx1 hROrder hx2
    rw [hThetaPrimeEq, hjx, (ExceptionalPlaceCoefficientLowerBound.div_order_zero_coeff m1 hJYNe hOrdZero2 hyo).2.2, hCoeffEq45, hRCoeff, hx3, hyc]
  have hCoeffZero : theta.coeff 0 = sc * (a' - 1) / hDegBound := by
    obtain ⟨m1, hOrdZero2, hCoeffEq45⟩ := ExceptionalPlaceCoefficientLowerBound.mul_order_zero_coeff hSupport hzOrder hSecondBound hz2
    rw [hEtaEq5, (ExceptionalPlaceCoefficientLowerBound.div_order_zero_coeff m1 hJYNe hOrdZero2 hyo).2.2, hCoeffEq45, hIterBound, hz3, hyc]
  have hEtaCoeffNe : theta.coeff 0 ≠ 0 := by
    rw [hCoeffZero]; exact div_ne_zero (mul_ne_zero hScaleNe haSubNe) hbSq
  have hLinearDeg : ∀ p : ℚ[X], p.natDegree ≤ 1 → IsPluriform2 1 (regularOff2 j) (j (aeval x p / y)) :=
    fun p hp => ExceptionalPlaceCoefficientLowerBound.isPluriform_of_low_degree e loc j hgen hs1 G p x y a' hjx hy0 hYSqEval hGProp hp
  have hEtaEmbeddings : ∀ σ : ℚ →+* ℂ, HasUnitMass2 1 (regularOff2 j) theta σ := by
    intro σ
    refine regInput ℚ K g G p0 x y a' hDegBound j σ hgen ⟨hjx, hyo, hyc, hbSq⟩ hYSqEval ?_
    have hps : p0.map σ = C ((n : ℂ)⁻¹) * (C ((t : ℂ) / c) * (X - 1)) := by
      rw [hp0, hScDef, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, map_div₀, map_mul, map_natCast, map_natCast, map_natCast,
        ← mul_assoc, ← C_mul]
      congr 2
      ring
    have hGMap : G.map σ = sexticFamily (t : ℂ) := by
      rw [hGEq, ExceptionalPlaceCoefficientLowerBound.map_sextic_family3, map_natCast]
    rw [hMonicRel, hps, hGMap, law.1 _ _ _ (inv_ne_zero (by exact_mod_cast hn.ne'))]
    have h1 : ‖(n : ℂ)⁻¹‖ₑ = (n : ℝ≥0∞)⁻¹ := by
      rw [enorm_inv (by exact_mod_cast hn.ne'), enorm_eq_nnnorm, Complex.nnnorm_natCast,
        ENNReal.coe_natCast]
    have h2 : (n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)
    calc _ = 4 * mass2 (C ((t : ℂ) / c) * (X - 1)) (sexticFamily (t : ℂ)) *
          ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) ^ 2 := by rw [h1]; push_cast; ring
      _ ≤ 1 := by rw [h2, one_pow, mul_one]; exact hTBound t ht0Le
  let deriv : ℚ⸨X⸩ →+ ℚ⸨X⸩ := (LaurentSeries.derivative ℚ).toAddMonoidHom
  have hLeibniz : ∀ u v : ℚ⸨X⸩, deriv (u * v) = u * deriv v + v * deriv u := by
    intro u v
    have := hLeibniz7.leibniz u v
    rw [hD0, hD0, hD0, smul_eq_mul, smul_eq_mul] at this
    exact this
  have hJXVal : deriv (j x) = 1 := by rw [hjx]; exact ExceptionalPlaceCoefficientLowerBound.derivative_shifted_variable_eq_one a'
  have hint : ∀ v : FinitePlace ℚ, (v a' < 1 → IsIntegralForm2 1 (regularOff2 j) θ v.1) ∧
      IsIntegralForm2 1 (regularOff2 j) θ' v.1 := by
    intro v
    refine ⟨fun hWitness => ExceptionalPlaceCoefficientLowerBound.integral_form_of_log_derivative_bound e j hgen hs1 x y θ v.1 fun O hO => ?_,
      ExceptionalPlaceCoefficientLowerBound.integral_form_of_log_derivative_bound e j hgen hs1 x y θ' v.1 fun O hO => ?_⟩
    · have hl := (ExceptionalPlaceCoefficientLowerBound.valuation_bounds_of_leibniz hRLogDivVarpiBound deriv hLeibniz O (t : ℤ) (j x) (j y) htMod hJYNe
        (by rw [← map_pow, hyx, ExceptionalPlaceCoefficientLowerBound.algHom_aeval_int])).2
        (ExceptionalPlaceCoefficientLowerBound.valuation_param_eq_one_of_ratio_lt_one2 O t htGe a' rfl (ExceptionalPlaceCoefficientLowerBound.valuation_rat_algebra_map_lt_one hO haNe hWitness))
      rw [hJXVal, mul_one] at hl
      rw [hThetaEq, map_natCast]
      exact hl
    · have hl := (ExceptionalPlaceCoefficientLowerBound.valuation_bounds_of_leibniz hRLogDivVarpiBound deriv hLeibniz O (t : ℤ) (j x) (j y) htMod hJYNe
        (by rw [← map_pow, hyx, ExceptionalPlaceCoefficientLowerBound.algHom_aeval_int])).1
      rw [hJXVal, mul_one] at hl
      rw [hThetaPrimeEq, map_natCast]
      exact hl
  have hb := two ℚ (regularOff2 j) (fun _ => theta) θ θ' hDegBound a' R _ hbSq hRBound
    (fun v => ⟨hLinearDeg p0 (by rw [hp0]; compute_degree!), hEtaCoeffNe, fun σ _ => hEtaEmbeddings σ⟩)
    (hLinearDeg _ (by compute_degree!)) (hLinearDeg _ (by compute_degree!)) hThetaCoeff hThetaCoeffZero hint hFApplied
  have hCoeffMul : theta.coeff 0 * hDegBound = sc * (a' - 1) := by rw [hCoeffZero, div_mul_cancel₀ _ hbSq]
  simp only [hCoeffMul, Nat.cast_one, one_mul, Module.finrank_self, Rat.numberField_discr,
    Int.cast_one, abs_one, Real.log_one, mul_zero, add_zero, Fintype.sum_unique,
    ExceptionalPlaceCoefficientLowerBound.rat_infinite_place_mult_eq_one2, Rat.infinitePlace_apply] at hb
  have hc : (0 : ℝ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htReal : (13 : ℝ) ≤ t := by exact_mod_cast htGe
  have htPos : (0 : ℝ) < t := by linarith only [htReal]
  have hPosLogA : log⁺ ((|a'| : ℚ) : ℝ) = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [Rat.cast_abs, abs_abs]; exact_mod_cast habs)
  have hlg : Real.log t - (Real.log 8 + Real.log c + Real.log n) ≤
      Real.log ((|sc * (a' - 1)| : ℚ) : ℝ) := by
    have hEighth : ((1 / 8 : ℚ) : ℝ) ≤ ((|a' - 1| : ℚ) : ℝ) := Rat.cast_le.2 hValBound
    have hx : (t : ℝ) / (8 * c * n) ≤ ((|sc * (a' - 1)| : ℚ) : ℝ) := by
      rw [show (|sc * (a' - 1)| : ℚ) = sc * |a' - 1| by
        rw [abs_mul, abs_of_pos (by rw [hScDef]; positivity : (0 : ℚ) < sc)]]
      push_cast at hEighth ⊢
      rw [hScDef]
      push_cast
      calc (t : ℝ) / (8 * c * n) = t / (c * n) * (1 / 8) := by field_simp
        _ ≤ t / (c * n) * |(a' : ℝ) - 1| := by gcongr
    have := Real.log_le_log (by positivity) hx
    rwa [Real.log_div htPos.ne' (by positivity), Real.log_mul (by positivity) hnR.ne',
      Real.log_mul (by norm_num) hc.ne'] at this
  have hSmallReal : (0 : ℝ) < small g := by exact_mod_cast hSmallPos
  obtain ⟨hLogBound, hLogUpper⟩ := ExceptionalPlaceCoefficientLowerBound.log_cubic_le_of_ge_thirteen htReal
  have hnn : (((n : ℤ) * ((small g : ℤ) * M) : ℤ) : ℝ) =
      (n : ℝ) * ((small g : ℝ) * (((t : ℝ) + 1) * (3 * t - 1) * (t - 3))) := by
    rw [hM]; push_cast; ring
  have hps : primeSum2 (S : Set (FinitePlace ℚ)) ≤ K0 + 3 * Real.log t := by
    have h := hSBad
    rw [Module.finrank_self, Nat.cast_one, one_mul, hnn,
      abs_of_pos (mul_pos hnR (mul_pos hSmallReal hLogBound)), Real.log_mul hnR.ne' (mul_pos hSmallReal hLogBound).ne',
      Real.log_mul hSmallReal.ne' hLogBound.ne'] at h
    rw [hK0]; linarith only [h, hLogUpper]
  rw [hPosLogA, sub_zero] at hb
  exact ExceptionalPlaceCoefficientLowerBound.false_of_incompatible_height_bounds3 hap hS0 hps hStrictLt3
    (by linarith only [hb, hSizeBound, hlg, hCNonneg])

end ArithmeticCore.MilnorWood2.Algebra3
