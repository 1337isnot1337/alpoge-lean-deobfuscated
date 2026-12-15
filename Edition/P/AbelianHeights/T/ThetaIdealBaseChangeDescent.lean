/- Reading edition
Shows the theta relation ideal and its specializations are compatible with finite number
field extensions, builds the induced map of ratio fields, and descends algebraic linear
relations among theta ratios back to the base field.
-/

module
public import P.AbelianHeights.T.ThetaFunctionFieldDescent
public import P.AbelianHeights.T.ThetaFunctionFieldRealization
public import P.AbelianHeights.A.AnalyticThetaPolynomialEvaluation
public import P.AbelianHeights.A.AnalyticZeroSetsAreNull
public import P.AbelianHeights.T.ThetaSeriesAnalyticExpansion
public import P.AbelianHeights.T.ThetaDifferentiableAlongLines
public import P.AbelianHeights.T.ThetaIdealPrimality
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MeasureTheory

private lemma twisted_ideal_refl_eq_theta_ideal {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) :
    thetaRelationIdeal2 L i τ M (Equiv.refl _) (fun _ => 1) = thetaRelationIdeal L i τ M := by
  unfold thetaRelationIdeal2 thetaRelationIdeal
  congr 2
  funext c z
  simp

private lemma product_compatibility_of_ker_eq {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {L : Type} [Field L] {i : L →+* ℂ} {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} (hρ : isThetaRealization L i τ M F ρ) :
    ThetaFunctionField.AnalyticThetaCone i τ ρ :=
  ⟨hρ, fun c => differentiableOn_univ.mp (analyticOnNhd_theta_series2 g M τ hτ c).differentiableOn,
    theta_poly_analytic_consequence analyticOnNhd_theta_series2 analytic_zero_set_null g M τ hτ L i⟩

section Lift

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L L' : Type} [Field L] [Field L']
  [Algebra L L'] {i : L →+* ℂ} {i' : L' →+* ℂ} {F F' : Type} [Field F] [Field F'] [Algebra L F]
  [Algebra L' F'] {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F}
  {ρ' : MvPolynomial (ThetaCharacteristic g M) L' →ₐ[L'] F'}

private lemma eval_map_base_change_eq (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (ThetaCharacteristic g M) L) (z : Fin g → ℂ) :
    ThetaFunctionField.thetaPolynomialEval2 i' τ (MvPolynomial.map (algebraMap L L') P) z =
      ThetaFunctionField.thetaPolynomialEval2 i τ P z := by
  simp only [ThetaFunctionField.thetaPolynomialEval2, evalThetaPolynomial, MvPolynomial.eval₂_map, hi]

private lemma map_mem_theta_ideal_iff (hi : i'.comp (algebraMap L L') = i)
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    MvPolynomial.map (algebraMap L L') P ∈ thetaRelationIdeal L' i' τ M ↔
      P ∈ thetaRelationIdeal L i τ M := by
  simp only [thetaRelationIdeal, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map,
    RingHom.comp_assoc, hi]

private lemma specialization_map_eq_zero_iff (hi : i'.comp (algebraMap L L') = i)
    (hρ : isThetaRealization L i τ M F ρ) (hOneLe43 : isThetaRealization L' i' τ M F' ρ')
    (P : MvPolynomial (ThetaCharacteristic g M) L) :
    ρ' (MvPolynomial.map (algebraMap L L') P) = 0 ↔ ρ P = 0 := by
  rw [← RingHom.mem_ker, ← RingHom.mem_ker, show RingHom.ker ρ' = _ from hOneLe43,
    show RingHom.ker ρ = _ from hρ]
  exact map_mem_theta_ideal_iff hi P

private def liftRatioValue (hM : 0 < M) (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F)
    (ρ' : MvPolynomial (ThetaCharacteristic g M) L' →ₐ[L'] F') (k : thetaFunctionField hM ρ) : F' :=
  ρ' (MvPolynomial.map (algebraMap L L') (ThetaFunctionField.exists_fraction_repr2 k).choose) /
    ρ' (MvPolynomial.map (algebraMap L L') (ThetaFunctionField.exists_fraction_repr2 k).choose_spec.choose)

private lemma lift_ratio_value_eq_div {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : isThetaRealization L i τ M F ρ) (hOneLe43 : isThetaRealization L' i' τ M F' ρ')
    (k : thetaFunctionField hM ρ) {P Q : MvPolynomial (ThetaCharacteristic g M) L} (hQ : ρ Q ≠ 0)
    (hk : (k : F) = ρ P / ρ Q) :
    liftRatioValue hM ρ ρ' k = ρ' (MvPolynomial.map (algebraMap L L') P) /
      ρ' (MvPolynomial.map (algebraMap L L') Q) := by
  unfold liftRatioValue
  generalize_proofs h
  obtain ⟨hChoiceSpec, hk₀⟩ := h.choose_spec.choose_spec
  have hChoiceNot := (specialization_map_eq_zero_iff hi hρ hOneLe43 h.choose_spec.choose).not.mpr hChoiceSpec
  have hQ' := (specialization_map_eq_zero_iff hi hρ hOneLe43 Q).not.mpr hQ
  rw [div_eq_div_iff hChoiceNot hQ']
  have h1 : ρ (h.choose * Q - P * h.choose_spec.choose) = 0 := by
    have h2 := hk₀.symm.trans hk
    rw [div_eq_div_iff hChoiceSpec hQ] at h2
    rw [map_sub, map_mul, map_mul, h2, sub_self]
  have h3 := (specialization_map_eq_zero_iff hi hρ hOneLe43 _).mpr h1
  simp only [map_sub, map_mul, sub_eq_zero] at h3
  exact h3

private def generatedFieldBaseChange {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : isThetaRealization L i τ M F ρ) (hOneLe43 : isThetaRealization L' i' τ M F' ρ') :
    thetaFunctionField hM ρ →+* F' where
  toFun := liftRatioValue hM ρ ρ'
  map_one' := by
    change liftRatioValue hM ρ ρ' 1 = 1
    rw [lift_ratio_value_eq_div hi hρ hOneLe43 1 (P := 1) (Q := 1) (by simp) (by simp)]
    simp
  map_mul' a b := by
    change liftRatioValue hM ρ ρ' (a * b) = liftRatioValue hM ρ ρ' a * liftRatioValue hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := ThetaFunctionField.exists_fraction_repr2 a
    obtain ⟨P', Q', hQ', hb⟩ := ThetaFunctionField.exists_fraction_repr2 b
    rw [lift_ratio_value_eq_div hi hρ hOneLe43 a hQ ha, lift_ratio_value_eq_div hi hρ hOneLe43 b hQ' hb,
      lift_ratio_value_eq_div hi hρ hOneLe43 (a * b) (P := P * P') (Q := Q * Q') (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_mul, ha, hb, map_mul, map_mul, mul_div_mul_comm])]
    simp only [map_mul, mul_div_mul_comm]
  map_zero' := by
    change liftRatioValue hM ρ ρ' 0 = 0
    rw [lift_ratio_value_eq_div hi hρ hOneLe43 0 (P := 0) (Q := 1) (by simp) (by simp)]
    simp
  map_add' a b := by
    change liftRatioValue hM ρ ρ' (a + b) = liftRatioValue hM ρ ρ' a + liftRatioValue hM ρ ρ' b
    obtain ⟨P, Q, hQ, ha⟩ := ThetaFunctionField.exists_fraction_repr2 a
    obtain ⟨P', Q', hQ', hb⟩ := ThetaFunctionField.exists_fraction_repr2 b
    have hQNot := (specialization_map_eq_zero_iff hi hρ hOneLe43 Q).not.mpr hQ
    have hQPrimeNot := (specialization_map_eq_zero_iff hi hρ hOneLe43 Q').not.mpr hQ'
    rw [lift_ratio_value_eq_div hi hρ hOneLe43 a hQ ha, lift_ratio_value_eq_div hi hρ hOneLe43 b hQ' hb,
      lift_ratio_value_eq_div hi hρ hOneLe43 (a + b) (P := P * Q' + P' * Q) (Q := Q * Q')
        (by simpa using mul_ne_zero hQ hQ')
        (by rw [IntermediateField.coe_add, ha, hb, div_add_div _ _ hQ hQ']; simp only [map_add,
          map_mul]; ring),
      div_add_div _ _ hQNot hQPrimeNot]
    simp only [map_add, map_mul]
    ring

private lemma lift_hom_algebra_map {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : isThetaRealization L i τ M F ρ) (hOneLe43 : isThetaRealization L' i' τ M F' ρ') (a : L) :
    generatedFieldBaseChange (hM := hM) hi hρ hOneLe43 (algebraMap L (thetaFunctionField hM ρ) a) =
      algebraMap L' F' (algebraMap L L' a) := by
  change liftRatioValue hM ρ ρ' _ = _
  rw [lift_ratio_value_eq_div hi hρ hOneLe43 _ (P := C a) (Q := 1) (by simp) (by simp [MvPolynomial.algHom_C])]
  simp [MvPolynomial.algHom_C]

private lemma lift_hom_coordinate_ratio {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : isThetaRealization L i τ M F ρ) (hOneLe43 : isThetaRealization L' i' τ M F' ρ') (c : ThetaCharacteristic g M)
    (hx : ρ (X c) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈ thetaFunctionField hM ρ) :
    generatedFieldBaseChange (hM := hM) hi hρ hOneLe43 ⟨_, hx⟩ =
      ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) := by
  change liftRatioValue hM ρ ρ' _ = _
  by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) : MvPolynomial (ThetaCharacteristic g M) L) = 0
  · have hZeroMem := (specialization_map_eq_zero_iff hi hρ hOneLe43 _).mpr h0
    rw [MvPolynomial.map_X] at hZeroMem
    rw [lift_ratio_value_eq_div hi hρ hOneLe43 _ (P := 0) (Q := 1) (by simp) (by simp [h0]), hZeroMem]
    simp
  · rw [lift_ratio_value_eq_div hi hρ hOneLe43 _ h0 rfl]
    simp only [MvPolynomial.map_X]

private lemma lift_hom_mem_ratio_field {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : isThetaRealization L i τ M F ρ) (hOneLe43 : isThetaRealization L' i' τ M F' ρ')
    (k : thetaFunctionField hM ρ) : generatedFieldBaseChange hi hρ hOneLe43 k ∈ thetaFunctionField hM ρ' := by
  obtain ⟨x, hx⟩ := k
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    have h := lift_hom_coordinate_ratio (hM := hM) hi hρ hOneLe43 c (IntermediateField.subset_adjoin L _ ⟨c, rfl⟩)
    have hmem : ρ' (X c) / ρ' (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ∈
        thetaFunctionField hM ρ' := IntermediateField.subset_adjoin L' _ ⟨c, rfl⟩
    rw [← h] at hmem
    exact hmem
  | algebraMap a =>
    rw [show (⟨algebraMap L F a, _⟩ : thetaFunctionField hM ρ) =
      algebraMap L (thetaFunctionField hM ρ) a from rfl, lift_hom_algebra_map hi hρ hOneLe43]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [show (⟨x + y, _⟩ : thetaFunctionField hM ρ) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add]
    exact add_mem ihx ihy
  | inv x hx ih =>
    rw [show (⟨x⁻¹, _⟩ : thetaFunctionField hM ρ) = (⟨x, hx⟩)⁻¹ from rfl, map_inv₀]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [show (⟨x * y, _⟩ : thetaFunctionField hM ρ) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul]
    exact mul_mem ihx ihy

private def ratioFieldHom {hM : 0 < M} (hi : i'.comp (algebraMap L L') = i)
    (hρ : isThetaRealization L i τ M F ρ) (hOneLe43 : isThetaRealization L' i' τ M F' ρ') :
    thetaFunctionField hM ρ →+* thetaFunctionField hM ρ' :=
  (generatedFieldBaseChange hi hρ hOneLe43).codRestrict _ (lift_hom_mem_ratio_field hi hρ hOneLe43)

private lemma ratio_field_hom_ae_eval_eq {hM : 0 < M} (hτ : sourceSiegel τ)
    (hi : i'.comp (algebraMap L L') = i)
    (hρ : isThetaRealization L i τ M F ρ) (hOneLe43 : isThetaRealization L' i' τ M F' ρ')
    (k : thetaFunctionField hM ρ) :
    ∀ᵐ z, ThetaFunctionField.realizeFieldElement i' τ ρ' ((ratioFieldHom hi hρ hOneLe43 k : _) : F') z =
      ThetaFunctionField.realizeFieldElement i τ ρ (k : F) z := by
  obtain ⟨P, Q, hQ, hk⟩ := ThetaFunctionField.exists_fraction_repr2 k
  have hQ' := (specialization_map_eq_zero_iff hi hρ hOneLe43 Q).not.mpr hQ
  have h1 := ThetaFunctionField.eventually_realize_eq_div (product_compatibility_of_ker_eq hτ hρ) hQ hk
  have h2 := ThetaFunctionField.eventually_realize_eq_div (product_compatibility_of_ker_eq hτ hOneLe43) hQ'
    (k := ((ratioFieldHom hi hρ hOneLe43 k : _) : F')) (lift_ratio_value_eq_div hi hρ hOneLe43 k hQ hk)
  refine ThetaFunctionField.ae_of_eventually_conullOpen ?_
  filter_upwards [h1, h2] with z hzFirst hz2
  rw [hz2.2, hzFirst.2, eval_map_base_change_eq hi, eval_map_base_change_eq hi]

end Lift

private lemma exists_algebraic_relation_descent {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [CharZero K] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional K K'] [Algebra.IsAlgebraic L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    {n : ℕ} (r : Fin n → K) (e' : Fin n → K') (halg : ∀ j, IsAlgebraic L' (e' j)) (hNonzero : e' ≠ 0)
    (hsum : ∑ j, e' j * algebraMap K K' (r j) = 0) :
    ∃ e : Fin n → K, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧ ∑ j, e j * r j = 0 := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  obtain ⟨j₀, hjNe⟩ := Function.ne_iff.mp hNonzero
  have hAlgebraic : ∀ j, IsAlgebraic L (e' j) := fun j => (halg j).restrictScalars L
  have hint : ∀ j, IsIntegral L ((e' j₀)⁻¹ * e' j) := fun j =>
    isAlgebraic_iff_isIntegral.mp ((IsAlgebraic.inv_iff.mpr (hAlgebraic j₀)).mul (hAlgebraic j))
  refine ⟨fun j => Algebra.trace K K' ((e' j₀)⁻¹ * e' j),
    fun j => (Algebra.isIntegral_trace (hint j)).isAlgebraic, ?_, ?_⟩
  · intro h
    have h1 := congr_fun h j₀
    simp only [inv_mul_cancel₀ hjNe, Pi.zero_apply] at h1
    rw [← map_one (algebraMap K K'), Algebra.trace_algebraMap, nsmul_eq_mul, mul_one,
      Nat.cast_eq_zero] at h1
    exact Module.finrank_pos.ne' h1
  · have h1 : ∑ j, Algebra.trace K K' ((e' j₀)⁻¹ * e' j) * r j =
        Algebra.trace K K' ((e' j₀)⁻¹ * ∑ j, e' j * algebraMap K K' (r j)) := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, ← smul_eq_mul (r j), ← LinearMap.map_smul, Algebra.smul_def]
      ring_nf
    rw [h1, hsum, mul_zero, map_zero]

private lemma finite_dimensional_of_adjoin_range {L L' K K' : Type} [Field L] [Field L'] [Field K]
    [Field K'] [Algebra L L'] [Algebra L K] [Algebra L' K'] [Algebra K K']
    [FiniteDimensional L L']
    (hΦ : ∀ a, algebraMap K K' (algebraMap L K a) = algebraMap L' K' (algebraMap L L' a))
    (htop : ∀ y : K', y ∈ IntermediateField.adjoin K (Set.range (algebraMap L' K'))) :
    FiniteDimensional K K' := by
  let _ : Algebra L K' := ((algebraMap L' K').comp (algebraMap L L')).toAlgebra
  have : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun a => (hΦ a).symm
  let b := Module.finBasis L L'
  let T := IntermediateField.adjoin K (Set.range fun k => algebraMap L' K' (b k))
  have : FiniteDimensional K T := IntermediateField.finiteDimensional_adjoin fun x hx => by
    obtain ⟨k, rfl⟩ := hx
    exact ((Algebra.IsIntegral.isIntegral (R := L) (b k)).algebraMap).tower_top
  have hle : IntermediateField.adjoin K (Set.range (algebraMap L' K')) ≤ T := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul, ← hΦ]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩)
  have hT : T = ⊤ := eq_top_iff.mpr fun y _ => hle (htop y)
  have : FiniteDimensional K (⊤ : IntermediateField K K') := hT ▸ inferInstance
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

private lemma exists_extension_with_primitive_root (L : Type) [Field L] [NumberField L] (i : L →+* ℂ)
    (N : ℕ) [NeZero N] :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L')
      (_ : FiniteDimensional L L') (i' : L' →+* ℂ),
      i'.comp (algebraMap L L') = i ∧ ∃ ζ : L', IsPrimitiveRoot ζ N := by
  let _ : Algebra L ℂ := i.toAlgebra
  have : FiniteDimensional L (CyclotomicField N L) :=
    IsCyclotomicExtension.finiteDimensional {N} L (CyclotomicField N L)
  let φ : CyclotomicField N L →ₐ[L] ℂ := IsAlgClosed.lift
  exact ⟨CyclotomicField N L, inferInstance, inferInstance, inferInstance, inferInstance,
    φ.toRingHom, RingHom.ext fun a => φ.commutes a,
    IsCyclotomicExtension.zeta N L _, IsCyclotomicExtension.zeta_spec N L _⟩

private lemma exists_specialization_of_prime {g : ℕ} (L : Type) [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (hP : (thetaRelationIdeal L i τ M).IsPrime) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra L F)
      (ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F), isThetaRealization L i τ M F ρ := by
  have := hP
  refine ⟨FractionRing (MvPolynomial (ThetaCharacteristic g M) L ⧸ thetaRelationIdeal L i τ M),
    inferInstance, inferInstance,
    (IsScalarTower.toAlgHom L (MvPolynomial (ThetaCharacteristic g M) L ⧸ thetaRelationIdeal L i τ M)
      (FractionRing (MvPolynomial (ThetaCharacteristic g M) L ⧸ thetaRelationIdeal L i τ M))).comp
      (Ideal.Quotient.mkₐ L (thetaRelationIdeal L i τ M)), ?_⟩
  show RingHom.ker _ = _
  ext P
  rw [RingHom.mem_ker, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', Ideal.Quotient.mkₐ_eq_mk,
    IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

private lemma algebraic_relation_of_ae_vanishing {g M : ℕ} (hM : 0 < M) (hLevelSpec3 : AnalyticRelationsDescend g M hM)
    (hMSecondSpec : ComplexThetaIdealInBaseChange g M) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    {L : Type} [Field L] [NumberField L] {i : L →+* ℂ} {y : ThetaCharacteristic g M → L}
    (hy : isScaledEmbedding i (thetaConstant M τ) y) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (ThetaCharacteristic g M) L →ₐ[L] F} (hρ : isThetaRealization L i τ M F ρ)
    {L' : Type} [Field L'] [NumberField L'] [Algebra L L'] [FiniteDimensional L L']
    {i' : L' →+* ℂ} (hi : i'.comp (algebraMap L L') = i)
    (hζ : ∃ ζ : L', IsPrimitiveRoot ζ (M ^ 2)) {F' : Type} [Field F'] [Algebra L' F']
    {ρ' : MvPolynomial (ThetaCharacteristic g M) L' →ₐ[L'] F'} (hOneLe43 : isThetaRealization L' i' τ M F' ρ')
    {n : ℕ} (r : Fin n → thetaFunctionField hM ρ) (c : Fin n → ℂ) (hc : c ≠ 0)
    (hz : ∀ᵐ z, ∑ j, c j * evalFieldElement i τ (Equiv.refl _) (fun _ => 1) ρ
      ((r j : thetaFunctionField hM ρ) : F) z = 0) :
    ∃ e : Fin n → thetaFunctionField hM ρ, (∀ j, IsAlgebraic L (e j)) ∧ e ≠ 0 ∧
      ∑ j, e j * r j = 0 := by
  have hy' : isScaledEmbedding i' (thetaConstant M τ) (algebraMap L L' ∘ y) := by
    obtain ⟨κ, hκ⟩ := hy
    exact ⟨κ, by rw [hκ, ← hi]; rfl⟩
  have hLevelEq : thetaIdealDefinedOver L' i' τ M := by
    refine le_antisymm ?_ (hMSecondSpec τ hτ L' i' _ hy' hζ)
    rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap]
    simp only [thetaRelationIdeal, RingHom.mem_ker, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_map, RingHom.comp_id] at hP ⊢
    exact hP
  have hz' : ∀ᵐ z, ∑ j, c j * evalFieldElement i' τ (Equiv.refl _) (fun _ => 1) ρ'
      ((ratioFieldHom hi hρ hOneLe43 (r j) : thetaFunctionField hM ρ') : F') z = 0 := by
    have hAeAll := ae_all_iff.mpr fun j => ratio_field_hom_ae_eval_eq hτ hi hρ hOneLe43 (r j)
    filter_upwards [hz, hAeAll] with z hzFirst hz2
    simp only [ThetaFunctionField.realizeFieldElement] at hz2
    simp only [hz2]
    exact hzFirst
  have hKerEq : RingHom.ker ρ' = thetaRelationIdeal2 L' i' τ M (Equiv.refl _) (fun _ => 1) := by
    rw [twisted_ideal_refl_eq_theta_ideal]
    exact hOneLe43
  obtain ⟨e', halg, hNonzero, hsum⟩ := hLevelSpec3 τ hτ L' i' _ hy' hLevelEq F' ρ' hOneLe43 i' τ (Equiv.refl _)
    (fun _ => 1) hτ (fun _ => norm_one) hKerEq n (fun j => ratioFieldHom hi hρ hOneLe43 (r j)) c hc hz'
  let _ : Algebra (thetaFunctionField hM ρ) (thetaFunctionField hM ρ') :=
    (ratioFieldHom hi hρ hOneLe43).toAlgebra
  have hΦ : ∀ a, algebraMap (thetaFunctionField hM ρ) (thetaFunctionField hM ρ')
      (algebraMap L (thetaFunctionField hM ρ) a) =
      algebraMap L' (thetaFunctionField hM ρ') (algebraMap L L' a) := fun a =>
    Subtype.ext (lift_hom_algebra_map hi hρ hOneLe43 a)
  have htop : ∀ y : thetaFunctionField hM ρ', y ∈ IntermediateField.adjoin
      (thetaFunctionField hM ρ) (Set.range (algebraMap L' (thetaFunctionField hM ρ'))) := by
    rintro ⟨x, hx⟩
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨c, rfl⟩ := hx
      convert IntermediateField.algebraMap_mem _
        (⟨_, IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩ : thetaFunctionField hM ρ) using 1
      exact Subtype.ext (lift_hom_coordinate_ratio hi hρ hOneLe43 c _).symm
    | algebraMap a => exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    | add x y hx hy ihx ihy => exact add_mem ihx ihy
    | inv x hx ih => exact inv_mem ih
    | mul x y hx hy ihx ihy => exact mul_mem ihx ihy
  have := finite_dimensional_of_adjoin_range hΦ htop
  have : CharZero (thetaFunctionField hM ρ) :=
    charZero_of_injective_algebraMap (algebraMap L (thetaFunctionField hM ρ)).injective
  exact exists_algebraic_relation_descent hΦ r e' halg hNonzero hsum

theorem theta_ratio_relations_assembly : ThetaConclusionAssembly := by
  intro hGenAll hAuxArg g
  obtain ⟨M₁, hM₁, hLevelSpec3⟩ := hGenAll g
  obtain ⟨M₂, hM₂, hMSecondSpec⟩ := hAuxArg g
  refine ⟨Nat.lcm M₁ M₂, Nat.lcm_pos hM₁ hM₂,
    fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ n r c hc hz => ?_⟩
  have : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  obtain ⟨L', _, _, _, _, i', hi, hζ⟩ := exists_extension_with_primitive_root L i (M ^ 2)
  obtain ⟨F', _, _, ρ', hOneLe43⟩ := exists_specialization_of_prime L' i' τ M
    (theta_ideal_prime_of_differentiable theta_differentiable_line g M L' i' τ hτ)
  exact algebraic_relation_of_ae_vanishing hM (hLevelSpec3 M hM ((Nat.dvd_lcm_left M₁ M₂).trans hdvd))
    (hMSecondSpec M hM ((Nat.dvd_lcm_right M₁ M₂).trans hdvd)) hτ hy hρ hi hζ hOneLe43 r c hc hz

end ArithmeticCore.AbelianHeights2
