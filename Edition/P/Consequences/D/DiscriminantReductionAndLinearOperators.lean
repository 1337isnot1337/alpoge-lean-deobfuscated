/- Reading edition
Uses the model discriminant to represent integral elements by polynomial evaluations and
constructs linear maps for iterated weighted differential operators.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
import P.Consequences.D.DifferentialOperatorsAndIntegrality

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def polynomialEquivAdjoin {t : K} (ht : Transcendental F t) : F[X] ≃ₐ[F] Algebra.adjoin F {t} :=
  (AlgEquiv.ofInjective (aeval t) (transcendental_iff_injective.mp ht)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval F t).symm)

private theorem coe_adjoin_equiv_eq_aeval {t : K} (ht : Transcendental F t) (p : F[X]) :
    ((polynomialEquivAdjoin ht p : Algebra.adjoin F {t}) : K) = aeval t p := rfl

private theorem exists_eval2_of_mem_adjoin_adjoin {t y w : K}
    (hw : w ∈ Algebra.adjoin (Algebra.adjoin F {t}) {y}) :
    ∃ W : F[X][X], w = W.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  let ev := eval₂RingHom (aeval t : F[X] →ₐ[F] K).toRingHom y
  suffices w ∈ ev.range by
    obtain ⟨W, hW⟩ := this
    exact ⟨W, hW.symm⟩
  induction hw using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨X, by simp [ev]⟩
  | algebraMap a =>
    have ha : (a : K) ∈ (aeval t : F[X] →ₐ[F] K).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact a.2
    obtain ⟨p, hp⟩ := ha
    exact ⟨C p, by simp [ev, ← hp]⟩
  | add u v _ _ hu hWitness => exact add_mem hu hWitness
  | mul u v _ _ hu hWitness => exact mul_mem hu hWitness

open IntermediateField in
private theorem algebraMap_comp_aeval_gen (t : K) :
    (algebraMap F⟮t⟯ K).comp (aeval (AdjoinSimple.gen F t)).toRingHom =
      (aeval t : F[X] →ₐ[F] K).toRingHom :=
  RingHom.ext fun p => AdjoinSimple.coe_aeval_gen_apply F t p

open IntermediateField in
private theorem finite_dimensional_adjoin_and_minpoly {P : F[X][X]} {t y : K} (hP : importedIsModel P t y) (hm : P.Monic) :
    FiniteDimensional F⟮t⟯ K ∧ Algebra.adjoin F⟮t⟯ {y} = ⊤ ∧
      minpoly F⟮t⟯ y = P.map (aeval (AdjoinSimple.gen F t)).toRingHom := by
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (hP.natDegree_eq ▸ hP.natDegree_pos)
  have hint : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hP.adjoin_eq
  have hadj : Algebra.adjoin F⟮t⟯ {y} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic, htop, top_toSubalgebra]
  refine ⟨hfin, hadj, ?_⟩
  have hRoot5 : aeval y (P.map (aeval (AdjoinSimple.gen F t)).toRingHom) = 0 := by
    rw [aeval_def, eval₂_map, algebraMap_comp_aeval_gen]
    exact hP.root
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) (hm.map _)
    (minpoly.dvd _ _ hRoot5) ?_).symm
  rw [hm.natDegree_map, hP.natDegree_eq, ← IntermediateField.adjoin.finrank hint, htop,
    IntermediateField.finrank_top']

private theorem exists_eval2_discr_mul [CharZero F] {P : F[X][X]} {t y : K} (hP : importedIsModel P t y)
    (hm : P.Monic) {z : K} (hz : IsIntegral (Algebra.adjoin F {t}) z) :
    ∃ A : F[X][X], aeval t P.discr * z = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  classical
  obtain ⟨hfin, hadj, hBelowFind⟩ := finite_dimensional_adjoin_and_minpoly hP hm
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  let e := polynomialEquivAdjoin (F := F) hP.transcendental
  have : UniqueFactorizationMonoid (Algebra.adjoin F {t}) :=
    e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hyA : IsIntegral (Algebra.adjoin F {t}) y := by
    refine ⟨P.map e.toRingHom, hm.map _, ?_⟩
    have he : (algebraMap (Algebra.adjoin F {t}) K).comp e.toRingHom =
        (aeval t : F[X] →ₐ[F] K).toRingHom :=
      RingHom.ext fun p => coe_adjoin_equiv_eq_aeval hP.transcendental p
    rw [eval₂_map, he]
    exact hP.root
  open IntermediateField.algebraAdjoinAdjoin in
  have hDual := traceForm_dualSubmodule_adjoin (Algebra.adjoin F {t})
    (IntermediateField.adjoin F {t}) hadj hyA
  have hc : aeval y (derivative (minpoly (IntermediateField.adjoin F {t}) y)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable _ y).aeval_derivative_ne_zero (minpoly.aeval _ y)
  open IntermediateField.algebraAdjoinAdjoin in
  have hzDual : z ∈ (Algebra.traceForm (IntermediateField.adjoin F {t}) K).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin (Algebra.adjoin F {t}) {y})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro w hw
    have hle : Algebra.adjoin (Algebra.adjoin F {t}) {y} ≤
        integralClosure (Algebra.adjoin F {t}) K :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr hyA)
    have hStepError := Algebra.isIntegral_trace (L := IntermediateField.adjoin F {t}) (hz.mul (hle hw))
    obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hStepError
    exact Submodule.mem_one.mpr ⟨a, by rw [Algebra.traceForm_apply]; exact ha⟩
  rw [hDual] at hzDual
  obtain ⟨w, hw, hwz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hzDual
  obtain ⟨W, rfl⟩ := exists_eval2_of_mem_adjoin_adjoin hw
  have hGenCond : aeval y (derivative (minpoly (IntermediateField.adjoin F {t}) y)) =
      (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
    rw [hBelowFind, derivative_map, aeval_def, eval₂_map, algebraMap_comp_aeval_gen]
  rw [hGenCond] at hc hwz
  have hpos := hP.natDegree_pos
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant P (derivative P) le_rfl
    (natDegree_derivative_le P) (Or.inl hpos.ne')
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), hm.leadingCoeff, mul_one] at hpq
  have homogeneousEvaluation := congrArg (eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) hpq
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_pow, eval₂_neg, eval₂_one, map_mul, map_pow,
    map_neg, map_one] at homogeneousEvaluation
  rw [hP.root, zero_mul, zero_add] at homogeneousEvaluation
  refine ⟨C ((-1) ^ (P.natDegree * (P.natDegree - 1) / 2)) * q * W, ?_⟩
  set u : K := (-1) ^ (P.natDegree * (P.natDegree - 1) / 2)
  set c := (derivative P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y
  have hu : u * u = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hDerivAux5 : c * q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = u * aeval t P.discr := homogeneousEvaluation
  have hd : aeval t P.discr = u * (c * q.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) := by
    rw [hDerivAux5, ← mul_assoc, hu, one_mul]
  have hs : (aeval t : F[X] →ₐ[F] K).toRingHom ((-1) ^ (P.natDegree * (P.natDegree - 1) / 2)) =
      u := by simp [u]
  rw [eval₂_mul, eval₂_mul, eval₂_C, hs, ← hwz, hd, smul_eq_mul]
  field_simp

private theorem aeval_discr_ne_zero [CharZero F] {P : F[X][X]} {t y : K} (hP : importedIsModel P t y)
    (hm : P.Monic) : aeval t P.discr ≠ 0 := by
  obtain ⟨hfin, -, hBelowFind⟩ := finite_dimensional_adjoin_and_minpoly hP hm
  have hint : IsIntegral (IntermediateField.adjoin F {t}) y := Algebra.IsIntegral.isIntegral y
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  set φ : F[X] →+* IntermediateField.adjoin F {t} :=
    (aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have hsep : (P.map φ).Separable := hBelowFind ▸ (minpoly.irreducible hint).separable
  have hpos : 0 < P.natDegree := hP.natDegree_pos
  have hDiscr : P.discr ≠ 0 := by
    intro h0
    have hres : resultant (P.map φ) (derivative (P.map φ)) = 0 := by
      have hEstimate : resultant (P.map φ) (derivative (P.map φ)) =
          resultant (P.map φ) (derivative (P.map φ)) P.natDegree (P.natDegree - 1) := by
        rw [natDegree_derivative, hm.natDegree_map]
      rw [hEstimate, derivative_map, resultant_map_map,
        resultant_deriv (natDegree_pos_iff_degree_pos.mp hpos), h0, mul_zero, map_zero]
    exact (resultant_eq_zero_iff.mp hres).2 hsep
  intro h
  exact hDiscr ((transcendental_iff_injective.mp hP.transcendental) (by rw [h, map_zero]))

private theorem aeval_isIntegral_over_adjoin (t : K) (q : F[X]) :
    IsIntegral (Algebra.adjoin F {t}) (aeval t q) :=
  isIntegral_algebraMap (R := Algebra.adjoin F {t}) (A := K)
    (x := ⟨aeval t q, aeval_mem_adjoin_singleton F t⟩)

private theorem model_generator_isIntegral {P : F[X][X]} {t y : K} (hP : importedIsModel P t y)
    (hm : P.Monic) : IsIntegral (Algebra.adjoin F {t}) y := by
  let ψ : F[X] →ₐ[F] Algebra.adjoin F {t} :=
    aeval (⟨t, Algebra.self_mem_adjoin_singleton F t⟩ : Algebra.adjoin F {t})
  have hcomp : (algebraMap (Algebra.adjoin F {t}) K).comp ψ.toRingHom =
      (aeval t : F[X] →ₐ[F] K).toRingHom := by
    ext q
    · simp [ψ]
    · simp [ψ]
  refine ⟨P.map ψ.toRingHom, hm.map _, ?_⟩
  rw [eval₂_map, hcomp]
  exact hP.root

private theorem exists_integral_remainder_div_discr [CharZero F] {P : F[X][X]} {t y : K} (hP : importedIsModel P t y)
    (hm : P.Monic) {z : K} (hz : IsIntegral (Algebra.adjoin F {t}) z) :
    ∃ c : Fin P.natDegree × Fin (2 * P.discr.natDegree) → F,
      IsIntegral (Algebra.adjoin F {t}) ((z - ∑ p, algebraMap F K (c p) *
        (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / aeval t P.discr)) / aeval t P.discr) := by
  classical
  set δ := aeval t P.discr with hδ
  have hDeltaNonneg : δ ≠ 0 := aeval_discr_ne_zero hP hm
  have hDiscNeZero : P.discr ≠ 0 := fun h => hDeltaNonneg (by rw [hδ, h, map_zero])
  obtain ⟨A, hA⟩ := exists_eval2_discr_mul hP hm hz
  have hP1 : P ≠ 1 := by
    intro h
    have := hP.natDegree_pos
    rw [h, natDegree_one] at this
    exact lt_irrefl 0 this
  have hModDeg : (A %ₘ P).natDegree < P.natDegree := natDegree_modByMonic_lt A hm hP1
  have homogeneousEvaluation : A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
      (A %ₘ P).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
    conv_lhs => rw [← modByMonic_add_div A P]
    rw [eval₂_add, eval₂_mul, hP.root, zero_mul, add_zero]
  set rem : ℕ → F[X] := fun j => (A %ₘ P).coeff j % P.discr ^ 2 with hDiff3
  set denominator_mul_inv_height_pow_le : ℕ → F[X] := fun j => (A %ₘ P).coeff j / P.discr ^ 2
  have hExp : ∀ j, aeval t (rem j) =
      ∑ i ∈ Finset.range (2 * P.discr.natDegree), (rem j).coeff i • t ^ i := by
    intro j
    by_cases h0 : rem j = 0
    · simp [h0]
    · refine aeval_eq_sum_range' ?_ t
      have hQ : (P.discr ^ 2).natDegree = 2 * P.discr.natDegree := by
        rw [natDegree_pow]
      by_cases hd : P.discr.natDegree = 0
      · exfalso
        apply h0
        rw [hDiff3]
        refine EuclideanDomain.mod_eq_zero.mpr ?_
        have hu : IsUnit (P.discr ^ 2) := by
          rw [isUnit_iff_degree_eq_zero, degree_eq_natDegree (pow_ne_zero 2 hDiscNeZero), hQ, hd]
          rfl
        exact hu.dvd
      · rw [← hQ]
        exact natDegree_mod_lt _ (by rw [hQ]; omega)
  have hsum : ∑ p : Fin P.natDegree × Fin (2 * P.discr.natDegree),
      algebraMap F K ((rem p.1).coeff p.2) * (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ) =
      (∑ j ∈ Finset.range P.natDegree, aeval t (rem j) * y ^ j) / δ := by
    rw [Fintype.sum_prod_type, Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range (fun j => aeval t (rem j) * y ^ j / δ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hExp, Finset.sum_mul, Finset.sum_div,
      ← Fin.sum_univ_eq_sum_range (fun i => (rem j).coeff i • t ^ i * y ^ (j : ℕ) / δ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def]
    ring
  have h1 : δ * z = ∑ j ∈ Finset.range P.natDegree, aeval t ((A %ₘ P).coeff j) * y ^ j := by
    rw [hA, homogeneousEvaluation, eval₂_eq_sum_range' _ hModDeg]
    rfl
  have h2 : ∀ j, aeval t ((A %ₘ P).coeff j) = δ ^ 2 * aeval t (denominator_mul_inv_height_pow_le j) + aeval t (rem j) := by
    intro j
    rw [hδ, ← map_pow, ← map_mul, ← map_add]
    exact congrArg _ (EuclideanDomain.div_add_mod _ _).symm
  have h3 : ∑ j ∈ Finset.range P.natDegree, aeval t ((A %ₘ P).coeff j) * y ^ j =
      δ ^ 2 * (∑ j ∈ Finset.range P.natDegree, aeval t (denominator_mul_inv_height_pow_le j) * y ^ j) +
        ∑ j ∈ Finset.range P.natDegree, aeval t (rem j) * y ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h2]
    ring
  refine ⟨fun p => (rem p.1).coeff p.2, ?_⟩
  have hB : (z - ∑ p : Fin P.natDegree × Fin (2 * P.discr.natDegree),
      algebraMap F K ((rem p.1).coeff p.2) * (t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ)) / δ =
      ∑ j ∈ Finset.range P.natDegree, aeval t (denominator_mul_inv_height_pow_le j) * y ^ j := by
    rw [hsum]
    have hz' : z = (δ * z) / δ := by field_simp
    rw [hz', h1, h3]
    field_simp
    ring
  rw [hB]
  have hy : IsIntegral (Algebra.adjoin F {t}) y := model_generator_isIntegral hP hm
  refine IsIntegral.sum _ fun j _ => ?_
  exact (aeval_isIntegral_over_adjoin t (denominator_mul_inv_height_pow_le j)).mul (hy.pow j)

private def integralElementsSubmodule (F : Type) [Field F] [Algebra F K] (t : K) : Submodule F K where
  carrier := {x | IsIntegral (Algebra.adjoin F {t}) x}
  add_mem' ha hb := IsIntegral.add ha hb
  zero_mem' := isIntegral_zero
  smul_mem' c x hx := by
    have hc : IsIntegral (Algebra.adjoin F {t}) (algebraMap F K c) := by
      rw [IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
      exact isIntegral_algebraMap
    change IsIntegral _ (c • x)
    rw [Algebra.smul_def]
    exact hc.mul hx

private theorem weighted_derivative_add (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (a b : K) :
    weightedDerivative D t r e i (a + b) = weightedDerivative D t r e i a + weightedDerivative D t r e i b := by
  simp only [weightedDerivative, map_add]
  ring

private theorem weighted_derivative_smul (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) (c : F)
    (a : K) : weightedDerivative D t r e i (c • a) = c • weightedDerivative D t r e i a := by
  have h : D (c • a) = c • D a := D.map_smul c a
  rw [weightedDerivative, weightedDerivative, h]
  simp only [Algebra.smul_def]
  ring

private def weightedDerivativeLinearMap (D : Derivation F K K) (t : K) (r : F[X]) (e i : ℕ) : K →ₗ[F] K where
  toFun := weightedDerivative D t r e i
  map_add' := weighted_derivative_add D t r e i
  map_smul' := weighted_derivative_smul D t r e i

private def weightedDerivativeSequence (D : Derivation F K K) (t : K) (r : F[X]) (i : ℕ) : ℕ → K →ₗ[F] K
  | 0 => LinearMap.id
  | n + 1 => weightedDerivativeLinearMap D t r (n + 1) i ∘ₗ weightedDerivativeSequence D t r i n

private def weightedDerivativeBlocks (D : Derivation F K K) (t : K) (r : F[X]) (n : ℕ) : ℕ → K →ₗ[F] K
  | 0 => LinearMap.id
  | M + 1 => weightedDerivativeBlocks D t r n M ∘ₗ weightedDerivativeSequence D t r (M + 1) n

private theorem coe_weighted_derivative_sequence (D : Derivation F K K) (t : K) (r : F[X]) (i n : ℕ) :
    ⇑(weightedDerivativeSequence D t r i n) = iteratedWeightedDerivative2 D t r i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext f
    simp only [weightedDerivativeSequence, iteratedWeightedDerivative2, LinearMap.coe_comp, Function.comp_apply, ih]
    rfl

private theorem coe_weighted_derivative_blocks (D : Derivation F K K) (t : K) (r : F[X]) (n M : ℕ) :
    ⇑(weightedDerivativeBlocks D t r n M) = poleClearingOperator D t r n M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    funext f
    simp only [weightedDerivativeBlocks, poleClearingOperator, LinearMap.coe_comp, Function.comp_apply, ih,
      coe_weighted_derivative_sequence]

theorem discriminant_operator_reduction : IntegralSpanFromLocalBounds := by
  intro hL F K _ _ _ _ P t y r D k M hC hP hm hD hr hk _ x hx
  classical
  set δ := aeval t P.discr with hδ
  have hDeltaNonneg : δ ≠ 0 := aeval_discr_ne_zero hP hm
  have hIntegral12 : IsIntegral (Algebra.adjoin F {t}) δ := by
    have h := Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := P.discr)
    exact isIntegral_algebraMap (x := (⟨δ, h⟩ : Algebra.adjoin F {t}))
  let R : Submodule F K := integralElementsSubmodule F t
  let N : Submodule F K := R.comap (LinearMap.mulRight F δ⁻¹)
  have hMemIff : ∀ u, u ∈ R ↔ IsIntegral (Algebra.adjoin F {t}) u := fun u => Iff.rfl
  have mem_points_of_same_image : ∀ u, u ∈ N ↔ IsIntegral (Algebra.adjoin F {t}) (u / δ) := fun u => by
    simp [N, R, integralElementsSubmodule, div_eq_mul_inv]
  have hNReal : ∀ u ∈ N, u ∈ R := fun u hu => by
    rw [mem_points_of_same_image] at hu
    have := hIntegral12.mul hu
    rwa [mul_div_cancel₀ u hDeltaNonneg] at this
  let v : Fin P.natDegree × Fin (2 * P.discr.natDegree) → K :=
    fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ) / δ
  let w := Fintype.linearCombination F v
  have hw : ∀ c, w c = ∑ p, algebraMap F K (c p) * v p := fun c => by
    simp [w, Fintype.linearCombination_apply, Algebra.smul_def]
  let T := weightedDerivativeBlocks D t r P.natDegree M
  have hT : ∀ u, T u = poleClearingOperator D t r P.natDegree M u := fun u => by
    simp [T, coe_weighted_derivative_blocks]
  let S := R.comap w
  have hS : ∀ z ∈ R, ∃ c : S, z - w c ∈ N := fun z hz => by
    obtain ⟨c, hc⟩ := exists_integral_remainder_div_discr hP hm hz
    have hLeading : z - w c ∈ N := by rw [mem_points_of_same_image, hw]; exact hc
    have hcR : w c ∈ R := by
      have := R.sub_mem hz (hNReal _ hLeading)
      rwa [sub_sub_cancel] at this
    exact ⟨⟨c, hcR⟩, hLeading⟩
  let φ := N.mkQ ∘ₗ w ∘ₗ S.subtype
  let ψ := N.mkQ ∘ₗ T ∘ₗ w ∘ₗ S.subtype
  have hKer : LinearMap.ker φ = LinearMap.ker ψ := by
    ext c
    simp only [LinearMap.mem_ker, φ, ψ, LinearMap.coe_comp, Function.comp_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_points_of_same_image, hT]
    exact ((DifferentialOperatorIntegrality.operator_integral_and_discr_div_iff hL hC hP hm hD hr hk P.natDegree M c.2).2).symm
  have hrank : Module.finrank F (LinearMap.range ψ) = Module.finrank F (LinearMap.range φ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have h2 := LinearMap.finrank_range_add_finrank_ker ψ
    rw [hKer] at h1
    omega
  have hle : LinearMap.range ψ ≤ LinearMap.range φ := by
    rintro _ ⟨c, rfl⟩
    have hCountBound : T (w c) ∈ R := by
      rw [hMemIff, hT]
      exact (DifferentialOperatorIntegrality.operator_integral_and_discr_div_iff hL hC hP hm hD hr hk P.natDegree M c.2).1
    obtain ⟨c', hc'⟩ := hS _ hCountBound
    refine ⟨c', ?_⟩
    simp only [φ, ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq N).2 hc').symm
  have heq : LinearMap.range ψ = LinearMap.range φ :=
    Submodule.eq_of_le_of_finrank_eq hle hrank
  obtain ⟨c0, hc0⟩ := hS x hx
  have hx' : N.mkQ x ∈ LinearMap.range ψ := by
    rw [heq]
    refine ⟨c0, ?_⟩
    simp only [φ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
    exact ((Submodule.Quotient.eq N).2 hc0).symm
  obtain ⟨c, hc⟩ := hx'
  simp only [ψ, LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply] at hc
  have hdiff : x - T (w c) ∈ N := by
    have := (Submodule.Quotient.eq N).1 hc
    rw [← neg_sub]
    exact N.neg_mem this
  rw [mem_points_of_same_image] at hdiff
  obtain ⟨A, hA⟩ := exists_eval2_discr_mul hP hm hdiff
  rw [mul_div_cancel₀ _ hDeltaNonneg] at hA
  refine ⟨A, fun j i => if h : j < P.natDegree ∧ i < 2 * P.discr.natDegree then
    (c.1 : Fin P.natDegree × Fin (2 * P.discr.natDegree) → F) (⟨j, h.1⟩, ⟨i, h.2⟩) else 0, ?_⟩
  rw [← hA, sub_add_eq_add_sub, eq_sub_iff_add_eq, add_right_inj]
  have hT3 : T (w c) = ∑ p, algebraMap F K (c.1 p) * poleClearingOperator D t r P.natDegree M (v p) := by
    rw [show w c = ∑ p, c.1 p • v p by simp [w, Fintype.linearCombination_apply], map_sum]
    simp only [map_smul]
    simp only [hT, Algebra.smul_def]
  rw [hT3, Fintype.sum_prod_type, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [v, j.2, i.2]

end ArithmeticResults.Curves2
