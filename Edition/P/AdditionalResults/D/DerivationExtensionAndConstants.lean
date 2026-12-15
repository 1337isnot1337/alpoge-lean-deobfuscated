/- Reading edition
Builds constant fields, derivation-stable subfields and transported derivations, then
proves derivations kill algebraic elements, restrict to adjoins, extend with preserved
constants, have rank at most trdeg, and exist on transcendentals.
-/

import Mathlib
import P.AdditionalResults.D.DerivationPolynomialAndHeightEstimates
import P.AdditionalResults.U.UniqueExtensionOfDerivations
import P.AdditionalResults.D.DifferentialFrameDefinitions

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularFiniteness.S.DerivationExtensionFacts

open Polynomial

noncomputable def mapCoeffs3 {A : Type} [CommRing A] (D : A → A) (p : A[X]) : A[X] :=
  p.sum fun n a => C (D a) * X ^ n

theorem coeff_mapCoeffs3 {A : Type} [CommRing A] (D : A → A) (hD : D 0 = 0) (p : A[X]) (m : ℕ) :
    (mapCoeffs3 D p).coeff m = D (p.coeff m) := by
  classical
  simp only [mapCoeffs3, Polynomial.sum_def, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp only [Polynomial.mem_support_iff, not_not] at h
    rw [h, hD]

theorem derivation_aeval_eq3 {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra A B] [Algebra R B]
    (D' : Derivation R B B) (D : A → A)
    (hCompat42 : ∀ a, D' (algebraMap A B a) = algebraMap A B (D a)) (p : A[X]) (z : B) :
    D' (aeval z p) = aeval z (mapCoeffs3 D p) + aeval z (derivative p) * D' z := by
  have h1 : aeval z p = ∑ n ∈ p.support, algebraMap A B (p.coeff n) * z ^ n := by
    rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have h2 : aeval z (mapCoeffs3 D p) = ∑ n ∈ p.support, algebraMap A B (D (p.coeff n)) * z ^ n := by
    simp only [mapCoeffs3, Polynomial.sum_def, map_sum, map_mul, aeval_C, map_pow, aeval_X]
  have h3 : aeval z (derivative p) =
      ∑ n ∈ p.support, algebraMap A B (p.coeff n) * (n : B) * z ^ (n - 1) := by
    rw [derivative_apply, Polynomial.sum_def, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, aeval_C, map_pow, aeval_X, map_natCast]
  rw [h1, h2, h3, map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow, hCompat42]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

def constantField8 {K F : Type} [Field K] [Field F] [Algebra K F] (δ : Derivation K F F) :
    IntermediateField K F where
  carrier := {f | δ f = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def derivationStableSubfield {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) : IntermediateField C F where
  carrier := {f | f ∈ E ∧ δ f ∈ E}
  mul_mem' {a b} ha hb := by
    obtain ⟨hMem74, hEq38⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    refine ⟨mul_mem hMem74 hb1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hMem74 hb2) (mul_mem hb1 hEq38)
  one_mem' := ⟨one_mem E, by rw [Derivation.map_one_eq_zero]; exact zero_mem E⟩
  add_mem' {a b} ha hb := by
    obtain ⟨hMem74, hEq38⟩ := ha
    obtain ⟨hb1, hb2⟩ := hb
    exact ⟨add_mem hMem74 hb1, by rw [map_add]; exact add_mem hEq38 hb2⟩
  zero_mem' := ⟨zero_mem E, by rw [map_zero]; exact zero_mem E⟩
  algebraMap_mem' c := ⟨E.algebraMap_mem c, by rw [Derivation.map_algebraMap]; exact zero_mem E⟩
  inv_mem' a ha := by
    obtain ⟨hMem74, hEq38⟩ := ha
    refine ⟨inv_mem hMem74, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hMem74) 2)) hEq38

def restrictDerivation5 {C F : Type} [Field C] [Field F] [Algebra C F] (δ : Derivation C F F)
    (E : IntermediateField C F) (hE : ∀ f ∈ E, δ f ∈ E) : Derivation C E E where
  toFun f := ⟨δ f, hE f f.2⟩
  map_add' x y := Subtype.ext (by simp)
  map_smul' c x := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz])

def transferDerivation {R A B : Type} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B where
  toFun b := e (D (e.symm b))
  map_add' x y := by simp
  map_smul' r x := by simp
  map_one_eq_zero' := by simp
  leibniz' a b := by simp [Derivation.leibniz, smul_eq_mul]

theorem vanishing_from_dependence {K F : Type} [Field K] [Field F] [CharZero K] [Algebra K F]
    (E : IntermediateField K F) (δ : Derivation K F F) (hE : ∀ e ∈ E, δ e = 0) (a : F)
    (ha : IsAlgebraic E a) : δ a = 0 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hint : IsIntegral E a := ha.isIntegral
  have hsep : (minpoly E a).Separable := (minpoly.irreducible hint).separable
  have h := derivation_aeval_eq3 δ (fun _ : E => (0 : E)) (fun e => by rw [map_zero]; exact hE e e.2)
    (minpoly E a) a
  have h0 : mapCoeffs3 (fun _ : E => (0 : E)) (minpoly E a) = 0 := by
    simp [mapCoeffs3, Polynomial.sum_def]
  simp only [h0, minpoly.aeval, map_zero, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval E a))

theorem isAlgebraic_adjoin_of_algebra_adjoin {K F : Type} [Field K] [Field F] [Algebra K F] (B : Set F) (a : F)
    (h : IsAlgebraic (Algebra.adjoin K B) a) : IsAlgebraic (IntermediateField.adjoin K B) a :=
  h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin K B)

end ModularFiniteness.S.DerivationExtensionFacts

namespace ModularFiniteness.S

open Polynomial ModularFiniteness.S.DerivationExtensionFacts

theorem derivation_kills_algebraic_holds : ModularFiniteness.S.DerivationKillsAlgebraic := by
  intro K F _ _ _ _ δ y hy
  have hint : IsIntegral K y := hy.isIntegral
  have hsep : (minpoly K y).Separable := (minpoly.irreducible hint).separable
  have h := δ.map_aeval (minpoly K y) y
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval K y))

theorem derivation_restricts_to_adjoin_holds : ModularFiniteness.S.DerivationRestrictsToAdjoin := by
  intro C F _ _ _ δ S hS
  have hle : IntermediateField.adjoin C S ≤ derivationStableSubfield δ (IntermediateField.adjoin C S) :=
    IntermediateField.adjoin_le_iff.mpr fun y hy =>
      ⟨IntermediateField.subset_adjoin C S hy, hS y hy⟩
  have hE : ∀ f ∈ IntermediateField.adjoin C S, δ f ∈ IntermediateField.adjoin C S :=
    fun f hf => (hle hf).2
  exact ⟨restrictDerivation5 δ _ hE, fun f => rfl⟩

theorem derivation_preserves_alg_adjoin_holds : ModularFiniteness.S.DerivationPreservesAlgebraicAdjoin := by
  intro C F _ _ _ _ δ L hL y hy
  have : CharZero L := ⟨fun m n h => by simpa using congrArg (algebraMap L F) h⟩
  have hint : IsIntegral L y := hy.isIntegral
  have hsep : (minpoly L y).Separable := (minpoly.irreducible hint).separable
  have h := derivation_aeval_eq3 δ (restrictDerivation5 δ L hL) (fun a => rfl) (minpoly L y) y
  rw [minpoly.aeval, map_zero] at h
  have hNonzero := hsep.aeval_derivative_ne_zero (minpoly.aeval L y)
  have hmem : ∀ q : L[X], aeval y q ∈ IntermediateField.adjoin L {y} := fun q =>
    IntermediateField.algebra_adjoin_le_adjoin L {y} (Polynomial.aeval_mem_adjoin_singleton L y)
  have key : δ y = -(aeval y (mapCoeffs3 (restrictDerivation5 δ L hL) (minpoly L y))) /
      aeval y (derivative (minpoly L y)) := by
    rw [eq_div_iff hNonzero]
    linear_combination (-1 : F) * h
  rw [key]
  exact div_mem (neg_mem (hmem _)) (hmem _)

theorem constants_preserved_of_unique_ext (hG : CyclicIsogenyBounds.G.UniqueFiniteFieldDerivationExtension) : ModularFiniteness.S.ConstantsPreservedFiniteExtension := by
  intro C F F' _ _ _ _ _ _ _ _ _ _ D hD
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  obtain ⟨D', hD', -⟩ := hG C F F' D
  refine ⟨D', hD', fun f' hf' => ?_⟩
  have hint : IsIntegral F f' := Algebra.IsIntegral.isIntegral f'
  have h := derivation_aeval_eq3 D' D hD' (minpoly F f') f'
  rw [hf', mul_zero, add_zero, minpoly.aeval, map_zero] at h
  have hMinpolyImageZero : mapCoeffs3 D (minpoly F f') = 0 := by
    by_contra hNonzero
    have h1 := minpoly.degree_le_of_ne_zero F f' hNonzero h.symm
    have h2 : (mapCoeffs3 D (minpoly F f')).degree < (minpoly F f').degree := by
      rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hint),
        Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      rw [coeff_mapCoeffs3 D (map_zero D)]
      rcases hm.lt_or_eq with hlt | heq
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, map_zero]
      · rw [← heq, (minpoly.monic hint).coeff_natDegree, Derivation.map_one_eq_zero]
    exact absurd h1 (not_le.mpr h2)
  have hc : ∀ n, (minpoly F f').coeff n ∈ Set.range (algebraMap C F) := fun n => by
    have := congrArg (fun q => q.coeff n) hMinpolyImageZero
    simp only [coeff_mapCoeffs3 D (map_zero D), Polynomial.coeff_zero] at this
    obtain ⟨c, hc⟩ := hD _ this
    exact ⟨c, hc⟩
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts (f := algebraMap C F) (minpoly F f')).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap C F) (minpoly F f')).mpr hc)
  have hQNeZero : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero hint hq.symm
  have hqa : aeval f' q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]
  have hFPrimeIntegral : IsIntegral C f' := IsAlgebraic.isIntegral (show IsAlgebraic C f' from ⟨q, hQNeZero, hqa⟩)
  have hMinpolyDegreeOne := IsAlgClosed.degree_eq_one_of_irreducible C (minpoly.irreducible hFPrimeIntegral)
  obtain ⟨c, hc⟩ := RingHom.mem_range.mp ((minpoly.degree_eq_one_iff).mp hMinpolyDegreeOne)
  exact ⟨c, hc⟩

theorem constants_preserved_finite_ext_holds : ModularFiniteness.S.ConstantsPreservedFiniteExtension := constants_preserved_of_unique_ext CyclicIsogenyBounds.G.unique_finite_field_derivation_ext

theorem derivation_rank_le_trdeg_holds : ModularFiniteness.S.DerivationRankLeTrdeg := by
  classical
  intro K F _ _ _ _ hfg
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid K F).exists_isBasis (↑S : Set F) (by simp)
  obtain ⟨hBIndependent, hBS, hBasisMaximal⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hBFinite : B.Finite := S.finite_toSet.subset hBS
  have : Fintype B := hBFinite.fintype
  let φ : Derivation K F F →ₗ[F] (B → F) :=
    { toFun := fun δ b => δ b
      map_add' := fun δ₁ δ₂ => by ext b; simp
      map_smul' := fun c δ => by ext b; simp }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro δ hδ
    have hB0 : ∀ b ∈ B, δ b = 0 := fun b hb => by
      simpa [φ] using congrFun hδ ⟨b, hb⟩
    have hle : IntermediateField.adjoin K B ≤ constantField8 δ := IntermediateField.adjoin_le_iff.mpr hB0
    have hS0 : ∀ a ∈ (↑S : Set F), δ a = 0 := fun a ha =>
      vanishing_from_dependence (IntermediateField.adjoin K B) δ (fun e he => hle he) a (isAlgebraic_adjoin_of_algebra_adjoin B a (hBasisMaximal a ha))
    have htop : (⊤ : IntermediateField K F) ≤ constantField8 δ := by
      rw [← hS]
      exact IntermediateField.adjoin_le_iff.mpr hS0
    ext f
    rw [Derivation.zero_apply]
    exact htop IntermediateField.mem_top
  have : Module.Finite F (Derivation K F F) := Module.Finite.of_injective φ hinj
  refine ⟨inferInstance, ?_⟩
  have h1 : Module.finrank F (Derivation K F F) ≤ Fintype.card B := by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h2 : (Fintype.card B : ℕ∞) = growthRate K B := by
    unfold ModularFiniteness.growthRate
    rw [(AlgebraicIndependent.matroid_indep_iff.mpr hBIndependent).eRk_eq_encard,
      Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  have h3 : growthRate K B ≤ growthRate K (Set.univ : Set F) :=
    (AlgebraicIndependent.matroid K F).eRk_mono (Set.subset_univ B)
  calc (Module.finrank F (Derivation K F F) : ℕ∞) ≤ Fintype.card B := by exact_mod_cast h1
    _ = growthRate K B := h2
    _ ≤ growthRate K (Set.univ : Set F) := h3

theorem derivation_exists_of_unique_exts (hUniqueLoc : CyclicIsogenyBounds.G.UniqueDerivationLocalization) (hUniqueExt : CyclicIsogenyBounds.G.UniqueFiniteFieldDerivationExtension) : ModularFiniteness.S.DerivationExistsTranscendental := by
  classical
  intro K F _ _ _ _ hfg y hy
  obtain ⟨S, hS⟩ := hfg
  have hSingletonIndep : (AlgebraicIndependent.matroid K F).Indep {y} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_singleton_iff (⟨y, Set.mem_singleton y⟩ : ({y} : Set F))).mpr hy
  obtain ⟨B, hB, hSingletonSubsetB⟩ := hSingletonIndep.subset_isBasis_of_subset
    (Set.singleton_subset_iff.mpr (Set.mem_insert y (↑S : Set F))) (by simp)
  obtain ⟨hBIndependent, hBX, hBasisMaximal⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have hYMemB : y ∈ B := hSingletonSubsetB (Set.mem_singleton y)
  let x : B → F := fun b => (b : F)
  have hx : AlgebraicIndependent K x := hBIndependent
  have hrange : Set.range x = B := Subtype.range_coe
  have hInsertAlg : ∀ a ∈ insert y (↑S : Set F), IsAlgebraic (Algebra.adjoin K (Set.range x)) a := by
    rw [hrange]; exact hBasisMaximal
  let E := IntermediateField.adjoin K (Set.range x)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have hInsertIntegral : ∀ a ∈ insert y (↑S : Set F), IsIntegral E a := fun a ha =>
    (isAlgebraic_adjoin_of_algebra_adjoin (Set.range x) a (hInsertAlg a ha)).isIntegral
  have hAdjoinEqTop : IntermediateField.adjoin E (↑S : Set F) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K (↑S : Set F) := by
      rw [hS]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin K (↑S : Set F) ≤
        (IntermediateField.adjoin E (↑S : Set F)).restrictScalars K :=
      IntermediateField.adjoin_le_iff.mpr fun s hs => IntermediateField.subset_adjoin E _ hs
    exact hle hz
  have : FiniteDimensional E (IntermediateField.adjoin E (↑S : Set F)) :=
    IntermediateField.finiteDimensional_adjoin fun a ha => hInsertIntegral a (Set.mem_insert_of_mem y ha)
  have : FiniteDimensional E F :=
    ((IntermediateField.equivOfEq hAdjoinEqTop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional
  let e := hx.aevalEquivField
  let partialY : Derivation K (MvPolynomial B K) (MvPolynomial B K) := MvPolynomial.pderiv ⟨y, hYMemB⟩
  obtain ⟨D1, hD1, -⟩ := hUniqueLoc K (MvPolynomial B K) (FractionRing (MvPolynomial B K))
    (nonZeroDivisors _) partialY
  obtain ⟨extendedDeriv, hDerivExtends, -⟩ := hUniqueExt K E F (transferDerivation e D1)
  refine ⟨extendedDeriv, ?_⟩
  have hYMemE : y ∈ E := IntermediateField.subset_adjoin K (Set.range x) (⟨⟨y, hYMemB⟩, rfl⟩ : y ∈ Set.range x)
  have he : e (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
      (MvPolynomial.X ⟨y, hYMemB⟩)) = (⟨y, hYMemE⟩ : E) := by
    apply Subtype.ext
    rw [hx.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  have hsymm : e.symm (⟨y, hYMemE⟩ : E) =
      algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K))
        (MvPolynomial.X ⟨y, hYMemB⟩) :=
    e.symm_apply_eq.mpr he.symm
  have hDerivYEqOne : transferDerivation e D1 (⟨y, hYMemE⟩ : E) = 1 := by
    show e (D1 (e.symm (⟨y, hYMemE⟩ : E))) = 1
    rw [hsymm, hD1]
    simp [partialY]
  have h1 : extendedDeriv y = extendedDeriv (algebraMap E F (⟨y, hYMemE⟩ : E)) := rfl
  rw [h1, hDerivExtends, hDerivYEqOne, map_one]

theorem derivation_exists_transcendental_holds : ModularFiniteness.S.DerivationExistsTranscendental := derivation_exists_of_unique_exts CyclicIsogenyBounds.G.unique_derivation_localization CyclicIsogenyBounds.G.unique_finite_field_derivation_ext

end ModularFiniteness.S
