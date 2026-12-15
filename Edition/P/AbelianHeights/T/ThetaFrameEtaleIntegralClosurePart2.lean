/- Reading edition
Shows theta coordinates give an étale map after inverting a frame determinant, and that
integral elements of the coordinate fraction field become coordinate-algebra members after
multiplying by determinant powers.
-/

module
public import P.AbelianHeights.W.WeightedThetaPresentationPolynomialsPart2
public import P.AbelianHeights.E.EvenThetaProductRadicalMembership
public import P.AdditionalResults.S.SpreadingOutEtaleCoordinates
public import P.Arithmetic.E.EtaleOverNormalIsNormal

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

abbrev frameDeterminant (M : ℕ) (f : Frame g M) : thetaJacobianAlgebra g M :=
  ⟨frameJacobianForm M f, frame_jacobian_form_mem_algebra M f⟩

abbrev thetaCoordinate (M : ℕ) (a : ThetaCharacteristic g M) : thetaJacobianAlgebra g M :=
  ⟨thetaGenerator M a, theta_constant_mem_jacobian_algebra M a⟩

private def subalgebraToFunctionField (g M : ℕ) : thetaJacobianAlgebra g M →ₐ[ℚ] FunctionField3 g :=
  (IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g)).comp (thetaJacobianAlgebra g M).val

private theorem toFraction_apply (r : thetaJacobianAlgebra g M) :
    subalgebraToFunctionField g M r = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) r.1 := rfl

private theorem injective_subalgebraToFunctionField (g M : ℕ) : Function.Injective (subalgebraToFunctionField g M) :=
  (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g)).comp Subtype.val_injective

private theorem toFraction_mem_image (r : thetaJacobianAlgebra g M) : subalgebraToFunctionField g M r ∈ thetaJacobianAlgebraImage g M :=
  ⟨r.1, r.2, rfl⟩

private theorem etale_comp_ringEquiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

private theorem exists_finite_generating_set (hfin : thetaJacobianModuleFinite g M) :
    ∃ s : Set (thetaJacobianAlgebra g M), s.Finite ∧ Algebra.adjoin ℚ s = ⊤ := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨Subtype.val ⁻¹' (s : Set (SiegelChartAlgebra g)) ∪ Set.range (thetaCoordinate M), ?_, ?_⟩
  · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).union (Set.finite_range _)
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : r.1 ∈ (Algebra.adjoin ℚ (Subtype.val ⁻¹' (s : Set (SiegelChartAlgebra g)) ∪
      Set.range (thetaCoordinate M))).map (thetaJacobianAlgebra g M).val := by
    rw [← Algebra.adjoin_image]
    have hmem : r.1 ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M)))
        (s : Set (SiegelChartAlgebra g)) := by
      have h := r.2
      rw [← SetLike.mem_coe, hs] at h
      exact h
    suffices h : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (thetaGenerator (g := g) M)))
        (s : Set (SiegelChartAlgebra g)), z ∈ Algebra.adjoin ℚ (Subtype.val '' (Subtype.val ⁻¹' (s : Set (SiegelChartAlgebra g)) ∪
          Set.range (thetaCoordinate M))) from h _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyR : y ∈ thetaJacobianAlgebra g M := by
        rw [← SetLike.mem_coe, hs]
        exact Submodule.subset_span hy
      exact Algebra.subset_adjoin ⟨⟨y, hyR⟩, Or.inl hy, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Algebra.adjoin_mono ?_ a.2) hy
      rintro _ ⟨c, rfl⟩
      exact ⟨thetaCoordinate M c, Or.inr ⟨c, rfl⟩, rfl⟩
  obtain ⟨r', hr', he⟩ := hr
  obtain rfl : r' = r := Subtype.ext he
  exact hr'

private theorem toFraction_zero : subalgebraToFunctionField g M 0 = 0 := map_zero (subalgebraToFunctionField g M)

private theorem toFraction_add (a b : thetaJacobianAlgebra g M) : subalgebraToFunctionField g M (a + b) = subalgebraToFunctionField g M a + subalgebraToFunctionField g M b :=
  map_add (subalgebraToFunctionField g M) a b

private theorem map_mul3 (a b : thetaJacobianAlgebra g M) : subalgebraToFunctionField g M (a * b) = subalgebraToFunctionField g M a * subalgebraToFunctionField g M b :=
  map_mul (subalgebraToFunctionField g M) a b

private theorem toFraction_pow (a : thetaJacobianAlgebra g M) (k : ℕ) : subalgebraToFunctionField g M (a ^ k) = subalgebraToFunctionField g M a ^ k :=
  map_pow (subalgebraToFunctionField g M) a k

private theorem etale_of_subsingleton {P S : Type*} [CommRing P] [CommRing S] [Subsingleton S] (φ : P →+* S) :
    φ.Etale := by
  let : Algebra P S := φ.toAlgebra
  have : IsLocalization.Away (0 : P) S :=
    IsLocalization.Away.mk 0 (isUnit_of_subsingleton _) (fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩)
      (fun _ _ _ ↦ ⟨1, by simp⟩)
  exact Algebra.Etale.of_isLocalizationAway (0 : P)

private theorem etale_of_unit_factor_away {R ι : Type*} [CommRing R] [Algebra ℚ R] {u t : R} (hu : IsUnit u)
    (x : ι → R)
    (h : (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away (u * t)).toRingHom.Etale) :
    (aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away t).toRingHom.Etale := by
  have : IsLocalization.Away (u * t) (Localization.Away t) :=
    IsLocalization.Away.of_associated (r := t) ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  let e₀ := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t)) (Localization.Away t)
  let e := e₀.restrictScalars ℚ
  have hcomp : e.toAlgHom.comp (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i)) =
      aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact e₀.commutes (x i)
  rw [← hcomp]
  exact etale_comp_ringEquiv h e.toRingEquiv

private theorem mem_adjoin_insert_image {s : Set (thetaJacobianAlgebra g M)} (hAdjoinTop8 : Algebra.adjoin ℚ s = ⊤)
    (t' : FunctionField3 g) (c : thetaJacobianAlgebra g M) :
    subalgebraToFunctionField g M c ∈ Algebra.adjoin ℚ (insert t' (subalgebraToFunctionField g M '' s)) := by
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_image, hAdjoinTop8]
  exact ⟨c, Algebra.mem_top, rfl⟩

private theorem derivation_det_eq_frameDeterminant (f : Frame g M) :
    (Matrix.of fun a j ↦ normalizedChartDerivation (g := g) a (subalgebraToFunctionField g M (thetaCoordinate M (f j)))).det =
      subalgebraToFunctionField g M (frameDeterminant M f) :=
  det_chart_derivations_eq_jacobian fun j ↦ thetaGenerator M (f j)

private theorem adjoin_frame_matrix_eq {s : Set (thetaJacobianAlgebra g M)} (hAdjoinTop8 : Algebra.adjoin ℚ s = ⊤)
    (t' : FunctionField3 g) (f : Frame g M) (y : thetaJacobianAlgebra g M) (i : ExtendedSymmetricIndex g) :
    ((Matrix.of fun a j ↦ normalizedChartDerivation (g := g) a (subalgebraToFunctionField g M (thetaCoordinate M (f j)))).updateCol i
      fun a ↦ normalizedChartDerivation a (subalgebraToFunctionField g M y)).det ∈ Algebra.adjoin ℚ (insert t' (subalgebraToFunctionField g M '' s)) := by
  have hUpdateCol : (Matrix.of fun a j ↦ normalizedChartDerivation (g := g) a
      (subalgebraToFunctionField g M (thetaCoordinate M (f j)))).updateCol i (fun a ↦ normalizedChartDerivation a (subalgebraToFunctionField g M y)) =
      Matrix.of fun a j ↦ normalizedChartDerivation a (algebraMap (SiegelChartAlgebra g) (FunctionField3 g)
        (Function.update (fun s ↦ thetaGenerator M (f s)) i y.1 j)) := by
    ext a j
    simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [hUpdateCol, det_chart_derivations_eq_jacobian]
  exact mem_adjoin_insert_image hAdjoinTop8 t' ⟨_, normalized_jacobian_mem_algebra y.2 f i⟩

private theorem exists_rational_scaled_etale (hfin : thetaJacobianModuleFinite g M) (hTraceEq12 : thetaJacobianTrdegBound g M)
    (f : Frame g M) (h0 : frameJacobianForm M f ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (aeval (fun i ↦ algebraMap (thetaJacobianAlgebra g M)
      (Localization.Away (algebraMap ℚ (thetaJacobianAlgebra g M) a * frameDeterminant M f)) (thetaCoordinate M (f i))) :
        MvPolynomial (ExtendedSymmetricIndex g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
  have hFrameNe : subalgebraToFunctionField g M (frameDeterminant M f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))).mpr h0
  obtain ⟨s, hsfin, hAdjoinTop8⟩ := exists_finite_generating_set hfin
  exact CotangentLifting.exists_etale_away_of_jacobian (A := ℚ) (K := ℚ) (H := FunctionField3 g) (subalgebraToFunctionField g M)
    (injective_subalgebraToFunctionField g M) s hsfin hAdjoinTop8 (frameDeterminant M f) (subalgebraToFunctionField g M (frameDeterminant M f))⁻¹
    (mul_inv_cancel₀ hFrameNe) (fun i ↦ thetaCoordinate M (f i)) (fun i ↦ normalizedChartDerivation i)
    (subalgebraToFunctionField g M (frameDeterminant M f))⁻¹ (Algebra.subset_adjoin (Set.mem_insert _ _))
    (by rw [derivation_det_eq_frameDeterminant]; exact inv_mul_cancel₀ hFrameNe) (fun y _ i ↦ adjoin_frame_matrix_eq hAdjoinTop8 _ f y i) hTraceEq12

theorem theta_coordinates_etale_away_det (hfin : thetaJacobianModuleFinite g M) (hTraceEq12 : thetaJacobianTrdegBound g M) (f : Frame g M) :
    (aeval (fun i => algebraMap (thetaJacobianAlgebra g M) (Localization.Away (frameDeterminant M f)) (thetaCoordinate M (f i))) :
      MvPolynomial (ExtendedSymmetricIndex g) ℚ →ₐ[ℚ] Localization.Away (frameDeterminant M f)).toRingHom.Etale := by
  by_cases h0 : frameJacobianForm M f = 0
  · have ht : frameDeterminant M f = 0 := Subtype.ext h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (frameDeterminant M f))
      (frameDeterminant M f)
    have h1 : algebraMap (thetaJacobianAlgebra g M) (Localization.Away (frameDeterminant M f)) (frameDeterminant M f) = 0 :=
      (congrArg (algebraMap (thetaJacobianAlgebra g M) (Localization.Away (frameDeterminant M f))) ht).trans (map_zero _)
    rw [h1, isUnit_zero_iff] at hu
    have := subsingleton_of_zero_eq_one hu
    exact etale_of_subsingleton _
  obtain ⟨a, ha, het⟩ := exists_rational_scaled_etale hfin hTraceEq12 f h0
  exact etale_of_unit_factor_away ((IsUnit.mk0 a ha).map _) _ het

private theorem integral_fraction_mul_pow_mem {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) {t : R} (ht : t ≠ 0)
    [IsIntegrallyClosed (Localization.Away t)] {p q : R}
    (hx : IsIntegral R (algebraMap R K p / algebraMap R K q)) :
    ∃ (k : ℕ) (c : R), algebraMap R K c = algebraMap R K p / algebraMap R K q * algebraMap R K t ^ k := by
  classical
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hunit : ∀ y : Submonoid.powers t, IsUnit (algebraMap R K y) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact IsUnit.mk0 _ (by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff _ hinj).mpr ht))
  let l : Localization.Away t →+* K := IsLocalization.lift hunit
  have hl : ∀ r, l (algebraMap R _ r) = algebraMap R K r := IsLocalization.lift_eq hunit
  have hLinearInjective : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).mpr fun z hz ↦ ?_
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) z
    change IsLocalization.mk' _ c s = z at hcs
    subst hcs
    have h := (IsLocalization.lift_mk'_spec hunit c 0 s).mp hz
    rw [mul_zero] at h
    have hc : c = 0 := hinj (by rw [h, map_zero])
    rw [hc, IsLocalization.mk'_zero]
  let : Algebra (Localization.Away t) K := l.toAlgebra
  have : IsScalarTower R (Localization.Away t) K := IsScalarTower.of_algebraMap_eq fun r ↦ (hl r).symm
  let L := IsFractionRing.liftAlgHom (R := Localization.Away t) (K := FractionRing (Localization.Away t))
    (g := Algebra.ofId (Localization.Away t) K) hLinearInjective
  set x' : FractionRing (Localization.Away t) :=
    algebraMap _ _ (algebraMap R (Localization.Away t) p) / algebraMap _ _ (algebraMap R (Localization.Away t) q)
    with hx'
  have hL : ∀ z : Localization.Away t, L (algebraMap _ (FractionRing (Localization.Away t)) z) = l z :=
    fun z ↦ IsFractionRing.lift_algebraMap hLinearInjective z
  have hLx : L x' = algebraMap R K p / algebraMap R K q := by
    rw [hx', map_div₀, hL, hL]
    exact congrArg₂ (· / ·) (hl p) (hl q)
  have hxA : IsIntegral (Localization.Away t) (algebraMap R K p / algebraMap R K q) := hx.tower_top
  rw [← hLx] at hxA
  have hIntegral : IsIntegral (Localization.Away t) x' := (isIntegral_algHom_iff L L.toRingHom.injective).mp hxA
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (Localization.Away t))).mp hIntegral
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  change IsLocalization.mk' _ c s = y at hcs
  subst hcs
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨k, c, ?_⟩
  have hLMk : l (IsLocalization.mk' (Localization.Away t) c s) = algebraMap R K p / algebraMap R K q := by
    rw [← hLx, ← hy, hL]
  have h := (IsLocalization.lift_mk'_spec hunit c _ s).mp hLMk
  rw [← hk, map_pow] at h
  rw [h, mul_comm]

private theorem localization_frameDet_integrallyClosed (hfin : thetaJacobianModuleFinite g M) (hTraceEq12 : thetaJacobianTrdegBound g M)
    (f : Frame g M) (h0 : frameJacobianForm M f ≠ 0) : IsIntegrallyClosed (Localization.Away (frameDeterminant M f)) := by
  have hScalarCondition : frameDeterminant M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away (frameDeterminant M f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hScalarCondition)
  let : Algebra (MvPolynomial (ExtendedSymmetricIndex g) ℚ) (Localization.Away (frameDeterminant M f)) :=
    (aeval (fun i ↦ algebraMap (thetaJacobianAlgebra g M) (Localization.Away (frameDeterminant M f))
      (thetaCoordinate M (f i))) : MvPolynomial (ExtendedSymmetricIndex g) ℚ →ₐ[ℚ] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (ExtendedSymmetricIndex g) ℚ) (Localization.Away (frameDeterminant M f)) :=
    theta_coordinates_etale_away_det hfin hTraceEq12 f
  exact ArithmeticCore.HeightUnderFieldExtension.is_integrally_closed_of_etale (P := MvPolynomial (ExtendedSymmetricIndex g) ℚ)

private theorem exists_eq_div2 {x : FunctionField3 g} (hx : x ∈ thetaJacobianField g M) :
    ∃ p q : thetaJacobianAlgebra g M, x = subalgebraToFunctionField g M p / subalgebraToFunctionField g M q := by
  rw [thetaJacobianField, Subfield.mem_closure_iff] at hx
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact ⟨⟨p', hp'⟩, ⟨q', hq'⟩, rfl⟩

private theorem isIntegral_of_isIntegral_image {x : FunctionField3 g} (hxi : IsIntegral (thetaJacobianAlgebraImage g M) x) :
    IsIntegral (thetaJacobianAlgebra g M) x := by
  let e : thetaJacobianAlgebra g M ≃ₐ[ℚ] thetaJacobianAlgebraImage g M := Subalgebra.equivMapOfInjective (thetaJacobianAlgebra g M)
    (IsScalarTower.toAlgHom ℚ (SiegelChartAlgebra g) (FunctionField3 g)) (IsFractionRing.injective (SiegelChartAlgebra g) (FunctionField3 g))
  have hcomp : (algebraMap (thetaJacobianAlgebra g M) (FunctionField3 g)).comp e.symm.toRingHom =
      (RingHom.id (FunctionField3 g)).comp (algebraMap (thetaJacobianAlgebraImage g M) (FunctionField3 g)) := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply s)
  exact IsIntegral.map_of_comp_eq _ _ hcomp hxi

private theorem integral_mul_det_pow_mem (hfin : thetaJacobianModuleFinite g M) (hTraceEq12 : thetaJacobianTrdegBound g M)
    (f : Frame g M) {x : FunctionField3 g} (hx : x ∈ thetaJacobianField g M) (hxi : IsIntegral (thetaJacobianAlgebraImage g M) x) :
    ∃ k : ℕ, x * subalgebraToFunctionField g M (frameDeterminant M f) ^ k ∈ thetaJacobianAlgebraImage g M := by
  by_cases h0 : frameJacobianForm M f = 0
  · refine ⟨1, ?_⟩
    have h1 : subalgebraToFunctionField g M (frameDeterminant M f) = 0 := by
      rw [toFraction_apply]
      exact (congrArg _ h0).trans (map_zero _)
    rw [h1, pow_one, mul_zero]
    exact zero_mem _
  have hScalarCondition : frameDeterminant M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have := localization_frameDet_integrallyClosed hfin hTraceEq12 f h0
  obtain ⟨p, q, rfl⟩ := exists_eq_div2 hx
  obtain ⟨k, c, hc⟩ := integral_fraction_mul_pow_mem (K := FunctionField3 g) (injective_subalgebraToFunctionField g M) hScalarCondition
    (isIntegral_of_isIntegral_image hxi)
  refine ⟨k, ?_⟩
  have hc' : subalgebraToFunctionField g M c = subalgebraToFunctionField g M p / subalgebraToFunctionField g M q * subalgebraToFunctionField g M (frameDeterminant M f) ^ k := hc
  rw [← hc']
  exact toFraction_mem_image c

theorem integral_mul_product_pow_mem (hfin : thetaJacobianModuleFinite g M) (hTraceEq12 : thetaJacobianTrdegBound g M)
    (hAdmissible49 : ThetaProductRadicalMembership g M) {n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ}
    (hn : ∀ σ, n σ ≠ 0 → IsParityLift σ) {x : FunctionField3 g} (hx : x ∈ thetaJacobianField g M)
    (hxi : IsIntegral (thetaJacobianAlgebraImage g M) x) :
    ∃ m : ℕ, x * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n) ^ m ∈ thetaJacobianAlgebraImage g M := by
  classical
  let J : Ideal (thetaJacobianAlgebra g M) :=
    { carrier := {r | x * subalgebraToFunctionField g M r ∈ thetaJacobianAlgebraImage g M}
      add_mem' := fun {a b} ha hb ↦ by
        change x * subalgebraToFunctionField g M (a + b) ∈ thetaJacobianAlgebraImage g M
        rw [toFraction_add, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change x * subalgebraToFunctionField g M 0 ∈ thetaJacobianAlgebraImage g M
        rw [toFraction_zero, mul_zero]
        exact zero_mem _
      smul_mem' := fun c r hr ↦ by
        change x * subalgebraToFunctionField g M (c * r) ∈ thetaJacobianAlgebraImage g M
        rw [map_mul3, mul_left_comm]
        exact mul_mem (toFraction_mem_image c) hr }
  have hW : ∀ f, frameDeterminant M f ∈ J.radical := fun f ↦ by
    obtain ⟨k, hk⟩ := integral_mul_det_pow_mem hfin hTraceEq12 f hx hxi
    refine ⟨k, ?_⟩
    change x * subalgebraToFunctionField g M (frameDeterminant M f ^ k) ∈ thetaJacobianAlgebraImage g M
    rwa [toFraction_pow]
  have hSpanLe : Ideal.span (Set.range fun f : Frame g M => frameDeterminant M f) ≤ J.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hW f)
  have hT : ∀ σ, IsParityLift σ → selectedThetaProduct M σ ∈ J.radical := fun σ hσ ↦ by
    have h := Ideal.radical_mono hSpanLe (hAdmissible49.1 σ hσ).1
    rwa [Ideal.radical_idem] at h
  have hsum : (⟨thetaProductLinearCombination M n, theta_product_sum_mem_algebra M n⟩ : thetaJacobianAlgebra g M) =
      ∑ σ, (n σ : thetaJacobianAlgebra g M) * selectedThetaProduct M σ := by
    apply Subtype.ext
    simp [thetaProductLinearCombination]
  have hch : (⟨thetaProductLinearCombination M n, theta_product_sum_mem_algebra M n⟩ : thetaJacobianAlgebra g M) ∈ J.radical := by
    rw [hsum]
    refine Ideal.sum_mem _ fun σ _ ↦ ?_
    by_cases h : n σ = 0
    · simp [h]
    · exact Ideal.mul_mem_left _ _ (hT σ (hn σ h))
  obtain ⟨m, hm⟩ := hch
  refine ⟨m, ?_⟩
  have h : x * subalgebraToFunctionField g M (⟨thetaProductLinearCombination M n, theta_product_sum_mem_algebra M n⟩ ^ m) ∈ thetaJacobianAlgebraImage g M := hm
  rwa [toFraction_pow] at h

end ArithmeticCore.AbelianHeights2
