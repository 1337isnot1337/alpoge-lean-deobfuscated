/- Reading edition
Proves that quotienting an étale algebra localized at a prime by selected coordinates in
that prime preserves regularity, computes the dimension drop, and extends those
coordinates to regular parameters.
-/

import Mathlib
import R.AdditionalResults.E.EtalePolynomialLocalRegularity
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.D.DerivationLocalizationAndDenominators
import R.AdditionalResults.R.RegularLocalRingsAndParameterProducts
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

namespace SchemeGeometry

noncomputable def coordinateIdeal2 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] (J : Finset (Fin m)) : Ideal S :=
  Ideal.span (coordinateImage k m S '' (J : Set (Fin m)))

theorem coordinate_ideal_eq_span2 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] (J : Finset (Fin m)) :
    coordinateIdeal2 k m S J = Ideal.span (coordinateImage k m S '' (J : Set (Fin m))) :=
  rfl

theorem coordinate_mem_coordinate_ideal (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (affineCoordinateRing k m) S] (J : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ J) : coordinateImage k m S j ∈ coordinateIdeal2 k m S J :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

theorem coordinate_ideal_le (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] (J : Finset (Fin m)) (I : Ideal S)
    (hI : ∀ j ∈ J, coordinateImage k m S j ∈ I) : coordinateIdeal2 k m S J ≤ I := by
  refine Ideal.span_le.mpr ?_
  rintro x ⟨j, hj, rfl⟩
  exact hI j (Finset.mem_coe.mp hj)

theorem map_polynomial_coordinate_ideal2 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (affineCoordinateRing k m) S] (J : Finset (Fin m)) :
    Ideal.map (algebraMap (affineCoordinateRing k m) S) (polynomialCoordinateIdeal k m J) =
      coordinateIdeal2 k m S J := by
  rw [coordinate_ideal_eq_span2, polynomial_coordinate_ideal_def, Ideal.map_span, Set.image_image]
  rfl

@[reducible] noncomputable def remainingVariablesQuotientAlgebra (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S] (J : Finset (Fin m)) :
    Algebra (MvPolynomial (ULift.{u} (Fin (m - J.card))) k) (S ⧸ coordinateIdeal2 k m S J) :=
  RingHom.toAlgebra
    (((Ideal.Quotient.mk (coordinateIdeal2 k m S J)).comp
      (algebraMap (affineCoordinateRing k m) S)).comp (includeRemainingVariables k m J).toRingHom)

private theorem etale_coordinate_algebraMap (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S] :
    (algebraMap (affineCoordinateRing k m) S).Etale := by
  have hiff : (algebraMap (affineCoordinateRing k m) S).toAlgebra
      = (inferInstance : Algebra (affineCoordinateRing k m) S) :=
    Algebra.algebra_ext _ _ fun r => rfl
  show @Algebra.Etale _ _ _ _ (algebraMap (affineCoordinateRing k m) S).toAlgebra
  rw [hiff]
  infer_instance

theorem regular_local_coordinate_quotient (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (hIndexJ : ∀ j ∈ J, coordinateImage k m S j ∈ q) :
    IsRegularLocalRing
      (A ⧸ Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J)) := by
  classical
  have hIq : coordinateIdeal2 k m S J ≤ q := coordinate_ideal_le k m S J q hIndexJ
  have hq' : (Ideal.map (Ideal.Quotient.mk (coordinateIdeal2 k m S J)) q).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hIq)
  let quotientAlgebra2 : Algebra (affineCoordinateRing k (m - J.card)) (S ⧸ coordinateIdeal2 k m S J) :=
    remainingVariablesQuotientAlgebra k m S J
  have : Algebra.Etale (affineCoordinateRing k (m - J.card)) (S ⧸ coordinateIdeal2 k m S J) :=
    etale_remaining_variables_quotient k m J (algebraMap (affineCoordinateRing k m) S)
      (etale_coordinate_algebraMap k m S) (coordinateIdeal2 k m S J)
      (map_polynomial_coordinate_ideal2 k m S J).symm
  have h2 : Submonoid.map (Ideal.Quotient.mk (coordinateIdeal2 k m S J)) q.primeCompl
      = (Ideal.map (Ideal.Quotient.mk (coordinateIdeal2 k m S J)) q).primeCompl := by
    ext x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    constructor
    · rintro ⟨b, hb, hba⟩ hcon
      refine hb ((Ideal.mem_quotient_iff_mem hIq).mp ?_)
      rw [hba]
      exact hcon
    · intro ha
      exact ⟨a, fun hq => ha ((Ideal.mem_quotient_iff_mem hIq).mpr hq), rfl⟩
  have hloc : IsLocalization
      (Submonoid.map (Ideal.Quotient.mk (coordinateIdeal2 k m S J)) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J)) :=
    inferInstanceAs (IsLocalization
      (Algebra.algebraMapSubmonoid (S ⧸ coordinateIdeal2 k m S J) q.primeCompl)
      (A ⧸ Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J)))
  have : IsLocalization (Ideal.map (Ideal.Quotient.mk (coordinateIdeal2 k m S J)) q).primeCompl
      (A ⧸ Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J)) := h2 ▸ hloc
  exact regular_local_etale_localization k (m - J.card)
    (S ⧸ coordinateIdeal2 k m S J)
    (Ideal.map (Ideal.Quotient.mk (coordinateIdeal2 k m S J)) q)
    (A ⧸ Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J))

private theorem coord_not_mem_sq_sup_coord_ideal (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (affineCoordinateRing k m) S] [Algebra.Etale (affineCoordinateRing k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J' : Finset (Fin m))
    (hJ' : ∀ i ∈ J', coordinateImage k m S i ∈ q) (j : Fin m) (hj : j ∉ J') :
    algebraMap S A (coordinateImage k m S j) ∉
      IsLocalRing.maximalIdeal A ^ 2 ⊔ Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J') := by
  classical
  let baseAlgebraS : Algebra k S := ((algebraMap (affineCoordinateRing k m) S).comp
    (algebraMap k (affineCoordinateRing k m))).toAlgebra
  have : IsScalarTower k (affineCoordinateRing k m) S := IsScalarTower.of_algebraMap_eq' rfl
  let baseAlgebraA : Algebra k A := ((algebraMap S A).comp (algebraMap k S)).toAlgebra
  have : IsScalarTower k S A := IsScalarTower.of_algebraMap_eq' rfl
  let D : Derivation k S S :=
    CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  let localDerivation : Derivation k A A := D.localizeDerivation q.primeCompl
  have hDA : ∀ s : S, localDerivation (algebraMap S A s) = algebraMap S A (D s) :=
    Derivation.localizeDerivation_algebraMap D q.primeCompl
  have hDCoordOne : D (coordinateImage k m S j) = 1 :=
    CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin m)) S (ULift.up.{u} j)
  have hDCoordZero : ∀ i : Fin m, i ≠ j → D (coordinateImage k m S i) = 0 := by
    intro i hiNeJ
    have hUpNe : (ULift.up.{u} j) ≠ ULift.up.{u} i := fun h => hiNeJ (congrArg ULift.down h).symm
    exact CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin m)) S
      (ULift.up.{u} j) (ULift.up.{u} i) hUpNe
  have hMapCoordIdeal : Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J')
      = Ideal.span ((fun i : Fin m => algebraMap S A (coordinateImage k m S i)) ''
        (J' : Set (Fin m))) := by
    rw [coordinate_ideal_eq_span2, Ideal.map_span, Set.image_image]
  have hMappedCoordSpan : Ideal.span ((fun i : Fin m => algebraMap S A (coordinateImage k m S i)) ''
      (J' : Set (Fin m))) ≤ IsLocalRing.maximalIdeal A := by
    refine Ideal.span_le.mpr ?_
    rintro x ⟨i, hi, rfl⟩
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (coordinateImage k m S i)
      inferInstance).mpr (hJ' i (Finset.mem_coe.mp hi))
  intro hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hmem
  have hsq : IsLocalRing.maximalIdeal A ^ 2
      = IsLocalRing.maximalIdeal A * IsLocalRing.maximalIdeal A := sq _
  rw [hsq] at ha
  have haMaxIdeal : localDerivation a ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro p hp r hr
      rw [localDerivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_right _ _ hr)
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy
  rw [hMapCoordIdeal] at hb
  have hbMaxIdeal : localDerivation b ∈ IsLocalRing.maximalIdeal A := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hb
    · rintro z ⟨i, hi, rfl⟩
      rw [hDA, hDCoordZero i (by rintro rfl; exact hj (Finset.mem_coe.mp hi)), map_zero]
      exact zero_mem _
    · rw [map_zero]
      exact zero_mem _
    · intro x y hx hy hxMem18 ihY
      rw [map_add]
      exact add_mem hxMem18 ihY
    · intro c x hx hxMem18
      have hxm : x ∈ IsLocalRing.maximalIdeal A := hMappedCoordSpan hx
      rw [smul_eq_mul, localDerivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hxMem18) (Ideal.mul_mem_right _ _ hxm)
  have hWeightCoordOne : localDerivation (algebraMap S A (coordinateImage k m S j)) = 1 := by
    rw [hDA, hDCoordOne, map_one]
  rw [← hab, map_add] at hWeightCoordOne
  have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [← hWeightCoordOne]
    exact add_mem haMaxIdeal hbMaxIdeal
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem krullDim_coordinate_quotient_add_card (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] (J : Finset (Fin m))
    (hIndexJ : ∀ j ∈ J, coordinateImage k m S j ∈ q) :
    ringKrullDim (A ⧸ Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J)) +
        (J.card : WithBot ℕ∞) = ringKrullDim A := by
  classical
  have : IsRegularLocalRing A := regular_local_etale_localization k m S q A
  revert hIndexJ
  induction J using Finset.induction_on with
  | empty =>
      intro _
      have h0 : Ideal.map (algebraMap S A) (coordinateIdeal2 k m S (∅ : Finset (Fin m))) = ⊥ := by
        rw [coordinate_ideal_eq_span2]
        simp
      have hBotKer : (⊥ : Ideal A) = RingHom.ker (RingHom.id A) := by
        ext a
        simp [RingHom.mem_ker]
      have e : (A ⧸ (⊥ : Ideal A)) ≃+* A :=
        (Ideal.quotEquivOfEq hBotKer).trans
          (RingHom.quotientKerEquivOfSurjective
            (show Function.Surjective (RingHom.id A) from fun a => ⟨a, rfl⟩))
      rw [h0, ringKrullDim_eq_of_ringEquiv e]
      simp
  | @insert j J' hjMemJ ih =>
      intro hIndexJ
      have hJ' : ∀ i ∈ J', coordinateImage k m S i ∈ q := fun i hi =>
        hIndexJ i (Finset.mem_insert_of_mem hi)
      have hCoordMemQ : coordinateImage k m S j ∈ q := hIndexJ j (Finset.mem_insert_self _ _)
      set I' := Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J') with hI'
      have hR : IsRegularLocalRing (A ⧸ I') :=
        regular_local_coordinate_quotient k m S q A J' hJ'
      set y : A := algebraMap S A (coordinateImage k m S j) with hy
      have hMapInsertIdeal : Ideal.map (algebraMap S A) (coordinateIdeal2 k m S (insert j J'))
          = I' ⊔ Ideal.span {y} := by
        rw [hI', hy, coordinate_ideal_eq_span2, coordinate_ideal_eq_span2, Finset.coe_insert,
          Set.image_insert_eq, Ideal.span_insert, Ideal.map_sup, Ideal.map_span, Ideal.map_span,
          Set.image_singleton]
        exact sup_comm _ _
      have hMapSpanY : Ideal.map (Ideal.Quotient.mk I') (Ideal.span {y})
          = Ideal.span {Ideal.Quotient.mk I' y} := by
        rw [Ideal.map_span, Set.image_singleton]
      have e := (Ideal.quotEquivOfEq hMapSpanY.symm).trans
        (DoubleQuot.quotQuotEquivQuotSup I' (Ideal.span {y}))
      have hKrullDimQuot : ringKrullDim
          (A ⧸ Ideal.map (algebraMap S A) (coordinateIdeal2 k m S (insert j J')))
          = ringKrullDim ((A ⧸ I') ⧸ Ideal.span {Ideal.Quotient.mk I' y}) := by
        rw [hMapInsertIdeal]
        exact (ringKrullDim_eq_of_ringEquiv e).symm
      have hMaxIdealQuotientPrime : IsLocalRing.maximalIdeal (A ⧸ I')
          = Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A) :=
        (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I')
          Ideal.Quotient.mk_surjective).symm
      have hy1 : Ideal.Quotient.mk I' y ∈ IsLocalRing.maximalIdeal (A ⧸ I') := by
        rw [hMaxIdealQuotientPrime, hy]
        exact Ideal.mem_map_of_mem _
          ((IsLocalization.AtPrime.to_map_mem_maximal_iff A q (coordinateImage k m S j)
            inferInstance).mpr hCoordMemQ)
      have hy2 : Ideal.Quotient.mk I' y ∉ IsLocalRing.maximalIdeal (A ⧸ I') ^ 2 := by
        rw [hMaxIdealQuotientPrime, ← Ideal.map_pow]
        intro hcon
        have hyComapMem : y ∈ Ideal.comap (Ideal.Quotient.mk I')
            (Ideal.map (Ideal.Quotient.mk I') (IsLocalRing.maximalIdeal A ^ 2)) := hcon
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hyComapMem
        rw [hy, hI'] at hyComapMem
        exact coord_not_mem_sq_sup_coord_ideal k m S q A J' hJ' j hjMemJ hyComapMem
      have hRegularQuot :=
        IsRegularLocalRing.quotient_parameter_dim_add_one hy1 hy2
      rw [hKrullDimQuot, Finset.card_insert_of_notMem hjMemJ]
      have hcard : (((J'.card + 1 : ℕ)) : WithBot ℕ∞) = 1 + (J'.card : WithBot ℕ∞) := by
        push_cast
        ring
      rw [hcard, ← add_assoc, hRegularQuot]
      exact ih hJ'

private theorem exists_generators_maximal_ideal_card_dim (Q : Type u) [CommRing Q] [IsRegularLocalRing Q] :
    ∃ (n : ℕ) (z : Fin n → Q), Ideal.span (Set.range z) = IsLocalRing.maximalIdeal Q ∧
      (n : WithBot ℕ∞) = ringKrullDim Q := by
  classical
  have : IsLocalRing Q := inferInstance
  have : IsNoetherianRing Q := inferInstance
  have : Module.Finite (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) :=
    inferInstance
  have hResidueSurjective : Function.Surjective (algebraMap Q (IsLocalRing.ResidueField Q)) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨y, rfl⟩
  set b := Module.finBasis (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q) with hb
  have hsurj : Function.Surjective (IsLocalRing.maximalIdeal Q).toCotangent :=
    Ideal.toCotangent_surjective _
  choose w hw using fun i => hsurj (b i)
  have hSpanBTop : Submodule.span Q (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Submodule.span (IsLocalRing.ResidueField Q) (Set.range b) := by
      rw [b.span_eq]
      trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · intro y hy
      exact Submodule.subset_span hy
    · exact zero_mem _
    · intro y z _ _ hy hz
      exact add_mem hy hz
    · intro c y _ hy
      obtain ⟨c', rfl⟩ := hResidueSurjective c
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ _ hy
  have hCotangentImage : ⇑(IsLocalRing.maximalIdeal Q).toCotangent '' (Set.range w) = Set.range b := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext hw)
  have hSpanWTop : Submodule.span Q (Set.range w) = ⊤ := by
    refine IsLocalRing.CotangentSpace.map_eq_top_iff.mp ?_
    rw [Submodule.map_span, hCotangentImage]
    exact hSpanBTop
  refine ⟨Module.finrank (IsLocalRing.ResidueField Q) (IsLocalRing.CotangentSpace Q),
    fun i => ((w i : Q)), ?_, ?_⟩
  · have h1 : Submodule.map (IsLocalRing.maximalIdeal Q).subtype
        (Submodule.span Q (Set.range w)) = Ideal.span (Set.range fun i => ((w i : Q))) := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [← h1, hSpanWTop, Submodule.map_subtype_top]
  · exact (IsRegularLocalRing.iff_finrank_cotangentSpace Q).mp ‹_›

theorem exists_parameters_extending_coords (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (affineCoordinateRing k m) S]
    [Algebra.Etale (affineCoordinateRing k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J₀ : Finset (Fin m))
    (hJ₀ : ∀ j ∈ J₀, coordinateImage k m S j ∈ q) :
    ∃ (d : ℕ) (x : Fin d → S),
      (∀ i, x i ∈ q) ∧
      (∀ j ∈ J₀, ∃ i, x i = coordinateImage k m S j) ∧
      Ideal.span (Set.range fun i => algebraMap S A (x i)) = IsLocalRing.maximalIdeal A ∧
      (d : WithBot ℕ∞) = ringKrullDim A := by
  classical
  set I := Ideal.map (algebraMap S A) (coordinateIdeal2 k m S J₀) with hI3
  have hreg : IsRegularLocalRing (A ⧸ I) :=
    regular_local_coordinate_quotient k m S q A J₀ hJ₀
  have : IsLocalRing (A ⧸ I) := inferInstance
  obtain ⟨n, z, hGenSpan, hzSpec7⟩ := exists_generators_maximal_ideal_card_dim (A ⧸ I)
  have hILeMax : I ≤ IsLocalRing.maximalIdeal A := by
    rw [hI3]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro s hs
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q s inferInstance).mpr
      (coordinate_ideal_le k m S J₀ q hJ₀ hs)
  have hMaxIdealQuotient : IsLocalRing.maximalIdeal (A ⧸ I)
      = Ideal.map (Ideal.Quotient.mk I) (IsLocalRing.maximalIdeal A) :=
    (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective).symm
  choose a ha using fun i : Fin n => Ideal.Quotient.mk_surjective (z i)
  have haMemMax : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    refine (Ideal.mem_quotient_iff_mem hILeMax).mp ?_
    rw [← hMaxIdealQuotient, ha i, ← hGenSpan]
    exact Ideal.subset_span ⟨i, rfl⟩
  choose gens7 hrNeTop using fun i : Fin n => IsLocalization.surj (M := q.primeCompl) (a i)
  have hsq : ∀ i : Fin n, (gens7 i).1 ∈ q := by
    intro i
    refine (IsLocalization.AtPrime.to_map_mem_maximal_iff A q (gens7 i).1 inferInstance).mp ?_
    rw [← hrNeTop i]
    exact Ideal.mul_mem_right _ _ (haMemMax i)
  refine ⟨J₀.card + n,
    Fin.append
      (fun i : Fin J₀.card => coordinateImage k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
      (fun i : Fin n => (gens7 i).1), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hJ₀ _ (J₀.equivFin.symm i).2
    · rw [Fin.append_right]
      exact hsq i
  · intro j hj
    refine ⟨Fin.castAdd n (J₀.equivFin ⟨j, hj⟩), ?_⟩
    rw [Fin.append_left, Equiv.symm_apply_apply]
  · have hxq : ∀ i : Fin (J₀.card + n),
        Fin.append
          (fun i : Fin J₀.card =>
            coordinateImage k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (gens7 i).1) i ∈ q := by
      intro i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left]
        exact hJ₀ _ (J₀.equivFin.symm i).2
      · rw [Fin.append_right]
        exact hsq i
    have hSpanEq : Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            coordinateImage k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (gens7 i).1) i)) ≤ IsLocalRing.maximalIdeal A := by
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q _ inferInstance).mpr (hxq i)
    have hILeSpan : I ≤ Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            coordinateImage k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (gens7 i).1) i)) := by
      rw [hI3, coordinate_ideal_eq_span2, Ideal.map_span, Set.image_image]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      refine Ideal.subset_span ⟨Fin.castAdd n (J₀.equivFin ⟨j, Finset.mem_coe.mp hj⟩), ?_⟩
      refine congrArg (algebraMap S A) ?_
      rw [Fin.append_left, Equiv.symm_apply_apply]
    refine le_antisymm hSpanEq ?_
    intro y hy
    refine (Ideal.mem_quotient_iff_mem hILeSpan).mp ?_
    have hz : ∀ i : Fin n, z i ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
        algebraMap S A (Fin.append
          (fun i : Fin J₀.card =>
            coordinateImage k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
          (fun i : Fin n => (gens7 i).1) i))) := by
      intro i
      have hunit : IsUnit (Ideal.Quotient.mk I (algebraMap S A ((gens7 i).2 : S))) :=
        (IsLocalization.map_units A ((gens7 i).2)).map (Ideal.Quotient.mk I)
      obtain ⟨v, hvInv⟩ := isUnit_iff_exists_inv.mp hunit
      have hmem : Ideal.Quotient.mk I (algebraMap S A ((gens7 i).1))
          ∈ Ideal.map (Ideal.Quotient.mk I) (Ideal.span (Set.range fun i =>
            algebraMap S A (Fin.append
              (fun i : Fin J₀.card =>
                coordinateImage k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
              (fun i : Fin n => (gens7 i).1) i))) := by
        refine Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Fin.natAdd J₀.card i, ?_⟩)
        exact congrArg (algebraMap S A) (Fin.append_right _ _ i)
      have heq : Ideal.Quotient.mk I (algebraMap S A ((gens7 i).1))
          = z i * Ideal.Quotient.mk I (algebraMap S A ((gens7 i).2 : S)) := by
        rw [← hrNeTop i, map_mul, ha i]
      have hzi : z i = Ideal.Quotient.mk I (algebraMap S A ((gens7 i).1)) * v := by
        rw [heq, mul_assoc, hvInv, mul_one]
      rw [hzi]
      exact Ideal.mul_mem_right _ _ hmem
    have hMaxLeMap : IsLocalRing.maximalIdeal (A ⧸ I) ≤ Ideal.map (Ideal.Quotient.mk I)
        (Ideal.span (Set.range fun i =>
          algebraMap S A (Fin.append
            (fun i : Fin J₀.card =>
              coordinateImage k m S ((J₀.equivFin.symm i : {x // x ∈ J₀}) : Fin m))
            (fun i : Fin n => (gens7 i).1) i))) := by
      rw [← hGenSpan]
      refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact hz i
    refine hMaxLeMap ?_
    rw [hMaxIdealQuotient]
    exact Ideal.mem_map_of_mem _ hy
  · have h2 := krullDim_coordinate_quotient_add_card k m S q A J₀ hJ₀
    rw [← hI3] at h2
    rw [← h2, ← hzSpec7, Nat.cast_add]
    exact add_comm _ _

end SchemeGeometry
