/- Reading edition
Compares Krull dimensions of schemes and stalks along étale, smooth and flat morphisms,
using unramified prime chains and going-down, and shows that field base change of a smooth
scheme preserves dimension.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.F.FieldBaseChangeOfNormalCrossings
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.K.KrullDimensionOfEtaleCharts
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.A.AffineOpenNeighborhoods
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.F.FiniteKrullDimensionOverFields
import R.AdditionalResults.P.PrincipalizationAlgorithmRequirements
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u v w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace SchemeGeometry

theorem schemeDimNat_eq_of_krullDim_eq {V P : Scheme.{u}}
    (h : topologicalKrullDim ↥V = topologicalKrullDim ↥P) :
    schemeDimNat V = schemeDimNat P := by
  rw [schemeDimNat_eq, schemeDimNat_eq, h]

theorem ringKrullDim_stalk_open_restrict (X : Scheme.{u}) (U : X.Opens) (x : U.toScheme) :
    ringKrullDim (U.toScheme.presheaf.stalk x) = ringKrullDim (X.presheaf.stalk (U.ι.base x)) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι x) := inferInstance
  exact (ringKrullDim_eq_of_ringEquiv
    (asIso (Scheme.Hom.stalkMap U.ι x)).commRingCatIsoToRingEquiv).symm

private theorem isNoetherianRing_stalk_open_restrict {X : Scheme.{u}} (U : X.Opens)
    (y : U.toScheme) (h : IsNoetherianRing (X.presheaf.stalk (U.ι.base y))) :
    IsNoetherianRing (U.toScheme.presheaf.stalk y) := by
  have : IsIso (Scheme.Hom.stalkMap U.ι y) := inferInstance
  have := h
  exact isNoetherianRing_of_ringEquiv _
    (asIso (Scheme.Hom.stalkMap U.ι y)).commRingCatIsoToRingEquiv

theorem stalk_krullDim_le_of_jacobianChart {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (x : X) (hx : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) ≤ ((m : ℕ∞) : WithBot ℕ∞) := by
  have := c.etale2
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    isNoetherianRing_stalk_open_restrict U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      ≤ ((m : ℕ∞) : WithBot ℕ∞) :=
    etale_affineSpace_stalk_krullDim_le c.map (⟨x, hx⟩ : U.toScheme)
  rw [ringKrullDim_stalk_open_restrict X U (⟨x, hx⟩ : U.toScheme)] at h1
  exact h1

theorem jacobianChart_dim_le_krullDim {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.IsLocallyNoetherian X]
    {U : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (hNonzero : (U : Set ↥X).Nonempty) :
    ((m : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim ↥X := by
  obtain ⟨x, hx, hxProp⟩ := exists_closed_point_in_affineOpen U hU hNonzero
  have : IsAffine U.toScheme := hU
  have := c.etale2
  have : IsNoetherianRing (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) :=
    isNoetherianRing_stalk_open_restrict U _ inferInstance
  have h1 : ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme))
      = ((m : ℕ∞) : WithBot ℕ∞) :=
    etale_affineSpace_closedPoint_stalk_dim c.map (⟨x, hx⟩ : U.toScheme) hxProp
  have h2 := ringKrullDim_stalk_open_restrict X U (⟨x, hx⟩ : U.toScheme)
  have h3 := stalk_krullDim_le_topKrullDim X (U.ι.base (⟨x, hx⟩ : U.toScheme))
  calc ((m : ℕ∞) : WithBot ℕ∞)
      = ringKrullDim (U.toScheme.presheaf.stalk (⟨x, hx⟩ : U.toScheme)) := h1.symm
    _ = ringKrullDim (X.presheaf.stalk (U.ι.base (⟨x, hx⟩ : U.toScheme))) := h2
    _ ≤ topologicalKrullDim ↥X := h3

private theorem isField_of_formallyUnramified_domain (K : Type v) (D : Type w) [Field K]
    [CommRing D] [IsDomain D] [Algebra K D] [Algebra.EssFiniteType K D]
    [Algebra.FormallyUnramified K D] : IsField D := by
  have : Algebra.FormallyUnramified D (FractionRing D) :=
    Algebra.FormallyUnramified.of_isLocalization (nonZeroDivisors D)
  have : Algebra.EssFiniteType D (FractionRing D) :=
    Algebra.EssFiniteType.of_isLocalization (FractionRing D) (nonZeroDivisors D)
  have : Algebra.FormallyUnramified K (FractionRing D) :=
    Algebra.FormallyUnramified.comp K D (FractionRing D)
  have : Algebra.EssFiniteType K (FractionRing D) :=
    Algebra.EssFiniteType.comp K D (FractionRing D)
  have : Algebra.IsSeparable K (FractionRing D) :=
    (Algebra.FormallyUnramified.iff_isSeparable K (FractionRing D)).mp inferInstance
  have : Algebra.IsIntegral K D :=
    ⟨fun y => (Algebra.IsSeparable.isIntegral K (algebraMap D (FractionRing D) y)).tower_bot
      (IsFractionRing.injective D (FractionRing D))⟩
  exact isField_of_isIntegral_of_isField' (Field.toIsField K)

private theorem prime_eq_bot_of_unramified_domain (R : Type v) (D : Type w) [CommRing R]
    [CommRing D] [IsDomain D] [Algebra R D] [Algebra.EssFiniteType R D]
    [Algebra.FormallyUnramified R D]
    (p : Ideal R) (hp : p.IsPrime) (hKerIff7 : ∀ r : R, algebraMap R D r = 0 ↔ r ∈ p)
    (Q : Ideal D) (hQ : Q.IsPrime) (hComapLe4 : ∀ r : R, algebraMap R D r ∈ Q → r ∈ p) :
    Q = ⊥ := by
  have := hp
  have := hQ
  have : IsDomain (R ⧸ p) := Ideal.Quotient.isDomain p
  obtain ⟨M, hMDef⟩ : ∃ M : Submonoid D, M = Submonoid.map (algebraMap R D) p.primeCompl :=
    ⟨_, rfl⟩
  have hMemM : ∀ r : R, r ∈ p.primeCompl → algebraMap R D r ∈ M := by
    intro r hr
    rw [hMDef]
    exact Submonoid.mem_map.mpr ⟨r, hr, rfl⟩
  have hMLeNzd : M ≤ nonZeroDivisors D := by
    intro z hz
    rw [hMDef] at hz
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp hz
    refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    exact hr ((hKerIff7 r).mp h0)
  have : IsDomain (Localization M) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (Localization M) hMLeNzd
  have : Algebra.FormallyUnramified D (Localization M) :=
    Algebra.FormallyUnramified.of_isLocalization M
  have : Algebra.EssFiniteType D (Localization M) :=
    Algebra.EssFiniteType.of_isLocalization (Localization M) M
  have : Algebra.FormallyUnramified R (Localization M) :=
    Algebra.FormallyUnramified.comp R D (Localization M)
  have : Algebra.EssFiniteType R (Localization M) :=
    Algebra.EssFiniteType.comp R D (Localization M)
  have hPKills : ∀ a : R, a ∈ p → algebraMap R (Localization M) a = 0 := by
    intro a ha
    rw [IsScalarTower.algebraMap_apply R D (Localization M) a, (hKerIff7 a).mpr ha, map_zero]
  have hUnit : ∀ z : nonZeroDivisors (R ⧸ p),
      IsUnit (Ideal.Quotient.lift p (algebraMap R (Localization M)) hPKills (z : R ⧸ p)) := by
    rintro ⟨z, hz⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hNonzero : (Ideal.Quotient.mk p r) ≠ 0 := nonZeroDivisors.ne_zero hz
    have hrp : r ∈ p.primeCompl := fun hmem => hNonzero (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
    have h1 : Ideal.Quotient.lift p (algebraMap R (Localization M)) hPKills
        (Ideal.Quotient.mk p r) = algebraMap D (Localization M) (algebraMap R D r) := by
      rw [Ideal.Quotient.lift_mk, IsScalarTower.algebraMap_apply R D (Localization M) r]
    rw [h1]
    exact IsLocalization.map_units (Localization M) ⟨algebraMap R D r, hMemM r hrp⟩
  let _ : Algebra (FractionRing (R ⧸ p)) (Localization M) :=
    RingHom.toAlgebra (IsLocalization.lift hUnit : FractionRing (R ⧸ p) →+* Localization M)
  have : IsScalarTower R (FractionRing (R ⧸ p)) (Localization M) := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    have h3 : algebraMap R (FractionRing (R ⧸ p)) r
        = algebraMap (R ⧸ p) (FractionRing (R ⧸ p)) (Ideal.Quotient.mk p r) :=
      IsScalarTower.algebraMap_apply R (R ⧸ p) (FractionRing (R ⧸ p)) r
    rw [h3, RingHom.algebraMap_toAlgebra, IsLocalization.lift_eq, Ideal.Quotient.lift_mk]
  have : Algebra.EssFiniteType (FractionRing (R ⧸ p)) (Localization M) :=
    Algebra.EssFiniteType.of_comp R (FractionRing (R ⧸ p)) (Localization M)
  have : Algebra.FormallyUnramified (FractionRing (R ⧸ p)) (Localization M) := by
    apply Algebra.FormallyUnramified.of_restrictScalars (R := R)
  have hField : IsField (Localization M) :=
    isField_of_formallyUnramified_domain (FractionRing (R ⧸ p)) (Localization M)
  by_contra hQNeBot6
  obtain ⟨y, hyQ, hy0⟩ : ∃ y ∈ Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hQNeBot6 ((Submodule.eq_bot_iff Q).mpr hcon)
  have hdisj : Disjoint (M : Set D) ((Q : Set D)) := by
    rw [Set.disjoint_left]
    intro z hzMem hzSpec
    rw [hMDef] at hzMem
    obtain ⟨r, hr, rfl⟩ := Submonoid.mem_map.mp hzMem
    exact hr (hComapLe4 r hzSpec)
  have hQP : (Q.map (algebraMap D (Localization M))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint M (Localization M) Q hQ hdisj
  have hyL : algebraMap D (Localization M) y ≠ 0 := by
    intro h0
    refine hy0 (IsLocalization.injective (Localization M) hMLeNzd ?_)
    rw [h0, map_zero]
  obtain ⟨z, hz⟩ := hField.mul_inv_cancel hyL
  have hmem : algebraMap D (Localization M) y ∈ Q.map (algebraMap D (Localization M)) :=
    Ideal.mem_map_of_mem _ hyQ
  have hOneMem : (1 : Localization M) ∈ Q.map (algebraMap D (Localization M)) := by
    rw [← hz]
    exact Ideal.mul_mem_right z _ hmem
  exact hQP.ne_top ((Ideal.eq_top_iff_one _).mpr hOneMem)

private theorem prime_eq_of_le_of_comap_eq (R : Type v) (S : Type w) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S]
    (q q' : Ideal S) (hq : q.IsPrime) (hq' : q'.IsPrime) (hle : q ≤ q')
    (hc : q.comap (algebraMap R S) = q'.comap (algebraMap R S)) : q = q' := by
  have := hq
  have := hq'
  have : IsDomain (S ⧸ q) := Ideal.Quotient.isDomain q
  have : Algebra.FormallyUnramified R (S ⧸ q) :=
    Algebra.FormallyUnramified.of_surjective (Ideal.Quotient.mkₐ R q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType S (S ⧸ q) :=
    Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ S q) Ideal.Quotient.mk_surjective
  have : Algebra.EssFiniteType R (S ⧸ q) := Algebra.EssFiniteType.comp R S (S ⧸ q)
  have hAlgMap : ∀ r : R, algebraMap R (S ⧸ q) r = Ideal.Quotient.mk q (algebraMap R S r) :=
    fun r => IsScalarTower.algebraMap_apply R S (S ⧸ q) r
  have hQ : (q'.map (Ideal.Quotient.mk q)).IsPrime := by
    refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
    rw [Ideal.mk_ker]
    exact hle
  have hbot : q'.map (Ideal.Quotient.mk q) = ⊥ := by
    refine prime_eq_bot_of_unramified_domain R (S ⧸ q) (q.comap (algebraMap R S))
      inferInstance ?_ (q'.map (Ideal.Quotient.mk q)) hQ ?_
    · intro r
      rw [hAlgMap r, Ideal.Quotient.eq_zero_iff_mem]
      exact Iff.rfl
    · intro r hr
      rw [hAlgMap r] at hr
      have hmem : algebraMap R S r ∈ q' := (Ideal.mem_quotient_iff_mem hle).mp hr
      rw [hc]
      exact hmem
  refine le_antisymm hle ?_
  intro z hz
  have hzMapMem : Ideal.Quotient.mk q z ∈ q'.map (Ideal.Quotient.mk q) := Ideal.mem_map_of_mem _ hz
  rw [hbot] at hzMapMem
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp hzMapMem)

private theorem comap_strictMono_of_unramified (R : Type v) (S : Type w) [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.EssFiniteType R S] [Algebra.FormallyUnramified R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro a b hab
  have hle : a.asIdeal ≤ b.asIdeal := hab.le
  refine lt_of_le_of_ne ?_ ?_
  · exact Ideal.comap_mono hle
  · intro heq
    refine absurd ?_ (ne_of_lt hab)
    exact PrimeSpectrum.ext (prime_eq_of_le_of_comap_eq R S a.asIdeal b.asIdeal a.isPrime b.isPrime hle
      (congrArg PrimeSpectrum.asIdeal heq))

theorem ringKrullDim_le_of_unramified_local (R : Type v) (S : Type w)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
    [Algebra.FormallyUnramified R S] :
    ringKrullDim S ≤ ringKrullDim R := by
  exact Order.krullDim_le_of_strictMono _ (comap_strictMono_of_unramified R S)

private theorem ringKrullDim_le_of_etale_localization {A B R S : Type u} [CommRing A]
    [CommRing B] [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] (φ : A →+* B) (leftMap3 : A →+* R) (rightMap2 : B →+* S) (ψ : R →+* S)
    (submonoidA : Submonoid A) (submonoidB : Submonoid B) (hφ : RingHom.Etale φ)
    (hLoc7 : @IsLocalization A _ submonoidA R _ leftMap3.toAlgebra)
    (hLocalization2 : @IsLocalization B _ submonoidB S _ rightMap2.toAlgebra)
    (hcomm : ∀ a : A, ψ (leftMap3 a) = rightMap2 (φ a)) (hlocal : IsLocalHom ψ) :
    ringKrullDim S ≤ ringKrullDim R := by
  let _ : Algebra A B := φ.toAlgebra
  let _ : Algebra A R := leftMap3.toAlgebra
  let _ : Algebra B S := rightMap2.toAlgebra
  let _ : Algebra R S := ψ.toAlgebra
  let _ : Algebra A S := (rightMap2.comp φ).toAlgebra
  have : IsLocalization submonoidA R := hLoc7
  have : IsLocalization submonoidB S := hLocalization2
  have : Algebra.Etale A B := hφ
  have : IsLocalHom (algebraMap R S) := hlocal
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun a => (hcomm a).symm
  have : Algebra.FormallyUnramified A B := inferInstance
  have : Algebra.FiniteType A B := inferInstance
  have : Algebra.EssFiniteType A B := inferInstance
  have : Algebra.FormallyUnramified B S := Algebra.FormallyUnramified.of_isLocalization (M := submonoidB)
  have : Algebra.EssFiniteType B S := Algebra.EssFiniteType.of_isLocalization S submonoidB
  have : Algebra.FormallyUnramified A S := Algebra.FormallyUnramified.comp A B S
  have : Algebra.EssFiniteType A S := Algebra.EssFiniteType.comp A B S
  have : Algebra.FormallyUnramified R S := Algebra.FormallyUnramified.localization_base submonoidA
  have : Algebra.EssFiniteType R S := Algebra.EssFiniteType.of_comp A R S
  exact ringKrullDim_le_of_unramified_local R S

theorem stalk_krullDim_le_of_etale {Y W : Scheme.{u}} (f : Y ⟶ W)
    [AlgebraicGeometry.Etale f] (y : Y) [IsNoetherianRing (Y.presheaf.stalk y)]
    [IsNoetherianRing (W.presheaf.stalk (f.base y))] :
    ringKrullDim (Y.presheaf.stalk y) ≤ ringKrullDim (W.presheaf.stalk (f.base y)) := by
  have hf : AlgebraicGeometry.Etale f := inferInstance
  obtain ⟨U, hxU, hU⟩ := Scheme.exists_affine_open_mem2 (X := W) (f.base y)
  obtain ⟨V₀, hyV0, hV0Affine⟩ := Scheme.exists_affine_open_mem2 (X := Y) y
  have hyInter : y ∈ (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens) := ⟨hyV0, hxU⟩
  obtain ⟨g, hBasicLe, hyg⟩ :=
    hV0Affine.exists_basicOpen_le (⟨y, hyInter⟩ : (V₀ ⊓ f ⁻¹ᵁ U : Y.Opens)) hyV0
  have hV : IsAffineOpen (Y.basicOpen g) := hV0Affine.basicOpen g
  have hVU : Y.basicOpen g ≤ f ⁻¹ᵁ U := le_trans hBasicLe inf_le_right
  have hyV : y ∈ Y.basicOpen g := hyg
  have hGermComp : f.appLE U (Y.basicOpen g) hVU ≫ Y.presheaf.germ (Y.basicOpen g) y hyV
      = W.presheaf.germ U (f.base y) hxU ≫ f.stalkMap y := by
    simp [Scheme.Hom.appLE]
  have hEtale : RingHom.Etale (f.appLE U (Y.basicOpen g) hVU).hom :=
    AlgebraicGeometry.HasRingHomProperty.appLE (P := @AlgebraicGeometry.Etale) f hf
      ⟨U, hU⟩ ⟨Y.basicOpen g, hV⟩ hVU
  refine ringKrullDim_le_of_etale_localization (f.appLE U (Y.basicOpen g) hVU).hom
    (W.presheaf.germ U (f.base y) hxU).hom
    (Y.presheaf.germ (Y.basicOpen g) y hyV).hom (f.stalkMap y).hom
    (hU.primeIdealOf ⟨f.base y, hxU⟩).asIdeal.primeCompl
    (hV.primeIdealOf ⟨y, hyV⟩).asIdeal.primeCompl hEtale
    (hU.isLocalization_stalk ⟨f.base y, hxU⟩)
    (hV.isLocalization_stalk ⟨y, hyV⟩) (fun a => ?_) inferInstance
  exact congrArg (fun t : Γ(W, U) ⟶ Y.presheaf.stalk y => t.hom a) hGermComp.symm

theorem krullDim_le_of_etale {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian V :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  refine topKrullDim_le_of_stalks V
    (topologicalKrullDim ↥P) ?_
  intro y
  have : IsNoetherianRing (V.presheaf.stalk y) := inferInstance
  have : IsNoetherianRing (P.presheaf.stalk (f.base y)) := inferInstance
  exact le_trans (stalk_krullDim_le_of_etale f y)
    (stalk_krullDim_le_topKrullDim P (f.base y))

theorem schemeDimNat_le_of_etale {V P : Scheme.{u}} (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] [AlgebraicGeometry.IsLocallyNoetherian P]
    (hP : topologicalKrullDim ↥P < ⊤) :
    schemeDimNat V ≤ schemeDimNat P :=
  schemeDimNat_le_of_krullDim_le _ _ (krullDim_le_of_etale f) hP

private theorem locallyNoetherian_of_smooth_over_field {k : Type u} [Field k]
    {P : Scheme.{u}} (toBase4 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth toBase4] :
    AlgebraicGeometry.IsLocallyNoetherian P := by
  refine ⟨fun U => ?_⟩
  exact @is_noetherian_ring_affine_sections k _ _ P toBase4 _ U (sectionsAlgebra4 k toBase4 U.1)
    (algebraMap_sectionAlgebra k toBase4 U.1)

theorem krullDim_le_of_etale_to_smooth {k : Type u} [Field k] {V P : Scheme.{u}}
    (toBase4 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth toBase4] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] :
    topologicalKrullDim ↥V ≤ topologicalKrullDim ↥P := by
  have : AlgebraicGeometry.IsLocallyNoetherian P :=
    locallyNoetherian_of_smooth_over_field toBase4
  exact krullDim_le_of_etale f

theorem schemeDimNat_le_of_etale_to_smooth {k : Type u} [Field k] {V P : Scheme.{u}}
    (toBase4 : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth toBase4] (f : V ⟶ P)
    [AlgebraicGeometry.Etale f] (hP : topologicalKrullDim ↥P < ⊤) :
    schemeDimNat V ≤ schemeDimNat P :=
  schemeDimNat_le_of_krullDim_le _ _
    (krullDim_le_of_etale_to_smooth toBase4 f) hP

private theorem ringKrullDim_le_of_series_lift (R S : Type u) [CommRing R] [CommRing S]
    (h : ∀ l : LTSeries (PrimeSpectrum R), ∃ l' : LTSeries (PrimeSpectrum S),
      l.length = l'.length) :
    ringKrullDim R ≤ ringKrullDim S := by
  show (⨆ l : LTSeries (PrimeSpectrum R), (l.length : WithBot ℕ∞)) ≤ ringKrullDim S
  refine iSup_le fun l => ?_
  obtain ⟨l', hl'⟩ := h l
  rw [hl']
  exact Order.LTSeries.length_le_krullDim l'

private theorem exists_prime_le_of_goingDown (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] (p : PrimeSpectrum R) (Q : PrimeSpectrum S)
    (h : p ≤ PrimeSpectrum.comap (algebraMap R S) Q) :
    ∃ P : PrimeSpectrum S, P ≤ Q ∧ PrimeSpectrum.comap (algebraMap R S) P = p := by
  rcases eq_or_lt_of_le h with heq | hlt
  · exact ⟨Q, le_rfl, heq.symm⟩
  · obtain ⟨hgd⟩ := (inferInstance : Algebra.HasGoingDown R S)
    have hle : p.asIdeal ≤ Ideal.comap (algebraMap R S) Q.asIdeal := by
      have h1 := (PrimeSpectrum.asIdeal_le_asIdeal p
        (PrimeSpectrum.comap (algebraMap R S) Q)).mpr (le_of_lt hlt)
      rwa [PrimeSpectrum.comap_asIdeal] at h1
    have hNonzero : p.asIdeal ≠ Ideal.comap (algebraMap R S) Q.asIdeal := by
      intro hIndexEq22
      have hpComap : p = PrimeSpectrum.comap (algebraMap R S) Q := by
        apply PrimeSpectrum.ext
        rw [PrimeSpectrum.comap_asIdeal]
        exact hIndexEq22
      exact (ne_of_lt hlt) hpComap
    have hlt' : p.asIdeal < Ideal.under R Q.asIdeal := lt_of_le_of_ne hle hNonzero
    obtain ⟨P, hPQ, hPp, hPEq⟩ := hgd Q.asIdeal hlt'
    refine ⟨⟨P, hPp⟩, (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hPQ, ?_⟩
    apply PrimeSpectrum.ext
    rw [PrimeSpectrum.comap_asIdeal]
    exact hPEq.over.symm

private theorem ltSeries_lift_of_goingDown (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.HasGoingDown R S] :
    ∀ (n : ℕ) (l : LTSeries (PrimeSpectrum R)), l.length = n → ∀ Q : PrimeSpectrum S,
      l.last ≤ PrimeSpectrum.comap (algebraMap R S) Q →
      ∃ l' : LTSeries (PrimeSpectrum S), l'.length = n ∧ l'.last ≤ Q ∧
        PrimeSpectrum.comap (algebraMap R S) l'.last = l.last := by
  intro n
  induction n with
  | zero =>
      intro l _hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := exists_prime_le_of_goingDown R S l.last Q hQ
      exact ⟨RelSeries.singleton _ P, rfl, hPQ, hPc⟩
  | succ n ih =>
      intro l hl Q hQ
      obtain ⟨P, hPQ, hPc⟩ := exists_prime_le_of_goingDown R S l.last Q hQ
      have hNonzero : l.length ≠ 0 := by rw [hl]; exact Nat.succ_ne_zero n
      have hlen : l.eraseLast.length = n := by
        have h1 : l.eraseLast.length = l.length - 1 := RelSeries.eraseLast_length l
        omega
      have hlt : l.eraseLast.last < l.last := RelSeries.eraseLast_last_rel_last l hNonzero
      have hle : l.eraseLast.last ≤ PrimeSpectrum.comap (algebraMap R S) P := by
        rw [hPc]
        exact le_of_lt hlt
      obtain ⟨l'', hListAll, hLeAlpha, hLastProp⟩ := ih l.eraseLast hlen P hle
      have hstrict : l''.last < P := by
        refine lt_of_le_of_ne hLeAlpha ?_
        intro hIndexEq22
        rw [hIndexEq22, hPc] at hLastProp
        exact (ne_of_lt hlt) hLastProp.symm
      refine ⟨l''.snoc P hstrict, ?_, ?_, ?_⟩
      · rw [RelSeries.snoc_length, hListAll]
      · rw [RelSeries.last_snoc]
        exact hPQ
      · rw [RelSeries.last_snoc]
        exact hPc

private theorem ringKrullDim_le_of_flat_local (R S : Type u) [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Module.Flat R S] : ringKrullDim R ≤ ringKrullDim S := by
  have : Algebra.HasGoingDown R S := Algebra.HasGoingDown.of_flat
  refine ringKrullDim_le_of_series_lift R S ?_
  intro l
  have hMaxPrime : (IsLocalRing.maximalIdeal S).IsPrime :=
    (IsLocalRing.maximalIdeal.isMaximal S).isPrime
  let Q : PrimeSpectrum S := ⟨IsLocalRing.maximalIdeal S, hMaxPrime⟩
  have hLastLe : l.last.asIdeal ≤ (PrimeSpectrum.comap (algebraMap R S) Q).asIdeal := by
    rw [PrimeSpectrum.comap_asIdeal]
    intro a ha
    rw [Ideal.mem_comap]
    have ha' : a ∈ IsLocalRing.maximalIdeal R :=
      IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top l.last.isPrime) ha
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha'
    show (algebraMap R S) a ∈ IsLocalRing.maximalIdeal S
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    exact ha' (IsLocalHom.map_nonunit a hu)
  obtain ⟨l', hl', -, -⟩ :=
    ltSeries_lift_of_goingDown R S l.length l rfl Q
      ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hLastLe)
  exact ⟨l', hl'.symm⟩

private theorem stalk_krullDim_le_of_smooth {X Y : Scheme.{u}} (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] (y : Y) :
    ringKrullDim (X.presheaf.stalk (f.base y)) ≤ ringKrullDim (Y.presheaf.stalk y) := by
  have hFlat : AlgebraicGeometry.Flat f := inferInstance
  let _ : Algebra ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    (Scheme.Hom.stalkMap f y).hom.toAlgebra
  have : Module.Flat ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y) :=
    AlgebraicGeometry.Flat.stalkMap f y
  have : IsLocalHom
      (algebraMap ↥(X.presheaf.stalk (f.base y)) ↥(Y.presheaf.stalk y)) :=
    inferInstanceAs (IsLocalHom (Scheme.Hom.stalkMap f y).hom)
  exact ringKrullDim_le_of_flat_local _ _

theorem krullDim_le_of_smooth_surjective {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (f : Y ⟶ X)
    [AlgebraicGeometry.Smooth f] [AlgebraicGeometry.Surjective f]
    [AlgebraicGeometry.IsLocallyNoetherian Y] :
    topologicalKrullDim ↥X ≤ topologicalKrullDim ↥Y := by
  refine topKrullDim_le_of_stalks X (topologicalKrullDim ↥Y) ?_
  intro x
  obtain ⟨y, rfl⟩ := f.surjective x
  exact le_trans (stalk_krullDim_le_of_smooth f y)
    (stalk_krullDim_le_topKrullDim Y y)

private theorem fieldBaseChange_fst_surjective {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (f : k →+* K) :
    Function.Surjective (pullback.fst p (fieldSpecMap k K f)).base := by
  have hsq := field_base_change_is_pullback p (CommRingCat.ofHom f)
  have hS : AlgebraicGeometry.Surjective (fieldSpecMap k K f) :=
    SchemeGeometry.fieldSpecMapSurjective k K f
  have : AlgebraicGeometry.Surjective (pullback.fst p (fieldSpecMap k K f)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @AlgebraicGeometry.Surjective) hsq hS
  exact Scheme.Hom.surjective _

private theorem krullDim_pullback_eq_of_surjective {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (hsurj : Function.Surjective (pullback.fst p (Spec.map φ)).base) :
    topologicalKrullDim ↥(pullback p (Spec.map φ)) = topologicalKrullDim ↥X := by
  have : AlgebraicGeometry.IsLocallyNoetherian X :=
    locallyNoetherian_of_smooth_over_field p
  have : AlgebraicGeometry.IsLocallyNoetherian (pullback p (Spec.map φ)) :=
    locallyNoetherian_of_smooth_over_field (pullback.snd p (Spec.map φ))
  refine le_antisymm ?_ ?_
  · refine topKrullDim_le_of_stalks _ _ ?_
    intro y
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_jacobian_chart p ((pullback.fst p (Spec.map φ)).base y)
    obtain ⟨V, -, c', -, hyV, -⟩ := exists_affine_chart_field_base_change p φ c y hxU
    exact le_trans
      (stalk_krullDim_le_of_jacobianChart (pullback.snd p (Spec.map φ)) c' y hyV)
      (jacobianChart_dim_le_krullDim p c hU
        ⟨(pullback.fst p (Spec.map φ)).base y, hxU⟩)
  · refine topKrullDim_le_of_stalks _ _ ?_
    intro x
    obtain ⟨U, m, hxU, hU, ⟨c⟩⟩ := exists_affine_jacobian_chart p x
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨V, -, c', hcSpec, hyV, -⟩ := exists_affine_chart_field_base_change p φ c y hxU
    exact le_trans (stalk_krullDim_le_of_jacobianChart p c _ hxU)
      (jacobianChart_dim_le_krullDim (pullback.snd p (Spec.map φ)) c' hcSpec ⟨y, hyV⟩)

theorem krullDim_fieldBaseChange_eq {k K : Type u} [Field k] [Field K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (f : k →+* K) :
    topologicalKrullDim ↥(pullback p (fieldSpecMap k K f)) = topologicalKrullDim ↥X :=
  krullDim_pullback_eq_of_surjective p (CommRingCat.ofHom f)
    (fieldBaseChange_fst_surjective p f)

theorem ResolutionProblem.dim_baseChange_eq (T : ResolutionProblem.{u}) (hT : T.Valid3) (L : Type u) [Field L]
    [CharZero L] (f : T.base →+* L) :
    (T.baseChange2 L f).dim = T.dim := by
  have : AlgebraicGeometry.Smooth T.structureMap2 := hT.smooth
  have h : topologicalKrullDim ↥(T.baseChange2 L f).scheme = topologicalKrullDim ↥T.scheme :=
    krullDim_fieldBaseChange_eq T.structureMap2 f
  exact schemeDimNat_eq_of_krullDim_eq h

end SchemeGeometry
