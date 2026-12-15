/- Reading edition
Defines irreducible components of ideal sheaf supports, proves finiteness under Noetherian
hypotheses, and identifies component stalk ideals when the support is locally a coordinate
hypersurface.
-/

import Mathlib
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.C.CenterIdealPowersAndOrderLoci
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem isPreirreducible_of_val_image {α : Type u} [TopologicalSpace α] {s : Set α}
    {T : Set s} (h : IsPreirreducible (Subtype.val '' T)) : IsPreirreducible T := by
  intro u v hu hWitness hTPow hTAux
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp hWitness
  obtain ⟨a, haMem, hau⟩ := hTPow
  obtain ⟨b, hbMem, hbv⟩ := hTAux
  obtain ⟨w, ⟨t, htT, rfl⟩, hwu, hwv⟩ :=
    h u' v' hu' hv' ⟨(a : α), ⟨a, haMem, rfl⟩, hau⟩ ⟨(b : α), ⟨b, hbMem, rfl⟩, hbv⟩
  exact ⟨t, htT, hwu, hwv⟩

private theorem primeIdealOf_fromSpec {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (P : PrimeSpectrum Γ(X, V)) :
    ∃ hz : hV.fromSpec.base P ∈ V, hV.primeIdealOf ⟨hV.fromSpec.base P, hz⟩ = P := by
  have hz : hV.fromSpec.base P ∈ V := by
    have h : hV.fromSpec.base P ∈ Set.range hV.fromSpec.base := ⟨P, rfl⟩
    rwa [hV.range_fromSpec] at h
  refine ⟨hz, hV.fromSpec.isOpenEmbedding.injective ?_⟩
  rw [hV.fromSpec_primeIdealOf]

private theorem mem_support_iff_ideal_le_prime2 {X : Scheme.{u}} (I : X.IdealSheafData)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra ↑Γ(X, V) ↑(X.presheaf.stalk x) :=
    RingHom.toAlgebra (X.presheaf.germ V x hx).hom
  have : IsLocalization.AtPrime ↑(X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hcomap : Ideal.comap (X.presheaf.germ V x hx).hom
      (IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
      = (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    have h := IsLocalization.AtPrime.under_maximalIdeal (R := ↑Γ(X, V))
      (S := ↑(X.presheaf.stalk x)) (I := (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
    exact h
  rw [mem_support_iff_stalk_le_maximal, stalk_ideal_eq_germ_map I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun J => I.ideal ⟨V, hV⟩ ≤ J) hcomap)

private theorem vanishingIdeal_le_prime_of_mem {X : Scheme.{u}} (Z : Closeds ↥X)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) (hxZ : x ∈ (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      = PrimeSpectrum.vanishingIdeal (hV.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
  intro f hf
  rw [heq, PrimeSpectrum.mem_vanishingIdeal] at hf
  refine hf (hV.primeIdealOf ⟨x, hx⟩) ?_
  have : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ (Z : Set ↥X)
  rw [this]
  exact hxZ

private theorem le_vanishingIdeal_of_subset_support {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have key : ∀ U : X.affineOpens,
      I.ideal U ≤ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
    intro U f hf
    have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
        = PrimeSpectrum.vanishingIdeal (U.2.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
    rw [heq, PrimeSpectrum.mem_vanishingIdeal]
    intro P hP
    obtain ⟨hz, hzEq5⟩ := primeIdealOf_fromSpec U.2 P
    have hzs : U.2.fromSpec.base P ∈ I.support := h hP
    rw [mem_support_iff_ideal_le_prime2 I U.2 hz, hzEq5] at hzs
    exact hzs hf
  exact key

structure IsSupportComponent {X : Scheme.{u}} (D : X.IdealSheafData) (C : Set X) : Prop where
  isIrreducible : IsIrreducible C
  maximal : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C
  subsetSupport : C ⊆ (D.support : Set X)

namespace IsSupportComponent

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem is_closed2 (hC : IsSupportComponent D C) : IsClosed C :=
  is_closed_of_maximal_in_support D hC.isIrreducible hC.subsetSupport hC.maximal

theorem closure_genericPoint_eq (hC : IsSupportComponent D C) :
    closure {hC.isIrreducible.genericPoint} = C :=
  hC.isIrreducible.isGenericPoint_genericPoint hC.is_closed2

theorem generic_point_mem (hC : IsSupportComponent D C) :
    hC.isIrreducible.genericPoint ∈ C := by
  have h : hC.isIrreducible.genericPoint ∈ closure {hC.isIrreducible.genericPoint} :=
    subset_closure (Set.mem_singleton _)
  rwa [hC.closure_genericPoint_eq] at h

theorem genericPoint_specializes3 (hC : IsSupportComponent D C) {x : X} (hx : x ∈ C) :
    hC.isIrreducible.genericPoint ⤳ x := by
  refine specializes_iff_mem_closure.mpr ?_
  rw [hC.closure_genericPoint_eq]
  exact hx

theorem genericPoint_mem_support (hC : IsSupportComponent D C) :
    hC.isIrreducible.genericPoint ∈ (D.support : Set X) :=
  hC.subsetSupport hC.generic_point_mem

end IsSupportComponent

theorem exists_supportComponent_of_mem {X : Scheme.{u}} (D : X.IdealSheafData) (x : X)
    (hx : x ∈ (D.support : Set X)) :
    ∃ C : Set X, IsSupportComponent D C ∧ x ∈ C := by
  have hchain : ∀ c ⊆ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)}, ∀ s ∈ c, s ⊆ ub := by
    intro c hcSub hch hNonzero
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht⟩ := hNonzero
      obtain ⟨y, hy⟩ := (hcSub ht).1.nonempty
      exact ⟨y, t, ht, hy⟩
    · rintro u v hu hWitness ⟨y, ⟨q, hq, hBnd⟩, hY⟩ ⟨z, ⟨r, hr, hzr⟩, hValNe⟩
      rcases hch.total hq hr with h | h
      · obtain ⟨w, hw, hwRel⟩ := (hcSub hr).1.2 u v hu hWitness ⟨y, h hBnd, hY⟩ ⟨z, hzr, hValNe⟩
        exact ⟨w, ⟨r, hr, hw⟩, hwRel⟩
      · obtain ⟨w, hw, hwRel⟩ := (hcSub hq).1.2 u v hu hWitness ⟨y, hBnd, hY⟩ ⟨z, h hzr, hValNe⟩
        exact ⟨w, ⟨q, hq, hw⟩, hwRel⟩
    · exact Set.sUnion_subset fun t ht => (hcSub ht).2
  obtain ⟨m, hxm, hm⟩ := zorn_subset_nonempty
    {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)} hchain {x}
    ⟨isIrreducible_singleton, Set.singleton_subset_iff.mpr hx⟩
  exact ⟨m, ⟨hm.1.1, fun C' hC' hSubsetCPrime hSubC =>
    Set.Subset.antisymm (hm.2 ⟨hC', hSubC⟩ hSubsetCPrime) hSubsetCPrime, hm.1.2⟩, hxm rfl⟩

theorem finite_supportComponents {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace ↥X]
    (D : X.IdealSheafData) :
    {C : Set X | IsSupportComponent D C}.Finite := by
  have hfin : (irreducibleComponents ↥((D.support : Set X))).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have hPreimageMem : ∀ C ∈ {C : Set X | IsSupportComponent D C},
      (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) ∈
        irreducibleComponents ↥((D.support : Set X)) := by
    intro C hC
    have hCSub5 : C ⊆ (D.support : Set X) := hC.subsetSupport
    have hImagePreimage :
        (Subtype.val '' (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) : Set ↥X) = C :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hCSub5)
    have hirr : IsIrreducible (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) := by
      obtain ⟨y, hy⟩ := hC.isIrreducible.nonempty
      refine ⟨⟨⟨y, hCSub5 hy⟩, hy⟩, ?_⟩
      apply isPreirreducible_of_val_image
      rw [hImagePreimage]
      exact hC.isIrreducible.2
    refine ⟨hirr, ?_⟩
    intro T' hT' hle
    have h1 : IsIrreducible (Subtype.val '' T' : Set ↥X) :=
      hT'.image _ continuous_subtype_val.continuousOn
    have h2 : (Subtype.val '' T' : Set ↥X) ⊆ (D.support : Set X) := by
      rintro _ ⟨t, _, rfl⟩
      exact t.2
    have h3 : C ⊆ (Subtype.val '' T' : Set ↥X) := by
      rw [← hImagePreimage]
      exact Set.image_mono hle
    have h4 := hC.maximal _ h1 h3 h2
    intro t ht
    have hmem : (t : ↥X) ∈ C := by rw [← h4]; exact ⟨t, ht, rfl⟩
    exact hmem
  have hsub : (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X)))) ''
      {C : Set X | IsSupportComponent D C} ⊆ irreducibleComponents ↥((D.support : Set X)) := by
    rintro _ ⟨C, hC, rfl⟩
    exact hPreimageMem C hC
  have hinj : Set.InjOn (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))))
      {C : Set X | IsSupportComponent D C} := by
    intro C1 h1 hC1Irred h2 heq
    have e1 :
        (Subtype.val '' (Subtype.val ⁻¹' C1 : Set ↥((D.support : Set X))) : Set ↥X) = C1 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h1.subsetSupport)
    have e2 :
        (Subtype.val '' (Subtype.val ⁻¹' hC1Irred : Set ↥((D.support : Set X))) : Set ↥X) = hC1Irred :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h2.subsetSupport)
    rw [← e1, ← e2]
    exact congrArg (Set.image Subtype.val) heq
  exact Set.Finite.of_finite_image (hfin.subset hsub) hinj

theorem stalkIdeal_ne_bot_of_no_component {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : SupportContainsNoComponent I) (x : X) : stalkIdeal I x ≠ ⊥ := by
  intro hbot
  rw [support_contains_no_component_iff] at hI
  refine hI (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x) ?_
  have hIrred : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hClosed : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  have hgen : closure {hIrred.genericPoint} = irreducibleComponent x :=
    hIrred.isGenericPoint_genericPoint hClosed
  have hspec : hIrred.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hgen]
    exact mem_irreducibleComponent
  obtain ⟨V, hxV⟩ := Scheme.exists_affineOpen_mem x
  have hGenericMemV : hIrred.genericPoint ∈ (V : X.Opens) := hspec.mem_open (V : X.Opens).isOpen hxV
  have hGermEq : CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) hIrred.genericPoint hGenericMemV)
      = (CommRingCat.Hom.hom (X.presheaf.stalkSpecializes hspec)).comp
        (CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) x hxV)) := by
    rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  have hGenericOrderBot : stalkIdeal I hIrred.genericPoint = ⊥ := by
    rw [stalk_ideal_eq_germ_map I hIrred.genericPoint V hGenericMemV, hGermEq, ← Ideal.map_map,
      ← stalk_ideal_eq_germ_map I x V hxV, hbot, Ideal.map_bot]
  have hbt : (⊥ : Ideal ↑(X.presheaf.stalk hIrred.genericPoint)) ≠ ⊤ := by
    intro h
    have h1 : (1 : ↑(X.presheaf.stalk hIrred.genericPoint)) ∈
        (⊥ : Ideal ↑(X.presheaf.stalk hIrred.genericPoint)) := by
      rw [h]; exact Submodule.mem_top
    rw [Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have hmem : hIrred.genericPoint ∈ I.support :=
    (mem_support_iff_stalk_ne_top I _).mpr (by rw [hGenericOrderBot]; exact hbt)
  calc irreducibleComponent x = closure {hIrred.genericPoint} := hgen.symm
    _ ⊆ closure ((I.support : Set ↥X)) :=
        closure_mono (Set.singleton_subset_iff.mpr hmem)
    _ = (I.support : Set ↥X) := I.support.isClosed.closure_eq

theorem orderAt_ne_top_of_no_component {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I) (x : X) : orderAt I x ≠ ⊤ :=
  order_at_ne_top_of_stalk_ne_bot I x (stalkIdeal_ne_bot_of_no_component I hI x)

private theorem vanishingIdeal_eq_on_coordinate_chart {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (D : X.IdealSheafData) {C : Set ↥X} (hClosed31 : IsClosed C)
    (hCSub5 : C ⊆ (D.support : Set ↥X))
    {W : X.Opens} (hW : IsAffineOpen W) {n : ℕ} (c : EtaleCoordinateChart p W n) (S : Finset (Fin n))
    (hD : restrictIdeal2 D W = c.coordinateIdeal S)
    (hSuppInC : ∀ y : ↥X, y ∈ W → y ∈ (D.support : Set ↥X) → y ∈ C) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨C, hClosed31⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
      = D.ideal ⟨W, hW⟩ := by
  refine le_antisymm ?_ ?_
  · have hRadical : (D.ideal ⟨W, hW⟩).IsRadical :=
      coordinate_ideal_is_radical p hW c D S hD
    have hIdealInf : D.ideal ⟨W, hW⟩ = sInf {P : Ideal Γ(X, W) | D.ideal ⟨W, hW⟩ ≤ P ∧ P.IsPrime} := by
      rw [← Ideal.radical_eq_sInf, hRadical.radical]
    rw [hIdealInf]
    refine le_sInf ?_
    rintro P ⟨hLeP, hPprime⟩
    obtain ⟨hz, hzEq5⟩ := primeIdealOf_fromSpec hW ⟨P, hPprime⟩
    have hzs : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ D.support := by
      rw [mem_support_iff_ideal_le_prime2 D hW hz, hzEq5]
      exact hLeP
    have hzC : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ C := hSuppInC _ hz hzs
    have hVanishingEq : (Scheme.IdealSheafData.vanishingIdeal (⟨C, hClosed31⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
        ≤ (hW.primeIdealOf ⟨_, hz⟩).asIdeal :=
      vanishingIdeal_le_prime_of_mem (⟨C, hClosed31⟩ : Closeds ↥X) hW hz hzC
    rw [hzEq5] at hVanishingEq
    exact hVanishingEq
  · exact le_vanishingIdeal_of_subset_support D (⟨C, hClosed31⟩ : Closeds ↥X) hCSub5 ⟨W, hW⟩

namespace IsSupportComponent

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem orderAt_genericPoint_ne_top [IsLocallyNoetherian X] (hC : IsSupportComponent D C)
    (I : X.IdealSheafData) (hI : SupportContainsNoComponent I) :
    orderAt I hC.isIrreducible.genericPoint ≠ ⊤ :=
  orderAt_ne_top_of_no_component I hI hC.isIrreducible.genericPoint

variable {k : Type u} [Field k]

theorem disjoint_of_ne_of_locally_coordinate {C' : Set X} (hC : IsSupportComponent D C) (hC' : IsSupportComponent D C')
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrictIdeal2 D U = ⊤ ∨ ∃ j : Fin n, restrictIdeal2 D U = c.coordinateIdeal {j})
    (hNonzero : C ≠ C') : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro y hyMem2 hyMemComponent
  apply hNonzero
  obtain ⟨V, hV, hyV, hGenericMemV, n, c, j, hD, hspec, hChartSpec7, hDSpec⟩ :=
    exists_chart_with_minimal_generic_prime p D hloc hC.isIrreducible hC.subsetSupport hC.maximal y hyMem2
  have hSpecializes : hC'.isIrreducible.genericPoint ⤳ y := hC'.genericPoint_specializes3 hyMemComponent
  have hGenericPrimeMemV : hC'.isIrreducible.genericPoint ∈ V := hSpecializes.mem_open V.isOpen hyV
  have hGenericMemSupport2 : hC'.isIrreducible.genericPoint ∈ D.support := hC'.genericPoint_mem_support
  have hPrimeSpec : ∀ P : Ideal Γ(X, V), P.IsPrime → c.coord2 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, hGenericPrimeMemV⟩).asIdeal →
      P = (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, hGenericPrimeMemV⟩).asIdeal := by
    intro P hP hCoordMem hle
    obtain ⟨hz, hzEq5⟩ := primeIdealOf_fromSpec hV ⟨P, hP⟩
    have hzs : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ D.support := by
      rw [mem_support_iff_ideal_le_prime2 D hV hz, hzEq5]
      rw [c.ideal_eq_span_coords hV D {j} hD, Ideal.span_le]
      rintro f ⟨i, hi, rfl⟩
      have hij : i = j := by simpa using hi
      subst hij
      exact hCoordMem
    have hSpecPrime : (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, hGenericPrimeMemV⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact hle
    have hFromSpecSpec : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hC'.isIrreducible.genericPoint := by
      have hMapSpec := hSpecPrime.map hV.fromSpec.base.hom.continuous
      rwa [hV.fromSpec_primeIdealOf] at hMapSpec
    have hclo : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} = C' := by
      refine hC'.maximal _ isIrreducible_singleton.closure ?_ ?_
      · have h1 : {hC'.isIrreducible.genericPoint} ⊆
            closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} :=
          Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp hFromSpecSpec)
        have h2 := closure_mono h1
        rw [closure_closure] at h2
        rw [← hC'.closure_genericPoint_eq]
        exact h2
      · have h3 : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))}
            ⊆ closure ((D.support : Set ↥X)) :=
          closure_mono (Set.singleton_subset_iff.mpr hzs)
        rwa [D.support.isClosed.closure_eq] at h3
    have hFromSpecMem : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ C' := by
      rw [← hclo]; exact subset_closure (Set.mem_singleton _)
    have hzeq : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
        = hC'.isIrreducible.genericPoint :=
      (hFromSpecSpec.antisymm (hC'.genericPoint_specializes3 hFromSpecMem)).eq
    have hfin : hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, hGenericPrimeMemV⟩
        = (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) := by
      rw [← hzEq5]
      congr 1
      exact Subtype.ext hzeq.symm
    exact (congrArg PrimeSpectrum.asIdeal hfin).symm
  have e1 := minimal_prime_eq_comap_coord_germ p hV c j D hD y
    hC.isIrreducible.genericPoint hyV hGenericMemV hspec hChartSpec7 hDSpec
  have e2 := minimal_prime_eq_comap_coord_germ p hV c j D hD y
    hC'.isIrreducible.genericPoint hyV hGenericPrimeMemV hSpecializes hGenericMemSupport2 hPrimeSpec
  have hP : hV.primeIdealOf ⟨hC.isIrreducible.genericPoint, hGenericMemV⟩
      = hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, hGenericPrimeMemV⟩ :=
    PrimeSpectrum.ext (e1.trans e2.symm)
  have hGenericEq : hC.isIrreducible.genericPoint = hC'.isIrreducible.genericPoint := by
    have h := congrArg (fun q => hV.fromSpec.base q) hP
    simpa only [hV.fromSpec_primeIdealOf] using h
  rw [← hC.closure_genericPoint_eq, ← hC'.closure_genericPoint_eq, hGenericEq]

theorem exists_isolating_coordinate_chart [TopologicalSpace.NoetherianSpace ↥X] (hC : IsSupportComponent D C)
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrictIdeal2 D U = ⊤ ∨ ∃ j : Fin n, restrictIdeal2 D U = c.coordinateIdeal {j})
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (n : ℕ) (c : EtaleCoordinateChart p V n) (j : Fin n),
      restrictIdeal2 D V = c.coordinateIdeal {j} ∧
      (∀ y : X, y ∈ V → y ∈ (D.support : Set X) → y ∈ C) ∧
      (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed2⟩ : TopologicalSpace.Closeds ↥X)).ideal ⟨V, hV⟩ = D.ideal ⟨V, hV⟩ ∧
      (∀ W : X.affineOpens, (↑W : X.Opens) ≤ V →
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed2⟩ : TopologicalSpace.Closeds ↥X)).ideal W = D.ideal W) ∧
      (∀ y : X, y ∈ V →
        stalkIdeal (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.is_closed2⟩ : TopologicalSpace.Closeds ↥X)) y = stalkIdeal D y) := by
  obtain ⟨U, hxU, n, c₀, hU⟩ := hloc x
  have hxs : x ∈ (D.support : Set X) := hC.subsetSupport hx
  have hSingletonCoord : ∃ j : Fin n, restrictIdeal2 D U = c₀.coordinateIdeal {j} := by
    rcases hU with h | h
    · exact absurd hxs (not_mem_support_of_restrict_top2 D U h x hxU)
    · exact h
  obtain ⟨j, hjSpec⟩ := hSingletonCoord
  obtain ⟨B, hBClosed, hxB, hBDisjoint⟩ :
      ∃ B : Set ↥X, IsClosed B ∧ x ∉ B ∧
        ∀ y : ↥X, y ∈ (D.support : Set X) → y ∉ B → y ∈ C := by
    refine ⟨⋃ C'' ∈ {C'' : Set X | IsSupportComponent D C''} \ {C}, C'', ?_, ?_, ?_⟩
    · refine Set.Finite.isClosed_biUnion
        ((finite_supportComponents D).subset Set.sdiff_subset) ?_
      intro C'' hC''
      exact hC''.1.is_closed2
    · intro hmem
      obtain ⟨C'', hComponentMem3, hMemComponent⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp
        (hC.disjoint_of_ne_of_locally_coordinate hComponentMem3.1 p hloc (fun h => hComponentMem3.2 h.symm)) hx hMemComponent
    · intro y hySupp hyComp
      obtain ⟨C'', hComponent7, hComponentSpec2⟩ := exists_supportComponent_of_mem D y hySupp
      by_cases h : C'' = C
      · exact h ▸ hComponentSpec2
      · exact absurd (Set.mem_iUnion₂.mpr ⟨C'', ⟨hComponent7, h⟩, hComponentSpec2⟩) hyComp
  have hxDiff : x ∈ (⟨(U : Set ↥X) ∩ Bᶜ, U.isOpen.inter hBClosed.isOpen_compl⟩ : X.Opens) :=
    ⟨hxU, hxB⟩
  obtain ⟨V, hxV, hVSub⟩ := Scheme.exists_affineOpen_mem_le hxDiff
  have hVU : (V : X.Opens) ≤ U := fun y hy => (hVSub hy).1
  have hNotMemB : ∀ y : ↥X, y ∈ (V : X.Opens) → y ∉ B := fun y hy => (hVSub hy).2
  have hRestrictEq : restrictIdeal2 D (V : X.Opens) = (c₀.restrict2 hVU).coordinateIdeal {j} :=
    restrict_coordinate_ideal_of_le hVU c₀ D {j} hjSpec
  have hSupportSub : ∀ y : X, y ∈ (V : X.Opens) → y ∈ (D.support : Set X) → y ∈ C :=
    fun y hy hySupp => hBDisjoint y hySupp (hNotMemB y hy)
  have key : ∀ W : X.affineOpens, (W : X.Opens) ≤ (V : X.Opens) →
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.is_closed2⟩ : Closeds ↥X)).ideal W = D.ideal W := by
    intro W hWV
    have hRestrictEqW : restrictIdeal2 D (W : X.Opens)
        = ((c₀.restrict2 hVU).restrict2 hWV).coordinateIdeal {j} :=
      restrict_coordinate_ideal_of_le hWV (c₀.restrict2 hVU) D {j} hRestrictEq
    exact vanishingIdeal_eq_on_coordinate_chart D hC.is_closed2 hC.subsetSupport W.2
      ((c₀.restrict2 hVU).restrict2 hWV) {j} hRestrictEqW
      (fun y hy hySupp => hSupportSub y (hWV hy) hySupp)
  refine ⟨(V : X.Opens), V.2, hxV, n, c₀.restrict2 hVU, j, hRestrictEq, hSupportSub, key V le_rfl, ?_, ?_⟩
  · intro W hWV
    exact key W hWV
  · intro y hy
    rw [stalk_ideal_eq_germ_map
        (Scheme.IdealSheafData.vanishingIdeal (⟨C, hC.is_closed2⟩ : Closeds ↥X)) y V hy,
      stalk_ideal_eq_germ_map D y V hy, key V le_rfl]

theorem vanishingIdeal_stalk_eq [TopologicalSpace.NoetherianSpace ↥X]
    (hC : IsSupportComponent D C) (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : EtaleCoordinateChart p U n),
      restrictIdeal2 D U = ⊤ ∨ ∃ j : Fin n, restrictIdeal2 D U = c.coordinateIdeal {j})
    (x : X) (hx : x ∈ C) :
    stalkIdeal (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, hC.is_closed2⟩ : TopologicalSpace.Closeds ↥X)) x = stalkIdeal D x := by
  obtain ⟨V, hV, hxV, n, c, j, -, -, -, -, hDSpec2⟩ := hC.exists_isolating_coordinate_chart p hloc x hx
  exact hDSpec2 x hxV

end IsSupportComponent

end SchemeGeometry
