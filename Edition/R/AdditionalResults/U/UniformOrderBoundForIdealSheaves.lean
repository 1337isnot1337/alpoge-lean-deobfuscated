/- Reading edition
On a standard problem, the locus where an ideal's stalk vanishes is open, and an ideal
whose support contains no irreducible component has nonzero stalks and uniformly bounded
order.
-/

import Mathlib
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.S.StalkDerivativesAndClosedOrderLoci
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeGeometry

theorem isOpen_stalkIdeal_eq_bot {X : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian X]
    (J : X.IdealSheafData) :
    IsOpen {x : ↥X | stalkIdeal J x = (⊥ : Ideal (X.presheaf.stalk x))} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  have hx' : stalkIdeal J x = (⊥ : Ideal (X.presheaf.stalk x)) := hx
  obtain ⟨U, hxU⟩ : ∃ U : X.affineOpens, x ∈ (U : X.Opens) := by
    have h1 : x ∈ (⨆ i : X.affineOpens, (i : X.Opens)) := by
      rw [AlgebraicGeometry.iSup_affineOpens_eq_top X]
      trivial
    exact TopologicalSpace.Opens.mem_iSup.mp h1
  have : IsNoetherianRing Γ(X, (U : X.Opens)) :=
    AlgebraicGeometry.IsLocallyNoetherian.component_noetherian U
  obtain ⟨s, hs⟩ : (J.ideal U).FG := IsNoetherian.noetherian (J.ideal U)
  have hGermZero : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) x hxU).hom g = 0 := by
    intro g hg
    have hgMemIdeal : g ∈ J.ideal U := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr hg)
    have hmem := germ_mem_stalk_ideal J x U hxU hgMemIdeal
    rw [hx'] at hmem
    simpa using hmem
  have hLocalBasic : ∀ g : Γ(X, (U : X.Opens)), ∃ (W : X.Opens) (i : W ⟶ (U : X.Opens)),
      x ∈ W ∧ (g ∈ s → (X.presheaf.map i.op).hom g = 0) := by
    intro g
    by_cases hg : g ∈ s
    · obtain ⟨V, hVLeU, hxV, hi⟩ :=
        X.toLocallyRingedSpace.toRingedSpace.exists_res_eq_zero_of_germ_eq_zero
          (U : X.Opens) g ⟨x, hxU⟩ (hGermZero g hg)
      exact ⟨V, hVLeU, hxV, fun _ => hi⟩
    · exact ⟨(U : X.Opens), 𝟙 _, hxU, fun h => absurd h hg⟩
  choose W i hxW hres using hLocalBasic
  refine ⟨((U : X.Opens) : Set ↥X) ∩
      ⋂ g ∈ (s : Set Γ(X, (U : X.Opens))), ((W g : X.Opens) : Set ↥X), ?_, ?_, ?_⟩
  · rintro y ⟨hyU, hyMemAll⟩
    have hyW : ∀ g ∈ s, y ∈ W g := fun g hg =>
      Set.mem_iInter₂.mp hyMemAll g (Finset.mem_coe.mpr hg)
    have hGermZeroY : ∀ g ∈ s, (X.presheaf.germ (U : X.Opens) y hyU).hom g = 0 := by
      intro g hg
      have h3 : (X.presheaf.germ (W g) y (hyW g hg)).hom
          ((X.presheaf.map (i g).op).hom g) = 0 := by
        rw [hres g hg, map_zero]
      exact (X.presheaf.germ_res_apply (i g) y (hyW g hg) g).symm.trans h3
    show stalkIdeal J y = ⊥
    rw [stalk_ideal_eq_germ_map J y U hyU, ← le_bot_iff, Ideal.map_le_iff_le_comap, ← hs,
      Submodule.span_le]
    intro g hg
    have hg0 := hGermZeroY g (Finset.mem_coe.mp hg)
    have hmem : (X.presheaf.germ (U : X.Opens) y hyU).hom g ∈
        (⊥ : Ideal (X.presheaf.stalk y)) := by
      rw [hg0]
      exact Submodule.zero_mem _
    simpa using hmem
  · exact (TopologicalSpace.Opens.isOpen (U : X.Opens)).inter
      (Set.Finite.isOpen_biInter s.finite_toSet
        (fun g _ => TopologicalSpace.Opens.isOpen (W g)))
  · exact ⟨hxU, Set.mem_iInter₂.mpr (fun g _ => hxW g)⟩

private theorem locallyNoetherian_of_standard (T : ResolutionProblem.{u}) (hT : T.Valid3) :
    AlgebraicGeometry.IsLocallyNoetherian T.scheme := by
  have := hT.locallyOfFiniteType
  have : IsNoetherianRing T.base := inferInstance
  constructor
  intro U
  exact @is_noetherian_ring_affine_sections T.base _ _ T.scheme T.structureMap2 _ U
    (sectionsAlgebra4 T.base T.structureMap2 U.1)
    (algebraMap_sectionAlgebra T.base T.structureMap2 U.1)

private theorem stalk_ideal_ne_bot_of_standard (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : T.scheme.IdealSheafData) (hIndexJ : SupportContainsNoComponent J) (x : ↥T.scheme) :
    stalkIdeal J x ≠ ⊥ := by
  have := locallyNoetherian_of_standard T hT
  intro hbot
  obtain ⟨y, hyMemComp, hyNotMem⟩ := Set.not_subset.mp
    (hIndexJ (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x))
  have hirr : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have hSuppClosed : IsClosed ((J.support : Set ↥T.scheme)) := J.support.2
  obtain ⟨z, hzC, hzStalkBot, hz2⟩ :=
    hirr.2 {w : ↥T.scheme | stalkIdeal J w = ⊥} ((J.support : Set ↥T.scheme)ᶜ)
      (isOpen_stalkIdeal_eq_bot J) hSuppClosed.isOpen_compl
      ⟨x, mem_irreducibleComponent, hbot⟩ ⟨y, hyMemComp, hyNotMem⟩
  have hStalkBot : stalkIdeal J z = ⊥ := hzStalkBot
  have hStalkTop : stalkIdeal J z = ⊤ := by
    by_contra hNonzero
    exact hz2 ((mem_support_iff_stalk_ne_top J z).2 hNonzero)
  have h1 : (1 : T.scheme.presheaf.stalk z) ∈ (⊥ : Ideal (T.scheme.presheaf.stalk z)) := by
    rw [← hStalkBot, hStalkTop]
    exact Submodule.mem_top
  rw [Ideal.mem_bot] at h1
  exact one_ne_zero h1

theorem exists_uniform_order_bound (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : T.scheme.IdealSheafData) (hIndexJ : SupportContainsNoComponent J) :
    ∃ B : ℕ, ∀ x : ↥T.scheme, orderAt J x ≤ (B : ℕ∞) := by
  have := hT.charZero
  have := hT.smooth
  have := hT.locallyOfFiniteType
  have := locallyNoetherian_of_standard T hT
  have hfin : ∀ x : ↥T.scheme, orderAt J x ≠ ⊤ := fun x =>
    order_at_ne_top_of_stalk_ne_bot J x
      (stalk_ideal_ne_bot_of_standard T hT J hIndexJ x)
  have hclosed : ∀ m : ℕ, IsClosed (orderLocus J m) := fun m =>
    is_closed_order_locus T.base T.structureMap2 J m
  have hspec : IsCompact (Set.univ : Set ↥(Spec (CommRingCat.of T.base))) := by
    simp
  have hCompactScheme : IsCompact (Set.univ : Set ↥T.scheme) := by
    have h := hT.valid6.isCompact_preimage Set.univ isOpen_univ hspec
    simpa using h
  have hempty : (Set.univ : Set ↥T.scheme) ∩ (⋂ m : ℕ, orderLocus J m) = ∅ := by
    rw [← Set.not_nonempty_iff_eq_empty]
    rintro ⟨x, -, hx⟩
    have hx' := Set.mem_iInter.mp hx
    have h1 : ∀ m : ℕ, (m : ℕ∞) ≤ orderAt J x := fun m => (mem_order_locus_iff J m x).1 (hx' m)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, orderAt J x = (n : ℕ∞) :=
      ⟨(orderAt J x).toNat, (ENat.natCast_toNat (hfin x)).symm⟩
    have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ ((n : ℕ) : ℕ∞) := by
      rw [← hn]
      exact h1 (n + 1)
    have h4 : n + 1 ≤ n := by exact_mod_cast h3
    omega
  obtain ⟨u, hu⟩ := hCompactScheme.elim_finite_subfamily_closed (fun m : ℕ => orderLocus J m) hclosed
    (Set.disjoint_iff_inter_eq_empty.mpr hempty)
  have hEmptyInter : ¬ ((Set.univ : Set ↥T.scheme) ∩ ⋂ i ∈ u, orderLocus J i).Nonempty := by
    rw [Set.not_nonempty_iff_eq_empty]
    exact Set.disjoint_iff_inter_eq_empty.mp hu
  refine ⟨u.sup id, fun x => ?_⟩
  have hxNotMemOrder : x ∉ orderLocus J (u.sup id) := by
    intro hx
    refine hEmptyInter ⟨x, Set.mem_univ x, ?_⟩
    simp only [Set.mem_iInter]
    intro i hi
    exact order_locus_antitone_threshold J (Finset.le_sup (f := id) hi) hx
  rw [mem_order_locus_iff] at hxNotMemOrder
  exact le_of_lt (not_le.mp hxNotMemOrder)

end SchemeGeometry
