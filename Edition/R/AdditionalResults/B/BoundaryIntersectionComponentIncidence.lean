/- Reading edition
Uses cancellation of unused coordinates in étale charts to show that a boundary
intersection component lies in exactly the divisors indexed by the defining subset.
-/

import Mathlib
import R.AdditionalResults.R.ReesBlowupAffineCharts
import R.AdditionalResults.B.BlowupAndBoundaryRestrictionHypotheses
import R.AdditionalResults.P.PolynomialChartsOfCoordinateBlowups
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.G.GenericOrderAlongCoordinateDivisors
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.G.GenericPointsAndIdealSheafSupports
import R.AdditionalResults.M.MarkedIdealTowerCompatibility
import R.AdditionalResults.B.BoundaryIntersectionCenterAlgorithm
import R.AdditionalResults.C.CoordinateIdealsAndBoundarySmoothness
import R.AdditionalResults.B.BoundaryIntersectionBaseChangeData
import R.AdditionalResults.M.MonomialBoundaryInvariantOrder
import R.AdditionalResults.C.ControlledBlowupSequences
import R.AdditionalResults.R.ResolutionProblemsAndMarkedBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemeGeometry

private theorem mem_basicOpen_iff {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {x : ↥X} (hx : x ∈ V) (f : Γ(X, V)) :
    x ∈ X.basicOpen f ↔ f ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have h1 : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  have h2 : (hV.primeIdealOf ⟨x, hx⟩) ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen f ↔ x ∈ X.basicOpen f := by
    show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ X.basicOpen f ↔ _
    rw [h1]
  rw [← h2, hV.fromSpec_preimage_basicOpen]
  exact PrimeSpectrum.mem_basicOpen f _

private theorem mem_support_iff_ideal_le_prime3 {X : Scheme.{u}} (I : X.IdealSheafData) {V : X.Opens}
    (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hx, Scheme.mem_zeroLocus_iff]
  constructor
  · intro h f hf
    by_contra hfP
    exact h f hf ((mem_basicOpen_iff hV hx f).mpr hfP)
  · intro h f hf hb
    exact (mem_basicOpen_iff hV hx f).mp hb (h (SetLike.mem_coe.mp hf))

private theorem mem_of_mul_pow_mem_of_regular_mod {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I) :
    ∀ (n : ℕ) (u : R), u * g ^ n ∈ I → u ∈ I := by
  intro n
  induction n with
  | zero =>
      intro u h
      simpa using h
  | succ n ih =>
      intro u h
      refine ih u (hnzd _ ?_)
      have e : g * (u * g ^ n) = u * g ^ (n + 1) := by ring
      rw [e]
      exact h

private theorem exists_prime_below_avoiding_regular {R : Type u} [CommRing R] (I : Ideal R) (g : R)
    (hnzd : ∀ x : R, g * x ∈ I → x ∈ I)
    (P : Ideal R) (hP : P.IsPrime) (hIP : I ≤ P) :
    ∃ Q : Ideal R, Q.IsPrime ∧ I ≤ Q ∧ Q ≤ P ∧ g ∉ Q := by
  classical
  have h1P : (1 : R) ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
  let M : Submonoid R :=
    { carrier := {x : R | ∃ (u : R) (n : ℕ), u ∉ P ∧ x = u * g ^ n}
      mul_mem' := by
        rintro x y ⟨u, n, hu, rfl⟩ ⟨v, l, hvMem, rfl⟩
        refine ⟨u * v, n + l, ?_, by ring⟩
        intro h
        rcases hP.mem_or_mem h with h' | h'
        · exact hu h'
        · exact hvMem h'
      one_mem' := ⟨1, 0, h1P, by ring⟩ }
  have hdisj : Disjoint (I : Set R) (M : Set R) := by
    rw [Set.disjoint_left]
    rintro x hxI ⟨u, n, hu, rfl⟩
    exact hu (hIP (mem_of_mul_pow_mem_of_regular_mod I g hnzd n u hxI))
  obtain ⟨Q, hQ, hIQ, hDisj⟩ := Ideal.exists_le_prime_disjoint I M hdisj
  refine ⟨Q, hQ, hIQ, ?_, ?_⟩
  · intro x hx
    by_contra hxP
    exact Set.disjoint_left.mp hDisj hx ⟨x, 0, hxP, by ring⟩
  · intro hg
    exact Set.disjoint_left.mp hDisj hg ⟨1, 1, h1P, by ring⟩

private theorem mem_map_of_etale_mul_mem {P A : Type u} [CommRing P] [CommRing A]
    {f : P →+* A} (hf : f.Etale) (I : Ideal P) (w : P)
    (hw : ∀ a b : P ⧸ I,
      (Ideal.Quotient.mk I) w * a = (Ideal.Quotient.mk I) w * b → a = b)
    (x : A) (hx : f w * x ∈ Ideal.map f I) : x ∈ Ideal.map f I := by
  have hg : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale :=
    etale_quotient_map_of_etale hf I
  let _ : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have : Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I) := hg
  have : Module.Flat (P ⧸ I) (A ⧸ Ideal.map f I) := inferInstance
  have hy : (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    rw [Ideal.quotientMap_mk, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  have hSmulEq : ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = (0 : A ⧸ Ideal.map f I) := by
    show (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map)
        ((Ideal.Quotient.mk I) w) * (Ideal.Quotient.mk (Ideal.map f I)) x = 0
    exact hy
  have hRegular : IsSMulRegular (P ⧸ I) ((Ideal.Quotient.mk I) w) := fun a b h => hw a b h
  have hreg : IsSMulRegular (A ⧸ Ideal.map f I) ((Ideal.Quotient.mk I) w) := hRegular.of_flat
  have hxZero : (Ideal.Quotient.mk (Ideal.map f I)) x = 0 := by
    refine hreg ?_
    show ((Ideal.Quotient.mk I) w) • ((Ideal.Quotient.mk (Ideal.map f I)) x)
      = ((Ideal.Quotient.mk I) w) • (0 : A ⧸ Ideal.map f I)
    rw [smul_zero]
    exact hSmulEq
  exact Ideal.Quotient.eq_zero_iff_mem.mp hxZero

private theorem mem_coord_ideal_of_unused_var_mul (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) {s : Fin m} (hs : s ∉ S) (r : MvPolynomial (ULift.{u} (Fin m)) k)
    (h : MvPolynomial.X (ULift.up.{u} s) * r ∈ polynomialCoordinateIdeal k m S) :
    r ∈ polynomialCoordinateIdeal k m S := by
  classical
  obtain ⟨ψ, hPsiSpec, hPsiX⟩ :
      ∃ ψ : MvPolynomial (ULift.{u} (Fin m)) k →+* MvPolynomial (ULift.{u} (Fin m)) k,
        (∀ a : k, ψ (MvPolynomial.C a) = MvPolynomial.C a) ∧
        (∀ j : Fin m, ψ (MvPolynomial.X (ULift.up.{u} j))
          = if j ∈ S then 0 else MvPolynomial.X (ULift.up.{u} j)) := by
    refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : ULift.{u} (Fin m) =>
        if i.down ∈ S then (0 : MvPolynomial (ULift.{u} (Fin m)) k)
        else MvPolynomial.X i), ?_, ?_⟩
    · intro a
      simp
    · intro j
      simp
  have hIdealLeKer : polynomialCoordinateIdeal k m S ≤ RingHom.ker ψ := by
    rw [polynomial_coordinate_ideal_def, Ideal.span_le]
    rintro _ ⟨j, hj, rfl⟩
    have hz : ψ (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
      rw [hPsiX j]
      exact if_pos (Finset.mem_coe.mp hj)
    exact SetLike.mem_coe.mpr (RingHom.mem_ker.mpr hz)
  have key : (Ideal.Quotient.mk (polynomialCoordinateIdeal k m S)).comp ψ
      = Ideal.Quotient.mk (polynomialCoordinateIdeal k m S) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, hPsiSpec]
    · intro i
      obtain ⟨j⟩ := i
      rw [RingHom.comp_apply, hPsiX j]
      by_cases hi : j ∈ S
      · rw [if_pos hi, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr (X_mem_polynomial_coordinate_ideal k m S hi)).symm
      · rw [if_neg hi]
  have h0 : ψ (MvPolynomial.X (ULift.up.{u} s) * r) = 0 :=
    RingHom.mem_ker.mp (hIdealLeKer h)
  rw [map_mul, hPsiX s, if_neg hs] at h0
  have hXNeZero : (MvPolynomial.X (ULift.up.{u} s) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have hPsiZero : ψ r = 0 := by
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hXNeZero
    · exact h1
  have hfin := DFunLike.congr_fun key r
  rw [RingHom.comp_apply, hPsiZero, map_zero] at hfin
  exact Ideal.Quotient.eq_zero_iff_mem.mp hfin.symm

private theorem unused_coord_generization_absurd {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {V : X.Opens} (hV : IsAffineOpen V) {m : ℕ}
    (c : EtaleCoordinateChart p V m) (Z D : X.IdealSheafData) (S : Finset (Fin m)) (s : Fin m)
    (hs : s ∉ S) (hDataZ : restrictIdeal2 Z V = c.coordinateIdeal S)
    (hD : restrictIdeal2 D V = c.coordinateIdeal {s})
    (ξ : ↥X) (hXiDomain : ξ ∈ V) (hXiMemSupport2 : ξ ∈ Z.support) (hXiMemD : ξ ∈ D.support)
    (hBoundaryCard : ∀ η : ↥X, η ∈ Z.support → ξ ∈ closure ({η} : Set ↥X) → η ∈ D.support) : False := by
  classical
  have hMapIdeal : Ideal.map c.polynomialMap (polynomialCoordinateIdeal k m S) = Z.ideal ⟨V, hV⟩ :=
    c.map_polynomial_coordinate_ideal hV Z S hDataZ
  have hID : Ideal.map c.polynomialMap (polynomialCoordinateIdeal k m {s}) = D.ideal ⟨V, hV⟩ :=
    c.map_polynomial_coordinate_ideal hV D {s} hD
  have hDSpan : D.ideal ⟨V, hV⟩ = Ideal.span {c.coord2 s} := by
    rw [← hID, polynomial_coordinate_ideal_def, Finset.coe_singleton, Set.image_singleton, Ideal.map_span,
      Set.image_singleton, c.polynomial_map_X]
  have hnzd : ∀ x : Γ(X, V), c.coord2 s * x ∈ Z.ideal ⟨V, hV⟩ → x ∈ Z.ideal ⟨V, hV⟩ := by
    intro x hx
    rw [← hMapIdeal] at hx ⊢
    refine mem_map_of_etale_mul_mem (c.polynomial_map_etale hV) (polynomialCoordinateIdeal k m S)
      (MvPolynomial.X (ULift.up.{u} s)) ?_ x ?_
    · intro A B hAB
      obtain ⟨A', rfl⟩ := Ideal.Quotient.mk_surjective A
      obtain ⟨B', rfl⟩ := Ideal.Quotient.mk_surjective B
      rw [← map_mul, ← map_mul, Ideal.Quotient.eq, ← mul_sub] at hAB
      exact Ideal.Quotient.eq.mpr (mem_coord_ideal_of_unused_var_mul k m S hs (A' - B') hAB)
    · rw [c.polynomial_map_X]
      exact hx
  have hIP : Z.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨ξ, hXiDomain⟩).asIdeal :=
    (mem_support_iff_ideal_le_prime3 Z hV hXiDomain).mp hXiMemSupport2
  obtain ⟨Q, hQp, hIQ, hQP, hQSpec⟩ :=
    exists_prime_below_avoiding_regular (Z.ideal ⟨V, hV⟩) (c.coord2 s) hnzd
      (hV.primeIdealOf ⟨ξ, hXiDomain⟩).asIdeal (hV.primeIdealOf ⟨ξ, hXiDomain⟩).isPrime hIP
  obtain ⟨q, hqEq⟩ : ∃ q : PrimeSpectrum Γ(X, V), q.asIdeal = Q := ⟨⟨Q, hQp⟩, rfl⟩
  have hrange : hV.fromSpec.base q ∈ V := by
    have h0 : hV.fromSpec.base q ∈ Set.range ⇑hV.fromSpec.base := ⟨q, rfl⟩
    rw [hV.range_fromSpec] at h0
    exact h0
  have hPrimeOf : hV.primeIdealOf ⟨hV.fromSpec.base q, hrange⟩ = q := by
    apply hV.fromSpec.isOpenEmbedding.injective
    rw [hV.fromSpec_primeIdealOf]
  have hMemSupport9 : hV.fromSpec.base q ∈ Z.support := by
    rw [mem_support_iff_ideal_le_prime3 Z hV hrange, hPrimeOf, hqEq]
    exact hIQ
  have hspec : ξ ∈ closure ({hV.fromSpec.base q} : Set ↥X) := by
    have hle : q.asIdeal ≤ (hV.primeIdealOf ⟨ξ, hXiDomain⟩).asIdeal := by
      rw [hqEq]
      exact hQP
    have h1 : q ⤳ hV.primeIdealOf ⟨ξ, hXiDomain⟩ := (PrimeSpectrum.le_iff_specializes _ _).mp hle
    have h2 := h1.map hV.fromSpec.base.hom.continuous
    rw [hV.fromSpec_primeIdealOf] at h2
    exact specializes_iff_mem_closure.mp h2
  have hMin := hBoundaryCard _ hMemSupport9 hspec
  rw [mem_support_iff_ideal_le_prime3 D hV hrange, hPrimeOf, hDSpan, hqEq] at hMin
  exact hQSpec (hMin (Ideal.mem_span_singleton_self _))

private theorem component_subset_unselected_absurd (T : ResolutionProblem.{u}) (hT : T.Valid3)
    (J : Finset (Fin T.boundary.length)) (C : Set ↥T.scheme)
    (hC : C ∈ boundaryIntersectionComponents T.boundary J) (i : Fin T.boundary.length) (hi : i ∉ J)
    (hsub : C ⊆ ((T.boundary.get i).support : Set ↥T.scheme)) : False := by
  classical
  obtain ⟨hirr, hCClosed, hmax⟩ := hC
  have hCIrred : IsIrreducible C := hirr
  have hclosed : IsClosed C :=
    is_closed_of_maximal_in_support (boundaryIntersectionIdeal T.boundary J) hCIrred hCClosed hmax
  have hgen : closure ({hCIrred.genericPoint} : Set ↥T.scheme) = C := by
    have h : closure ({hCIrred.genericPoint} : Set ↥T.scheme) = closure C :=
      hCIrred.genericPoint_closure_eq
    rw [h, hclosed.closure_eq]
  have hGenericMemC : hCIrred.genericPoint ∈ C := IsGenericPoint.mem hgen
  have hGenericMemSupport : hCIrred.genericPoint ∈ (boundaryIntersectionIdeal T.boundary J).support := hCClosed hGenericMemC
  have hGenericMemBoundary : hCIrred.genericPoint ∈ (T.boundary.get i).support := hsub hGenericMemC
  obtain ⟨U, hGenericMemOpen, m, c, a, hinj, hnone, hsome⟩ := hT.hChart8.2 hCIrred.genericPoint
  obtain ⟨V, hV0, hxMemV, hVU⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp T.scheme.isBasis_affineOpens hGenericMemOpen
  have hV : IsAffineOpen V := hV0
  have key : ∀ j : Fin T.boundary.length, hCIrred.genericPoint ∈ (T.boundary.get j).support →
      ∃ t : Fin m, a (j : ℕ) = some t ∧
        restrictIdeal2 (T.boundary.get j) V = (c.restrict2 hVU).coordinateIdeal {t} := by
    intro j hj
    cases hA : a (j : ℕ) with
    | none =>
        exfalso
        have h1 : restrictIdeal2 (T.boundary[(j : ℕ)]'j.isLt) U = ⊤ := hnone (j : ℕ) j.isLt hA
        have h2 : restrictIdeal2 (T.boundary.get j) U = ⊤ := by
          rw [List.get_eq_getElem]
          exact h1
        exact not_mem_support_of_restrict_top2 (T.boundary.get j) U h2
          hCIrred.genericPoint hGenericMemOpen hj
    | some t =>
        refine ⟨t, rfl, ?_⟩
        have h1 : restrictIdeal2 (T.boundary[(j : ℕ)]'j.isLt) U = c.coordinateIdeal {t} :=
          hsome (j : ℕ) j.isLt t hA
        have h2 : restrictIdeal2 (T.boundary.get j) U = c.coordinateIdeal {t} := by
          rw [List.get_eq_getElem]
          exact h1
        exact restrict_coordinate_ideal_of_le hVU c (T.boundary.get j) {t} h2
  have hGenericMem : ∀ j ∈ J, hCIrred.genericPoint ∈ (T.boundary.get j).support := by
    intro j hj
    refine Scheme.IdealSheafData.support_antitone ?_ hGenericMemSupport
    rw [boundary_intersection_ideal_eq]
    exact le_biSup T.boundary.get hj
  obtain ⟨coordIndex, hsi, hKeyRes⟩ := key i hGenericMemBoundary
  obtain ⟨S, hSSpec⟩ :
      ∃ S : Finset (Fin m), ∀ t : Fin m, t ∈ S ↔ ∃ j ∈ J, a (j : ℕ) = some t :=
    ⟨Finset.univ.filter (fun t : Fin m => ∃ j ∈ J, a (j : ℕ) = some t), by
      intro t
      simp⟩
  have hNotMemS : coordIndex ∉ S := by
    intro hmem
    obtain ⟨j, hj, haj⟩ := (hSSpec coordIndex).mp hmem
    have hIJEq : (i : ℕ) = (j : ℕ) := hinj (i : ℕ) i.isLt (j : ℕ) j.isLt coordIndex hsi haj
    have hij : i = j := Fin.eq_of_val_eq hIJEq
    exact hi (by rw [hij]; exact hj)
  have hRestrictEq : restrictIdeal2 (boundaryIntersectionIdeal T.boundary J) V = (c.restrict2 hVU).coordinateIdeal S := by
    have hRestrictSup : restrictIdeal2 (boundaryIntersectionIdeal T.boundary J) V
        = ⨆ j ∈ J, restrictIdeal2 (T.boundary.get j) V := by
      rw [boundary_intersection_ideal_eq]
      exact StandardBoundaryProperties.restrict_ideal_finset_iSup V T.boundary.get J
    have hcb : (c.restrict2 hVU).coordinateIdeal S = ⨆ t ∈ S, (c.restrict2 hVU).coordinateIdeal {t} :=
      StandardBoundaryProperties.coordinate_ideal_eq_iSup T.structureMap2 V m (c.restrict2 hVU) S
    rw [hRestrictSup, hcb]
    refine le_antisymm (iSup₂_le fun j hj => ?_) (iSup₂_le fun t ht => ?_)
    · obtain ⟨t, hat, hres⟩ := key j (hGenericMem j hj)
      rw [hres]
      exact le_biSup (fun t : Fin m => (c.restrict2 hVU).coordinateIdeal {t})
        ((hSSpec t).mpr ⟨j, hj, hat⟩)
    · obtain ⟨j, hj, hat⟩ := (hSSpec t).mp ht
      obtain ⟨t', hajSome, hres⟩ := key j (hGenericMem j hj)
      have hTEq : t = t' := Option.some.inj (hat.symm.trans hajSome)
      rw [hTEq, ← hres]
      exact le_biSup (fun j : Fin T.boundary.length => restrictIdeal2 (T.boundary.get j) V) hj
  refine unused_coord_generization_absurd hV (c.restrict2 hVU) (boundaryIntersectionIdeal T.boundary J) (T.boundary.get i)
    S coordIndex hNotMemS hRestrictEq hKeyRes hCIrred.genericPoint hxMemV hGenericMemSupport hGenericMemBoundary ?_
  intro η hMemSupport9 hMemClosure2
  have hClosureIrred : IsIrreducible (closure ({η} : Set ↥T.scheme)) := isIrreducible_singleton.closure
  have hs1 : C ⊆ closure ({η} : Set ↥T.scheme) := by
    rw [← hgen]
    exact closure_minimal (Set.singleton_subset_iff.mpr hMemClosure2) isClosed_closure
  have hClosureSubSupport : closure ({η} : Set ↥T.scheme)
      ⊆ ((boundaryIntersectionIdeal T.boundary J).support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr hMemSupport9)
      (boundaryIntersectionIdeal T.boundary J).support.2
  have heq : closure ({η} : Set ↥T.scheme) = C := hmax _ hClosureIrred hs1 hClosureSubSupport
  have hEtaMemC : η ∈ C := by
    rw [← heq]
    exact subset_closure (Set.mem_singleton η)
  exact hsub hEtaMemC

theorem component_subset_boundary_iff_mem : ∀ (T : ResolutionProblem.{u}), T.Valid3 →
    ∀ (J : Finset (Fin T.boundary.length)),
      ∀ C ∈ boundaryIntersectionComponents T.boundary J,
        ∀ (i : Fin T.boundary.length),
          C ⊆ ((T.boundary.get i).support : Set ↥T.scheme) ↔ i ∈ J := by
  intro T hT J C hC i
  constructor
  · intro hsub
    by_contra hi
    exact component_subset_unselected_absurd T hT J C hC i hi hsub
  · intro hi x hx
    have hle : T.boundary.get i ≤ boundaryIntersectionIdeal T.boundary J := by
      rw [boundary_intersection_ideal_eq]
      exact le_biSup T.boundary.get hi
    exact Scheme.IdealSheafData.support_antitone hle (hC.2.1 hx)

end SchemeGeometry

end
