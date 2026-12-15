/- Reading edition
Defines partial derivatives on affine Jacobian charts and proves their coordinate
formulas, chain rule, compatibility with restriction, and transformation under elementary
coordinate shears.
-/

import Mathlib
import R.AdditionalResults.L.LocalCoordinatesFromKaehlerDifferentials
import R.AdditionalResults.C.CoordinateCentersAndCartierDivisors
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesFromDifferentialsPart2
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.N.NormalCrossingsCenterExtension
import R.AdditionalResults.S.SmoothCentersInJacobianCoordinates
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem formallySmooth_of_jacobian_chart {X₁ : Scheme.{u}} {k₁ : Type u} [Field k₁]
    {p₁ : X₁ ⟶ Spec (CommRingCat.of k₁)} {U₁ : X₁.Opens} {m₁ : ℕ}
    [Algebra k₁ Γ(X₁, U₁)]
    (hk : algebraMap k₁ Γ(X₁, U₁) = baseRingHom2 k₁ p₁ U₁)
    (hU : IsAffineOpen U₁) (c : EtaleCoordinateChart p₁ U₁ m₁) :
    Algebra.FormallySmooth k₁ Γ(X₁, U₁) := by
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) := c.algebra
  have instT : IsScalarTower k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [hk, MvPolynomial.algebraMap_eq]
      exact (c.polynomial_map_C a).symm
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁) :=
    c.algebra_formally_etale hU
  exact Algebra.FormallySmooth.comp k₁ (MvPolynomial (ULift.{u} (Fin m₁)) k₁) Γ(X₁, U₁)

private theorem homOfLE_appTop_comp_topIso {Y : Scheme.{u}} {V₁ W₁ : Y.Opens} (h : W₁ ≤ V₁) :
    Scheme.Hom.appTop (Y.homOfLE h) ≫ W₁.topIso.hom =
      V₁.topIso.hom ≫ Y.presheaf.map (homOfLE h).op := by
  have hMapEq : ∀ {A B : (Y.Opens)ᵒᵖ} (g₁ g₂ : A ⟶ B),
      Y.presheaf.map g₁ = Y.presheaf.map g₂ := fun g₁ g₂ =>
    AlgebraicGeometry.Scheme.presheaf_map_eq_of_parallel ..
  simp
  exact (Y.presheaf.map_comp _ _).symm.trans
    ((hMapEq _ _).trans (Y.presheaf.map_comp _ _))

private theorem not_mem_support_of_restrict_ideal_eq_top2 {Y : Scheme.{u}} (I : Y.IdealSheafData)
    {U : Y.Opens} (h : restrictIdeal2 I U = ⊤) {y : Y} (hyU : y ∈ U) : y ∉ I.support := by
  intro hy
  have h1 : (⟨y, hyU⟩ : ↥U) ∈ (I.comap U.ι).support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]
    exact hy
  rw [← restrict_ideal_eq_comap, h, AlgebraicGeometry.Scheme.IdealSheafData.support_top] at h1
  have h2 : (⟨y, hyU⟩ : ↥U) ∈ ((⊥ : TopologicalSpace.Closeds ↥U) : Set ↥U) := h1
  simp at h2

private theorem exists_unit_mul_of_span_eq {R : Type*} [CommRing R] {y z : R}
    (hy : y ∈ nonZeroDivisors R) (hMemSpan10 : Ideal.span {z} = Ideal.span {y}) :
    ∃ u : R, IsUnit u ∧ z = u * y := by
  have hz : z ∈ Ideal.span {y} := by
    rw [← hMemSpan10]
    exact Ideal.mem_span_singleton_self z
  have hy' : y ∈ Ideal.span {z} := by
    rw [hMemSpan10]
    exact Ideal.mem_span_singleton_self y
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hz
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy'
  have hsub : (b * u - 1) * y = 0 := by
    rw [sub_mul, one_mul, mul_assoc, hu, hb, sub_self]
  have hNonZeroDiv : ∀ w : R, w * y = 0 → w = 0 := (mem_nonZeroDivisors_iff.mp hy).2
  have h1 : b * u - 1 = 0 := hNonZeroDiv _ hsub
  have h2 : b * u = 1 := by
    rw [sub_eq_zero] at h1
    exact h1
  have h3 : u * b = 1 := by
    rw [mul_comm]
    exact h2
  exact ⟨u, ⟨⟨u, b, h3, h2⟩, rfl⟩, hu.symm⟩

private theorem basis_repr_sum_smul_apply {ι₀ : Type*} [Fintype ι₀]
    {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (b : Module.Basis ι₀ R M) (cc : ι₀ → R) (i : ι₀) :
    b.repr (∑ j : ι₀, cc j • b j) i = cc i := by
  rw [Module.Basis.repr_sum_self]

private theorem differential_basis_repr_map (k₀ : Type*) [CommRing k₀] (ι₀ : Type*) [Fintype ι₀]
    [DecidableEq ι₀] (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k₀ S] [Algebra k₀ S'] [Algebra (MvPolynomial ι₀ k₀) S]
    [Algebra (MvPolynomial ι₀ k₀) S'] [Algebra S S']
    [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S] [IsScalarTower k₀ (MvPolynomial ι₀ k₀) S']
    [IsScalarTower k₀ S S'] [IsScalarTower (MvPolynomial ι₀ k₀) S S']
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S]
    [Algebra.FormallyEtale (MvPolynomial ι₀ k₀) S']
    (ω : KaehlerDifferential k₀ S) (i : ι₀) :
    (CoordinateDerivations2.differentialBasis k₀ ι₀ S').repr (KaehlerDifferential.map k₀ k₀ S S' ω) i
      = algebraMap S S' ((CoordinateDerivations2.differentialBasis k₀ ι₀ S).repr ω i) := by
  have hb : ∀ j : ι₀,
      KaehlerDifferential.map k₀ k₀ S S' (CoordinateDerivations2.differentialBasis k₀ ι₀ S j)
        = CoordinateDerivations2.differentialBasis k₀ ι₀ S' j := by
    intro j
    simp only [CoordinateDerivations2.differential_basis_apply, KaehlerDifferential.map_D,
      CoordinateDerivations2.algebraMap_coord]
  have hω : ω = ∑ j : ι₀, (CoordinateDerivations2.differentialBasis k₀ ι₀ S).repr ω j •
      CoordinateDerivations2.differentialBasis k₀ ι₀ S j :=
    ((CoordinateDerivations2.differentialBasis k₀ ι₀ S).sum_repr ω).symm
  have key : KaehlerDifferential.map k₀ k₀ S S' ω
      = ∑ j : ι₀, algebraMap S S' ((CoordinateDerivations2.differentialBasis k₀ ι₀ S).repr ω j) •
        CoordinateDerivations2.differentialBasis k₀ ι₀ S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((CoordinateDerivations2.differentialBasis k₀ ι₀ S).repr ω j)
      (CoordinateDerivations2.differentialBasis k₀ ι₀ S' j)
  rw [key]
  exact basis_repr_sum_smul_apply (CoordinateDerivations2.differentialBasis k₀ ι₀ S')
    (fun j => algebraMap S S' ((CoordinateDerivations2.differentialBasis k₀ ι₀ S).repr ω j)) i

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  [AlgebraicGeometry.Smooth p] {V : X.Opens} {n : ℕ}

theorem jacobian_chart_section_family (hV : IsAffineOpen V)
    (c : EtaleCoordinateChart p V n) (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.algebra_formally_etale hV
    IsUnit ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) →
      ∃ c' : EtaleCoordinateChart p V n, ∀ j : Fin n, c'.coord2 j = w (ULift.up j) := by
  intro hp
  let algK2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  have hk : algebraMap k Γ(X, V) = baseRingHom2 k p V := algebraMap_sectionAlgebra k p V
  have hSmoothBasic : Algebra.FormallySmooth k Γ(X, V) := formallySmooth_of_jacobian_chart hk hV c
  have hDetEq22 : IsUnit ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := hp
  obtain ⟨f, hfC, hfX, hfComp⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, V),
        (∀ a : k, f (MvPolynomial.C a) = baseRingHom2 k p V a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) = w i) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k) w).toRingHom, fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval w (MvPolynomial.C a) = baseRingHom2 k p V a
      rw [MvPolynomial.aeval_C, hk]
    · show MvPolynomial.aeval w (MvPolynomial.X i) = w i
      rw [MvPolynomial.aeval_X]
    · exact CoordinateDerivations2.formallyEtale_coords_of_det_isUnit
        (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)) w hDetEq22
  exact exists_chart_of_etale_polynomial_map p hV w f hfC hfX
    (etale_of_formallyEtale_poly p hV f hfC hfComp)

theorem jacobian_chart_section_family_at
    (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) {x : X} (hx : x ∈ V)
    (w : ULift.{u} (Fin n) → Γ(X, V)) :
    letI : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.algebra_formally_etale hV
    ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (hLe50 : V' ≤ V) (_ : x ∈ V')
        (c' : EtaleCoordinateChart p V' n),
        ∀ j : Fin n,
          c'.coord2 j = (X.presheaf.map (homOfLE hLe50).op).hom (w (ULift.up j)) := by
  intro hg0
  let algK2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  obtain ⟨g, hgd⟩ : ∃ g : Γ(X, V),
      g = (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i) := ⟨_, rfl⟩
  have hg : g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hgd]
    exact hg0
  have hle : X.basicOpen g ≤ V := X.basicOpen_le g
  have hBasicAffine : IsAffineOpen (X.basicOpen g) := hV.basicOpen g
  have hxg : x ∈ X.basicOpen g := mem_basic_open_of_not_mem_prime hV hx g hg
  let kAlgebra : Algebra k Γ(X, X.basicOpen g) := sectionsAlgebra4 k p (X.basicOpen g)
  let algBasic2 : Algebra Γ(X, V) Γ(X, X.basicOpen g) :=
    (X.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, X.basicOpen g) z =
        (X.presheaf.map (homOfLE hle).op).hom z := fun _ => rfl
  have hTower : IsScalarTower k Γ(X, V) Γ(X, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (SchemeGeometry.restrict_baseRingHom_apply k p hle a).symm
  have hLocalization : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hV.isLocalization_basicOpen g
  have hunit : IsUnit (algebraMap Γ(X, V) Γ(X, X.basicOpen g)
      ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).det
        fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i))) := by
    rw [← hgd]
    exact IsLocalization.map_units (M := Submonoid.powers g) Γ(X, X.basicOpen g)
      ⟨g, Submonoid.mem_powers g⟩
  obtain ⟨e, he⟩ := exists_basis_det_unit_localization (k := k)
    (S' := Γ(X, X.basicOpen g)) (Submonoid.powers g) w hunit
  have hSmoothBasic : Algebra.FormallySmooth k Γ(X, X.basicOpen g) :=
    formallySmooth_of_jacobian_chart (algebraMap_sectionAlgebra k p (X.basicOpen g)) hBasicAffine
      (c.restrict2 hle)
  obtain ⟨f, hfC, hfX, hfComp⟩ :
      ∃ f : MvPolynomial (ULift.{u} (Fin n)) k →+* Γ(X, X.basicOpen g),
        (∀ a : k, f (MvPolynomial.C a) = baseRingHom2 k p (X.basicOpen g) a) ∧
        (∀ i : ULift.{u} (Fin n), f (MvPolynomial.X i) =
          algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) ∧
        @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, X.basicOpen g) _ _
          f.toAlgebra := by
    refine ⟨(MvPolynomial.aeval (R := k)
      (fun i : ULift.{u} (Fin n) =>
        algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))).toRingHom,
      fun a => ?_, fun i => ?_, ?_⟩
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.C a) = baseRingHom2 k p (X.basicOpen g) a
      rw [MvPolynomial.aeval_C, algebraMap_sectionAlgebra k p (X.basicOpen g)]
    · show MvPolynomial.aeval
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i))
        (MvPolynomial.X i) = algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)
      rw [MvPolynomial.aeval_X]
    · exact CoordinateDerivations2.formallyEtale_coords_of_det_isUnit e
        (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) he
  obtain ⟨c', hc'⟩ := exists_chart_of_etale_polynomial_map p hBasicAffine
    (fun i : ULift.{u} (Fin n) => algebraMap Γ(X, V) Γ(X, X.basicOpen g) (w i)) f hfC hfX
    (etale_of_formallyEtale_poly p hBasicAffine f hfC hfComp)
  exact ⟨X.basicOpen g, hBasicAffine, hle, hxg, c', fun j => (hc' j).trans (halg _)⟩

theorem exists_sheared_jacobian_chart (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : EtaleCoordinateChart p V n,
      c'.coord2 j₂ = c.coord2 j₂ + baseRingHom2 k p V t * c.coord2 j₁ ∧
        ∀ j : Fin n, j ≠ j₂ → c'.coord2 j = c.coord2 j := by
  let algK2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  have hk : algebraMap k Γ(X, V) = baseRingHom2 k p V := algebraMap_sectionAlgebra k p V
  have hAlgebraMap2 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.polynomialMap :=
    c.algebra_map_eq_polynomial_map
  have hCoordEq31 : ∀ j : Fin n,
      CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.coord2 j :=
    fun j => c.algebra_coord_eq_chart_coord j
  have h1 : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.coord2 j₂) = 1 := by
    rw [← hCoordEq31 j₂]
    exact CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
  have h2 : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.coord2 j₁) = 0 := by
    rw [← hCoordEq31 j₁]
    refine CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, V)
      (ULift.up j₂) (ULift.up j₁) ?_
    intro hcon
    exact hj (congrArg ULift.down hcon).symm
  have h3 : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (baseRingHom2 k p V t) = 0 := by
    rw [← hk]
    simp
  have hpd : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₂)
      (c.coord2 j₂ + baseRingHom2 k p V t * c.coord2 j₁) = 1 := by
    simp [Derivation.leibniz, h1, h2, h3]
  obtain ⟨w, hWEq19, hwOther, hwSpec3⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₂) = c.coord2 j₂ + baseRingHom2 k p V t * c.coord2 j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → w (ULift.up j) = c.coord2 j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₂)
          (KaehlerDifferential.D k Γ(X, V)
            (c.coord2 j₂ + baseRingHom2 k p V t * c.coord2 j₁)) := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.coord2 i.down) (ULift.up j₂)
      (c.coord2 j₂ + baseRingHom2 k p V t * c.coord2 j₁), ?_, fun j hNe10 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₂ => hNe10 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₂
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (basis_eq_D_coord c hk hAlgebraMap2 i.down).symm
  have hDetEq22 : IsUnit ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) := by
    rw [hwSpec3, basis_det_update_eq_repr, ← CoordinateDerivations2.partial_derivation_apply, hpd]
    exact isUnit_one
  obtain ⟨c', hc'⟩ := jacobian_chart_section_family hV c w hDetEq22
  refine ⟨c', ?_, fun j hNe10 => ?_⟩
  · rw [hc' j₂, hWEq19]
  · rw [hc' j, hwOther j hNe10]

theorem jacobian_chart_replace_coord_at
    (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) {x : X} (hx : x ∈ V) (j₁ : Fin n)
    (x' : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.algebra_formally_etale hV
    CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal →
      ∃ (V' : X.Opens) (_ : IsAffineOpen V') (hLe50 : V' ≤ V) (_ : x ∈ V')
        (c' : EtaleCoordinateChart p V' n),
        c'.coord2 j₁ = (X.presheaf.map (homOfLE hLe50).op).hom x' ∧
          ∀ j : Fin n, j ≠ j₁ →
            c'.coord2 j = (X.presheaf.map (homOfLE hLe50).op).hom (c.coord2 j) := by
  intro hp2
  let algK2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  have hpd : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j₁) x' ∉
      (hV.primeIdealOf ⟨x, hx⟩).asIdeal := hp2
  have hk : algebraMap k Γ(X, V) = baseRingHom2 k p V := algebraMap_sectionAlgebra k p V
  have hAlgebraMap2 : algebraMap (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) = c.polynomialMap :=
    c.algebra_map_eq_polynomial_map
  obtain ⟨w, hWEq19, hwOther, hwSpec3⟩ : ∃ w : ULift.{u} (Fin n) → Γ(X, V),
      w (ULift.up j₁) = x' ∧
      (∀ j : Fin n, j ≠ j₁ → w (ULift.up j) = c.coord2 j) ∧
      (fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) =
        Function.update (⇑(CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)))
          (ULift.up j₁) (KaehlerDifferential.D k Γ(X, V) x') := by
    refine ⟨Function.update (fun i : ULift.{u} (Fin n) => c.coord2 i.down) (ULift.up j₁) x',
      ?_, fun j hNe10 => ?_, ?_⟩
    · rw [Function.update_apply]
      exact if_pos rfl
    · rw [Function.update_apply]
      exact if_neg (fun hcon : ULift.up j = ULift.up j₁ => hNe10 (congrArg ULift.down hcon))
    · funext i
      rw [Function.update_apply, Function.update_apply]
      by_cases hi : i = ULift.up j₁
      · rw [if_pos hi, if_pos hi]
      · rw [if_neg hi, if_neg hi]
        exact (basis_eq_D_coord c hk hAlgebraMap2 i.down).symm
  have hDetEq22 : ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).det
      fun i : ULift.{u} (Fin n) => KaehlerDifferential.D k Γ(X, V) (w i)) ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    rw [hwSpec3, basis_det_update_eq_repr, ← CoordinateDerivations2.partial_derivation_apply]
    exact hpd
  obtain ⟨V', hVAffine, hle, hxV, c', hc'⟩ :=
    jacobian_chart_section_family_at hV c hx w hDetEq22
  refine ⟨V', hVAffine, hle, hxV, c', ?_, fun j hNe10 => ?_⟩
  · rw [hc' j₁, hWEq19]
  · rw [hc' j, hwOther j hNe10]

def chartPartial (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) (j : Fin n)
    (f : Γ(X, V)) : Γ(X, V) :=
  letI algV : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  letI algPolyV : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  haveI hTowerV : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  haveI hEtaleV : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f

omit [AlgebraicGeometry.Smooth p] in
theorem chart_partial_apply (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) (j : Fin n)
    (f : Γ(X, V)) :
    letI : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.algebra_formally_etale hV
    chartPartial hV c j f =
      CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) f :=
  rfl

private theorem sum_derivation_apply16 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (D : ι → Derivation R A A) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      simp [ih]

omit [AlgebraicGeometry.Smooth p] in
private theorem chart_partial_chain_rule_general {W : X.Opens} (hW : IsAffineOpen W) {n₁ n₂ : ℕ}
    (c₁ : EtaleCoordinateChart p W n₁) (c₂ : EtaleCoordinateChart p W n₂) (j : Fin n₂) (f : Γ(X, W)) :
    chartPartial hW c₂ j f =
      ∑ i : Fin n₁, chartPartial hW c₂ j (c₁.coord2 i) * chartPartial hW c₁ i f := by
  classical
  let algK2 : Algebra k Γ(X, W) := sectionsAlgebra4 k p W
  obtain ⟨D, hD⟩ : ∃ D : Derivation k Γ(X, W) Γ(X, W),
      ∀ z : Γ(X, W), D z = chartPartial hW c₂ j z := by
    let algPolySnd : Algebra (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) := c₂.algebra
    have hTowerSnd : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.is_scalar_tower
    have hEtaleSnd : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₂)) k) Γ(X, W) :=
      c₂.algebra_formally_etale hW
    exact ⟨CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n₂)) Γ(X, W) (ULift.up j),
      fun _ => rfl⟩
  let algPolyFst : Algebra (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) := c₁.algebra
  have hTowerFst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.is_scalar_tower
  have hEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n₁)) k) Γ(X, W) :=
    c₁.algebra_formally_etale hW
  have hCoordEq31 : ∀ i : ULift.{u} (Fin n₁),
      CoordinateDerivations2.coord2 k (ULift.{u} (Fin n₁)) Γ(X, W) i = c₁.coord2 i.down := by
    rintro ⟨i⟩
    exact c₁.algebra_coord_eq_chart_coord i
  have hpd : ∀ i : ULift.{u} (Fin n₁),
      CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n₁)) Γ(X, W) i f =
        chartPartial hW c₁ i.down f := by
    rintro ⟨i⟩
    rfl
  have hsum := CoordinateDerivations2.derivation_eq_sum_partials k (ULift.{u} (Fin n₁)) Γ(X, W) D
  have happ : D f = ∑ i : ULift.{u} (Fin n₁),
      D (CoordinateDerivations2.coord2 k (ULift.{u} (Fin n₁)) Γ(X, W) i) *
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n₁)) Γ(X, W) i f := by
    conv_lhs => rw [hsum]
    rw [sum_derivation_apply16]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hbij : Function.Bijective (fun i : ULift.{u} (Fin n₁) => i.down) := by
    constructor
    · rintro ⟨a⟩ ⟨b⟩ hab
      exact congrArg ULift.up hab
    · intro b
      exact ⟨ULift.up b, rfl⟩
  rw [← hD f, happ]
  refine Fintype.sum_bijective (fun i : ULift.{u} (Fin n₁) => i.down) hbij _ _ ?_
  intro i
  rw [hCoordEq31 i, hpd i, hD]

omit [AlgebraicGeometry.Smooth p] in
private theorem chart_partial_coord_self (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j : Fin n) : chartPartial hV c j (c.coord2 j) = 1 := by
  let algK2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  have hCoordEq31 : CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) = c.coord2 j :=
    c.algebra_coord_eq_chart_coord j
  show CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.coord2 j) = 1
  rw [← hCoordEq31]
  exact CoordinateDerivations2.partial_derivation_coord_self k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)

omit [AlgebraicGeometry.Smooth p] in
private theorem chart_partial_coord_of_ne (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j i : Fin n) (h : j ≠ i) : chartPartial hV c j (c.coord2 i) = 0 := by
  let algK2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  have hCoordEq31 : CoordinateDerivations2.coord2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up i) = c.coord2 i :=
    c.algebra_coord_eq_chart_coord i
  show CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (c.coord2 i) = 0
  rw [← hCoordEq31]
  refine CoordinateDerivations2.partial_derivation_coord_of_ne k (ULift.{u} (Fin n)) Γ(X, V)
    (ULift.up j) (ULift.up i) ?_
  intro hcon
  exact h (congrArg ULift.down hcon)

omit [AlgebraicGeometry.Smooth p] in
private theorem chart_partial_coord (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j i : Fin n) :
    chartPartial hV c j (c.coord2 i) = if i = j then (1 : Γ(X, V)) else 0 := by
  by_cases h : i = j
  · rw [if_pos h, ← h]
    exact chart_partial_coord_self hV c i
  · rw [if_neg h]
    exact chart_partial_coord_of_ne hV c j i (fun hc => h hc.symm)

omit [AlgebraicGeometry.Smooth p] in
private theorem chart_partial_add_scalar_mul (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    (j : Fin n) (a b : Γ(X, V)) (t : k) :
    chartPartial hV c j (a + baseRingHom2 k p V t * b) =
      chartPartial hV c j a + baseRingHom2 k p V t * chartPartial hV c j b := by
  let algK2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  have hk : algebraMap k Γ(X, V) = baseRingHom2 k p V := algebraMap_sectionAlgebra k p V
  have h3 : CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (baseRingHom2 k p V t) = 0 := by
    rw [← hk]
    simp
  show CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j)
      (a + baseRingHom2 k p V t * b)
    = CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
      + baseRingHom2 k p V t *
        CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
  simp [Derivation.leibniz, h3]

omit [AlgebraicGeometry.Smooth p] in
private theorem chart_partial_mul (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) (j : Fin n)
    (a b : Γ(X, V)) :
    chartPartial hV c j (a * b) =
      a * chartPartial hV c j b + b * chartPartial hV c j a := by
  let algK2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algPoly : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  have instT : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
  have hEtale2 : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  show CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) (a * b)
    = a * CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) b
      + b * CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

omit [AlgebraicGeometry.Smooth p] in
private theorem chart_partial_chain_rule (hV : IsAffineOpen V)
    (c c' : EtaleCoordinateChart p V n) (j : Fin n) (f : Γ(X, V)) :
    chartPartial hV c' j f =
      ∑ i : Fin n, chartPartial hV c' j (c.coord2 i) * chartPartial hV c i f :=
  chart_partial_chain_rule_general hV c c' j f

theorem exists_shear_with_partial_formulas (hV : IsAffineOpen V)
    (c : EtaleCoordinateChart p V n) (j₁ j₂ : Fin n) (hj : j₁ ≠ j₂) (t : k) :
    ∃ c' : EtaleCoordinateChart p V n,
      c'.coord2 j₂ = c.coord2 j₂ + baseRingHom2 k p V t * c.coord2 j₁ ∧
      (∀ j : Fin n, j ≠ j₂ → c'.coord2 j = c.coord2 j) ∧
      (∀ f : Γ(X, V),
        chartPartial hV c' j₁ f =
          chartPartial hV c j₁ f -
            baseRingHom2 k p V t * chartPartial hV c j₂ f) ∧
      (∀ (j : Fin n) (f : Γ(X, V)), j ≠ j₁ →
        chartPartial hV c' j f = chartPartial hV c j f) := by
  classical
  obtain ⟨c', h1, h2⟩ := exists_sheared_jacobian_chart hV c j₁ j₂ hj t
  have hc1 : c'.coord2 j₁ = c.coord2 j₁ := h2 j₁ hj
  have hB : ∀ j : Fin n, chartPartial hV c' j (c.coord2 j₂) =
      chartPartial hV c' j (c'.coord2 j₂) -
        baseRingHom2 k p V t * chartPartial hV c' j (c.coord2 j₁) := by
    intro j
    have happ : chartPartial hV c' j (c'.coord2 j₂) =
        chartPartial hV c' j (c.coord2 j₂) +
          baseRingHom2 k p V t * chartPartial hV c' j (c.coord2 j₁) := by
      rw [h1]
      exact chart_partial_add_scalar_mul hV c' j (c.coord2 j₂) (c.coord2 j₁) t
    exact eq_sub_of_add_eq happ.symm
  have hgen : ∀ j i : Fin n, chartPartial hV c' j (c.coord2 i) =
      (if i = j then (1 : Γ(X, V)) else 0) -
        (if i = j₂ then (if j = j₁ then baseRingHom2 k p V t else 0) else 0) := by
    intro j i
    by_cases hi : i = j₂
    · rw [hi, hB j, ← hc1, chart_partial_coord hV c' j j₂, chart_partial_coord hV c' j j₁]
      by_cases hjEq7 : j = j₁
      · simp [hjEq7]
      · simp [hjEq7, Ne.symm hjEq7]
    · rw [← h2 i hi, chart_partial_coord hV c' j i, if_neg hi, sub_zero]
  refine ⟨c', h1, h2, ?_, ?_⟩
  · intro f
    rw [chart_partial_chain_rule hV c c' j₁ f]
    have hPartialMul : ∀ i : Fin n,
        chartPartial hV c' j₁ (c.coord2 i) * chartPartial hV c i f =
          (if i = j₁ then chartPartial hV c j₁ f else 0) +
            (if i = j₂ then
              -(baseRingHom2 k p V t * chartPartial hV c j₂ f) else 0) := by
      intro i
      rw [hgen j₁ i]
      by_cases hi1 : i = j₁
      · simp [hi1, hj]
      · by_cases hIEq5 : i = j₂
        · simp [hIEq5, Ne.symm hj]
        · simp [hi1, hIEq5]
    simp only [hPartialMul]
    simp [Finset.sum_add_distrib, sub_eq_add_neg]
  · intro j f hNe10
    rw [chart_partial_chain_rule hV c c' j f]
    have hPartialMul : ∀ i : Fin n,
        chartPartial hV c' j (c.coord2 i) * chartPartial hV c i f =
          (if i = j then chartPartial hV c j f else 0) := by
      intro i
      rw [hgen j i, if_neg hNe10, ite_self, sub_zero]
      by_cases hi : i = j
      · simp [hi]
      · simp [hi]
    simp only [hPartialMul]
    simp

omit [AlgebraicGeometry.Smooth p] in
private theorem restrict_chart_ringHom (c : EtaleCoordinateChart p V n) {W : X.Opens}
    (hWV : W ≤ V) :
    (c.restrict2 hWV).polynomialMap =
      ((X.presheaf.map (homOfLE hWV).op).hom).comp c.polynomialMap := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · rw [RingHom.comp_apply, EtaleCoordinateChart.polynomial_map_C, EtaleCoordinateChart.polynomial_map_C,
      SchemeGeometry.restrict_baseRingHom_apply]
  · obtain ⟨i⟩ := i
    rw [RingHom.comp_apply, EtaleCoordinateChart.polynomial_map_X, EtaleCoordinateChart.polynomial_map_X]
    exact SchemeGeometry.EtaleCoordinateChart.restrict_coord c hWV i

omit [AlgebraicGeometry.Smooth p] in
private theorem restrict_chart_partial (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n)
    {W : X.Opens} (hW : IsAffineOpen W) (hWV : W ≤ V) (j : Fin n) (f : Γ(X, V)) :
    (X.presheaf.map (homOfLE hWV).op).hom (chartPartial hV c j f)
      = chartPartial hW (c.restrict2 hWV) j
          ((X.presheaf.map (homOfLE hWV).op).hom f) := by
  let algKV2 : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
  let algW2 : Algebra k Γ(X, W) := sectionsAlgebra4 k p W
  let algPolyKV : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
  let algPolyKW : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict2 hWV).algebra
  let algRestrict : Algebra Γ(X, V) Γ(X, W) :=
    (X.presheaf.map (homOfLE hWV).op).hom.toAlgebra
  have hTowerPolyV : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.is_scalar_tower
  have hTowerPolyW : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict2 hWV).is_scalar_tower
  have hEtalePolyV : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
    c.algebra_formally_etale hV
  have hEtalePolyW : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, W) :=
    (c.restrict2 hWV).algebra_formally_etale hW
  have halg : ∀ z : Γ(X, V),
      algebraMap Γ(X, V) Γ(X, W) z = (X.presheaf.map (homOfLE hWV).op).hom z := fun _ => rfl
  have hTowerRes : IsScalarTower k Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun a => by
      rw [halg]
      exact (SchemeGeometry.restrict_baseRingHom_apply k p hWV a).symm
  have hTowerPolyRes : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun z => by
      rw [halg]
      show (c.restrict2 hWV).polynomialMap z
        = (X.presheaf.map (homOfLE hWV).op).hom (c.polynomialMap z)
      rw [restrict_chart_ringHom c hWV]
      rfl
  have key : algebraMap Γ(X, V) Γ(X, W)
      ((CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j))
      = (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) (algebraMap Γ(X, V) Γ(X, W) f)) (ULift.up j) := by
    rw [← KaehlerDifferential.map_D k k Γ(X, V) Γ(X, W)]
    exact (differential_basis_repr_map k (ULift.{u} (Fin n)) Γ(X, V) Γ(X, W)
      (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j)).symm
  have hl : chartPartial hV c j f
      = (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, V)).repr
        (KaehlerDifferential.D k Γ(X, V) f) (ULift.up j) := rfl
  have hr : chartPartial hW (c.restrict2 hWV) j
      ((X.presheaf.map (homOfLE hWV).op).hom f)
      = (CoordinateDerivations2.differentialBasis k (ULift.{u} (Fin n)) Γ(X, W)).repr
        (KaehlerDifferential.D k Γ(X, W) ((X.presheaf.map (homOfLE hWV).op).hom f))
        (ULift.up j) := rfl
  rw [hl, hr, ← halg]
  exact key

private theorem restrict_mem_primeIdealOf {V₁ W₁ : X.Opens} (hV₁ : IsAffineOpen V₁)
    (hW₁ : IsAffineOpen W₁) (hle : W₁ ≤ V₁) {y : X} (hyV : y ∈ V₁) (hyW3 : y ∈ W₁)
    (f : Γ(X, V₁)) (hf : f ∈ (hV₁.primeIdealOf ⟨y, hyV⟩).asIdeal) :
    (X.presheaf.map (homOfLE hle).op).hom f ∈ (hW₁.primeIdealOf ⟨y, hyW3⟩).asIdeal := by
  by_contra hcon
  have h1 : y ∈ X.basicOpen ((X.presheaf.map (homOfLE hle).op).hom f) :=
    mem_basic_open_of_not_mem_prime hW₁ hyW3 _ hcon
  have hGermMap : (X.presheaf.germ W₁ y hyW3).hom ((X.presheaf.map (homOfLE hle).op).hom f)
      = (X.presheaf.germ V₁ y hyV).hom f := by
    simp
  have h2 : y ∈ X.basicOpen f := by
    rw [X.mem_basicOpen f y hyV, ← hGermMap]
    exact (X.mem_basicOpen _ y hyW3).mp h1
  exact not_mem_basicOpen_of_mem_prime hV₁ hyV f hf h2

omit [AlgebraicGeometry.Smooth p] in
theorem normal_crossings_generator_at
    (hV : IsAffineOpen V) (c : EtaleCoordinateChart p V n) {x : X} (hx : x ∈ V)
    (N : List X.IdealSheafData) (γ : ℕ → Option (Fin n)) (H : X.IdealSheafData)
    (g : Γ(X, V)) (hγ : boundaryMatchesChart c γ N) (hCoordInjective2 : stepIndicesInjective γ N.length)
    (hSnc8 : HasNormalCrossingsAt p (H :: N) x) (hg : H.ideal ⟨V, hV⟩ = Ideal.span {g})
    (hxH : x ∈ H.support)
    (hSupportMem2 : ∀ i : ℕ, ∀ hi : i < N.length, ∀ j : Fin n,
      γ i = some j → x ∈ (N[i]'hi).support) :
    letI : Algebra k Γ(X, V) := sectionsAlgebra4 k p V
    letI : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.algebra
    haveI : IsScalarTower k (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) := c.is_scalar_tower
    haveI : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) Γ(X, V) :=
      c.algebra_formally_etale hV
    ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin n)) Γ(X, V) (ULift.up j) g ∉
        (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  classical
  show ∃ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) ∧
      chartPartial hV c j g ∉ (hV.primeIdealOf ⟨x, hx⟩).asIdeal
  by_contra hcon
  have hNoneCase : ∀ j : Fin n, (∀ i : ℕ, i < N.length → γ i ≠ some j) →
      chartPartial hV c j g ∈ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    intro j hj
    by_contra hm
    exact hcon ⟨j, hj, hm⟩
  obtain ⟨U, hxU, m, c₂, coordOf, hainj, hNone, hSome⟩ := hSnc8.exists_adapted_coordinates
  have hlen0 : 0 < (H :: N).length := by
    rw [List.length_cons]
    omega
  have hHeadEq : (H :: N)[0]'hlen0 = H := rfl
  obtain ⟨t, hat⟩ : ∃ t : Fin m, coordOf 0 = some t := by
    rcases hInjOpt : coordOf 0 with _ | t
    · exfalso
      have htop : restrictIdeal2 ((H :: N)[0]'hlen0) U = ⊤ := hNone 0 hlen0 hInjOpt
      rw [hHeadEq] at htop
      exact (not_mem_support_of_restrict_ideal_eq_top2 H htop hxU) hxH
    · exact ⟨t, rfl⟩
  have hHIdeal : restrictIdeal2 H U = c₂.coordinateIdeal {t} := by
    have h1 := hSome 0 hlen0 t hat
    rwa [hHeadEq] at h1
  have hxMem : x ∈ (U ⊓ V : X.Opens) := ⟨hxU, hx⟩
  obtain ⟨basicFun, hxBasic, hBasicLe4⟩ := hV.exists_basicOpen_le (⟨x, hxMem⟩ : (U ⊓ V : X.Opens)) hx
  obtain ⟨W, hWAffine, hWV, hWU, hxW⟩ :
      ∃ W : X.Opens, IsAffineOpen W ∧ W ≤ V ∧ W ≤ U ∧ x ∈ W :=
    ⟨X.basicOpen basicFun, hV.basicOpen basicFun, X.basicOpen_le basicFun,
      le_trans hxBasic inf_le_left, hBasicLe4⟩
  have hHW : restrictIdeal2 H W = (c₂.restrict2 hWU).coordinateIdeal {t} :=
    restrict_coordinate_ideal_of_le hWU c₂ H {t} hHIdeal
  have hIdealH : H.ideal ⟨W, hWAffine⟩ = Ideal.span {(c₂.restrict2 hWU).coord2 t} := by
    have h1 := (c₂.restrict2 hWU).ideal_eq_span_coords hWAffine H {t} hHW
    rwa [Finset.coe_singleton, Set.image_singleton] at h1
  have hHSpan : H.ideal ⟨W, hWAffine⟩
      = Ideal.span {(X.presheaf.map (homOfLE hWV).op).hom g} := by
    have h1 := ideal_restrict_eq_span_image H hV hWAffine hWV {g} hg
    rwa [Set.image_singleton] at h1
  obtain ⟨u, hu, hgu⟩ := exists_unit_mul_of_span_eq
    (coord_mem_non_zero_divisors hWAffine (c₂.restrict2 hWU) t) (hHSpan.symm.trans hIdealH)
  have hCoordMem : (c₂.restrict2 hWU).coord2 t ∈ (hWAffine.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    refine ideal_le_prime_of_mem_support H hWAffine hxW hxH ?_
    rw [hIdealH]
    exact Ideal.mem_span_singleton_self _
  have hSomeCase : ∀ j : Fin n, (∃ i : ℕ, i < N.length ∧ γ i = some j) →
      chartPartial hWAffine (c₂.restrict2 hWU) t ((c.restrict2 hWV).coord2 j) ∈
        (hWAffine.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rintro j ⟨i, hi, hGamma⟩
    have hNiV : restrictIdeal2 (N[i]'hi) V = c.coordinateIdeal {j} := (hγ i hi).2 j hGamma
    have hNiW : restrictIdeal2 (N[i]'hi) W = (c.restrict2 hWV).coordinateIdeal {j} :=
      restrict_coordinate_ideal_of_le hWV c (N[i]'hi) {j} hNiV
    have hIdealN : (N[i]'hi).ideal ⟨W, hWAffine⟩
        = Ideal.span {(c.restrict2 hWV).coord2 j} := by
      have h1 := (c.restrict2 hWV).ideal_eq_span_coords hWAffine (N[i]'hi) {j} hNiW
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    have hLtLen : i + 1 < (H :: N).length := by
      rw [List.length_cons]
      omega
    have hConsGet : (H :: N)[i + 1]'hLtLen = N[i]'hi := rfl
    obtain ⟨s, hsEq⟩ : ∃ s : Fin m, coordOf (i + 1) = some s := by
      rcases hInjOpt : coordOf (i + 1) with _ | s
      · exfalso
        have htop := hNone (i + 1) hLtLen hInjOpt
        rw [hConsGet] at htop
        exact (not_mem_support_of_restrict_ideal_eq_top2 (N[i]'hi) htop hxU) (hSupportMem2 i hi j hGamma)
      · exact ⟨s, rfl⟩
    have hst : s ≠ t := by
      intro heq
      have h0 : (0 : ℕ) = i + 1 :=
        hainj 0 hlen0 (i + 1) hLtLen t hat (by rw [hsEq, heq])
      omega
    have hNiU : restrictIdeal2 (N[i]'hi) U = c₂.coordinateIdeal {s} := by
      have h1 := hSome (i + 1) hLtLen s hsEq
      rwa [hConsGet] at h1
    have hVanishEq : restrictIdeal2 (N[i]'hi) W = (c₂.restrict2 hWU).coordinateIdeal {s} :=
      restrict_coordinate_ideal_of_le hWU c₂ (N[i]'hi) {s} hNiU
    have hIdealNs : (N[i]'hi).ideal ⟨W, hWAffine⟩
        = Ideal.span {(c₂.restrict2 hWU).coord2 s} := by
      have h1 := (c₂.restrict2 hWU).ideal_eq_span_coords hWAffine (N[i]'hi) {s} hVanishEq
      rwa [Finset.coe_singleton, Set.image_singleton] at h1
    obtain ⟨v, _, hvSpec⟩ := exists_unit_mul_of_span_eq
      (coord_mem_non_zero_divisors hWAffine (c₂.restrict2 hWU) s) (hIdealN.symm.trans hIdealNs)
    have hsq : (c₂.restrict2 hWU).coord2 s ∈ (hWAffine.primeIdealOf ⟨x, hxW⟩).asIdeal := by
      refine ideal_le_prime_of_mem_support (N[i]'hi) hWAffine hxW (hSupportMem2 i hi j hGamma) ?_
      rw [hIdealNs]
      exact Ideal.mem_span_singleton_self _
    rw [hvSpec, chart_partial_mul,
      chart_partial_coord_of_ne hWAffine (c₂.restrict2 hWU) t s (Ne.symm hst),
      mul_zero, zero_add]
    exact Ideal.mul_mem_right _ _ hsq
  have hRel := chart_partial_chain_rule_general hWAffine (c.restrict2 hWV) (c₂.restrict2 hWU) t
    ((X.presheaf.map (homOfLE hWV).op).hom g)
  have hsum : chartPartial hWAffine (c₂.restrict2 hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      ∈ (hWAffine.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    rw [hRel]
    refine Ideal.sum_mem _ fun i _ => ?_
    by_cases hInjective40 : ∃ l : ℕ, l < N.length ∧ γ l = some i
    · exact Ideal.mul_mem_right _ _ (hSomeCase i hInjective40)
    · refine Ideal.mul_mem_left _ _ ?_
      have hNotHit : ∀ l : ℕ, l < N.length → γ l ≠ some i := by
        intro l hl hMem
        exact hInjective40 ⟨l, hl, hMem⟩
      have h1 := hNoneCase i hNotHit
      have h2 := restrict_mem_primeIdealOf hV hWAffine hWV hx hxW _ h1
      rw [restrict_chart_partial hV c hWAffine hWV i g] at h2
      exact h2
  have hgt : chartPartial hWAffine (c₂.restrict2 hWU) t
      ((X.presheaf.map (homOfLE hWV).op).hom g)
      = u * 1 + (c₂.restrict2 hWU).coord2 t *
        chartPartial hWAffine (c₂.restrict2 hWU) t u := by
    rw [hgu, chart_partial_mul, chart_partial_coord_self]
  rw [hgt] at hsum
  have huMem : u ∈ (hWAffine.primeIdealOf ⟨x, hxW⟩).asIdeal := by
    have h2 : (c₂.restrict2 hWU).coord2 t *
        chartPartial hWAffine (c₂.restrict2 hWU) t u
        ∈ (hWAffine.primeIdealOf ⟨x, hxW⟩).asIdeal := Ideal.mul_mem_right _ _ hCoordMem
    have h3 := Ideal.sub_mem _ hsum h2
    rwa [add_sub_cancel_right, mul_one] at h3
  exact (hWAffine.primeIdealOf ⟨x, hxW⟩).isPrime.ne_top
    (Ideal.eq_top_of_isUnit_mem _ huMem hu)

end SchemeGeometry
