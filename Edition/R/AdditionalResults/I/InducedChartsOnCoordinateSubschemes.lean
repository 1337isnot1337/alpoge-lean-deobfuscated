/- Reading edition
Constructs étale charts on coordinate subschemes using the remaining variables and proves
compatibility of coordinate ideals and coordinate derivations with restriction.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.C.CoordinateDifferentialsAndDerivations
import R.AdditionalResults.A.AffineJacobianChartsForSmoothSchemes
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.R.RelativeDerivativeIdealSheaves
import R.AdditionalResults.I.IdealSheafPullbacksAndSupports
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

theorem affine_open_preimage_subscheme {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) :=
  hU.preimage Z.subschemeι

private theorem card_fin_complement (m : ℕ) (S : Finset (Fin m)) : Sᶜ.card = m - S.card := by
  rw [Finset.card_compl, Fintype.card_fin]

def complementIndex2 (m : ℕ) (S : Finset (Fin m)) : Fin (m - S.card) ↪o Fin m :=
  Sᶜ.orderEmbOfFin (card_fin_complement m S)

theorem complement_index_not_mem (m : ℕ) (S : Finset (Fin m)) (i : Fin (m - S.card)) :
    complementIndex2 m S i ∉ S :=
  Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Sᶜ (card_fin_complement m S) i)

theorem exists_complement_index (m : ℕ) (S : Finset (Fin m)) {j : Fin m} (hj : j ∉ S) :
    ∃ i : Fin (m - S.card), complementIndex2 m S i = j := by
  have hmem : j ∈ (↑(Sᶜ) : Set (Fin m)) := Finset.mem_coe.mpr (Finset.mem_compl.mpr hj)
  rw [← Finset.range_orderEmbOfFin Sᶜ (card_fin_complement m S)] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨i, hi⟩

def polynomialCoordinateIdeal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    Ideal (MvPolynomial (ULift.{u} (Fin m)) k) :=
  Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m)))

theorem polynomial_coordinate_ideal_def (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    polynomialCoordinateIdeal k m S =
      Ideal.span ((fun j : Fin m => MvPolynomial.X (ULift.up.{u} j)) '' (S : Set (Fin m))) :=
  rfl

theorem X_mem_polynomial_coordinate_ideal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) :
    MvPolynomial.X (ULift.up.{u} j) ∈ polynomialCoordinateIdeal k m S :=
  Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩

def includeRemainingVariables (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin (m - S.card))) k →ₐ[k] MvPolynomial (ULift.{u} (Fin m)) k :=
  MvPolynomial.aeval fun i : ULift.{u} (Fin (m - S.card)) =>
    MvPolynomial.X (ULift.up.{u} (complementIndex2 m S i.down))

@[simp] theorem include_remaining_variables_X (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    includeRemainingVariables k m S (MvPolynomial.X (ULift.up.{u} i)) =
      MvPolynomial.X (ULift.up.{u} (complementIndex2 m S i)) :=
  MvPolynomial.aeval_X _ _

theorem include_remaining_variables_C (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    includeRemainingVariables k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval
      (fun i : ULift.{u} (Fin (m - S.card)) => MvPolynomial.X (ULift.up.{u} (complementIndex2 m S i.down)))
      (MvPolynomial.C a) = MvPolynomial.C a
  simp

private def projectVariable (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (j : ULift.{u} (Fin m)) : MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  if h : j.down ∈ S then 0
  else MvPolynomial.X (ULift.up.{u} (Classical.choose (exists_complement_index m S h)))

def projectRemainingVariables (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) :
    MvPolynomial (ULift.{u} (Fin m)) k →ₐ[k] MvPolynomial (ULift.{u} (Fin (m - S.card))) k :=
  MvPolynomial.aeval (projectVariable k m S)

theorem project_X_of_mem (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) {j : Fin m}
    (hj : j ∈ S) : projectRemainingVariables k m S (MvPolynomial.X (ULift.up.{u} j)) = 0 := by
  have h1 : projectRemainingVariables k m S (MvPolynomial.X (ULift.up.{u} j)) = projectVariable k m S (ULift.up.{u} j) :=
    MvPolynomial.aeval_X _ _
  rw [h1]
  exact dif_pos hj

theorem project_X_complement_index (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (i : Fin (m - S.card)) :
    projectRemainingVariables k m S (MvPolynomial.X (ULift.up.{u} (complementIndex2 m S i))) =
      MvPolynomial.X (ULift.up.{u} i) := by
  have hnot : complementIndex2 m S i ∉ S := complement_index_not_mem m S i
  have h1 : projectRemainingVariables k m S (MvPolynomial.X (ULift.up.{u} (complementIndex2 m S i)))
      = projectVariable k m S (ULift.up.{u} (complementIndex2 m S i)) := MvPolynomial.aeval_X _ _
  have h2 : projectVariable k m S (ULift.up.{u} (complementIndex2 m S i))
      = MvPolynomial.X (ULift.up.{u} (Classical.choose (exists_complement_index m S hnot))) :=
    dif_neg hnot
  have h3 : Classical.choose (exists_complement_index m S hnot) = i :=
    (complementIndex2 m S).injective (Classical.choose_spec (exists_complement_index m S hnot))
  rw [h1, h2, h3]

theorem project_remaining_variables_C (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m)) (a : k) :
    projectRemainingVariables k m S (MvPolynomial.C a) = MvPolynomial.C a := by
  show MvPolynomial.aeval (projectVariable k m S) (MvPolynomial.C a) = MvPolynomial.C a
  simp

theorem project_eq_zero_of_mem_coord_ideal (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {q : MvPolynomial (ULift.{u} (Fin m)) k} (hq : q ∈ polynomialCoordinateIdeal k m S) :
    projectRemainingVariables k m S q = 0 := by
  have hCoordLeKer : polynomialCoordinateIdeal k m S ≤ RingHom.ker ((projectRemainingVariables k m S).toRingHom) := by
    rw [polynomial_coordinate_ideal_def, Ideal.span_le]
    rintro x ⟨j, hj, rfl⟩
    have hx : (projectRemainingVariables k m S).toRingHom (MvPolynomial.X (ULift.up.{u} j)) = 0 :=
      project_X_of_mem k m S (Finset.mem_coe.mp hj)
    exact RingHom.mem_ker.mpr hx
  have h : q ∈ RingHom.ker ((projectRemainingVariables k m S).toRingHom) := hCoordLeKer hq
  have h2 : (projectRemainingVariables k m S).toRingHom q = 0 := RingHom.mem_ker.mp h
  exact h2

open scoped TensorProduct in
theorem etale_quotient_map_of_etale {P A : Type u} [CommRing P] [CommRing A] {f : P →+* A}
    (hf : f.Etale) (I : Ideal P) :
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).Etale := by
  let sourcePolyAlgebra : Algebra P A := f.toAlgebra
  have hfA : Algebra.Etale P A := hf
  let instQuot : Algebra (P ⧸ I) (A ⧸ Ideal.map f I) :=
    (Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map).toAlgebra
  have hqm : ∀ x : P, algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (Ideal.Quotient.mk I x)
      = Ideal.Quotient.mk (Ideal.map f I) (f x) := by
    intro x
    show Ideal.quotientMap (Ideal.map f I) f Ideal.le_comap_map (Ideal.Quotient.mk I x) = _
    rw [Ideal.quotientMap_mk]
  have hst : IsScalarTower P (P ⧸ I) (A ⧸ Ideal.map f I) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    show Ideal.Quotient.mk (Ideal.map f I) (f x)
      = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) (algebraMap P (P ⧸ I) x)
    rw [Ideal.Quotient.algebraMap_eq, hqm x]
  have hcomm : ∀ x : P, (1 : P ⧸ I) ⊗ₜ[P] (f x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := by
    intro x
    have h1 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h2 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = algebraMap P ((P ⧸ I) ⊗[P] A) x :=
      AlgHom.commutes (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A)) x
    have h3 : (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)) (f x)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x) := rfl
    have h4 : (Algebra.TensorProduct.includeLeft : (P ⧸ I) →ₐ[P] ((P ⧸ I) ⊗[P] A))
        (Ideal.Quotient.mk I x) = (Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A) := rfl
    rw [← h3, ← h4, h1, h2]
  have hb : ∀ (x : P) (a : A),
      (1 : P ⧸ I) ⊗ₜ[P] (f x * a) = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
    intro x a
    have e1 : ((1 : P ⧸ I) ⊗ₜ[P] (f x)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (1 : P ⧸ I) ⊗ₜ[P] (f x * a) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    have e2 : ((Ideal.Quotient.mk I x) ⊗ₜ[P] (1 : A)) * ((1 : P ⧸ I) ⊗ₜ[P] a)
        = (Ideal.Quotient.mk I x) ⊗ₜ[P] a := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [← e1, ← e2, hcomm]
  obtain ⟨φ, hφ⟩ : ∃ φ : ((P ⧸ I) ⊗[P] A) →ₐ[P ⧸ I] (A ⧸ Ideal.map f I),
      ∀ (q : P ⧸ I) (a : A), φ (q ⊗ₜ[P] a)
        = algebraMap (P ⧸ I) (A ⧸ Ideal.map f I) q * Ideal.Quotient.mk (Ideal.map f I) a :=
    ⟨Algebra.TensorProduct.lift (Algebra.ofId (P ⧸ I) (A ⧸ Ideal.map f I))
        (Ideal.Quotient.mkₐ P (Ideal.map f I)) (fun _ _ => Commute.all _ _),
      fun q a => by
        simp [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, Ideal.Quotient.mkₐ_eq_mk]⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (A ⧸ Ideal.map f I) →+* ((P ⧸ I) ⊗[P] A),
      ∀ a : A, ψ (Ideal.Quotient.mk (Ideal.map f I) a) = (1 : P ⧸ I) ⊗ₜ[P] a := by
    have hResidualZero : ∀ a ∈ Ideal.map f I,
        (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom a = 0 := by
      have hle : Ideal.map f I ≤ RingHom.ker
          (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        rw [Ideal.mem_comap, RingHom.mem_ker]
        show (1 : P ⧸ I) ⊗ₜ[P] (f x) = 0
        rw [hcomm, Ideal.Quotient.eq_zero_iff_mem.mpr hx, TensorProduct.zero_tmul]
      intro a ha
      exact RingHom.mem_ker.mp (hle ha)
    exact ⟨Ideal.Quotient.lift (Ideal.map f I)
      (Algebra.TensorProduct.includeRight : A →ₐ[P] ((P ⧸ I) ⊗[P] A)).toRingHom hResidualZero,
      fun _ => rfl⟩
  have hleft : ∀ t : ((P ⧸ I) ⊗[P] A), ψ (φ t) = t := by
    intro t
    refine TensorProduct.induction_on (motive := fun t => ψ (φ t) = t) t ?_ ?_ ?_
    · simp
    · intro q a
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [hφ, hqm, ← map_mul (Ideal.Quotient.mk (Ideal.map f I)), hψ]
      exact hb x a
    · intro u v hu hWitness
      rw [map_add, map_add, hu, hWitness]
  have hsurj : Function.Surjective φ := by
    intro b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨(1 : P ⧸ I) ⊗ₜ[P] a, by rw [hφ, map_one, one_mul]⟩
  have e : ((P ⧸ I) ⊗[P] A) ≃ₐ[P ⧸ I] (A ⧸ Ideal.map f I) :=
    AlgEquiv.ofBijective φ ⟨Function.LeftInverse.injective hleft, hsurj⟩
  have hbc : Algebra.Etale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := inferInstance
  have hfe : Algebra.FormallyEtale (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.formallyEtale
  have hfp : Algebra.FinitePresentation (P ⧸ I) ((P ⧸ I) ⊗[P] A) := hbc.finitePresentation
  show Algebra.Etale (P ⧸ I) (A ⧸ Ideal.map f I)
  exact ⟨Algebra.FormallyEtale.of_equiv e, hfp.equiv e⟩

private theorem project_include_remaining_variables (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (q : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    projectRemainingVariables k m S (includeRemainingVariables k m S q) = q := by
  have h : (projectRemainingVariables k m S).comp (includeRemainingVariables k m S) = AlgHom.id k _ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    obtain ⟨i⟩ := i
    rw [AlgHom.comp_apply, include_remaining_variables_X, project_X_complement_index, AlgHom.id_apply]
  exact DFunLike.congr_fun h q

private theorem quotient_include_project_eq (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    (p : MvPolynomial (ULift.{u} (Fin m)) k) :
    Ideal.Quotient.mk (polynomialCoordinateIdeal k m S) (includeRemainingVariables k m S (projectRemainingVariables k m S p))
      = Ideal.Quotient.mk (polynomialCoordinateIdeal k m S) p := by
  have h : (Ideal.Quotient.mkₐ k (polynomialCoordinateIdeal k m S)).comp
        ((includeRemainingVariables k m S).comp (projectRemainingVariables k m S))
      = Ideal.Quotient.mkₐ k (polynomialCoordinateIdeal k m S) := by
    refine MvPolynomial.algHom_ext fun j => ?_
    obtain ⟨j⟩ := j
    by_cases hj : j ∈ S
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, project_X_of_mem k m S hj, map_zero, map_zero]
      symm
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact X_mem_polynomial_coordinate_ideal k m S hj
    · obtain ⟨i, rfl⟩ := exists_complement_index m S hj
      rw [AlgHom.comp_apply, AlgHom.comp_apply, project_X_complement_index, include_remaining_variables_X]
  exact DFunLike.congr_fun h p

private theorem quotient_include_bijective (k : Type u) [Field k] (m : ℕ)
    (S : Finset (Fin m)) :
    Function.Bijective
      ((Ideal.Quotient.mk (polynomialCoordinateIdeal k m S)).comp (includeRemainingVariables k m S).toRingHom) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q hq
    have hq' : includeRemainingVariables k m S q ∈ polynomialCoordinateIdeal k m S :=
      (Ideal.Quotient.eq_zero_iff_mem).1 hq
    have h0 := project_eq_zero_of_mem_coord_ideal k m S hq'
    rwa [project_include_remaining_variables] at h0
  · intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨projectRemainingVariables k m S p, ?_⟩
    show Ideal.Quotient.mk (polynomialCoordinateIdeal k m S) (includeRemainingVariables k m S (projectRemainingVariables k m S p))
        = Ideal.Quotient.mk (polynomialCoordinateIdeal k m S) p
    exact quotient_include_project_eq k m S p

theorem etale_remaining_variables_quotient (k : Type u) [Field k] (m : ℕ) (S : Finset (Fin m))
    {A : Type u} [CommRing A] (f : MvPolynomial (ULift.{u} (Fin m)) k →+* A)
    (hf : f.Etale) (J : Ideal A) (hIndexJ : J = Ideal.map f (polynomialCoordinateIdeal k m S)) :
    (((Ideal.Quotient.mk J).comp f).comp (includeRemainingVariables k m S).toRingHom).Etale := by
  subst hIndexJ
  have hcomp : ((Ideal.Quotient.mk (Ideal.map f (polynomialCoordinateIdeal k m S))).comp f).comp
        (includeRemainingVariables k m S).toRingHom
      = (Ideal.quotientMap (Ideal.map f (polynomialCoordinateIdeal k m S)) f Ideal.le_comap_map).comp
        ((Ideal.Quotient.mk (polynomialCoordinateIdeal k m S)).comp (includeRemainingVariables k m S).toRingHom) :=
    RingHom.ext fun q => by
      simp only [RingHom.comp_apply, Ideal.quotientMap_mk]
  rw [hcomp]
  apply RingHom.Etale.stableUnderComposition
  · apply RingHom.Etale.of_bijective
    exact quotient_include_bijective k m S
  · exact etale_quotient_map_of_etale hf (polynomialCoordinateIdeal k m S)

private theorem derivations_commute_of_agree_on_X {k : Type u} [Field k] {n : ℕ}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : MvPolynomial (ULift.{u} (Fin n)) k →+* A)
    (hfe : @Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A _ _ f.toAlgebra)
    (ρ : A →+* B) (D : Derivation k A A) (D' : Derivation k B B)
    (hC : ∀ a : k, f (MvPolynomial.C a) = algebraMap k A a)
    (hRhoAlgebraMap : ∀ a : k, ρ (algebraMap k A a) = algebraMap k B a)
    (hX : ∀ j : ULift.{u} (Fin n),
      ρ (D (f (MvPolynomial.X j))) = D' (ρ (f (MvPolynomial.X j))))
    (x : A) : ρ (D x) = D' (ρ x) := by
  let sourcePolyAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) A := f.toAlgebra
  let mapAlgebra : Algebra A B := ρ.toAlgebra
  let algPolyB : Algebra (MvPolynomial (ULift.{u} (Fin n)) k) B := (ρ.comp f).toAlgebra
  have hst : IsScalarTower (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hFormallyEtale : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin n)) k) A := hfe
  have hfu : Algebra.FormallyUnramified (MvPolynomial (ULift.{u} (Fin n)) k) A := inferInstance
  have hsub : Subsingleton (KaehlerDifferential (MvPolynomial (ULift.{u} (Fin n)) k) A) :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential ..
  have key : ∀ a y : A, ρ (D (a * y)) - D' (ρ (a * y))
      = ρ a * (ρ (D y) - D' (ρ y)) + ρ y * (ρ (D a) - D' (ρ a)) := by
    intro a y
    simp only [Derivation.leibniz, map_mul, map_add, smul_eq_mul]
    ring
  have hP : ∀ q : MvPolynomial (ULift.{u} (Fin n)) k, ρ (D (f q)) = D' (ρ (f q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp [hC a, hRhoAlgebraMap a]
    | add q₁ q₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | mul_X q j hq =>
        have hk := key (f q) (f (MvPolynomial.X j))
        rw [hq, hX j, sub_self, sub_self, mul_zero, mul_zero, add_zero, ← map_mul f] at hk
        exact sub_eq_zero.mp hk
  let G : Derivation (MvPolynomial (ULift.{u} (Fin n)) k) A B :=
    { toFun := fun y => ρ (D y) - D' (ρ y)
      map_add' := by
        intro a b
        show ρ (D (a + b)) - D' (ρ (a + b))
            = (ρ (D a) - D' (ρ a)) + (ρ (D b) - D' (ρ b))
        simp only [map_add]
        ring
      map_smul' := by
        intro r y
        show ρ (D (r • y)) - D' (ρ (r • y)) = r • (ρ (D y) - D' (ρ y))
        have hsA : r • y = f r * y := rfl
        have hsB : ∀ b : B, r • b = ρ (f r) * b := fun _ => rfl
        rw [hsA, hsB, key, hP r]
        ring
      map_one_eq_zero' := by
        show ρ (D 1) - D' (ρ 1) = 0
        simp
      leibniz' := by
        intro a b
        show ρ (D (a * b)) - D' (ρ (a * b))
            = a • (ρ (D b) - D' (ρ b)) + b • (ρ (D a) - D' (ρ a))
        have hsA : ∀ (a : A) (b : B), a • b = ρ a * b := fun _ _ => rfl
        rw [hsA, hsA]
        exact key a b }
  have hfin : ρ (D x) - D' (ρ x) = 0 := by
    have hDifferentialZero : (KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x = 0 :=
      Subsingleton.elim _ _
    have h2 : G.liftKaehlerDifferential
        ((KaehlerDifferential.D (MvPolynomial (ULift.{u} (Fin n)) k) A) x) = G x :=
      Derivation.liftKaehlerDifferential_comp_D G x
    rw [hDifferentialZero, map_zero] at h2
    exact h2.symm
  exact sub_eq_zero.mp hfin

theorem EtaleCoordinateChart.restrict_coord {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U V : X.Opens} {m : ℕ} (c : EtaleCoordinateChart p U m)
    (hVU : V ≤ U) (j : Fin m) :
    (c.restrict2 hVU).coord2 j = (X.presheaf.map (homOfLE hVU).op).hom (c.coord2 j) := by
  have key : ∀ {A B C D : (Opens ↥X)ᵒᵖ} {R : CommRingCat.{u}} (f : R ⟶ X.presheaf.obj A)
      (α : A ⟶ B) (β : B ⟶ D) (γ : A ⟶ C) (δ : C ⟶ D) (z : R),
      (X.presheaf.map β).hom ((f ≫ X.presheaf.map α).hom z)
        = (X.presheaf.map δ).hom ((X.presheaf.map γ).hom (f.hom z)) := by
    intro A B C D R f α β γ δ z
    have h : X.presheaf.map α ≫ X.presheaf.map β = X.presheaf.map γ ≫ X.presheaf.map δ :=
      (X.presheaf.map_comp α β).symm.trans
        ((congrArg X.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _))).trans
          (X.presheaf.map_comp γ δ))
    exact congrArg (fun g : X.presheaf.obj A ⟶ X.presheaf.obj D => g.hom (f.hom z)) h
  simp [EtaleCoordinateChart.restrict2, EtaleCoordinateChart.coord2]
  all_goals
    first
      | rfl
      | exact key _ _ _ _ _ _

variable {X : Scheme.{u}} {k : Type u} [Field k] {p : X ⟶ Spec (CommRingCat.of k)}
  {U : X.Opens} {m : ℕ}

theorem EtaleCoordinateChart.map_polynomial_coordinate_ideal (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal2 Z U = c.coordinateIdeal S) :
    Ideal.map c.polynomialMap (polynomialCoordinateIdeal k m S) = Z.ideal ⟨U, hU⟩ := by
  have hCoordX : (fun j : Fin m => c.polynomialMap (MvPolynomial.X (ULift.up.{u} j))) = c.coord2 :=
    funext fun j => c.polynomial_map_X j
  rw [c.ideal_eq_span_coords hU Z S h, polynomial_coordinate_ideal_def, Ideal.map_span]
  congr 1
  rw [Set.image_image]
  exact congrArg (fun g => g '' (S : Set (Fin m))) hCoordX

def EtaleCoordinateChart.subschemeCoordinates (c : EtaleCoordinateChart p U m) (Z : X.IdealSheafData)
    (S : Finset (Fin m)) (i : ULift.{u} (Fin (m - S.card))) :
    Γ((Z.subschemeι ⁻¹ᵁ U).toScheme, ⊤) :=
  (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
    ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 (complementIndex2 m S i.down)))

private theorem comp_app_top_apply {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : Γ(C, ⊤)) :
    ((f ≫ g).appTop).hom x = (f.appTop).hom ((g.appTop).hom x) := rfl

private theorem ring_iso_inv_hom_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : A) :
    e.inv.hom (e.hom.hom x) = x := by
  simp

private theorem ring_iso_hom_inv_apply {A B : CommRingCat.{u}} (e : A ≅ B) (x : B) :
    e.hom.hom (e.inv.hom x) = x := by
  simp

private theorem ring_iso_inv_bijective {A B : CommRingCat.{u}} (e : A ≅ B) :
    Function.Bijective e.inv.hom := by
  constructor
  · intro x y hxy
    have h := congrArg e.hom.hom hxy
    rwa [ring_iso_hom_inv_apply, ring_iso_hom_inv_apply] at h
  · intro x
    exact ⟨e.hom.hom x, ring_iso_inv_hom_apply e x⟩

private theorem iso_app_top_hom_inv_apply {A B : Scheme.{u}} (e : A ≅ B) (x : Γ(A, ⊤)) :
    (e.hom.appTop).hom ((e.inv.appTop).hom x) = x := by
  have h1 : ((e.hom ≫ e.inv).appTop).hom x
      = ((CategoryTheory.CategoryStruct.id A : A ⟶ A).appTop).hom x := by rw [e.hom_inv_id]
  rw [comp_app_top_apply] at h1
  rw [h1]
  simp

private theorem affine_polynomial_sections_def (K : Type u) [Field K] (n : ℕ)
    (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    affineSpacePolynomialMap K n x =
      ((AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom.appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) :=
  rfl

private theorem affine_polynomial_sections_X (K : Type u) [Field K] (n : ℕ) (i : ULift.{u} (Fin n)) :
    affineSpacePolynomialMap K n (MvPolynomial.X i) =
      AffineSpace.coord (Spec (CommRingCat.of K)) i := by
  have h := AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of K) i
  rw [affine_polynomial_sections_def, ← h]
  exact iso_app_top_hom_inv_apply
    (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)) _

private theorem affine_polynomial_sections_C (K : Type u) [Field K] (n : ℕ) (a : K) :
    affineSpacePolynomialMap K n (MvPolynomial.C a) =
      ((affineSpaceProjection2 K n).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
  have hSpecIsoInv : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).inv ≫
      affineSpaceProjection2 K n =
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) :=
    AffineSpace.SpecIso_inv_over ..
  have hSpecIsoHom : (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom ≫
      Spec.map (CommRingCat.ofHom
        (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
      = affineSpaceProjection2 K n := by
    rw [← hSpecIsoInv, Iso.hom_inv_id_assoc]
  have h1 : ((Scheme.ΓSpecIso
        (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom (MvPolynomial.C a)
      = ((Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))).appTop).hom
        ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom a) := by
    have hGammaNat := Scheme.ΓSpecIso_inv_naturality
      (CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K))
    show ((CommRingCat.ofHom (MvPolynomial.C : K →+* MvPolynomial (ULift.{u} (Fin n)) K)) ≫
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv).hom a = _
    conv_lhs => rw [hGammaNat]
    rfl
  rw [affine_polynomial_sections_def, h1, ← comp_app_top_apply, hSpecIsoHom]

private theorem etale_spec_map_of_etale {R T : CommRingCat.{u}} (φ : R ⟶ T) (hφ : φ.hom.Etale) :
    Etale (Spec.map φ) := by
  rw [AlgebraicGeometry.HasRingHomProperty.Spec_iff (P := @Etale)]
  exact hφ

private theorem etale_hom_of_vector_of_ring_map {sourceScheme : Scheme.{u}} [IsAffine sourceScheme]
    {K : Type u} [Field K]
    {n : ℕ} (q : sourceScheme ⟶ Spec (CommRingCat.of K)) (v : ULift.{u} (Fin n) → Γ(sourceScheme, ⊤))
    (hWitness : (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (AffineSpace.homOfVector q v ≫
        (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom).Etale) :
    Etale (AffineSpace.homOfVector q v) := by
  set f := AffineSpace.homOfVector q v
  set e := AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)
  set φ := (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
      (f ≫ e.hom).appTop with hφ
  have hEtale : φ.hom.Etale := hWitness
  have nat : (f ≫ e.hom) ≫
      (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ
      = sourceScheme.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop := Scheme.toSpecΓ_naturality _
  have key : f = sourceScheme.toSpecΓ ≫ Spec.map φ ≫ e.inv := by
    rw [hφ, Spec.map_comp]
    calc f = ((f ≫ e.hom) ≫
        (Spec (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).toSpecΓ) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by simp
      _ = (sourceScheme.toSpecΓ ≫ Spec.map (f ≫ e.hom).appTop) ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫ e.inv := by rw [nat]
      _ = sourceScheme.toSpecΓ ≫ (Spec.map (f ≫ e.hom).appTop ≫
          Spec.map (Scheme.ΓSpecIso
            (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv) ≫ e.inv := by
            simp [Category.assoc]
  have : Etale (Spec.map φ) := etale_spec_map_of_etale φ hEtale
  rw [key]
  infer_instance

private theorem affine_ring_map_eq_app_top {sourceScheme : Scheme.{u}} {K : Type u} [Field K] {n : ℕ}
    (F : sourceScheme ⟶ affineCoordinateSpace K n) (x : MvPolynomial (ULift.{u} (Fin n)) K) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv ≫
        (F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom) x
      = (F.appTop).hom (affineSpacePolynomialMap K n x) := by
  rw [affine_polynomial_sections_def]
  show ((F ≫ (AffineSpace.SpecIso (ULift.{u} (Fin n)) (CommRingCat.of K)).hom).appTop).hom
      ((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin n)) K))).inv.hom x) = _
  rw [comp_app_top_apply]

private theorem subscheme_app_le_eq_quotient (idealSheaf3 : X.IdealSheafData) (affineOpen3 : X.Opens)
    (hUo : IsAffineOpen affineOpen3) (z : Γ(X, affineOpen3)) :
    (idealSheaf3.subschemeι.appLE affineOpen3 (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3) le_rfl).hom z
      = (idealSheaf3.subschemeObjIso ⟨affineOpen3, hUo⟩).inv.hom
          (Ideal.Quotient.mk (idealSheaf3.ideal ⟨affineOpen3, hUo⟩) z) := by
  have hh : idealSheaf3.subschemeι.app affineOpen3
      = CommRingCat.ofHom (Ideal.Quotient.mk (idealSheaf3.ideal ⟨affineOpen3, hUo⟩)) ≫
        (idealSheaf3.subschemeObjIso ⟨affineOpen3, hUo⟩).inv :=
    Scheme.IdealSheafData.subschemeι_app idealSheaf3 ⟨affineOpen3, hUo⟩
  have h2 : idealSheaf3.subschemeι.appLE affineOpen3 (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3) le_rfl = idealSheaf3.subschemeι.app affineOpen3 := by
    simp [Scheme.Hom.appLE]
  rw [h2]
  conv_lhs => rw [hh]
  rfl

private theorem chart_ring_map_apply2 (c : EtaleCoordinateChart p U m)
    (x : MvPolynomial (ULift.{u} (Fin m)) k) :
    c.polynomialMap x = U.topIso.hom.hom (c.map.appTop.hom (affineSpacePolynomialMap k m x)) :=
  rfl

private theorem subscheme_pullback_app_top {sourceScheme targetScheme2 : Scheme.{u}} (q : sourceScheme ⟶ targetScheme2)
    (idealSheaf3 : sourceScheme.IdealSheafData) (affineOpen3 : sourceScheme.Opens) (x : Γ(targetScheme2, ⊤)) :
    (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3).topIso.inv.hom
        ((idealSheaf3.subschemeι.appLE affineOpen3 (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3) le_rfl).hom
          (affineOpen3.topIso.hom.hom (((affineOpen3.ι ≫ q).appTop).hom x)))
      = (((idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3).ι ≫ (idealSheaf3.subschemeι ≫ q)).appTop).hom x := by
  have hPreimageTop : q ⁻¹ᵁ (⊤ : targetScheme2.Opens) = ⊤ := by simp
  have hSubPreimageTop : (idealSheaf3.subschemeι ≫ q) ⁻¹ᵁ (⊤ : targetScheme2.Opens) = ⊤ := by simp
  have e1 : affineOpen3 ≤ q ⁻¹ᵁ (⊤ : targetScheme2.Opens) := le_top.trans hPreimageTop.ge
  have e2 : (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3) ≤ (idealSheaf3.subschemeι ≫ q) ⁻¹ᵁ (⊤ : targetScheme2.Opens) :=
    le_top.trans hSubPreimageTop.ge
  have hq : (affineOpen3.ι ≫ q).appTop = q.appLE ⊤ affineOpen3 e1 ≫ affineOpen3.topIso.inv :=
    (app_le_comp_top_iso_inv q affineOpen3 e1).symm
  have hAppLEComp : (idealSheaf3.subschemeι ≫ q).appLE ⊤ (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3) e2 ≫
        (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3).topIso.inv
      = ((idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3).ι ≫ (idealSheaf3.subschemeι ≫ q)).appTop :=
    app_le_comp_top_iso_inv (idealSheaf3.subschemeι ≫ q) (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3) e2
  have key : (affineOpen3.ι ≫ q).appTop ≫ affineOpen3.topIso.hom ≫
        idealSheaf3.subschemeι.appLE affineOpen3 (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3) le_rfl ≫
          (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3).topIso.inv
      = ((idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3).ι ≫ (idealSheaf3.subschemeι ≫ q)).appTop := by
    rw [hq, ← hAppLEComp, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
      Scheme.Hom.appLE_comp_appLE]
  show ((affineOpen3.ι ≫ q).appTop ≫ affineOpen3.topIso.hom ≫
      idealSheaf3.subschemeι.appLE affineOpen3 (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3) le_rfl ≫
        (idealSheaf3.subschemeι ⁻¹ᵁ affineOpen3).topIso.inv).hom x = _
  rw [key]

private theorem subscheme_coord_ring_map_eq (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m)) :
    (((Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (ULift.{u} (Fin (m - S.card))) k))).inv ≫
        (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
            (c.subschemeCoordinates Z S) ≫
          (AffineSpace.SpecIso (ULift.{u} (Fin (m - S.card)))
            (CommRingCat.of k)).hom).appTop).hom)
      = ((((Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom).comp
            ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom)).comp
          (((Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)).comp c.polynomialMap).comp
            (includeRemainingVariables k m S).toRingHom)) := by
  refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
  · have hHomOfVector : AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.subschemeCoordinates Z S) ≫ affineSpaceProjection2 k (m - S.card)
        = (Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p) := AffineSpace.homOfVector_over ..
    rw [affine_ring_map_eq_app_top, affine_polynomial_sections_C, ← comp_app_top_apply, hHomOfVector]
    show _ = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
      ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
        (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
          (c.polynomialMap (includeRemainingVariables k m S (MvPolynomial.C a)))))
    rw [include_remaining_variables_C, chart_ring_map_apply2, affine_polynomial_sections_C, ← comp_app_top_apply,
      c.map_comp2, ← subscheme_app_le_eq_quotient Z U hU, subscheme_pullback_app_top]
  · obtain ⟨i⟩ := i
    rw [affine_ring_map_eq_app_top, affine_polynomial_sections_X, AffineSpace.homOfVector_appTop_coord]
    show (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 (complementIndex2 m S i)))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeObjIso ⟨U, hU⟩).inv.hom
          (Ideal.Quotient.mk (Z.ideal ⟨U, hU⟩)
            (c.polynomialMap (includeRemainingVariables k m S (MvPolynomial.X (ULift.up.{u} i))))))
    rw [include_remaining_variables_X, EtaleCoordinateChart.polynomial_map_X, ← subscheme_app_le_eq_quotient Z U hU]

theorem EtaleCoordinateChart.etale_subscheme_coordinates (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal2 Z U = c.coordinateIdeal S) :
    Etale (AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
      (c.subschemeCoordinates Z S)) := by
  have hPreimageAffine2 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := affine_open_preimage_subscheme Z hU
  refine etale_hom_of_vector_of_ring_map _ _ ?_
  rw [subscheme_coord_ring_map_eq c hU Z S]
  apply RingHom.Etale.stableUnderComposition
  · exact etale_remaining_variables_quotient k m S c.polynomialMap (c.polynomial_map_etale hU) (Z.ideal ⟨U, hU⟩)
      (c.map_polynomial_coordinate_ideal hU Z S h).symm
  · apply RingHom.Etale.of_bijective
    exact (ring_iso_inv_bijective (Z.subschemeι ⁻¹ᵁ U).topIso).comp
      (ring_iso_inv_bijective (Z.subschemeObjIso ⟨U, hU⟩))

def EtaleCoordinateChart.coordinateSubschemeChart (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal2 Z U = c.coordinateIdeal S) :
    EtaleCoordinateChart (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (m - S.card) :=
  EtaleCoordinateChart.ofVector (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U) (c.subschemeCoordinates Z S)
    (c.etale_subscheme_coordinates hU Z S h)

theorem EtaleCoordinateChart.coordinate_subscheme_chart_coord (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal2 Z U = c.coordinateIdeal S)
    (i : Fin (m - S.card)) :
    (c.coordinateSubschemeChart hU Z S h).coord2 i =
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 (complementIndex2 m S i)) := by
  have hMapEq16 : (c.coordinateSubschemeChart hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.subschemeCoordinates Z S) :=
    EtaleCoordinateChart.power_coordinate_map_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.subschemeCoordinates Z S) (c.etale_subscheme_coordinates hU Z S h)
  have hCoordEq31 : ((c.coordinateSubschemeChart hU Z S h).map.appTop).hom
      (AffineSpace.coord (Spec (CommRingCat.of k))
        (ULift.up i : ULift.{u} (Fin (m - S.card))))
      = (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
          ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
            (c.coord2 (complementIndex2 m S i))) := by
    rw [hMapEq16]
    apply AffineSpace.homOfVector_appTop_coord
  rw [EtaleCoordinateChart.coord_def (c.coordinateSubschemeChart hU Z S h) i, hCoordEq31]
  exact ring_iso_hom_inv_apply _ _

private theorem subscheme_chart_ring_map_apply (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal2 Z U = c.coordinateIdeal S)
    (x : MvPolynomial (ULift.{u} (Fin (m - S.card))) k) :
    (c.coordinateSubschemeChart hU Z S h).polynomialMap x
      = (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.polynomialMap (includeRemainingVariables k m S x)) := by
  have hMapEq16 : (c.coordinateSubschemeChart hU Z S h).map =
      AffineSpace.homOfVector ((Z.subschemeι ⁻¹ᵁ U).ι ≫ (Z.subschemeι ≫ p))
        (c.subschemeCoordinates Z S) :=
    EtaleCoordinateChart.power_coordinate_map_map (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U)
      (c.subschemeCoordinates Z S) (c.etale_subscheme_coordinates hU Z S h)
  have hψ := DFunLike.congr_fun (subscheme_coord_ring_map_eq c hU Z S) x
  simp only [RingHom.comp_apply] at hψ
  rw [chart_ring_map_apply2 (c.coordinateSubschemeChart hU Z S h) x, hMapEq16, ← affine_ring_map_eq_app_top, hψ,
    ring_iso_hom_inv_apply]
  exact (subscheme_app_le_eq_quotient Z U hU _).symm

private theorem presheaf_map_comp_eq {W : Scheme.{u}} {A B C : (Opens ↥W)ᵒᵖ}
    (α : A ⟶ B) (β : B ⟶ C) (γ : A ⟶ C) :
    W.presheaf.map α ≫ W.presheaf.map β = W.presheaf.map γ :=
  (W.presheaf.map_comp α β).symm.trans
    (congrArg W.presheaf.map (Quiver.Hom.unop_inj (Subsingleton.elim _ _)))

private theorem open_inclusion_app_le_top {W : Scheme.{u}} (V : W.Opens)
    (e : (⊤ : (V.toScheme).Opens) ≤ V.ι ⁻¹ᵁ V) :
    V.ι.appLE V ⊤ e = V.topIso.inv := by
  simp [Scheme.Hom.appLE]
  exact presheaf_map_comp_eq _ _ _

private theorem subscheme_chart_app_top_coord (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U)
    (Z : X.IdealSheafData) (S : Finset (Fin m)) (h : restrictIdeal2 Z U = c.coordinateIdeal S)
    (i : Fin (m - S.card)) :
    ((c.coordinateSubschemeChart hU Z S h).map.appTop).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)) =
      (Z.subschemeι ⁻¹ᵁ U).topIso.inv.hom
        ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 (complementIndex2 m S i))) := by
  simp [EtaleCoordinateChart.coordinateSubschemeChart, EtaleCoordinateChart.power_coordinate_map_map,
    EtaleCoordinateChart.subschemeCoordinates]

theorem EtaleCoordinateChart.restrict_remaining_coordinate_ideal (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal2 Z U = c.coordinateIdeal S) (i : Fin (m - S.card)) (E : X.IdealSheafData)
    (hE : restrictIdeal2 E U = c.coordinateIdeal {complementIndex2 m S i}) :
    restrictIdeal2 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) =
      (c.coordinateSubschemeChart hU Z S h).coordinateIdeal {i} := by
  have hPreimageAffine : IsAffineOpen (Z.subschemeι ⁻¹ᵁ U) := affine_open_preimage_subscheme Z hU
  have hPreimageAffine2 : IsAffine (Z.subschemeι ⁻¹ᵁ U).toScheme := hPreimageAffine
  have hAa : IsAffine (affineCoordinateSpace k (m - S.card)) := inferInstance
  have e1 : (⊤ : ((Z.subschemeι ⁻¹ᵁ U).toScheme).Opens) ≤
      (Z.subschemeι ⁻¹ᵁ U).ι ⁻¹ᵁ (Z.subschemeι ⁻¹ᵁ U) := by simp
  have hRestrictIdeal : (restrictIdeal2 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((Z.subschemeι ⁻¹ᵁ U).ι.appLE (Z.subschemeι ⁻¹ᵁ U) ⊤ e1).hom
        ((E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, hPreimageAffine⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_map (E.comap Z.subschemeι)
      (Z.subschemeι ⁻¹ᵁ U).ι ⟨Z.subschemeι ⁻¹ᵁ U, hPreimageAffine⟩ ⟨⊤, isAffineOpen_top _⟩ e1
  have hL2 : (E.comap Z.subschemeι).ideal ⟨Z.subschemeι ⁻¹ᵁ U, hPreimageAffine⟩ =
      Ideal.map (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (E.ideal ⟨U, hU⟩) :=
    Scheme.IdealSheafData.comap_ideal_eq_map E Z.subschemeι ⟨U, hU⟩
      ⟨Z.subschemeι ⁻¹ᵁ U, hPreimageAffine⟩ le_rfl
  have hEIdealSpan : E.ideal ⟨U, hU⟩ = Ideal.span {c.coord2 (complementIndex2 m S i)} := by
    rw [c.ideal_eq_span_coords hU E {complementIndex2 m S i} hE, Finset.coe_singleton,
      Set.image_singleton]
  have hR1 : ((c.coordinateSubschemeChart hU Z S h).coordinateIdeal {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.map ((c.coordinateSubschemeChart hU Z S h).map.appTop).hom
        ((coordinateSubspaceIdeal k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩) := by
    rw [EtaleCoordinateChart.coordinate_ideal_eq_comap]
    exact Scheme.IdealSheafData.comap_ideal_top_eq_map _ _
  have hCoordIdeal : (coordinateSubspaceIdeal k (m - S.card) {i}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up i)} := by
    rw [coordinate_subspace_ideal_eq, Scheme.IdealSheafData.of_ideal_top_ideal_top, Finset.coe_singleton,
      Set.image_singleton]
  refine Scheme.IdealSheafData.ext_of_isAffine ?_
  show (restrictIdeal2 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    ((c.coordinateSubschemeChart hU Z S h).coordinateIdeal {i}).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [hRestrictIdeal, hL2, hEIdealSpan, hR1, hCoordIdeal]
  simp only [Ideal.map_span, Set.image_singleton]
  rw [subscheme_chart_app_top_coord, open_inclusion_app_le_top]

theorem restrict_comap_subscheme_top {X : Scheme.{u}} (Z : X.IdealSheafData)
    (U : X.Opens) (E : X.IdealSheafData) (hE : restrictIdeal2 E U = ⊤) :
    restrictIdeal2 (E.comap Z.subschemeι) (Z.subschemeι ⁻¹ᵁ U) = ⊤ := by
  rw [restrict_ideal_eq_comap] at hE
  rw [restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← morphismRestrict_ι Z.subschemeι U, Scheme.IdealSheafData.comap_comp, hE,
    Scheme.IdealSheafData.comap_top]

theorem subscheme_app_le_surjective {X : Scheme.{u}} (Z : X.IdealSheafData) {U : X.Opens}
    (hU : IsAffineOpen U) :
    Function.Surjective (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom := by
  intro y
  obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective (I := Z.ideal ⟨U, hU⟩)
    ((Z.subschemeObjIso ⟨U, hU⟩).hom.hom y)
  refine ⟨z, ?_⟩
  rw [subscheme_app_le_eq_quotient Z U hU, hz]
  exact ring_iso_inv_hom_apply _ y

theorem EtaleCoordinateChart.exists_coordinate_derivation_basis [Algebra k Γ(X, U)]
    (halg : (algebraMap k Γ(X, U)) = baseRingHom2 k p U)
    (c : EtaleCoordinateChart p U m) (hU : IsAffineOpen U) :
    ∃ B : Module.Basis (Fin m) Γ(X, U) (Derivation k Γ(X, U) Γ(X, U)),
      ∀ i j : Fin m, B i (c.coord2 j) = if j = i then 1 else 0 := by
  classical
  let polyAlgebra : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := c.algebra
  have hst : IsScalarTower k (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) := by
    refine IsScalarTower.of_algebraMap_eq fun x => ?_
    rw [halg, MvPolynomial.algebraMap_eq]
    exact (EtaleCoordinateChart.polynomial_map_C c x).symm
  have hfe : Algebra.FormallyEtale (MvPolynomial (ULift.{u} (Fin m)) k) Γ(X, U) :=
    c.algebra_formally_etale hU
  refine ⟨(CoordinateDerivations2.derivationBasis3 k (ULift.{u} (Fin m)) Γ(X, U)).reindex
      (Equiv.ulift), fun i j => ?_⟩
  have hB : ((CoordinateDerivations2.derivationBasis3 k (ULift.{u} (Fin m)) Γ(X, U)).reindex
        (Equiv.ulift)) i
      = CoordinateDerivations2.partialDerivation2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up i) := by
    rw [Module.Basis.reindex_apply, CoordinateDerivations2.derivation_basis_apply2]
    rfl
  have hCoordEq31 : c.coord2 j
      = CoordinateDerivations2.coord2 k (ULift.{u} (Fin m)) Γ(X, U) (ULift.up j) :=
    (EtaleCoordinateChart.algebra_coord_eq_chart_coord c j).symm
  rw [hB, hCoordEq31, CoordinateDerivations2.partial_derivation_coord]
  by_cases hij : j = i
  · subst hij
    simp
  · rw [if_neg (fun hh : (ULift.up i : ULift.{u} (Fin m)) = ULift.up j =>
      hij (congrArg ULift.down hh).symm), if_neg hij]

theorem EtaleCoordinateChart.coordinate_derivation_commutes_comap (c : EtaleCoordinateChart p U m)
    (hU : IsAffineOpen U) (Z : X.IdealSheafData) (S : Finset (Fin m))
    (h : restrictIdeal2 Z U = c.coordinateIdeal S) [Algebra k Γ(X, U)]
    [Algebra k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)]
    (halg : (algebraMap k Γ(X, U)) = baseRingHom2 k p U)
    (hAlgebraMapEq5 : (algebraMap k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)) =
      baseRingHom2 k (Z.subschemeι ≫ p) (Z.subschemeι ⁻¹ᵁ U))
    (i : Fin (m - S.card))
    (D : Derivation k Γ(X, U) Γ(X, U))
    (D' : Derivation k Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U)
      Γ(Z.subscheme, Z.subschemeι ⁻¹ᵁ U))
    (hD : ∀ j : Fin m, D (c.coord2 j) = if j = complementIndex2 m S i then 1 else 0)
    (hD' : ∀ j : Fin (m - S.card),
      D' ((c.coordinateSubschemeChart hU Z S h).coord2 j) = if j = i then 1 else 0)
    (x : Γ(X, U)) :
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D x) =
      D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom x) := by
  classical
  have hCoordEq31 : ∀ j : Fin m,
      (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (D (c.coord2 j))
        = D' ((Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 j)) := by
    intro j
    by_cases hj : j ∈ S
    · have hCoordMem : c.coord2 j ∈ Z.ideal ⟨U, hU⟩ := by
        rw [c.ideal_eq_span_coords hU Z S h]
        exact Ideal.subset_span ⟨j, Finset.mem_coe.mpr hj, rfl⟩
      have hResidualZero : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom (c.coord2 j) = 0 := by
        rw [subscheme_app_le_eq_quotient Z U hU, Ideal.Quotient.eq_zero_iff_mem.mpr hCoordMem, map_zero]
      have hJNeComplement : j ≠ complementIndex2 m S i := fun hh => complement_index_not_mem m S i (hh ▸ hj)
      rw [hD j, if_neg hJNeComplement, hResidualZero]
      simp
    · obtain ⟨l, rfl⟩ := exists_complement_index m S hj
      have hAppLE : (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom
          (c.coord2 (complementIndex2 m S l)) = (c.coordinateSubschemeChart hU Z S h).coord2 l :=
        (EtaleCoordinateChart.coordinate_subscheme_chart_coord c hU Z S h l).symm
      rw [hD (complementIndex2 m S l), hAppLE, hD' l]
      by_cases hli : l = i
      · subst hli
        simp
      · rw [if_neg hli, if_neg (fun hh : complementIndex2 m S l = complementIndex2 m S i =>
          hli ((complementIndex2 m S).injective hh))]
        exact map_zero _
  refine derivations_commute_of_agree_on_X c.polynomialMap (c.algebra_formally_etale hU)
    (Z.subschemeι.appLE U (Z.subschemeι ⁻¹ᵁ U) le_rfl).hom D D' ?_ ?_ ?_ x
  · intro a
    rw [halg]
    exact c.polynomial_map_C a
  · intro a
    rw [halg, hAlgebraMapEq5, ← EtaleCoordinateChart.polynomial_map_C c a,
      ← EtaleCoordinateChart.polynomial_map_C (c.coordinateSubschemeChart hU Z S h) a,
      subscheme_chart_ring_map_apply c hU Z S h, include_remaining_variables_C]
  · rintro ⟨j⟩
    rw [EtaleCoordinateChart.polynomial_map_X]
    exact hCoordEq31 j

end SchemeGeometry
