/- Reading edition
Defines normalized changes of Laurent generators and formulates criteria for their
uniqueness, lifting, finite parametrization, integral reduction and detection of integral
closure.
-/

import P.GeometricBounds.S.StandardFiltrationStructureStatements
import P.GeometricBounds.C.CurveAlgebraReductionHeight

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def SaturatedFiltration.subst_computed_inputs (C : SaturatedFiltration R g) {a : ℕ} (b : Fin a → R) : R⸨X⸩ := C.f a + ∑ h, b h • C.f h

def SaturatedFiltration.IsNormalizedBasisChange (C : SaturatedFiltration R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : SaturatedFiltration R g) : Prop :=
  (∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0) ∧ C'.IsStandard ∧ C'.order_nonpos_and_gap_encard_eq = S ∧
    ∃ Φ, C.EquivariantBasisChanges C' 1 Φ ∧ Φ (C.subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1

def SaturatedFiltration.IsGlobalSection (C : SaturatedFiltration R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : SaturatedFiltration R g) : Prop :=
  C.IsNormalizedBasisChange S b C' ∧ C'.MatchedGenerated ∧ IsUnit C'.base_scale_input

def SaturatedFiltration.residualTerm (C : SaturatedFiltration R g) (h : ℕ) : R := (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))

def SaturatedFiltration.IsCompleteSectionFamily (C : SaturatedFiltration R g) {ι : Type} (C' : ι → SaturatedFiltration R g) : Prop := (∀ a, ∃ b, C.IsGlobalSection (C' a).order_nonpos_and_gap_encard_eq b (C' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : SaturatedFiltration L g), (C.map ρ).IsGlobalSection S b D → ∃ a, D = (C' a).map ρ

def SaturatedFiltration.DetectsGeometricGoodReduction (C : SaturatedFiltration R g) {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ IsIntegrallyClosed (C.map ρ).ring

def NormalizedBasisChangeProperties : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g), 0 < g → IsUnit (small g : R) → C.IsStandard →
  (∀ S b C', C.IsNormalizedBasisChange S b C' → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
    (∀ C'', C.IsNormalizedBasisChange S b C'' → C'' = C') ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'),
      (C.map ρ).IsNormalizedBasisChange S (ρ ∘ b) (C'.map ρ)) ∧
  ∀ C' Φ, C'.IsStandard → C.EquivariantBasisChanges C' 1 Φ → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → ∃ b, C.IsNormalizedBasisChange C'.order_nonpos_and_gap_encard_eq b C' ∧
    Φ (C.subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1

def BasisChangePolynomialCriterion : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g) (S : Finset ℕ), 0 < g →
  IsUnit (small g : R) → C.IsStandard → ∃ (P : Fin (4 * g) → MvPolynomial (Fin (2 * g)) R) (m : MvPolynomial (Fin (2 * g)) R),
    ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (ρ : R →+* R') (b : Fin (2 * g) → R'),
      (∃ C', (C.map ρ).IsGlobalSection S b C') ↔ IsUnit (m.eval₂ ρ b) ∧ ∀ i, (P i).eval₂ ρ b = 0

def FirstOrderNormalizationLift : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g) (I : Ideal R) (b : Fin (2 * g) → R), 0 < g →
  IsUnit (small g : R) → C.IsStandard → C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → I ≤ Ideal.jacobson ⊥ → (∀ h, b h ∈ I) →
  (∀ h : Fin (2 * g), h.1 ∈ C.order_nonpos_and_gap_encard_eq → b h = 0) → ∃ C', C.IsNormalizedBasisChange C.order_nonpos_and_gap_encard_eq b C' ∧ (∀ j w, C'.c j w - C.c j w ∈ I) ∧
    ∀ h < 2 * g, (2 * g : ℕ) * (C'.residualTerm h - C.residualTerm h) - ∑ h', b h' * C.partner_orientation_spec C.top (single (2 * g + 1 : ℤ) 1 *
      C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) ∈ I ^ 2

def DirectionalRigidity : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C C' C'' : SaturatedFiltration R g) (S : Finset ℕ) (I : Ideal R)
  (b b' : Fin (2 * g) → R), 0 < g → IsUnit (small g : R) → C.IsStandard → I ^ 2 = ⊥ → (∀ h, b h - b' h ∈ I) →
    C.IsGlobalSection S b C' → C.IsGlobalSection S b' C'' → b = b'

def UniqueNormalization : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : SaturatedFiltration R g), 0 < g → IsUnit (small g : R) → C.IsStandard →
  C.IsAdmissibleZeta → IsUnit C.base_scale_input ∧ (∃ b C', C.IsGlobalSection C.order_nonpos_and_gap_encard_eq b C' ∧ C'.IsAdmissibleZeta) ∧
    ∀ C' Φ, C.MatchedGenerated → C'.IsStandard → C'.MatchedGenerated → C'.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq → C.EquivariantBasisChanges C' 1 Φ → C' = C ∧ Φ = AlgEquiv.refl

def FieldBasisChangeAndExtension : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : SaturatedFiltration K g) (μ : Kˣ), C.IsStandard →
  (∀ C' Φ Ψ, 0 < g → (small g : K) ≠ 0 → C.EquivariantBasisChanges C' μ Φ → C.EquivariantBasisChanges C' μ Ψ → Φ = Ψ) ∧
  (∀ Φ, IsLeadingScaledAuto μ Φ → ∃ C' : SaturatedFiltration K g, C'.IsStandard ∧ C'.IsAdmissibleZeta ∧ C.EquivariantBasisChanges C' μ Φ) ∧ ∀ ι : C.ring →ₐ[K] K⸨X⸩,
    (∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) →
      ∃ Φ, IsLeadingScaledAuto μ Φ ∧ ∀ f, ι f = Φ f.1

def PolynomialBounds2 : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (g : ℕ)
  (C : SaturatedFiltration O g), 0 < g → IsUnit (small g : O) → C.IsStandard → (C.map (residue O)).IsAdmissibleZeta → ∃ b C', C.IsGlobalSection C.order_nonpos_and_gap_encard_eq b C'

def DualNumberLifting : Prop := ∀ (R K σ τ : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  [Finite σ] (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R), (∀ b b' : σ → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
    IsUnit (MvPolynomial.aeval b m) → (∀ i, MvPolynomial.aeval b (P i) = 0 ∧ MvPolynomial.aeval b' (P i) = 0) → b = b') →
  ∃ (Z : Finset (σ → K)) (T : Finset K), (∀ b, b ∈ Z ↔ MvPolynomial.aeval b m ≠ 0 ∧ ∀ i, MvPolynomial.aeval b (P i) = 0) ∧
    ∀ R' : Subalgebra R K, (T : Set K) ⊆ R' → ∀ (L : Type) [Field L] (ρ : R' →+* L) (b : σ → L),
      m.eval₂ (ρ.comp (algebraMap R R')) b ≠ 0 → (∀ i, (P i).eval₂ (ρ.comp (algebraMap R R')) b = 0) →
        ∃ z : σ → R', (fun i => (z i : K)) ∈ Z ∧ b = ρ ∘ z

def FiniteNormalizedFamilyAfterExtension : Prop := ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  (g : ℕ) (C : SaturatedFiltration R g), 0 < g → IsUnit (small g : R) → C.IsStandard → ∃ T : Finset K, ∀ R' : Subalgebra R K,
    (T : Set K) ⊆ R' → ∃ (r : ℕ) (C' : Fin r → SaturatedFiltration R' g), (C.map (algebraMap R R')).IsCompleteSectionFamily C'

def DVRCompletionAndRamification : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
      (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ)) ∧
  ∀ M : ℕ, ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (ρ : O →+* O'),
    Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1)

def ImportedModel : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : SaturatedFiltration K g), 0 < g → C.IsStandard →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, IsMonicPole j y ∧ SupportedIn (algebraMap O K).range y) →
  (∀ h < 2 * g, ∃ a ≠ (0 : K), SupportedIn (algebraMap O K).range (a • C.f h)) →
    ∃ D : SaturatedFiltration O g, D.IsStandard ∧ (D.map (algebraMap O K)).ring = C.ring ∧ (D.map (residue O)).IsAdmissibleZeta

def SemistableReduction : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : SaturatedFiltration K g) (C' : ι → SaturatedFiltration K g) (D : SaturatedFiltration O g) (μ : Kˣ) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g →
  IsUnit (small g : O) → C.IsStandard → C.IsCompleteSectionFamily C' → D.IsStandard → C.EquivariantBasisChanges (D.map (algebraMap O K)) μ Φ →
    ∃ (a : ι) (D' : SaturatedFiltration O g) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.IsStandard ∧ (C' a).IsWeightedScaling μ (D'.map (algebraMap O K)) ∧
      D.EquivariantBasisChanges D' 1 Ψ ∧ (D'.map (residue O)).IsAdmissibleZeta

def MonomialLiftOfResiduePowers : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : ℕ) (D : SaturatedFiltration O g), 0 < g → IsUnit (small g : O) →
  D.IsStandard → (D.map (residue O)).errorSubspace → ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩), IsLeadingScaledAuto 1 Ψ ∧
    IsNormalizedGenerators g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), SupportedIn (maximalIdeal O) (y j - single (-(j : ℤ)) 1)

def MainBounds : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : SaturatedFiltration K g) (C' : ι → SaturatedFiltration K g) (μ : Kˣ), 0 < g → IsUnit (small g : O) → C.IsStandard →
  C.IsCompleteSectionFamily C' → (∃ a, ∀ p ∈ scalingBox g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ (algebraMap O K).range) →
  (∀ a, ∃ p ∈ scalingBox g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∉ algebraMap O K '' maximalIdeal O) →
    ∃ (a : ι) (D : SaturatedFiltration O g), D.IsStandard ∧ (C' a).IsWeightedScaling μ (D.map (algebraMap O K)) ∧ ¬ (D.map (residue O)).errorSubspace

def PowerConditionProperties : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : SaturatedFiltration K g), 0 < g → C.IsStandard →
  (C.errorSubspace → ¬ IsIntegrallyClosed C.ring) ∧ ((small g : K) ≠ 0 → C.MatchedGenerated → (∀ p ∈ scalingBox g, C.c p.1 p.2 = 0) → C.errorSubspace) ∧
  (∀ C' μ Φ, C.EquivariantBasisChanges C' μ Φ → C.errorSubspace → C'.errorSubspace) ∧ ∀ (L : Type) [Field L] (ρ : K →+* L), C.errorSubspace → (C.map ρ).errorSubspace

def SmoothPointCriterion : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g a b : ℕ) (C : SaturatedFiltration L g) (y z : C.ring)
  (F : MvPolynomial (Fin 2) L), C.IsStandard → 0 < a → 0 < b → a.Coprime b → IsMonicPole a y.1 → IsMonicPole b z.1 →
  IsMonicPairRelation a b y.1 z.1 F → (F.coeff 0 = 0 ↔ ∃ χ : C.ring →ₐ[L] L, χ y = 0 ∧ χ z = 0) ∧ ∀ χ : C.ring →ₐ[L] L,
    (MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0 ↔
      (∀ χ' : C.ring →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
        RingHom.ker χ ≤ Ideal.span {y - algebraMap L _ (χ y)} ⊔ RingHom.ker χ ^ 2)

def IntegralClosureAndPointCriteria : Prop := ∀ g : ℕ, (∀ (L : Type) [Field L] [IsAlgClosed L] (C : SaturatedFiltration L g), C.IsStandard →
    ((IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
      RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) ∧ (∀ χ : C.ring →ₐ[L] L, ¬ RingHom.ker χ ≤ RingHom.ker χ ^ 2) ∧
    ∀ (a : ℕ) (y : C.ring), y ≠ 0 → y.1.order = -a → {χ : C.ring →ₐ[L] L | χ y = 0}.encard ≤ a)) ∧
  ∀ (R : Type) [CommRing R] (C : SaturatedFiltration R g), C.IsStandard → Algebra.Smooth R C.ring →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), IsIntegrallyClosed (C.map ρ).ring

def FiniteDiscriminantExistence : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (g : ℕ) (C : SaturatedFiltration R g), 0 < g → IsUnit (small g : R) →
  C.IsStandard → ∃ (r : ℕ) (δ : Fin r → R), C.DetectsGeometricGoodReduction δ

def PointedCurveFiltrationModels : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  IsPointedCurve2 g A → ∃ (C : SaturatedFiltration F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.IsStandard ∧ C.IsAdmissibleZeta ∧ C.MatchedGenerated ∧ C.DetectsGeometricGoodReduction (fun _ : Unit => 1) ∧
    IsLeadingScaledAuto 1 Φ ∧ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring ∧ ∀ w : NumberField.FinitePlace F, HasSmoothIntegralModel g A w.1 →
      ∃ (O : Subring F) (D : SaturatedFiltration O g) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.IsStandard ∧
        D.DetectsGeometricGoodReduction (fun _ : Unit => 1) ∧ C.EquivariantBasisChanges (D.map O.subtype) μ Ψ

def SmoothDiskFromScaledCoefficients : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (C : SaturatedFiltration F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (D : SaturatedFiltration E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), C.IsStandard →
  IsLeadingScaledAuto 1 Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring → D.IsStandard → (C.map (algebraMap F E)).EquivariantBasisChanges D 1 Ψ → μ ≠ 0 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, IsSmoothFormDisk g v ι μ

end ArithmeticCore.MilnorWood2.Genus2
