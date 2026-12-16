/- Reading edition
Defines framed generic points of homogeneous ideals and statements about defect models,
integrality under derivations, polynomial realization of sections, frame transport under
field extensions, and algebraic height domination.
-/

import P.Varieties.L.LogChartLiftingStatements
import P.AdditionalResults.W.WronskianCertificatesAndFiberPowerCriteria

noncomputable section

open MvPolynomial SmoothHypersurfaces2

namespace ProjectiveVarieties2

structure GenericFramedPoint {N n : ℕ} {E R J : Type} [Field E] [Field R] [Algebra E R] (G : J → Poly2 N E) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R) : Prop where
  exists_generic_point4 : IsGenericPoint4 G x
  one : x l = 1
  top : IntermediateField.adjoin E (Set.range x) = ⊤
  frame : UniformBounds2.TranscendenceBasisWithDualDerivations (x ∘ S) D

def Irred2 : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : MultiForm s N K), IsNiceForm n d a b F →
  importedIsModel n d a b (defectIdeal d F)

def ExistsGenericFrame : Prop := ∀ (N n d a b : ℕ) (E J : Type) [Field E] [CharZero E] [Fintype J] (G : J → Poly2 N E),
  (∀ j, (G j).IsHomogeneous d) → importedIsModel n d a b (hom_isSaturated (gen G)) → ∃ (R : Type) (_ : Field R) (_ : Algebra E R) (l : Fin N)
    (S : Fin n → Fin N) (x : Fin N → R) (D : Fin n → Derivation E R R), GenericFramedPoint G l S x D

def ForAllFramedPoints (Q : ∀ (N n _d : ℕ) (E R J : Type) [Field E] [Field R] [Algebra E R] (_ : J → Poly2 N E) (_ : Fin N)
    (_ : Fin n → Fin N) (_ : Fin N → R) (_ : Fin n → Derivation E R R), Prop) : Prop :=
  ∀ (N n d : ℕ) (E R J : Type) [Field E] [CharZero E] [Field R] [Algebra E R] [Fintype J] (G : J → Poly2 N E) l S
    (x : Fin N → R) D, (∀ j, (G j).IsHomogeneous d) → GenericFramedPoint G l S x D → Q N n d E R J G l S x D

def ModelPointFirstCompanion : Prop := ForAllFramedPoints fun _ n d E R _ _ _ _ G _ _ _ _ => ∀ a b, importedIsModel n d a b (hom_isSaturated (gen G)) → UniformBounds2.FinitenessOverClosure E R

def PointHeightBoundsAndGeneralType : Prop := ForAllFramedPoints fun N n _ E R _ _ _ _ G l S x D => ∀ a b e γ, DeterminantChartData n a b e (gen G) γ →
  (∀ (k : ℕ) (f : Poly2 N E) (O : ValuationSubring R), f.IsHomogeneous (b * k) → Over E O →
    UniformBounds2.HasLogJacobianValuationBound D O (a * k) (aeval x f / aeval x (diagonalChartPolynomial γ l S) ^ k) 1) ∧ (0 < a → 0 < b → GT.GeneralType2 E R)

def ForAllFiniteTypeDomains (Q : ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (_ : Subalgebra k L), Prop) : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (B : Subalgebra k L) [IsFractionRing B L], B.FG → Q k L B

def IntegralClosureFinite : Prop := ForAllFiniteTypeDomains fun _ L _ _ _ B => Module.Finite B (integralClosure B L)

def DerivationPreservesIntegrality : Prop := ForAllFiniteTypeDomains fun k L _ _ _ B => ∀ D : Derivation k L L, (∀ x ∈ B, D x ∈ B) →
  ∀ x, IsIntegral B x → IsIntegral B (D x)

def DerivationTagIntegrality : Prop := ForAllFiniteTypeDomains fun k L _ _ _ B => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (D : σ → Derivation k L L) (m : ℕ)
  (g : L), (∀ i, ∀ x ∈ B, D i x ∈ B) → UniformBounds2.TaggedIndex D m (fun _ => 1) g → IsIntegral B g

def Integral : Prop := ∀ (N n d a b e q m : ℕ) (k A L J T I : Type) [Field k] [CharZero k] [CommRing A] [Field L]
  [Algebra k L] [Fintype J] [Fintype T] [DecidableEq T] [Fintype I] [DecidableEq I] (φ : A →+* L) (G : J → Poly2 N A)
  (γ : ChartPolynomialFamily N n a A) (l : Fin N) (S : Fin n → Fin N) (t : T → L) (y : Fin q → L) (x : I → Fin N → L)
  (D : T ⊕ I × Fin n → Derivation k L L) (g : L), (∀ j, (G j).IsHomogeneous d) → DeterminantChartData n a b e (gen G) γ →
  (∀ i, On2 (gen G) φ (x i) ∧ x i l = 1) → (∀ c, φ c ∈ Algebra.adjoin k (Set.range y)) →
  (∀ i, (∀ u, D (.inl u) (y i) ∈ Algebra.adjoin k (Set.range y)) ∧ ∀ u, D (.inr u) (y i) = 0) →
  IntermediateField.adjoin k (Set.range y ∪ Set.range fun u : I × Fin N => x u.1 u.2) = ⊤ →
  UniformBounds2.TranscendenceBasisWithDualDerivations (Sum.elim t fun u => x u.1 (S u.2)) D → UniformBounds2.TaggedIndex D m (fun _ => 1) g →
    ∀ (O : ValuationSubring L) (l' : I → Fin N), Over k O → (∀ i, y i ∈ O) →
      (∀ i, x i (l' i) ≠ 0 ∧ ∀ j, x i j / x i (l' i) ∈ O) →
        g ^ a * (∏ i, eval₂ φ (x i) (diagonalChartPolynomial γ l S) / x i (l' i) ^ b) ^ m ∈ O

def SectionsRealizePolynomials : Prop := ForAllFramedPoints fun N n _ E _ _ _ _ _ G l S x D => ∀ a b e γ, 0 < a → 0 < b →
  IsLocalCompleteIntersection (N - (n + 1)) G → DeterminantChartData n a b e (gen G) γ → ∃ k₀, ∀ k ≥ k₀, ∀ g, UniformBounds2.TaggedIndex D (a * k) (fun _ => 1) g →
    ∃ f : Poly2 N E, f.IsHomogeneous (b * k) ∧ aeval x f = g * aeval x (diagonalChartPolynomial γ l S) ^ k

def DerivativeTransferCriterion : Prop := ∀ (s N n d a b : ℕ) (k E R : Type) [Field k] [CharZero k] [Field E] [Field R] [Algebra k E]
  [Algebra E R] (F F' : MultiForm s N E) (l l' : Fin N) (S S' : Fin n → Fin N) (x x' : Fin N → R) D D' (δ : Derivation k E E),
  0 < a → 0 < b → IsNiceForm n d a b F → IsNiceForm n d a b F' → GenericFramedPoint (components3 d F) l S x D → GenericFramedPoint (components3 d F') l' S' x' D' →
    derivCoeffs2 δ F = 0 → ∃ Y, derivCoeffs2 δ F' = matrixAction2 Y F'

def IsTrdegPreservingExtension {E R Ω R' : Type} [Field E] [Field R] [Field Ω] [Field R'] [Algebra E R] [Algebra Ω R'] (φ : E →+* Ω)
    (j : R →+* R') : Prop := (∀ c, j (algebraMap E R c) = algebraMap Ω R' (φ c)) ∧
  IntermediateField.adjoin Ω (Set.range j) = ⊤ ∧ Algebra.trdeg Ω R' = Algebra.trdeg E R

def SimultaneousExtensionExists : Prop := ∀ (E R : Type) [Field E] [CharZero E] [Field R] [Algebra E R] (r : ℕ) (ψ : Fin r → R),
  UniformBounds2.FinitenessOverClosure E R → UniformBounds2.RatioGeneratingBasis E ψ → ∃ s₀, ∀ (L Ω I : Type) [Field L] [Algebra E L] [Field Ω] [Fintype I]
    (ι : I → R →ₐ[E] L) (i j : L →+* Ω) (g : Matrix (Fin r) (Fin r) Ω), s₀ ≤ Fintype.card I → UniformBounds2.IsIndependentCompositum ι → g.det ≠ 0 →
    (∀ z, ∃ c : Ω, (fun u => j (ι z (ψ u))) = c • g.mulVec fun u => i (ι z (ψ u))) →
      ∃ (R' : Type) (_ : Field R') (_ : Algebra Ω R') (i' j' : R →+* R'),
        IsTrdegPreservingExtension (i.comp (algebraMap E L)) i' ∧ IsTrdegPreservingExtension (j.comp (algebraMap E L)) j'

def FrameTransportUnderExtension : Prop := ForAllFramedPoints fun _ _ _ E R _ _ _ _ G l S x _ => ∀ (Ω R' : Type) [Field Ω] [Field R'] [Algebra Ω R']
  (φ : E →+* Ω) (j : R →+* R'), UniformBounds2.FinitenessOverClosure E R → IsTrdegPreservingExtension φ j → ∃ D', GenericFramedPoint (quarterMin φ G) l S (j ∘ x) D'

def IsAlgebraicDescentField (E R : Type) [Field E] [Field R] [Algebra AlgNumbers E] [Algebra E R] : Prop := ∀ (r : ℕ) (ψ : Fin r → R),
  UniformBounds2.RatioGeneratingBasis E ψ → ∃ s₀, UniformBounds2.ForAllIndependentEmbeddings AlgNumbers E R (Fin s₀ × Fin r) fun L _ _ _ _ ι =>
    ∀ w : E, IsAlgebraic (UniformBounds2.Φ AlgNumbers ψ ι) (algebraMap E L w)

def FramedPointsDescend : Prop := forallRigidNiceForms fun _ N n d _ _ _ E _ _ _ _ F => ∀ (R : Type) [Field R] [Algebra E R] (l : Fin N)
  (S : Fin n → Fin N) (x : Fin N → R) D, GenericFramedPoint (components3 d F) l S x D → UniformBounds2.FinitenessOverClosure E R → IsAlgebraicDescentField E R

def AlgebraicHeightDomination : Prop := ∀ (k K ι κ : Type) [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] (z : ι → K) (w : κ → K),
  (∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range z)) (w i)) → ∃ (P : MvPolynomial ι k) (l : ℕ), 0 < l ∧
    aeval z P ≠ 0 ∧ ∀ O : ValuationSubring K, Over k O → O.valuation (aeval z P) * UniformBounds2.ht w O ≤ UniformBounds2.ht z O ^ l

def AlgebraicTaggedBound : Prop := UniformBounds2.ForAllTranscendenceBases AlgNumbers fun E R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => IsAlgebraicDescentField E R → ∀ (q κ : ℕ) (w : Fin q → E),
  ∃ (r M : ℕ) (L : Type) (_ : Field L) (_ : Algebra E L) (_ : Algebra AlgNumbers L) (_ : IsScalarTower AlgNumbers E L)
    (ι : Fin r → R →ₐ[E] L) (s : L), 0 < M ∧ UniformBounds2.IsIndependentCompositum ι ∧ s ≠ 0 ∧ ∀ D, UniformBounds2.TranscendenceBasisWithDualDerivations (k := AlgNumbers) (UniformBounds2.Z t y ι) D →
      ∀ i, UniformBounds2.TaggedIndex D M (fun _ => 1) (s * (algebraMap E L (one2 w i) ^ κ) ^ M)

def HasBoundedImplicitDerivative : Prop := UniformBounds2.ForAllDerivationBases fun k L σ _ _ _ _ _ _ D => ∀ (M : ℕ) (s : L), 0 < M → ∃ (L' : Type) (_ : Field L')
  (_ : Algebra L L') (_ : Algebra k L') (_ : IsScalarTower k L L') (D' : σ → Derivation k L' L') (ω : L'),
    FiniteDimensional L L' ∧ ω ^ M = algebraMap L L' s ∧ (∀ i x, D' i (algebraMap L L' x) = algebraMap L L' (D i x)) ∧
      ∀ h : L, UniformBounds2.TaggedIndex D M (fun _ => 1) (s * h ^ M) → Regular2 D' (ω * algebraMap L L' h)

end ProjectiveVarieties2
