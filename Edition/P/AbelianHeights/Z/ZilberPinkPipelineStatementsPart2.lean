/- Reading edition
Defines admissible level conditions, bounded presentations and cone data, and the chain of
step propositions linking theta relations to uniform cone bounds, together with an
explicit computable growth function.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import P.AbelianHeights.T.ThetaConeScaledDerivationConstructionPart2
public import P.AbelianHeights.N.NormalGradedThetaGeneratorsPart2
public import P.AbelianHeights.E.EffectiveThetaConeAndFrameBoundsPart2

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 ArithmeticCore.VarietyChartAndMorphismExistence Fintype
open scoped Nat

variable {g M : ℕ}

def HasBoundedAlgebraicRelation3 (s : ℕ) {ι D : Type} (H : Set D) (F : ι → D → ℂ) : Prop :=
  ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ Bounded2 s P ∧ ∀ d ∈ H, aeval (fun i => F i d) P = 0

def ThetaRelationBound (s M k : ℕ) (u : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop := ∀ f : Frame g M,
  HasBoundedAlgebraicRelation3 s {d : ℂ × Matrix (Fin g) (Fin g) ℂ | sourceSiegel d.2} fun (o : Option (Option (SymmetricIndex g))) d =>
    o.elim (d.1 ^ k * u d.2) fun i => d.1 * thetaConstant M d.2 (f i)

def allThetaRelationsBounded (g M s : ℕ) : Prop := (∀ a : ThetaCharacteristic g M, ThetaRelationBound s M 1 fun τ => thetaConstant M τ a) ∧
  (∀ f : Frame g M, ThetaRelationBound s M (thetaFrameExponent g) fun τ => thetaFrameDeterminant M τ f) ∧
  (∀ E : Fin g → ThetaCharacteristic g M, ThetaRelationBound s M (g + 2) fun τ => gradientThetaDet M τ E) ∧
  ∀ (f : Frame g M) (c : Fin (g + 2) → ThetaCharacteristic g M),
    HasBoundedAlgebraicRelation3 s {d : (ℂ × ℂ) × Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) | sourceSiegel d.2.1}
      (Sum.elim (fun i d => d.1.1 * thetaConstant M d.2.1 (f i)) fun j d => d.1.2 * thetaSeries M d.2.1 d.2.2 (c j))

def IsUniformLevelBound (M₀ G : ℕ → ℕ) : Prop :=
  ∀ g, 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → allThetaRelationsBounded g M (G (g + M))

def IsRegularPair (P : NormalThetaPresentation g M) (σ₀ : ThetaCharacteristic g 2 → ThetaCharacteristic g M)
    (n₂ : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ) : Prop :=
  IsParityLift σ₀ ∧ (∀ σ, n₂ σ ≠ 0 → IsParityLift σ) ∧ (selectedThetaProduct M σ₀).1 ≠ 0 ∧
    thetaProductLinearCombination M n₂ ≠ 0 ∧ ∀ x₁ x₂ : P.ring,
      (x₁ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (selectedThetaProduct M σ₀).1 →
      (x₂ : FunctionField3 g) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n₂) →
      IsSMulRegular (P.ring ⧸ Ideal.span {x₁}) (Ideal.Quotient.mk (Ideal.span {x₁}) x₂)

def IsAdmissibleLevel (g M : ℕ) : Prop := 2 ≤ g ∧ 0 < M ∧ 4 ∣ M ∧ thetaJacobianModuleFinite g M ∧ thetaJacobianTrdegBound g M ∧
  thetaJacobianHomogeneousDecomposition g M ∧ thetaJacobianIndependenceTransfer g M ∧ ThetaProductRadicalMembership g M ∧
    ∀ P : NormalThetaPresentation g M, ∃ σ₀ n₂, IsRegularPair P σ₀ n₂

def AdmissibleLevelBound (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M → IsAdmissibleLevel g M

def IsSizedOverIndependent {K ι : Type} [Field K] [CharZero K] [Fintype ι] (s : ℕ) (w : ι → K) : Prop :=
  ∃ (τ : Type) (_ : Fintype τ) (y : τ → K) (h : AlgebraicIndependent ℚ y), (IndependentParameterField.mk K τ y h).StructuralData s w

def indeterminateValues2 (T : ThetaConeRealization g M) : (T.cone.θ ⊕ T.cone.η) ⊕ ThetaCharacteristic g M → ThetaFiberFractionField g :=
  Sum.elim (fun l => baseFractionToFiberField g (T.ρ (X l))) (fiberTheta M)

def thetaGeneratorMap (g M : ℕ) :
    Option (ThetaCharacteristic g M ⊕ Frame g M ⊕ (Fin g → ThetaCharacteristic g M)) ⊕ ThetaCharacteristic g M → ThetaFiberFractionField g :=
  Sum.elim (fun o => baseToFiberField g (o.elim (algebraMap ℂ _ (thetaRootOfUnity M))
    (Sum.elim (thetaGenerator M) (Sum.elim (frameJacobianForm M) (scaledGradientDet M))))) (fiberTheta M)

structure BoundedPresentation2 (P : NormalThetaPresentation g M) (s : ℕ) : Prop where
  level : g + M ≤ s
  sized : IsSizedOverIndependent s (Sum.elim (fun l => baseFractionToFiberField g (P.generator4 l)) (thetaGeneratorMap g M))
  weight : ∀ y, P.wt y ≤ s
  integral : ∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧ UnivariateCoefficientBound s q ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y) : MvPolynomial P.PresentationVariable2 ℤ) ∈ P.relationIdeal2
  forms2 : ∃ n : ℕ, 0 < n ∧ n ≤ s ∧
    (∀ f, ∃ y, P.gen y = n * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f)) ∧
    ∀ E, ∃ y, P.gen y = n * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E)

structure BoundedConeDatum (T : ThetaConeRealization g M) (s : ℕ) : Prop where
  level : g + M + card (Frame g M) ≤ s
  sized : IsSizedOverIndependent s (indeterminateValues2 T)
  weight : ∀ y, T.cone.wt y ≤ s
  baseLe3 : T.c ≤ s ∧ T.r ≤ s ∧ T.Φ.natDegree ≤ s ∧ card T.cone.A ≤ s ∧ T.N₀ ∣ s.factorial
  forms2 : (∀ f, Bounded2 s (T.cone.W f)) ∧ (∀ E, Bounded2 s (T.D E)) ∧ (∀ k, Bounded2 s (T.ch k)) ∧ Bounded2 s T.root
  toChartAtlas : ∃ f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ,
    (∀ j, f j ∈ T.cone.I ∧ Bounded2 s (f j) ∧ ∃ d, (f j).IsWeightedHomogeneous T.cone.lossWeight d) ∧
    (∀ F ∈ T.cone.I, ∃ a : ℕ, s.factorial ^ a • F ∈ Ideal.span (Set.range f)) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ UnivariateCoefficientBound s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) ∧
    ∀ α, (∀ i, T.cone.eqn α i ∈ Set.range f) ∧ ∃ (n : ℕ) (Δ : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ),
      (∃ a, n ∣ s.factorial ^ a) ∧ T.cone.Δ α = n • Δ ∧ Bounded2 s Δ ∧
      (Matrix.of fun i j : T.cone.bound α => pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ ∧
      ∀ j, Δ * f j ∈ Ideal.span (Set.range (T.cone.eqn α))

variable (G : ℕ → ℕ)

def IsAdmissibleGrowth : Prop := TranscendenceBasisAlgSize G ∧ PolynomialBoundProperties2 G ∧ GeometricBoundProperties G

def UniformDegreeBound : Prop := ∀ g M s, IsAdmissibleLevel g M → g + M ≤ s → allThetaRelationsBounded g M s → IsSizedOverIndependent (G s) (thetaGeneratorMap g M)

def ModularFieldGenerated : Prop := ∀ g M, IsAdmissibleLevel g M → ∀ x ∈ thetaJacobianField g M,
  baseFractionToFiberField g x ∈ Subfield.closure (Set.range fun o => thetaGeneratorMap g M (.inl o))

def PolynomialRelationExists : Prop := ∀ g M s, IsAdmissibleLevel g M → g + M ≤ s → IsSizedOverIndependent s (thetaGeneratorMap g M) →
  ∃ P : NormalThetaPresentation g M, BoundedPresentation2 P (G s)

def Pair : Prop := ∀ g M s (P : NormalThetaPresentation g M), IsAdmissibleLevel g M → BoundedPresentation2 P s →
  ∃ σ₀ n₂, IsRegularPair P σ₀ n₂ ∧ ∀ σ, (n₂ σ).natAbs ≤ G s

def ConeDatumExists : Prop := ∀ g M s (P : NormalThetaPresentation g M), IsAdmissibleLevel g M → BoundedPresentation2 P s →
  ∃ T : ThetaConeRealization g M, BoundedConeDatum T (G s)

def CechVanishingBound : Prop := ∀ (E : IndependentParameterField) (s : ℕ) (ι c : Type) [Fintype ι] [Fintype c] [LinearOrder c] (w : ι → E.K)
  (y : c → E.K) (N : ℕ), E.StructuralData s w → E.StructuralData s y → N ≠ 0 → (G s)! ∣ N →
  let 𝔞 := RingHom.ker (aeval (R := adjoinWithInverse N w) y)
  (∀ F ∈ 𝔞, ∀ m, homogeneousComponent m F ∈ 𝔞) →
  (∀ a, Module.Flat (adjoinWithInverse N w) (Localization.Away (Ideal.Quotient.mk 𝔞 (X a)))) →
  ∀ (B' ν : Type) [CommRing B'] [Algebra (adjoinWithInverse N w) B'] (q m : ℕ), G s ≤ m →
    AlgebraicTools.CechCocycleIsCoboundary (AlgebraicTools.mulVarTensor 𝔞 (ν →₀ B')) (AlgebraicTools.gradedImageTensor 𝔞 (ν →₀ B')) q m

def FrameSpecializationExists : Prop := ∀ g M s (T : ThetaConeRealization g M), IsAdmissibleLevel g M → BoundedConeDatum T s →
  ∃ (N : ℕ) (F : ScaledDerivationSetup T.cone.CoordinateRing3 (ThetaFiberFractionField g) g), T.N₀ ∣ N ∧ N ∣ (G s)! ∧ F.badLocus ∣ (G s)! ∧
    F.rank ≤ G s ∧ F.orderBound4 ≤ G s ∧ card F.Source2 ≤ s ∧ (∀ a, ∃ c, F.coord a = fiberTheta M c) ∧
    Nonempty (T.ThetaFramePresentation N F)

def WittLiftProperty : Prop := ∀ g M s (T : ThetaConeRealization g M), IsAdmissibleLevel g M → BoundedConeDatum T s →
  ∃ b ≤ G s, T.cone.RegularFunctionsWithPrimeBound g (g * thetaFrameExponent g - 2) b fun _ => G s

def ConeConstruction : Prop := ∀ g M s (T : ThetaConeRealization g M) (e b p₀ : ℕ), BoundedConeDatum T s → s ≤ p₀ →
  T.cone.RegularFunctionsWithPrimeBound g e b (fun _ => p₀) →
    ∃ 𝒞 : Cone, 𝒞.HasThetaFrameRealization g M ∧ 𝒞.HasComplexityAtMost (2 ^ (s + thetaFrameExponent g)) ∧ 𝒞.RegularFunctionsWithPrimeBound g e b fun _ => p₀

def UniformConeBound (M₀ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₀ g ∧ ∀ M, 0 < M → M₀ g ∣ M →
  ∃ 𝒞 : Cone, 𝒞.HasThetaFrameRealization g M ∧ 𝒞.HasComplexityAtMost (G (g + M)) ∧
    𝒞.RegularFunctionsWithPrimeBound g (g * thetaFrameExponent g - 2) (G (g + M)) fun _ => 2 * G (g + M)

def UniformBoundLift : Prop := ∀ G G', Lift G G' → UniformDegreeBound G'
def PolynomialRelationLift : Prop := ModularFieldGenerated → ∀ G G', Lift G G' → IsAdmissibleGrowth G → PolynomialRelationExists G'
def PairSelectionStep : Prop := ∀ G G', Lift G G' → IsAdmissibleGrowth G → Pair G'
def ConeDatumStep : Prop := ∀ G G', Lift G G' → IsAdmissibleGrowth G → Pair G → ConeDatumExists G'
def CechVanishingStep : Prop := ∀ G G', IteratedLift 1 G G' → IsAdmissibleGrowth G → CechVanishingBound G'
def SpecializationLift : Prop := ∀ G G', Lift G G' → IsAdmissibleGrowth G → CechVanishingBound G → FrameSpecializationExists G'
def WittLiftFromSpecialization : Prop := ∀ G G', Lift G G' → IsAdmissibleGrowth G → FrameSpecializationExists G → WittLiftProperty G'
def AssemblyStep : Prop := ConeConstruction → ∀ M₁ M₂ G G', Lift G G' → AdmissibleLevelBound M₁ → IsUniformLevelBound M₂ G → UniformDegreeBound G →
  PolynomialRelationExists G → ConeDatumExists G → WittLiftProperty G → UniformConeBound G' fun g => M₁ g * M₂ g

def finalGrowth (R : ℕ → ℕ) : ℕ → ℕ := jump2^[3] fun b => sixfoldJumpGrowth b + ∑ j ∈ Finset.range (b + 1), R j

def MainBoundComputable : Prop := ∀ M₁ M₂ R, AdmissibleLevelBound M₁ → IsUniformLevelBound M₂ R →
  ThetaConeWithBounds (fun g => M₁ g * M₂ g) (fun g M => finalGrowth R (g + M)) (fun g M => finalGrowth R (g + M))
    (fun g M _ => 2 * finalGrowth R (g + M)) ∧ (Computable R → Computable (finalGrowth R))

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
