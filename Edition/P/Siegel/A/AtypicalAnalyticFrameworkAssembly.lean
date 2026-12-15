/- Reading edition
States the intermediate propositions of an analytic Zilber–Pink framework, covering
lattice bases, subharmonic log-growth functions, rigidity of derivatives, and rational Lie
algebras, then combines them to obtain the final bounded-monomial existence statement.
-/

import Mathlib
import P.Siegel.A.AnalyticGeometryInputStatements
set_option autoImplicit false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def IntegralLatticeBasisExists : Prop := ∀ (p : Type) [Fintype p] [DecidableEq p] (Λ : Submodule ℤ (p → ℤ)),
  ∃ (r : ℕ) (B : Matrix p (Fin r) ℤ), (∀ b, b ∈ Λ ↔ ∃ c, b = B *ᵥ c) ∧
    Function.Injective (B.map (Int.cast : ℤ → ℝ)).mulVec ∧
    ∀ M M' : Matrix p p ℤ, M * M' = 1 → (∀ b ∈ Λ, M *ᵥ b ∈ Λ ∧ M' *ᵥ b ∈ Λ) →
      ∃ C : Matrix (Fin r) (Fin r) ℤ, M * B = B * C ∧ C.det ^ 2 = 1
structure SubharmonicLogGrowth {g : ℕ} (φ : Point3 g → ℝ) : Prop where
  hAnalytic2 : AnalyticOnNhd ℝ φ (heightSubmodule g)
  sub : ∀ (τ : ℂ → Point3 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ heightSubmodule g → 0 ≤ laplacian2 (fun z => φ (τ z)) u
  tagCoordMap : ∃ C : ℝ, 0 ≤ C ∧ ∀ v ∈ heightSubmodule g, ∀ X : ℝ, 2 ≤ X → (∀ i j, |imagPartMatrix v i j| ≤ X) → φ v ≤ C * Real.log X
def LogGramDetSubharmonicity : Prop := ∀ (g : ℕ) (p r : Type) [Fintype p] [DecidableEq p] [Fintype r] [DecidableEq r]
  (R : EquivariantPositiveMetric g p) (B : Matrix p r ℝ), Function.Injective B.mulVec →
    SubharmonicLogGrowth (fun v => logGramDet (evalAtMatrix R.Hp (imagPartMatrix v)) B) ∧
    ∀ (τ : ℂ → Point3 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ heightSubmodule g →
      laplacian2 (fun z => logGramDet (evalAtMatrix R.Hp (imagPartMatrix (τ z))) B) u = 0 →
      ∃ C : Matrix r r ℝ, R.rep2 (hNoPrimeFactor ℝ (fun z => imagPartMatrix (τ z)) u 1) * B = B * C
def LogGramDetFromInputs : Prop := hNeg → hJCube → AdjointPairs → LogGramDetSubharmonicity
def HeightLogBoundNearCusp : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → ∀ (g' : ℕ) (X : PeriodicAnalyticData S Γ g'), ∀ φ : Point3 g' → ℝ, SubharmonicLogGrowth φ →
    (∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v) → ∀ f : ℂ → d → ℂ, AnalyticOnNhd ℂ f upperHalf →
    (∀ u ∈ upperHalf, MvPolynomial.eval (f u) h ≠ 0) → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im →
      ∀ q, (f u, q) ∈ S → φ (X.pr q.1) ≤ C + C * Real.log u.im
def CuspLogBoundFromInputs : Prop := ActionCocycleIdentities → AnalyticLiftingUpperHalfPlane → ProductExpansionNormBounds → HeightLogBoundNearCusp
def SubharmonicConstancy : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → S.Nonempty →
    ∀ (g' : ℕ) (X : PeriodicAnalyticData S Γ g'), ∀ φ : Point3 g' → ℝ, SubharmonicLogGrowth φ →
    (∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v) →
    ∃ c : ℝ, ∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c
def ConstancyFromInputs : Prop := recursive_bound_spec → OperatorAnticommutators → HeightLogBoundNearCusp → SubharmonicConstancy
def AnalyticLevelSection : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ →
    ∀ (g' : ℕ) (X : PeriodicAnalyticData S Γ g'), ∀ (φ : Point3 g' → ℝ) (c : ℝ), ContinuousOn φ (heightSubmodule g') →
    (∀ γ : Γ, ∀ v ∈ heightSubmodule g', φ (act5 (X.π γ) v) = φ v) →
    (∀ w, MvPolynomial.eval w h ≠ 0 → ∃ q, (w, q) ∈ S ∧ φ (X.pr q.1) = c) →
    ∃ w0 σ, AnalyticAt ℂ σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧ φ (X.pr (σ w).1) = c
def DerivativeSpanRigidity : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsPreconnected S →
    ∀ (g' : ℕ) (X : PeriodicAnalyticData S Γ g'), ∀ L : Submodule ℝ (MatrixFamily g' ℝ),
    (∃ w0 σ, AnalyticAt ℂ σ w0 ∧ ∀ᶠ w in 𝓝 w0, (w, σ w) ∈ S ∧
      ∀ z : d → ℂ, hNoPrimeFactor ℝ (fun y => imagPartMatrix (X.pr (σ y).1)) w z ∈ L) →
    ∀ p ∈ S, ∀ p' ∈ S, imagPartMatrix (X.pr p.2.1) - imagPartMatrix (X.pr p'.2.1) ∈ L
def SpanRigidityFromInputs : Prop := hJCube → IdentityPrincipleOnCover → DerivativeSpanRigidity
def LatticeSpanProperty : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : PeriodicAnalyticData S Γ g'), ∀ (p : Type) [Fintype p] [DecidableEq p] (R : EquivariantPositiveMetric g' p) (Λ : Submodule ℤ (p → ℤ)),
    (∀ γ : Γ, ∀ b ∈ Λ, R.ρ (X.π γ) *ᵥ b ∈ Λ) → ∀ q ∈ S, ∀ q' ∈ S, ∀ b ∈ Λ,
      R.rep2 (imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1)) *ᵥ (fun i => (b i : ℝ)) ∈
        Submodule.span ℝ ((fun (b : p → ℤ) i => (b i : ℝ)) '' (Λ : Set (p → ℤ)))
def LatticeInvarianceFromInputs : Prop := hJCube → IntegralLatticeBasisExists → LogGramDetSubharmonicity → SubharmonicConstancy → AnalyticLevelSection → DerivativeSpanRigidity → LatticeSpanProperty
def IsAdjointCombination {g : ℕ} (Γ : Subgroup (SubFamily g)) (a : MatrixFamily g ℝ) : Prop :=
  ∃ (s : Finset (SubFamily g)) (c : SubFamily g → ℝ), (∀ γ ∈ s, γ ∈ Γ) ∧
    ∀ b : MatrixFamily g ℝ, a * b - b * a = ∑ γ ∈ s, c γ • conjAction3 ℝ γ b
def LieDifferenceProperty : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : PeriodicAnalyticData S Γ g'), ∀ q ∈ S, ∀ q' ∈ S,
      IsAdjointCombination X.π.range (imagPartMatrix (X.pr q.2.1) - imagPartMatrix (X.pr q'.2.1))
def AdjointCombinationFromInputs : Prop := AdjointRepresentationExists → BlockDiagonalRepresentation → LatticeSpanProperty → LieDifferenceProperty

def RealSpanRationalCriterion : Prop := ∀ (g : ℕ) (U : Set (MatrixFamily g ℚ)) (a : MatrixFamily g ℝ),
  a ∈ realSpan2 U ↔ ∀ l : ℝ →ₗ[ℚ] ℚ, a.map l ∈ Submodule.span ℚ U
def MultiplicityBound : Prop := ∀ (g : ℕ) (Γ : Subgroup (SubFamily g)) (a : MatrixFamily g ℝ) (l : ℝ →ₗ[ℚ] ℚ),
  (IsAdjointCombination Γ a → isCommutatorInGammaSpan ℚ Γ (a.map l)) ∧ (IsSymplecticLieSubalgebra a → IsSymplecticLieSubalgebra (a.map l))
def RationalLieSubalgebraExists : Prop := ∀ (g : ℕ) (Γ : Subgroup (SubFamily g)),
  (∃ L : LieSubalgebra ℚ (MatrixFamily g ℚ), ∀ a, a ∈ L ↔ IsSymplecticLieSubalgebra a ∧ isCommutatorInGammaSpan ℚ Γ a) ∧
  ∀ a, isCommutatorInGammaSpan ℚ Γ a → isCommutatorInGammaSpan ℝ Γ a ∧ isCommutatorInGammaSpan ℂ Γ a
def RealSpanLieClosure : Prop := ∀ (g : ℕ) (𝔫 : LieSubalgebra ℚ (MatrixFamily g ℚ)),
  (∀ a ∈ realSpan2 (𝔫 : Set (MatrixFamily g ℚ)), ∀ b ∈ realSpan2 (𝔫 : Set (MatrixFamily g ℚ)),
    a * b - b * a ∈ realSpan2 (𝔫 : Set (MatrixFamily g ℚ))) ∧
  ((∀ a ∈ 𝔫, IsSymplecticLieSubalgebra a) → ∀ a ∈ realSpan2 (𝔫 : Set (MatrixFamily g ℚ)), IsSymplecticLieSubalgebra a)
def AdmissibleSpanFromInputs : Prop := hOneLeJ → hJCube → LieDifferenceProperty → RealSpanRationalCriterion → MultiplicityBound → RationalLieSubalgebraExists → CanonicalHeightBoundForInducedHom
def hHost : Prop := ∀ (g : ℕ) (J : MatrixFamily g ℝ) (L : Submodule ℝ (MatrixFamily g ℝ)), isPositiveComplexStructure J → (∀ a ∈ L, IsSymplecticLieSubalgebra a) →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → IsCommutatorStable J L → L ⊓ pp J ≤ minimalBreakpoints (L : Set (MatrixFamily g ℝ))
def ConstantFinrankOnConnected : Prop := ∀ (g : ℕ) (X : Type) [TopologicalSpace X] (s : Set X) (J : X → MatrixFamily g ℝ)
  (L : Submodule ℝ (MatrixFamily g ℝ)), IsPreconnected s → ContinuousOn J s →
    (∀ x ∈ s, J x * J x = -1 ∧ IsCommutatorStable (J x) L) → ∀ x ∈ s, ∀ y ∈ s,
      Module.finrank ℝ ↥(L ⊓ pp (J x)) = Module.finrank ℝ ↥(L ⊓ pp (J y))
def FinrankComplexImageBound : Prop := ∀ (g : ℕ), ∀ τ ∈ siegelProof g, ∀ (L : Submodule ℝ (MatrixFamily g ℝ)) (E : Submodule ℂ (CoordinateFamily g)),
  L ≤ pp (evalSup τ) → (∀ a ∈ L, ev τ (a.map ofReal) ∈ E) → Module.finrank ℝ L ≤ 2 * Module.finrank ℂ E
def FinrankBoundFromInputs : Prop := hOneLeJ → FinrankComplexImageBound
def hFamilyBound2 : Prop := ∀ (g : ℕ) (J : MatrixFamily g ℝ) (L : Submodule ℝ (MatrixFamily g ℝ)), J * J = -1 →
  (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → IsCommutatorStable J L →
    IsCommutatorStable J ((L ⊓ pp J) ⊔ minimalBreakpoints ((L ⊓ pp J : Submodule ℝ _) : Set (MatrixFamily g ℝ))) ∧
    ∀ b ∈ L, IsCommutatorStable b ((L ⊓ pp J) ⊔ minimalBreakpoints ((L ⊓ pp J : Submodule ℝ _) : Set (MatrixFamily g ℝ)))
def MinimalLieSubalgebraCriterion : Prop := ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (ParameterFiberPair g d e)) (Γ : Subgroup (SubFamily g)), IsEquivariantSheetCover h S Γ → IsConnected S →
    ∀ (g' : ℕ) (X : PeriodicAnalyticData S Γ g'), ∀ 𝔫, MinimalLieAlgebraData ((fun p => X.pr p.2.1) '' S) X.π.range 𝔫 →
    ∀ p ∈ S, ∀ 𝔪 : LieSubalgebra ℚ (MatrixFamily g' ℚ),
      realSpan2 (𝔫 : Set (MatrixFamily g' ℚ)) ⊓ pp (imagPartMatrix (X.pr p.2.1)) ≤ realSpan2 (𝔪 : Set (MatrixFamily g' ℚ)) → 𝔫 ≤ 𝔪
def MinimalityFromInputs : Prop := hOneLeJ → hJCube → hMeetDist → DerivativeSpanRigidity → RealSpanLieClosure → ConstantFinrankOnConnected → hFamilyBound2 → MinimalLieSubalgebraCriterion

theorem induced_hom_bound_of_inputs (u1 : hNeg) (hLeMul3 : InverseDetDerivFromCalculus) (hFirstCond : hOneLeJ) (hSum8 : hLambdaBounds) (action_identities_hold : ActionCocycleFromCalculus) (hStep53 : SiegelAnalyticityFromInputs) (hFixed53 : ComplexStructureDerivFromInputs) (hUniform12 : AdjointRepresentationFromInputs)
    (hs : BlockDiagonalRepresentation) (projected_imaginary_flow_bound : ProjectionTraceNonneg) (k1_2 : prime_ideal_trdeg_properties) (hMulDBound : LaplacianBasicFacts) (k2 : ConstancyFromLaplacianFacts) (hLogMulDLe : SchwarzPickUpperHalfPlane) (hLower8 : ImagBoundFromSchwarzPick) (hUniformization : PolynomialComplementConnected)
    (hRecursiveBound : CoverSurjectiveFromConnected) (hModelInput : IdentityPrincipleFromAction) (coveringMap_holds : CoveringMapFromAction) (analyticContinuation_holds : LiftingFromCoveringMap) (hThetaMulLe : IntegralLatticeBasisExists) (hThetaMulUpper : LogGramDetFromInputs) (hOperatorInput : CuspLogBoundFromInputs)
    (hAnalyticAux3 : ConstancyFromInputs) (hUniformizationAux : AnalyticLevelSection) (hAnalyticControl : SpanRigidityFromInputs) (hPowEq19 : LatticeInvarianceFromInputs) (hMulLe18 : AdjointCombinationFromInputs) (hMatrixInput4 : RealSpanRationalCriterion) (hMatrixAux3 : MultiplicityBound)
    (hRigidity : RationalLieSubalgebraExists) (mon : AdmissibleSpanFromInputs) : CanonicalHeightBoundForInducedHom :=
  have hStepBound := hStep53 u1 hFirstCond hSum8
  mon hFirstCond hStepBound (hMulLe18 (hUniform12 u1 hFirstCond hSum8 hStepBound (hFixed53 u1 hFirstCond hStepBound)) hs
    (hPowEq19 hStepBound hThetaMulLe (hThetaMulUpper u1 hStepBound (k1_2 u1 (hLeMul3 u1) projected_imaginary_flow_bound))
      (hAnalyticAux3 (hRecursiveBound hUniformization) (k2 hMulDBound) (hOperatorInput (action_identities_hold u1) (analyticContinuation_holds (action_identities_hold u1) (coveringMap_holds (action_identities_hold u1))) (hLower8 hLogMulDLe))) hUniformizationAux
      (hAnalyticControl hStepBound (hModelInput (action_identities_hold u1))))) hMatrixInput4 hMatrixAux3 hRigidity
end Siegel2.AnalyticUniformization
