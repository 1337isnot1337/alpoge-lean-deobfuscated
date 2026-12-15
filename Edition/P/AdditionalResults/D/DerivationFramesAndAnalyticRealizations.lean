/- Reading edition
Defines derivation frames over a dynamical field, interpretable polynomial systems,
invariant derivation subspaces and analytic realizations, and reduces a height-elimination
statement to the nonexistence of certain filtration data.
-/

import P.AdditionalResults.I.InvariantSubfieldSaturationInduction
import P.AdditionalResults.A.AnalyticSymmetryDichotomyFramework

set_option autoImplicit false
noncomputable section
namespace Bound2.W
open MvPolynomial IntermediateField BoundContext Filter Topology Matrix MeasureTheory

structure DifferentialCoordinates (W : DynamicalFieldData) (K : W.F) (R : ℕ) where
  t : Fin R → W.Ω
  D : Fin R → Derivation ℂ W.Ω W.Ω
  kill : ∀ i, ∀ a ∈ K, D i a = 0
  dual : ∀ i j, D i (t j) = if i = j then 1 else 0
  gen : IsClosedInvariantField K ∧ algebraicClosureOfSet (K ∪ Set.range t) = ⊤ ∧ ∃ m : DynamicalModel W.s W.d ⊤, ∀ i, t i ∈ adjoin ℂ (embed2 m.y)
abbrev JetCoordIdx (k R : ℕ) := Fin k × (Fin R →₀ ℕ)
def HasBoundedPositiveJetOrders {k R : ℕ} {A : Type} [CommRing A] (c : ℕ) (P : MvPolynomial (JetCoordIdx k R) A) : Prop := ∀ v ∈ P.vars, 0 < v.2.degree ∧ v.2.degree ≤ c
def iterateMultiIndex {R : ℕ} {A : Type} (D : Fin R → A → A) (α : Fin R →₀ ℕ) (a : A) : A := α.toMultiset.toList.foldr D a
def multiFactorial2 {R : ℕ} (α : Fin R →₀ ℕ) : ℕ := ∏ i, (α i).factorial
section
variable {W : DynamicalFieldData} {K : W.F} {R k : ℕ} (f : DifferentialCoordinates W K R) (c : ℕ)
abbrev JetPolynomial (W : DynamicalFieldData) (R : ℕ) := MvPolynomial (Fin R) W.Ω
def jetCoefficients (z : Fin k → JetPolynomial W R) : JetCoordIdx k R → W.Ω := fun v => (z v.1).coeff v.2
def DifferentialCoordinates.truncatedTaylorIncrement (a : W.Ω) : JetPolynomial W R :=
  ∑ α ∈ (Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => c)).erase 0, monomial α (iterateMultiIndex (fun i x => f.D i x) α a / (multiFactorial2 α : W.Ω))
def DifferentialCoordinates.transformJet (σ : W.Ω ≃ₐ[ℂ] W.Ω) (z : JetPolynomial W R) : JetPolynomial W R := aeval (fun i => f.truncatedTaylorIncrement c (σ (f.t i))) (MvPolynomial.map (σ : W.Ω →+* W.Ω) z)
def IsJetAlgebraicSet (Z : Set (Fin k → JetPolynomial W R)) : Prop := ∃ T : Set (MvPolynomial (JetCoordIdx k R) W.Ω), (∀ P ∈ T, HasBoundedPositiveJetOrders c P) ∧ Z = {z | ∀ P ∈ T, eval (jetCoefficients z) P = 0}
def DifferentialCoordinates.IsInvariantJetAlgebraicSet (Z : Set (Fin k → JetPolynomial W R)) : Prop := IsJetAlgebraicSet c Z ∧ ∃ b, 0 < b ∧ (∀ a, (W.s ^ b) a ∈ K ↔ a ∈ K) ∧ ∀ z, f.transformJet c (W.s ^ b) ∘ z ∈ Z ↔ z ∈ Z
def IsTangentToJetSet (X : Fin R → JetPolynomial W R) (Z : Set (Fin k → JetPolynomial W R)) : Prop := ∀ P : MvPolynomial (JetCoordIdx k R) W.Ω, HasBoundedPositiveJetOrders c P → (∀ z ∈ Z, eval (jetCoefficients z) P = 0) → ∀ z ∈ Z,
  ∑ v ∈ P.vars, eval (jetCoefficients z) (pderiv v P) * (∑ j, X j * pderiv j (z v.1)).coeff v.2 = 0
def DifferentialCoordinates.logHeight2 : Set (Fin R → JetPolynomial W R) := {X | (∀ j, (X j).coeff 0 = 0) ∧ ∀ k (Z : Set (Fin k → JetPolynomial W R)), f.IsInvariantJetAlgebraicSet c Z → IsTangentToJetSet c X Z}
def DifferentialCoordinates.HasRankOneJetLifts (φ v : Fin R → W.Ω) : Prop := φ ⬝ᵥ v = 1 ∧ ∀ e, 0 < e → e ≤ c → ∃ Y ∈ f.logHeight2 c, ∀ j (α : Fin R →₀ ℕ), α.degree ≤ e →
  (Y j).coeff α = ((∑ i, φ i • X i : JetPolynomial W R) ^ e).coeff α * v j
def DifferentialCoordinates.ContainsAllZeroConstantJets : Prop := ∀ c (Y : Fin R → JetPolynomial W R), (∀ j, (Y j).coeff 0 = 0) → Y ∈ f.logHeight2 c
def DifferentialCoordinates.directionalDerivation4 (u : Fin R → W.Ω) (a : W.Ω) : W.Ω := ∑ i, u i * f.D i a
def DifferentialCoordinates.IsInvariantDistribution (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := ∃ b, 0 < b ∧ ∀ u ∈ U, ∃ u' ∈ U, ∀ a, (W.s ^ b) (f.directionalDerivation4 u a) = f.directionalDerivation4 u' ((W.s ^ b) a)
def DifferentialCoordinates.IsInvariantInvolutiveDistribution (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := f.IsInvariantDistribution U ∧ ∀ u ∈ U, ∀ u' ∈ U, (fun i => f.directionalDerivation4 u (u' i) - f.directionalDerivation4 u' (u i)) ∈ U
def DifferentialCoordinates.IsJetNormalForm (g : Fin R → JetPolynomial W R) : Prop := (∀ j, (g j).coeff 0 = 0) ∧ (of fun i j => (g i).coeff (.single j 1)).det ≠ 0 ∧
  ∀ k (Z : Set (Fin k → JetPolynomial W R)), f.IsInvariantJetAlgebraicSet c Z ↔ (∀ Y ∈ f.logHeight2 c, IsTangentToJetSet c Y Z) ∧ ∃ T : Set (MvPolynomial (JetCoordIdx k R) ℂ), (∀ P ∈ T, HasBoundedPositiveJetOrders c P) ∧ IsJetAlgebraicSet c Z ∧
    ∀ z : Fin k → JetPolynomial W R, aeval g ∘ z ∈ Z ↔ ∀ P ∈ T, aeval (jetCoefficients z) P = 0
def HasValuationWitnesses (K : W.F) (P : W.V → W.Ω → W.F → Prop) : Prop := ∀ (m : DynamicalModel W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z → ∃ (V : W.V) (D : Ideal m.S.R) (u : W.Ω) (n : ℕ),
  (∀ a ∈ K, a ∈ V) ∧ IsProjectiveValuationCenter V m.y D ∧ Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n ∧ (∀ a ∈ Z, V.valuation a = 1) ∧ u ∈ adjoin ℂ (embed2 m.y) ∧ V.valuation u < 1 ∧
    (∀ a ∈ adjoin ℂ (embed2 m.y), V.valuation a < 1 → V.valuation a ≤ V.valuation u) ∧ P V u (adjoin ℂ (embed2 ((W.s ^ (m.b * n)) ∘ m.y)))
def DifferentialCoordinates.HasTransverseDerivation (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := HasValuationWitnesses K fun V u F => ∃ v ∈ U, (∀ i, v i ∈ V) ∧ f.directionalDerivation4 v u = 1 ∧ ∀ a ∈ F, a ∈ V → V.valuation (f.directionalDerivation4 v a) < 1
def DifferentialCoordinates.IsTangentToValuation (U : Submodule W.Ω (Fin R → W.Ω)) : Prop := HasValuationWitnesses K fun V u _ => ∀ v ∈ U, (∀ i, v i ∈ V) → V.valuation (f.directionalDerivation4 v u) < 1
def DifferentialCoordinates.IsFieldOfConstants (U : Submodule W.Ω (Fin R → W.Ω)) (K₁ : W.F) : Prop := ∀ a, a ∈ K₁ ↔ ∀ u ∈ U, f.directionalDerivation4 u a = 0
end
def ForAllAdmissibleData6 (P : ∀ {W : DynamicalFieldData} {K : W.F} {R : ℕ}, DifferentialCoordinates W K R → Prop) : Prop := ∀ W K R (f : DifferentialCoordinates W K R), P f
def JetNormalFormExists : Prop := ForAllAdmissibleData6 fun f => ∀ c, ∃ g, f.IsJetNormalForm c g
def SmallDerivativeMovesBaseField : Prop := ForAllAdmissibleData6 fun {_ K _} f => ∀ U, f.IsInvariantInvolutiveDistribution U → f.IsTangentToValuation U → ¬ f.IsFieldOfConstants U K
def ConstantDegreeOrSubspaceDrop : Prop := ForAllAdmissibleData6 fun {W K _} f => ∀ U K₁, f.IsInvariantInvolutiveDistribution U → f.IsFieldOfConstants U K₁ → transcendenceDegree K₁ + Module.finrank W.Ω U = transcendenceDegree (⊤ : W.F) ∨
  ∃ U' < U, f.IsInvariantDistribution U' ∧ ∃ (m : DynamicalModel W.s W.d ⊤) (Z : Finset W.Ω), 0 ∉ Z ∧ ∀ (V : W.V) D (n : ℕ), IsProjectiveValuationCenter V m.y D → Algebra.trdeg ℂ (m.S.R ⧸ D) + 2 = m.S.n →
    (∀ a ∈ K, a ∈ V) → (∀ a ∈ Z, V.valuation a = 1) → ∀ v ∈ U, (∀ i, v i ∈ V) →
      (∀ a ∈ adjoin ℂ (embed2 ((W.s ^ (m.b * n)) ∘ m.y)), a ∈ V → V.valuation (f.directionalDerivation4 v a) < 1) → ∃ v' ∈ U', ∀ i, V.valuation (v i - v' i) < 1
def RankOneJetsAndIntermediateFields : Prop := ForAllAdmissibleData6 fun {W K _} f => IsCompatibleWithAllModels K ⊤ → ∀ c, (∃ φ v, f.HasRankOneJetLifts c φ v) ∧ ∀ U U', f.IsInvariantDistribution U → f.IsInvariantDistribution U' →
  (∀ φ v, f.HasRankOneJetLifts c φ v → v ∈ U ∨ ∀ u ∈ U', φ ⬝ᵥ u = 0) → ∃ K₁ : W.F, IsClosedInvariantField K₁ ∧
    (K ≤ K₁ ∧ K₁ < ⊤ ∧ (∀ u, (∀ a ∈ K₁, f.directionalDerivation4 u a = 0) → u ∈ U) ∨ K < K₁ ∧ ∀ u ∈ U', ∀ a ∈ K₁, f.directionalDerivation4 u a = 0)
def InvariantDirectionRigidity : Prop := ForAllAdmissibleData6 fun {_ K _} f => IsInvarianceSaturated K ⊤ → IsCompatibleWithAllModels K ⊤ → f.ContainsAllZeroConstantJets

section
variable {W : DynamicalFieldData} {N s κ : ℕ}
structure AnalyticRealization (W : DynamicalFieldData) (N : ℕ) where
  A : Subalgebra ℂ W.Ω
  U : Set (E N)
  ι : A →ₐ[ℂ] E N → ℂ
  op : IsOpen U ∧ IsConnected U
  isFormula_and2 : ∀ a, AnalyticOnNhd ℂ (ι a) U ∧ (a ≠ 0 → ∃ x ∈ U, ι a x ≠ 0)
def AnalyticRealization.Le (b b' : AnalyticRealization W N) : Prop := b'.U ⊆ b.U ∧ ∀ a : b.A, ∃ a' : b'.A, a'.1 = a.1 ∧ Set.EqOn (b'.ι a') (b.ι a) b'.U
structure BoxRealization (W : DynamicalFieldData) (X : Box N s κ) extends AnalyticRealization W N where
  m : DynamicalModel W.s W.d ⊤
  j : m.S.ι
  t : Fin N → A
  dom : U = B N ∧ X.d = (m.S.d : NNReal) ∧ m.S.n = N + 1 ∧ m.y j ≠ 0 ∧ (∀ i, m.y i / m.y j ∈ A) ∧ ∀ a ∈ A, a ∈ adjoin ℂ (embed2 m.y)
  co : ∀ i, ∀ x ∈ B N, ι (t i) x = x i
  multCompat : ∀ i (a a' a'' : A), (W.s ^ (m.b * X.n i)) a * a'' = a' → ∀ x ∈ B N, ι a x * ι a'' (X.β i x) = ι a' (X.β i x)
def evalAnalyticJet {R k : ℕ} (e : Fin R → Fin N) (p : E N × (Fin k → E N → ℂ)) (P : MvPolynomial (JetCoordIdx k R) (E N → ℂ)) : ℂ :=
  eval (fun (v : JetCoordIdx k R) (x : E N) => iterateMultiIndex (fun i (u : E N → ℂ) y => fderiv ℂ u y (Pi.single (e i) 1)) v.2 (p.2 v.1) x / (multiFactorial2 v.2 : ℂ)) P p.1
section
variable (X : Box N s κ) {R k : ℕ} (e : Fin R → Fin N) (c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ)))
def ForwardBranchContinuation : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∃ z, (X.β i p.1, z) ∈ S ∧ ∀ l, z l ∘ X.β i =ᶠ[𝓝 p.1] p.2 l
def BackwardBranchContinuation : Prop := ∀ i, ∀ S ∈ 𝓕, ∀ᶠ p in 𝓕, ∀ x ∈ X.V, X.β i x = p.1 → ∃ z, (x, z) ∈ S ∧ ∀ l, p.2 l ∘ X.β i =ᶠ[𝓝 x] z l
def IsAnalyticJetRelation (U : Set (E N)) (P : MvPolynomial (JetCoordIdx k R) (E N → ℂ)) : Prop := HasBoundedPositiveJetOrders c P ∧ (∀ α, AnalyticOnNhd ℂ (P.coeff α) U) ∧ (∃ α, ∃ x ∈ U, P.coeff α x ≠ 0) ∧
  ∀ᶠ p in 𝓕, p.1 ∈ U → evalAnalyticJet e p P = 0
def JetRelationExtension : Prop := ∀ U ⊆ B N, IsOpen U → IsConnected U → X.μ U ≠ 0 → ∀ P, IsAnalyticJetRelation e c 𝓕 U P → ∃ P', P'.support ⊆ P.support ∧ IsAnalyticJetRelation e c 𝓕 (B N) P'
end
variable {X : Box N s κ} (L : BoxRealization W X)
def MarkedModelFamily (W : DynamicalFieldData) := ∀ K : W.F, IsClosedInvariantField K → Σ m : DynamicalModel W.s W.d K, {j : m.S.ι // m.y j ≠ 0}
def HasGenericDifferentialRankBounds (O : W.V) (μ : MarkedModelFamily W) {r : ℕ} (ψ : E r → E N) : Prop := ∀ (K : W.F) (k : IsClosedInvariantField K) (b : AnalyticRealization W N) (q : (μ K k).1.S.ι → b.A), L.toAnalyticRealization.Le b →
  (∀ i, (q i).1 = (μ K k).1.y i / (μ K k).1.y (μ K k).2) → ∃ (σ : W.Ω ≃ₐ[ℂ] W.Ω) (n : ℕ), IsClosedInvariantField (W := W) (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) ∧ HasCenterDimension O (K.map (σ : W.Ω →ₐ[ℂ] W.Ω)) n ∧
    ∀ᵐ t ∂X.X.T (B r) ψ, ψ t ∈ b.U → n ≤ Module.finrank ℂ (LinearMap.range (fderiv ℂ (fun u i => b.ι (q i) (ψ u)) t).toLinearMap)
end
def AnalyticJetCoefficientIndependence : Prop := ∀ (W : DynamicalFieldData) (N s κ : ℕ) (X : Box N s κ) (L : BoxRealization W X) (K : W.F) (R : ℕ) (f : DifferentialCoordinates W K R) (e : Fin R → Fin N) (k c : ℕ) (𝓕 : Filter (E N × (Fin k → E N → ℂ))),
  (∀ i, f.t i = L.t (e i)) → (∀ j ∉ Set.range e, (L.t j).1 ∈ K) → (∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K) →
  Tendsto Prod.fst 𝓕 (MeasureTheory.ae X.μ) → (∀ᶠ p in 𝓕, ∀ i, AnalyticAt ℂ (p.2 i) p.1) →
  ForwardBranchContinuation X 𝓕 ∨ BackwardBranchContinuation X 𝓕 ∧ JetRelationExtension X e c 𝓕 →
  ∃ Z : Set (Fin k → JetPolynomial W R), f.IsInvariantJetAlgebraicSet c Z ∧ ∀ Y : Finset W.Ω, ∃ b : AnalyticRealization W N, L.toAnalyticRealization.Le b ∧ ↑Y ⊆ (b.A : Set W.Ω) ∧ X.μ b.U ≠ 0 ∧
    (∀ P : MvPolynomial (JetCoordIdx k R) b.A, HasBoundedPositiveJetOrders c P → ((∀ z ∈ Z, aeval (jetCoefficients z) P = 0) ↔ ∀ᶠ p in 𝓕, p.1 ∈ b.U → evalAnalyticJet e p (MvPolynomial.map b.ι.toRingHom P) = 0)) ∧
    ∀ n (Q : Fin n → MvPolynomial (JetCoordIdx k R) b.A) (g : Fin n → E N → ℂ), (∀ i, HasBoundedPositiveJetOrders c (Q i) ∧ AnalyticOnNhd ℂ (g i) b.U) →
      (∀ᶠ p in 𝓕, p.1 ∈ b.U → ∑ i, g i p.1 * evalAnalyticJet e p (MvPolynomial.map b.ι.toRingHom (Q i)) = 0) →
      LinearIndependent W.Ω (fun i (z : Z) => aeval (jetCoefficients z.1) (Q i)) → ∀ i, Set.EqOn (g i) 0 b.U
def ClosedEigenformExists (H : FieldPredicate3) : Prop := ForAllAdmissibleData6 fun {W K R} f => ∀ K₀, H W K₀ → ¬ K₀ ≤ K → ∃ (ω : Fin R → W.Ω) (b : ℕ) (c : ℂ), ω ≠ 0 ∧ 0 < b ∧ (∀ i j, f.D i (ω j) = f.D j (ω i)) ∧
  ∀ i, ∑ j, (W.s ^ b) (ω j) * f.D i ((W.s ^ b) (f.t j)) = c • ω i

structure BoxSaturationSetup where
  W : DynamicalFieldData
  O : W.V
  K : W.F
  R : ℕ
  s : ℕ
  κ : ℕ
  r : ℕ
  j : ℕ
  X : Box (R + s) s κ
  L : BoxRealization W X
  f : DifferentialCoordinates W K R
  μ : MarkedModelFamily W
  S : MeasuredDynamicalSystem X (r + j) fun ψ => HasRankAndSlicingProperties X r j (B _) ψ ∧ HasGenericDifferentialRankBounds L O μ ψ
  fr : (∀ i, f.t i = L.t (Fin.castAdd s i)) ∧ (∀ i, (L.t (Fin.natAdd R i)).1 ∈ K ∧ ∀ x ∈ B _, X.q x i = x (Fin.natAdd R i)) ∧
    ∀ a, (W.s ^ L.m.b) a ∈ K ↔ a ∈ K
  hyp : HasDenseRange O ∧ IsInvarianceSaturated K ⊤ ∧ IsCompatibleWithAllModels K ⊤ ∧ HasNoSaturatedProperSubfield O ⊤ ∧ HasCenterDimension O ⊤ (r + j) ∧ ∀ T, IsClosedInvariantField T → HasCenterDimension O T 0 → transcendenceDegree T = 0
def CounterexampleYieldsFiltrationData (H : FieldPredicate3) (h : HeightFunction) : Prop := ¬ SaturationObstruction H h → Nonempty BoxSaturationSetup
def ObstructionOfFullJetSpace : Prop := ∀ (D : BoxSaturationSetup) (Z : GradedCoordinateSystem D.X), D.f.ContainsAllZeroConstantJets → ¬ hasNontrivialSymmetryAlgebra Z
def BoxFamilyObstruction : Prop := ∀ D : BoxSaturationSetup, ¬ GridBoundary D.S
theorem saturation_obstruction_of_auxiliary_results {H h} (a : CounterexampleYieldsFiltrationData H h) (heightElim : HeightElimination) (e : BoundaryOrNontrivialSymmetry) (galoisCoords2 : InvariantDirectionRigidity) (descentInput2 : ObstructionOfFullJetSpace) (closingInput : BoxFamilyObstruction) : SaturationObstruction H h := by
  by_contra n
  obtain ⟨D⟩ := a n
  obtain ⟨Z⟩ := heightElim _ _ _ D.X
  exact (e _ _ _ _ _ _ _ D.S Z fun _ p => p.1).elim (closingInput D) (descentInput2 D Z (galoisCoords2 _ _ _ D.f D.hyp.2.1 D.hyp.2.2.1))

end Bound2.W
