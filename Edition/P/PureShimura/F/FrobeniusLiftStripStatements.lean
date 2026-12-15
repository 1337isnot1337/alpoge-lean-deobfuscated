/- Reading edition
Formulates uniform statements over local Frobenius-lift strip data, covering filtration
properties, algebraic elements, descent of Frobenius-twisted matrix equations,
two-variable lifts, chart exponent bounds and graded family lifts.
-/

import P.PureShimura.F.FrobeniusLiftsAndPowerSeriesStrips
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystalChartTransportAxioms
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix MvPowerSeries
open Transfer4 (WeightedLieData)
section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieData n l) (μ : Fin l → ℤ) (Λ : FiniteGrowthAlgebra.AuxVar2 l) {A R : Type} [CommRing A] [CommRing R]
end
def UniformOverLiftData (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (Q : ∀ {p : ℕ} (e : Loc p), IsRegularCoweight e → ℕ → Prop) : Prop := forAllLargePrimesLoc (degree18 := degree18) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem UniformOverLiftData.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q} (hSource2 : UniformOverLiftData (degree18 := sourceLevel) (Sₜ := sourceBounds) Q) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : UniformOverLiftData (degree18 := degree18) (Sₜ := Sₜ) Q := PureShimura2.LatticeModel.forAllLargePrimesLoc.up hSource2
def LiftDataExists : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => Nonempty (IsRegularCoweight e)
def LiftFiltrationProperties : Prop := UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e r _ => Monotone r.A ∧ (∀ d s, r.ι s ∈ r.A d) ∧ (∀ y ∈ r.A 0, ∃ s, y = r.ι s) ∧ ∀ d j, 2 * j ≤ d →
  ∃ u π : r.A d, u.1 = p * r.τ⁻¹.1 ^ d ∧ π.1 = p * r.τ⁻¹.1 ^ j ∧ isChartPlace p (Ideal.span {u}) π ∧
    (∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ d → ∃ ev, r.consistentBlockSum d t ev) ∧
    ∀ y : r.A d, (∀ t ev, r.consistentBlockSum d t ev → ev y = 0) → y = 0
def AlgebraicElementsInFiltration : Prop := UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e r _ => (∀ y, IsAlgebraic r.ι.range y → ∃ d j, r.τ.1 ^ j * y ∈ r.A d) ∧
  ∀ (s : FormalCoordinateData 1 e.W) (j : ℕ) y, ¬ (p : e.W) ∣ coeff (Finsupp.single 0 j) s → r.ι s * y ∈ r.ι.range → ∀ d, j ≤ d → r.τ.1 ^ j * y ∈ r.A d
def FrobeniusEquationDescent : Prop := UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} _ r _ => ∀ n (c : SquareMatrix n r.O) (B B' : SquareMatrix n (FormalCoordinateData 1 _)) d j, (∀ a b, r.τ.1 ^ j * c a b ∈ r.A d) →
  (p : r.O) ^ 2 • c.map r.φ = B.map r.ι * c * B'.map r.ι → ∃ c₀ : SquareMatrix n (FormalCoordinateData 1 _), c = c₀.map r.ι
def TwoVariableFrobeniusLiftExists : Prop := UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e r _ => ∃ (φ₂ : FormalCoordinateData 2 e.W →+* _) (horizontalPoints : Fin 2 → FormalCoordinateData 2 e.W →+* FormalCoordinateData 1 e.W) (pr : Fin 2 → FormalCoordinateData 1 e.W →+* FormalCoordinateData 2 e.W)
  (β : FormalCoordinateData 2 e.W →+* PowerSeries r.O), isPowerSeriesFrobeniusLift p e.frobeniusOnValuationRing φ₂ ∧ IsSaturated2 p β ∧ PowerSeries.constantCoeff.comp β = r.ι.comp (horizontalPoints 0) ∧
  (∀ c, β (C c) = .C (r.ι (C c))) ∧ (∀ φ' : PowerSeries r.O →+* PowerSeries r.O, φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (r.φ c)) →
    φ'.comp β = β.comp φ₂) ∧ ∀ i, r.φ₁.comp (horizontalPoints i) = (horizontalPoints i).comp φ₂ ∧ constantCoeff.comp (horizontalPoints i) = constantCoeff ∧
    (pr i).comp C = C ∧ ∀ j, (horizontalPoints i).comp (pr j) = if i = j then RingHom.id _ else C.comp constantCoeff
def FrobeniusPairIterationProperties : Prop := forAllLargePrimesWeight (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p n _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ : A →+* A) N (G G' γ : SquareMatrix n A), TorsionApproximation p A →
  Pair p H μ Λ φ N G G' γ → Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (frobTwist φ G γ N) ∧
    (∀ k, isLatticeAutomorphism H Λ k → isWeightTriangular H μ γ → (isWeightTriangular H μ (k * γ) ↔ isWeightTriangular H μ k)) ∧
    ∀ m (ψ : FormalCoordinateData m A →+* FormalCoordinateData m A) G₁ subgroupB Γ, isPowerSeriesFrobeniusLift p φ ψ → LocalModelGrowth p H μ Λ ψ G G' γ G₁ subgroupB Γ → Pair p H μ Λ ψ N G₁ subgroupB Γ ∧
      G₁.map constantCoeff = G ∧ subgroupB.map constantCoeff = G' ∧ Γ.map constantCoeff = γ
def ResidueTrivialInGroup : Prop := FiniteGrowthAlgebra.boundedConstantStatement (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun H c Λ => ∀ (A : Type) [CommRing A] [IsLocalRing A], FiniteGrowthAlgebra.withinBounds c (⊤ : Subring A) → ∀ g : SquareMatrix _ A,
  isLatticeAutomorphism H Λ g → FiniteGrowthAlgebra.EntrywiseCongrMod (IsLocalRing.maximalIdeal A) g 1 → g ∈ FiniteGrowthAlgebra.G H Λ ⊤
def PairAdmitsTriangularCorrection : Prop := forAllLargePrimesWeight (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p n _ H μ Λ _ => ∀ (B : Type) [CommRing B] (φ : B →+* B) N (G G' Γ : SquareMatrix n B), TorsionApproximation p B → Lift p φ →
  IsPthRootClosed p B → Pair p H μ Λ φ N G G' Γ → IsUnit (weightOneMinor H μ G) → IsUnit (weightOneMinor H μ G') →
  ∃ Z, ActiveKeysBounded H μ Λ Z ∧ isWeightTriangular H μ (ex H ((p : B) • Z) * frobTwist φ G Γ N)
variable {p : ℕ} (e : Loc p)
def RoutingEqualitiesYieldPairs : Prop := UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e r c => ∀ Λ b, (∀ h, e.modularRelationBound Λ e.μ b h → ∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, ∃ G, e.LocalCompatibility2 Λ b (h * k) G) ∧
  (∀ h G, e.LocalCompatibility2 Λ b h G → b ∈ FiniteGrowthAlgebra.G e.H Λ ⊤ → e.modularRelationBound Λ e.μ b h) ∧
  ∀ N h h' G₀ G₀', e.modularRelationBound Λ e.μ b h → e.LocalCompatibility2 Λ b h G₀ → e.LocalCompatibility2 Λ b h' G₀' → e.SizeAtMost2 N (h⁻¹ * h') →
    ∃ G G' Γ, LiftedPairData e r Λ N b h h' G G' Γ ∧ DegreeBound4 (c * p) G ∧ DegreeBound4 c Γ
def PairChartExponentBound : Prop := ∀ c₀ : ℕ, UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.Condition c₀) fun {p} e r c => ∀ Λ N b h h' G G' Γ, LiftedPairData e r Λ N b h h' G G' Γ →
  ∃ j, r.AdmissibleTwist Λ j (frobTwist r.φ₁ G Γ N) ∧ (DegreeBound4 (c₀ * p) G → DegreeBound4 c₀ Γ → j ≤ c * p ^ N)
def GradedFamilyLiftExists : Prop := UniformOverLiftData (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e r _ => ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart _ m R) x G₂ (G : SquareMatrix _ (FormalCoordinateData 1 e.W)) g, a.withinBounds p e.H e.μ ⊤ →
  a.Condition p → FixesLowVectors r.ρ x → (∀ i, IsAlgebraic r.ι.range (x (a.t i))) → (∀ i j, IsAlgebraic r.ι.range (g i j)) → Lie.isAutomorphismMatrix e.H.L g →
  HasIndexFactorization p e.H e.μ ⊤ G → IsLiftCompatible p e.H a r.φ x G₂ → Intertwining2 r.φ (G.map r.ι) G₂ g → ∃ f k, StructuralData p e.H e.μ ⊤ a r.φ₁ G f k ∧
    IsPrimrecBoundedIndex e.H a (Ideal.span {(p : r.O)}) (r.ι.comp f) x (g * k.map r.ι)
end PureShimura2.LatticeModel
