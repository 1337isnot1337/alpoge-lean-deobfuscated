/- Reading edition
Formulates uniform statements on admissible charts, giving existence and uniqueness of
parallel transport, Frobenius structures, gauge normal forms and deformations, plus
compatibility with pullbacks, derivations and local gauge reduction.
-/

import P.PureShimura.F.FrobeniusChartTransportStatements
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix MvPowerSeries
open Transfer4 (WeightedLieData)
def forAllAdmissibleCharts (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : WeightedLieData n l) (_ : Fin l → ℤ) (_ : FiniteGrowthAlgebra.AuxVar2 l) {R : Type} [CommRing R] (_ : LocalAlgebraicChart n m R)
    (A : Type) [CommRing A], Prop) : Prop :=
  forAllLargePrimesWeight (degree18 := degree18) (Sₜ := Sₜ) fun p _ _ H μ Λ _ => ∀ m (R : Type) [CommRing R] (a : LocalAlgebraicChart _ m R), a.withinBounds p H μ Λ → ∀ (A : Type) [CommRing A], Q p H μ Λ a A
theorem forAllAdmissibleCharts.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q} (hSource2 : forAllAdmissibleCharts (degree18 := sourceLevel) (Sₜ := sourceBounds) Q) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : forAllAdmissibleCharts (degree18 := degree18) (Sₜ := Sₜ) Q := PureShimura2.LatticeModel.forAllLargePrimesWeight.up hSource2
variable {n l m m' : ℕ} (H : WeightedLieData n l) {R R' A : Type} [CommRing R] [CommRing R'] [CommRing A]
def ParallelTransportUnique : Prop := forAllAdmissibleCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x x', isChartPlace p I π → AsympMonotone (Ideal.span {π}) x x' →
  (∃! Y, IsPrimrecBoundedIndex H a I x x' Y) ∧ ∀ Y, IsPrimrecBoundedIndex H a I x x' Y → isLatticeAutomorphism H Λ Y ∧ FiniteGrowthAlgebra.EntrywiseCongrMod (Ideal.span {π}) Y 1 ∧
    (π = p → ∃ Y', isLatticeAutomorphism H Λ Y' ∧ Y * hCofWeight p H μ A = hCofWeight p H μ A * Y') ∧
    ∀ x'' Y', AsympMonotone (Ideal.span {π}) x' x'' → IsPrimrecBoundedIndex H a I x' x'' Y' → IsPrimrecBoundedIndex H a I x x'' (Y' * Y)
def TransportCompatibleWithPullback : Prop := forAllAdmissibleCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ _ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : LocalAlgebraicChart _ m' R') Λ' (η : R' →+* R) Γ,
  a'.withinBounds p H μ Λ' → (∀ i, isGaugeCompatible H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) x x' Y Y', isChartPlace p I π →
    AsympMonotone (Ideal.span {π}) x x' → IsPrimrecBoundedIndex H a I x x' Y → IsPrimrecBoundedIndex H a' I (x.comp η) (x'.comp η) Y' → Y' * Γ.map x = Γ.map x' * Y
def FrobeniusStructureUnique : Prop := forAllAdmissibleCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ (φ : A →+* A) x, TorsionApproximation p A → Lift p φ → (∃! G, IsLiftCompatible p H a φ x G) ∧
  ∀ G, IsLiftCompatible p H a φ x G → HasIndexFactorization p H μ Λ G ∧ (∀ d : Derivation ℤ A A, isGaugeCompatible H a a d x (φ.comp x) G) ∧
    ∀ x' G' Y, IsLiftCompatible p H a φ x' G' → IsPrimrecBoundedIndex H a (Ideal.span {(p : A)}) x x' Y → Intertwining2 φ G G' Y
def GaugeNormalFormUnique : Prop := forAllAdmissibleCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ Λ _ _ a A _ => ∀ I (π : A) x, isChartPlace p I π →
  (∀ Z, ActiveKeysBounded H μ Λ Z → ∃! x', AsympMonotone (Ideal.span {π}) x x' ∧ ∃ Y, IsPrimrecBoundedIndex H a I x x' Y ∧ isWeightTriangular H μ (Y * ex H (π • Z))) ∧
  ∀ g : SquareMatrix _ A, isLatticeAutomorphism H Λ g → (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) →
    ∃! Z, ActiveKeysBounded H μ Λ Z ∧ isWeightTriangular H μ (g * ex H (π • Z))
def FrobeniusDeformationUnique : Prop := forAllAdmissibleCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ Λ R _ a A _ => ∀ m' φ₀ (φ : MvPowerSeries (Fin m') A →+* _) x₀ G₀ G k₀, isPowerSeriesFrobeniusLift p φ₀ φ →
  IsReduced (A ⧸ Ideal.span {(p : A)}) → IsLiftCompatible p H a φ₀ x₀ G₀ → HasIndexFactorization p H μ Λ G → isLatticeAutomorphism H Λ k₀ →
  Intertwining2 φ₀ G₀ (G.map constantCoeff) k₀ → ∃! z : (R →+* MvPowerSeries (Fin m') A) × SquareMatrix _ _, isLatticeAutomorphism H Λ z.2 ∧ isWeightTriangular H μ z.2 ∧
    (∃ G₁, IsLiftCompatible p H a φ z.1 G₁ ∧ Intertwining2 φ G₁ G z.2) ∧
    ∃ Y, IsPrimrecBoundedIndex H a (Ideal.span {(p : A)}) x₀ (constantCoeff.comp z.1) Y ∧ z.2.map constantCoeff * Y = k₀
def DerivationCompatibility2 : Prop := forAllAdmissibleCharts (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ _ H μ _ _ _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : LocalAlgebraicChart _ m' R') Λ' m'' φ₀
  (φ : MvPowerSeries (Fin m'') A →+* _) x x' G G' Γ, a'.withinBounds p H μ Λ' → isPowerSeriesFrobeniusLift p φ₀ φ → IsLiftCompatible p H a φ x G → IsLiftCompatible p H a' φ x' G' →
    Intertwining2 φ G G' Γ → ∀ d : right2 (MvPowerSeries (Fin m'') A), (∀ c, d (C c) = 0) → isGaugeCompatible H a a' d x x' Γ
def UniversalDeformationExists : Prop := forAllLargePrimesWeight (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ H μ Λ _ => ∀ (A : Type) [CommRing A] (φ₀ : A →+* A) (G₀ : SquareMatrix _ A), TorsionApproximation p A → Lift p φ₀ →
  Function.Bijective φ₀ → HasIndexFactorization p H μ Λ G₀ → ∃ (m : ℕ) (a : LocalAlgebraicChart _ m (MvPowerSeries (Fin m) A)), a.withinBounds p H μ Λ ∧ isPowerSeriesFrobeniusLift p φ₀ a.φ ∧
    (∀ i, a.t i = X i ∧ ∀ c, a.d i (C c) = 0) ∧ a.G.map constantCoeff = G₀
def forAllLargePrimesLoc (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (Q : ∀ {p : ℕ}, Loc p → ℕ → Prop) : Prop := ∀ s : TaggedSlotIndex, PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition s).conj2 (Sₜ)) degree18 PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ p (e : Loc p), e.toTaggedSlotIndex = s → c < p → Q e c
theorem forAllLargePrimesLoc.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q} (hSource2 : forAllLargePrimesLoc (degree18 := sourceLevel) (Sₜ := sourceBounds) Q) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : forAllLargePrimesLoc (degree18 := degree18) (Sₜ := Sₜ) Q := @fun x0 => (@hSource2 x0).lift approachInst
variable {p : ℕ} (e : Loc p)
def LocalGaugeReduction : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {p} e c => ∀ Λ b ϱ (B : ℕ), e.modularRelationBound Λ e.μ b 1 → e.DiagonalTorsion Λ ϱ → e.isFixedTorusConjugate ϱ b →
  (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ h₁, e.modularRelationBound Λ e.μ b h₁ ∧ e.SizeAtMost2 (c * (B + 1)) h₁ ∧
    (∀ j, e.isFixedTorusConjugate ϱ j → (∀ i, e.v.ν ((ϱ⁻¹ * e.C j * ϱ) i i - 1) < 1) → e.sameIntegralCoset h₁ (j * h₁)) ∧
    (∃ f, 0 < f ∧ f ≤ p ^ c ∧ f ∣ Transfer4.coordWeight c p ∧ e.sameIntegralCoset h₁ (h₁.map (e.σ ^ f : e.K ≃+* e.K))) ∧
    ϱ⁻¹ * ϱ.map (e.v.σ ^ c : ℂ ≃+* ℂ) ∈ FiniteGrowthAlgebra.T e.H ⊤ ∧ ∀ N, ∃ w ∈ FiniteGrowthAlgebra.N e.H Λ (⊤ : Subring ℂ), ∀ h ∈ FiniteGrowthAlgebra.G e.H Λ ⊤,
      e.sameIntegralCoset (e.iteratedTwist b N h₁) h → (∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, h⁻¹ * b * h.map e.σ = k * e.H.scale2 e.μ e.ϖ) →
      ∃ Z, ActiveKeysBounded e.H e.μ Λ Z ∧ (∀ i, e.v.ν (Z i) ^ c ≤ (p : ℝ)⁻¹) ∧ isWeightTriangular e.H e.μ ((ϱ * w)⁻¹ * e.C h * ex e.H Z)
end PureShimura2.LatticeModel
