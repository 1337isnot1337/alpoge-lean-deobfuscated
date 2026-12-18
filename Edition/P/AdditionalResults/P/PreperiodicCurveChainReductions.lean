/- Reading edition
Defines chains of parametrized plane curves carrying preperiodic points and formulates
reductions from curve and height estimates to a uniform preperiodic point bound.
-/

import P.AdditionalResults.H.HeightReductionStatementsForMaps
import P.AdditionalResults.A.ArithmeticDerivationHeightEstimate
import P.AdditionalResults.D.DynamicalHeightAndTorsionBounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions
open MvPolynomial Module ArithmeticBackground Matrix
noncomputable section
variable {K : Type} [Field K] {δ : ℕ}

def ProjectiveEndomorphism.up (f : ProjectiveEndomorphism K δ) (σ : K →+* Qbar) (y : CoordSpace Qbar 2) : CoordSpace Qbar 2 := fun i => eval₂ σ y (f.F i)
def IsExceptional (f : ProjectiveEndomorphism K δ) (σ : K →+* Qbar) (b : ℕ) (x : CoordSpace Qbar 2) : Prop :=
  ¬ GeneralPosition2 b {y : CoordSpace Qbar 2 | y ≠ 0 ∧ ∃ (m n : ℕ) (c : Qbar), (f.up σ)^[m] y = c • (f.up σ)^[n] x}
def Flat (f : ProjectiveEndomorphism K δ) (σ : K →+* Qbar) (g : GL (Fin 3) Qbar) (U : ℝ) : Prop := ∀ y : CoordSpace Qbar 2,
  (∃ (m n : ℕ) (c : Qbar), m < n ∧ (f.up σ)^[n] y = c • (f.up σ)^[m] y) → BoundContext.algebraicTupleLogHeight (g.1 *ᵥ y) ≤ U
structure ParametrizedPlaneCurve (σ : K →+* Qbar) (m : ℕ) where
  ι : Fin 3 → ProjPolynomial K 1
  q : ProjPolynomial K 2
  hom : (∀ i, (ι i).IsHomogeneous m) ∧ q.IsHomogeneous m
  hTrivialZero : ∀ t : CoordSpace Qbar 1, (∀ i, eval₂ σ t (ι i) = 0) → t = 0
  prime : Prime (MvPolynomial.map σ q)
  on : bind₁ ι q = 0
def ParametrizedPlaneCurve.point2 {σ : K →+* Qbar} {m : ℕ} (C : ParametrizedPlaneCurve σ m) (t : CoordSpace Qbar 1) : CoordSpace Qbar 2 := fun i => eval₂ σ t (C.ι i)
structure PreperiodicCurveChain (f : ProjectiveEndomorphism K δ) (σ : K →+* Qbar) (b D n J : ℕ) where
  (m e : ℕ → ℕ)
  C : ∀ j, ParametrizedPlaneCurve σ (m j)
  φ : ∀ j, HomogeneousSelfMap K 1 (e j)
  X : ℕ → Set (CoordSpace K 1)
  le : ∀ j ≤ J, m j ≤ D
  step : ∀ j < J, e j * m (j + 1) = δ * m j ∧ e j ≤ δ ^ 2 ∧ (φ j).MapsToProj (X j) (X (j + 1)) ∧
    ∃ c : K, ∀ i, bind₁ (φ j).F ((C (j + 1)).ι i) = MvPolynomial.C c * bind₁ (C j).ι (f.F i)
  ne : ∀ i ≤ J, ∀ j ≤ J, (C i).q ∣ (C j).q → i = j
  gen : ∀ j ≤ J, GeneralPosition2 n (X j) ∧ ∀ t ∈ X j, t ≠ 0 ∧ f.FrameReduction fun i => eval t ((C j).ι i)
  one : ∀ j ≤ J, ∀ t t', t ≠ 0 → t' ≠ 0 → IsExceptional f σ b ((C j).point2 t) → IsExceptional f σ b ((C j).point2 t') → ∃ c : Qbar, t' = c • t

def preperiodicChainDichotomy : Prop := ∀ δ b, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K δ) (σ : K →+* Qbar) (D n J : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition2 D {x : CoordSpace K 2 | x ≠ 0 ∧ f.FrameReduction x} → (∀ P ∈ S, f.FrameReduction P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ c < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : ImportedChain K q n T, ∀ ν ≤ T, ActiveKeysBounded H₀ (C.Y ν)) ∨ Nonempty (PreperiodicCurveChain f σ b D n J)
def lineBoundImpliesChainDichotomy : Prop := DynamicalHeightBounds.PreperiodicPointCountBound → preperiodicChainDichotomy
def OrthogonalHeightReduction : Prop := ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* Qbar) (m : ℕ) (C : ParametrizedPlaneCurve σ m) (X : Set (CoordSpace K 1))
  (g : GL (Fin 3) Qbar) (U : ℝ), 1 ≤ U → GeneralPosition2 (c * m ^ c) X → (∀ t ∈ X, BoundContext.algebraicTupleLogHeight (g.1 *ᵥ C.point2 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U
def derivationBoundImpliesParamHeight : Prop := derivationHeightEstimate → OrthogonalHeightReduction
def curveChainFlatnessImprovement : Prop := ∀ δ, 2 ≤ δ → ∃ b c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K δ) (σ : K →+* Qbar) (D J : ℕ)
  (C : PreperiodicCurveChain f σ b D (c * (finrank ℚ K * D) ^ c) (3 * J)) (g : GL (Fin 3) Qbar) (U τ : ℝ), c * D ^ c ≤ δ ^ J → 1 ≤ τ → 1 ≤ U →
    Flat f σ g U → (∀ j ≤ 3 * J, ActiveKeysBounded τ (C.X j)) → ∃ g', Flat f σ g' (c * (D : ℝ) ^ c * (τ + U / (δ : ℝ) ^ J))
def flatnessImprovementReduction : Prop := derivationHeightEstimate → DynamicalHeightBounds.PreperiodicPointCountBound → curveChainFlatnessImprovement
def preperiodicCountReduction : Prop := ReducedLocusInCurve → preperiodicChainDichotomy → OrthogonalHeightReduction → chainHeightDecay → curveChainFlatnessImprovement → PeriodicPointCountBound

end
end SupplementaryConditions
