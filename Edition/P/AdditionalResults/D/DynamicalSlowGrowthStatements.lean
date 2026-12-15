/- Reading edition
Defines the nonzero points whose iterated heights grow at most like ε·eⁿ, and packages the
conjectural dynamical, rigidity and extension statements that combine into finiteness
bounds.
-/

import P.AdditionalResults.P.ProjectiveEndomorphismStatements
import P.AdditionalResults.I.InvariantCurvesOfPlaneEndomorphisms
import P.AdditionalResults.A.ArithmeticDerivationHeightEstimate
set_option autoImplicit false

namespace SupportingContext
open MvPolynomial Module ArithmeticBackground SupplementaryConditions SupplementaryConditions.L
noncomputable section

def asymptoticallyBoundedPoints {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : SupplementaryConditions.HomogeneousSelfMap K N e) (ε : ℝ) : Set (CoordSpace K N) :=
  {x | x ≠ 0 ∧ ∃ C : ℝ, ∀ n, ht (f.act2^[n] x) ≤ ε * (e : ℝ) ^ n + C}
def restrictTo : Prop := ∀ N (f : ProjectiveSelfMap N) (q : P N), 2 ≤ f.d → Prime q → CoordDual q → Invariant2 f q → q.IsHomogeneous 1
def birationalDegreeOne : Prop := ∀ N (f f' : ProjectiveSelfMap N) (G H : Fin (N + 1) → P N) (l M : P N) (e e' s : ℕ) (a c : Qbar), s < f.d →
  s + 1 = e * e' → a ≠ 0 → c ≠ 0 → Prime l → l.IsHomogeneous 1 → Invariant2 f l → M.IsHomogeneous s →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → Function.Injective (bind₁ G) → (∃ i, ¬ l ∣ G i) →
  (∀ i, bind₁ G (H i) = C a * l ^ s * X i) → bind₁ G M = (C a * l ^ s) ^ e → (∀ i, bind₁ G (f'.F i) = C c * f.pull (G i)) → e = 1
def uniformLevelBound : Prop := ∀ N (f f' : ProjectiveSelfMap N) (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → 2 ≤ f.d → f'.d = f.d → IsBirationalOfDegree k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → IsScaledLinearChange γ ∨ HasTwoInvariantCurves f
def UniformLevelBoundOfBirationalDegreeOne : Prop := restrictTo → birationalDegreeOne → uniformLevelBound
def GeneralPositionBoundOfExplicitAbc : Prop := ∀ N, ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.HomogeneousSelfMap K N δ) (σ : K →+* Qbar)
  (g : ProjectiveSelfMap N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → HasTwoInvariantCurves g → c * finrank ℚ K * ε ≤ 1 →
    ¬ GeneralPosition2 (c * finrank ℚ K ^ c) (asymptoticallyBoundedPoints f ε)
def exceptionalHeightReduction : Prop := restrictTo → BoundedOrbitsDegenerate → GeneralPositionBoundOfExplicitAbc
def boundedCommonFieldExtension (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : SupplementaryConditions.HomogeneousSelfMap K N s)
  (X Y : Set (CoordSpace K N)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + logDiscr K) ≤ U → Φ.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y →
    ∃ u : GL (Fin (N + 1)) K, IsAdapted b X fun x => ht (u.1.mulVec x) ≤ η * U
def BoundedCommonFieldExtensionCriterion : Prop := derivationHeightEstimate → ∀ N, 1 ≤ N → boundedCommonFieldExtension N
def UniformBoundStatement6 : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.HomogeneousSelfMap K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ GeneralPosition2 (c * finrank ℚ K ^ κ) (asymptoticallyBoundedPoints f ε)
def GeneralPositionBoundFromUniformBounds : Prop := BoundedOrbitsDegenerate → (∀ N, OrbitRigidity N) → uniformLevelBound → GeneralPositionBoundOfExplicitAbc → (∀ N, 1 ≤ N → boundedCommonFieldExtension N) → UniformBoundStatement6
def ConsequencesOfGeneralPositionBound : Prop := UniformBoundStatement6 → SmallPointCountBound ∧ UniformPreperiodicHypersurface

end
end SupportingContext
