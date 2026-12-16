/- Reading edition
Defines quantitative general position and height reduction hypotheses and specifies how
they yield vanishing polynomials, canonical height gaps and projective point counts.
-/

import P.AdditionalResults.I.IteratedSquaringBounds
import P.AdditionalResults.D.DegreeBalanceHeightReductionChain
import P.AdditionalResults.P.PreperiodicCurveChainReductions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences
open MvPolynomial Module Matrix ArithmeticBackground SupplementaryConditions SupplementaryConditions.L SupplementaryConditions.C SupportingContext.DegreeBalance
open SupportingContext (asymptoticallyBoundedPoints)
noncomputable section

def HighDegreeGeneralPositionObstruction : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, c ≤ 2 ^ (N + 1) * (9 + 18 * N) + 329 * (N + 1) ^ 2 ∧
  ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : SupplementaryConditions.HomogeneousSelfMap K N s) (X Y : Set (CoordSpace K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y → ¬ GeneralPosition2 (c * s ^ c) X
def ChainEmbeddingDiscriminantBound (N : ℕ) : Prop := ∃ L k c : ℕ, L + k + c ≤ Q.T (185 + 20 * N) N ∧
  ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, SupplementaryConditions.HomogeneousSelfMap K N (e j)) (X : ℕ → Set (CoordSpace K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).MapsToProj (X j) (X (j + 1))) → (∀ j ≤ L, ActiveKeysBounded U (X j)) →
  ∃ thetaChar : (K →+* Qbar) → (K →+* Qbar) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', thetaChar σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      logDiscr K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', thetaChar σ σ' → ∃ γ : Fin (N + 1) → ProjPolynomial Qbar N, IsBirationalOfDegree (W ^ k) γ ∧
      IsAdapted (W ^ k) (X 0) fun x => ∃ a : Qbar, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def EmbeddedSmallPointObstruction : Prop := ∀ N, ∃ c ≤ Q.T 20 N, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.HomogeneousSelfMap K N δ) (σ : K →+* Qbar)
  (g : ProjectiveSelfMap N) (ε : ℝ), g.d = δ → (∀ i, g.F i = map σ (f.F i)) → HasTwoInvariantCurves g → c * finrank ℚ K * ε ≤ 1 →
    ¬ GeneralPosition2 (c * finrank ℚ K ^ c) (asymptoticallyBoundedPoints f ε)
def LinearHeightReduction (N : ℕ) : Prop := ∀ η : ℝ, 0 < η → ∀ s : ℕ, 2 ≤ s → 100 * (N + 1) * 2 ^ N ≤ s * η → ∃ b ≤ slotDegree (T 40 (N + s)) 1,
  ∀ (K : Type) [Field K] [NumberField K] (Φ : SupplementaryConditions.HomogeneousSelfMap K N s)
  (X Y : Set (CoordSpace K N)) (U : ℝ), b * (finrank ℚ K : ℝ) * (1 + logDiscr K) ≤ U → Φ.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y →
    ∃ u : GL (Fin (N + 1)) K, IsAdapted b X fun x => ht (u.1.mulVec x) ≤ η * U
def SmallPointGeneralPositionObstruction : Prop := ∀ N δ, 1 ≤ N → 2 ≤ δ → ∃ c ≤ slotDegree (T 80 (N + δ)) 1, ∃ κ ≤ Q.T (195 + 20 * N) N,
  ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.HomogeneousSelfMap K N δ) (ε : ℝ),
  (c * finrank ℚ K ^ κ : ℕ) * ε ≤ 1 → ¬ GeneralPosition2 (c * finrank ℚ K ^ κ) (asymptoticallyBoundedPoints f ε)
def ChainHeightNormalization : Prop := ∀ q, ∃ (lam : ℝ) (c κ : ℕ), c ≤ T 800 q ∧ κ ≤ Q.T 228 q ∧ κ ≤ c ∧ 2 ≤ lam ^ κ ∧ 1 < lam ∧
  ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : ImportedChain K q (c * finrank ℚ K ^ κ) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, ActiveKeysBounded H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ κ * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def BoundedChainsFromApproxPrimeShifts : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, q + c ≤ Q.T 4 δ ∧ ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition2 D {x : CoordSpace K 2 | x ≠ 0 ∧ f.FrameReduction x} → (∀ P ∈ S, f.IsPeriodic3 P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : ImportedChain K q n T, ∀ ν ≤ T, ActiveKeysBounded H₀ (C.Y ν)
def OrbitReindexingFromDegeneracy : Prop := ∀ δ (δ0 : 0 < δ), ∃ c ≤ Q.T 2 δ, ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (D : ℕ) (x : CoordSpace K 2),
  x ≠ 0 → ¬ f.FrameReduction x → ¬ GeneralPosition2 D {y | ∃ j ≤ c * D ^ c, y = f.act2^[j] x} → Nonempty (MassReindexing f δ0 D (c * D ^ c) x)
def FiniteSystemEpsilonLowerBound : Prop := ∀ δ, 2 ≤ δ → ∃ c ≤ T 850 δ, ∃ κ ≤ Q.T 230 δ,
  ∀ (K : Type) [Field K] [NumberField K] (σ : Type) [Finite σ] (hxPolar : σ → σ) (e m : σ → ℕ)
  (ψ : ∀ s, SupplementaryConditions.HomogeneousSelfMap K 1 (e s)) (D : ℕ) (ε : ℝ), (∃ s₀, ∀ s, ∃ j ≤ D, hxPolar^[j] s₀ = s) →
  (∀ s, 0 < m s ∧ m s ≤ D ∧ e s ≤ δ ^ 2 ∧ e s * m (hxPolar s) = δ * m s) →
  (∀ s, GeneralPosition2 (c * finrank ℚ K ^ κ) (smallOrbitHeightSet (exponent_arith_bound hxPolar ψ) δ s ε)) → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * D)) * ε
def MassReindexingLowerBound : Prop := ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∃ c ≤ T 880 δ, ∃ κ ≤ Q.T 231 δ,
  ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (D a : ℕ)
  (x : CoordSpace K 2) (ε : ℝ) (Z : MassReindexing f δ0 D a x), ¬ f.FrameReduction x → x ∈ asymptoticallyBoundedPoints f.toHomogeneousSelfMap2 ε → (∀ s, ¬ NoSimplePole (Z.C s)) →
    1 ≤ (δ : ℝ) ^ (a + c * (finrank ℚ K * D) ^ κ) * ε
def FixedPlaceEpsilonLowerBound : Prop := ∃ c ≤ slotDegree (T 81 5) 1, ∃ κ ≤ Q.T 216 1,
  ∀ δ (δ0 : 0 < δ), 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (P : CoordinateFamily (PrimeFieldClosure K) 2)
  (O : IndexSet (PrimeFieldClosure K) P.Φ) (z : P.Φ) (x : CoordSpace K 2) (ε : ℝ), Over (planeMapOverAlgebraicClosure f δ0) P P → sectionDefect P → NoSimplePole P → Invariant2 P O → FiniteCoords P O z →
    O.orthogonalCore P.y (up x) → ¬ f.FrameReduction x → x ∈ asymptoticallyBoundedPoints f.toHomogeneousSelfMap2 ε → 1 ≤ (δ : ℝ) ^ (c * (finrank ℚ K * P.e) ^ κ) * ε
def BoundedChainOrAlternative : Prop := ∀ δ b, 2 ≤ δ → ∃ c ≤ T 58 (δ + b), ∀ (K : Type) [Field K] [NumberField K] (f : SupplementaryConditions.ProjectiveEndomorphism K δ) (σ : K →+* Qbar)
  (D n J : ℕ) (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition2 D {x : CoordSpace K 2 | x ≠ 0 ∧ f.FrameReduction x} → (∀ P ∈ S, f.FrameReduction P.rep) →
  c * ((finrank ℚ K + D + n) * δ ^ J) ^ 65536 < S.card →
    (∃ H₀ : ℝ, ∀ T, ∃ C : ImportedChain K (δ ^ 2) n T, ∀ ν ≤ T, ActiveKeysBounded H₀ (C.Y ν)) ∨ Nonempty (PreperiodicCurveChain f σ b D n J)
def ParametrizedHeightDescent : Prop := ∃ c ≤ T 60 0, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* Qbar) (m : ℕ) (C : ParametrizedPlaneCurve σ m) (X : Set (CoordSpace K 1))
  (g : GL (Fin 3) Qbar) (U : ℝ), 1 ≤ U → GeneralPosition2 (c * m ^ c) X → (∀ t ∈ X, BoundContext.algebraicTupleLogHeight (g.1 *ᵥ C.point2 (σ ∘ t)) ≤ U) →
    ∃ u : GL (Fin 2) K, ∀ t ∈ X, ht (u.1 *ᵥ t) ≤ c * ((finrank ℚ K : ℝ) * m) ^ c * U

def SmallPointObstructionFromEstimates : Prop := HighDegreeGeneralPositionObstruction → (∀ N, ChainEmbeddingDiscriminantBound N) → EmbeddedSmallPointObstruction → (∀ N, 1 ≤ N → LinearHeightReduction N) → SmallPointGeneralPositionObstruction
def VanishingFromSmallPointObstruction : Prop := SmallPointGeneralPositionObstruction → SmallPointCountBound ∧ UniformPreperiodicHypersurface
def ChainNormalizationFromEstimates : Prop := HighDegreeGeneralPositionObstruction → ChainEmbeddingDiscriminantBound 1 → ChainHeightNormalization
def HeightGapFromChainNormalization : Prop := SmallPointGeneralPositionObstruction → ChainHeightNormalization → LowerHeightBound
def ApproxPrimeShiftBoundFromChains : Prop := SmallPointGeneralPositionObstruction → BoundedChainsFromApproxPrimeShifts → ChainHeightNormalization → ApproxPrimeShiftPointCountBound
def UniformPointBoundFromChains : Prop := SmallPointGeneralPositionObstruction → BoundedChainOrAlternative → ChainHeightNormalization → Uniform3

end
end SupplementaryConsequences
