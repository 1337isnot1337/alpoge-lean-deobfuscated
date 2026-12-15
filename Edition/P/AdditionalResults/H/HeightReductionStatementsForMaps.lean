/- Reading edition
Defines projective coordinate spaces, homogeneous maps without common zeros, heights,
general position, and chains of maps, then states the propositions and implications
forming a reduction scheme for height bounds.
-/

import P.AdditionalResults.P.PlaneDynamicsCountingConjectures
import P.AdditionalResults.O.OrbitZeroSetProgressionStatements
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions
open MvPolynomial Module ArithmeticBackground
noncomputable section

abbrev CoordSpace (K : Type) (N : ℕ) : Type := Fin (N + 1) → K
abbrev ProjPolynomial (K : Type) [Field K] (N : ℕ) : Type := MvPolynomial (Fin (N + 1)) K

structure HomogeneousSelfMap (K : Type) [Field K] (N e : ℕ) where
  F : Fin (N + 1) → ProjPolynomial K N
  hom : ∀ i, (F i).IsHomogeneous e
  hTrivialZero : ∀ x : CoordSpace (AlgebraicClosure K) N, (∀ i, aeval x (F i) = 0) → x = 0

variable {K : Type} [Field K] {N e : ℕ}
def HomogeneousSelfMap.act2 (f : HomogeneousSelfMap K N e) (x : CoordSpace K N) : CoordSpace K N := fun i => eval x (f.F i)
def ProjectiveEndomorphism.toHomogeneousSelfMap2 {δ : ℕ} (f : ProjectiveEndomorphism K δ) : HomogeneousSelfMap K 2 δ := ⟨f.F, f.hom, f.hTrivialZero⟩
def HomogeneousSelfMap.MapsToProj (f : HomogeneousSelfMap K N e) (X Y : Set (CoordSpace K N)) : Prop := ∀ x ∈ X, ∃ c : K, c ≠ 0 ∧ c • f.act2 x ∈ Y
def IsAdapted (k : ℕ) (X : Set (CoordSpace K N)) (p : CoordSpace K N → Prop) : Prop :=
  ∃ (G : ProjPolynomial K N) (m : ℕ), G ≠ 0 ∧ G.IsHomogeneous m ∧ m ≤ k ∧ ∀ x ∈ X, eval x G ≠ 0 → p x
def GeneralPosition2 (k : ℕ) (X : Set (CoordSpace K N)) : Prop := ¬ IsAdapted k X fun _ => False
def ht [NumberField K] (x : CoordSpace K N) : ℝ := Height.logHeight x / finrank ℚ K
def ActiveKeysBounded [NumberField K] (U : ℝ) (X : Set (CoordSpace K N)) : Prop := ∀ x ∈ X, x ≠ 0 ∧ ht x ≤ U
def IsBirationalOfDegree (k : ℕ) (γ : Fin (N + 1) → ProjPolynomial K N) : Prop := ∃ (m m' : ℕ) (γ' : Fin (N + 1) → ProjPolynomial K N) (M : ProjPolynomial K N), m ≤ k ∧
  (∀ i, (γ i).IsHomogeneous m) ∧ (∀ i, (γ' i).IsHomogeneous m') ∧ M ≠ 0 ∧ ∀ i, bind₁ γ (γ' i) = M * X i
def IsScaledLinearChange (γ : Fin (N + 1) → ProjPolynomial K N) : Prop :=
  ∃ (A : GL (Fin (N + 1)) K) (h : ProjPolynomial K N), ∀ i, γ i = h * ∑ j, C (A.1 i j) * X j
def logDiscr (K : Type) [Field K] [NumberField K] : ℝ := Real.log |(NumberField.discr K : ℝ)|

def BoundedOrbitsDegenerate : Prop := ∀ N, 1 ≤ N → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (s : ℕ) (Φ : HomogeneousSelfMap K N s) (X Y : Set (CoordSpace K N))
  (U : ℝ), 1 ≤ U → c * finrank ℚ K * U ≤ s → Φ.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y → ¬ GeneralPosition2 (c * s ^ c) X
def OrbitRigidity (N : ℕ) : Prop := ∃ L k c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (W : ℕ) (U : ℝ) (e : ℕ → ℕ)
  (f : ∀ j, HomogeneousSelfMap K N (e j)) (X : ℕ → Set (CoordSpace K N)), c * finrank ℚ K ^ c ≤ W → (W : ℝ) ^ k ≤ U →
  (∀ j < L, W ≤ e j ∧ e j ≤ W ^ 2 ∧ (f j).MapsToProj (X j) (X (j + 1))) → (∀ j ≤ L, ActiveKeysBounded U (X j)) →
  ∃ thetaChar : (K →+* Qbar) → (K →+* Qbar) → Prop,
    (∀ K₁ : IntermediateField ℚ K, (∀ σ σ', thetaChar σ σ' → ∀ a ∈ K₁, σ a = σ' a) →
      logDiscr K₁ ≤ c * (finrank ℚ K : ℝ) ^ c * (U / W + (W : ℝ) ^ k)) ∧
    ∀ σ σ', thetaChar σ σ' → ∃ γ : Fin (N + 1) → ProjPolynomial Qbar N, IsBirationalOfDegree (W ^ k) γ ∧
      IsAdapted (W ^ k) (X 0) fun x => ∃ a : Qbar, a ≠ 0 ∧ ∀ i, eval (σ ∘ x) (γ i) = a * σ' (x i)
def birationalLineIsLinear : Prop := ∀ (k : ℕ) (γ : Fin 2 → ProjPolynomial Qbar 1), IsBirationalOfDegree k γ → IsScaledLinearChange γ
def GaloisAnnihilatorHeightBound : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K δ),
  ¬ GeneralPosition2 (c * finrank ℚ K ^ κ) {x : CoordSpace K 2 | x ≠ 0 ∧ f.FrameReduction x} ∨ ∀ (σ σ' : K →+* Qbar) (k : ℕ) (γ : Fin 3 → ProjPolynomial Qbar 2), IsBirationalOfDegree k γ →
    (∀ i j, bind₁ (fun l => map σ (f.F l)) (γ i) * bind₁ γ (map σ' (f.F j)) =
      bind₁ (fun l => map σ (f.F l)) (γ j) * bind₁ γ (map σ' (f.F i))) → IsScaledLinearChange γ
def boundedCommonFieldExtension : Prop := ∀ η : ℝ, 0 < η → ∃ s₀, ∀ s ≥ s₀, ∃ b : ℕ, ∀ (K : Type) [Field K] [NumberField K] (Φ : HomogeneousSelfMap K 2 s)
  (X Y : Set (CoordSpace K 2)) (U : ℝ), b * (finrank ℚ K : ℝ) ^ b * (1 + logDiscr K) ≤ U → Φ.MapsToProj X Y → ActiveKeysBounded U X → ActiveKeysBounded U Y →
    ∃ u : GL (Fin 3) K, IsAdapted b X fun x => ht (u.1.mulVec x) ≤ η * U
structure ImportedChain (K : Type) [Field K] (q n T : ℕ) where
  e : ℕ → ℕ
  ψ : ∀ ν, HomogeneousSelfMap K 1 (e ν)
  Y : ℕ → Set (CoordSpace K 1)
  deg : ∀ ν < T, 2 ≤ e ν ∧ e ν ≤ q
  maps : ∀ ν < T, (ψ ν).MapsToProj (Y ν) (Y (ν + 1))
  gen : ∀ ν ≤ T, GeneralPosition2 n (Y ν)
def chainHeightDecay : Prop := ∀ q, ∃ (lam : ℝ) (c : ℕ), 1 < lam ∧ ∀ (K : Type) [Field K] [NumberField K] (T : ℕ)
  (C : ImportedChain K q (c * finrank ℚ K ^ c) T) (H₀ : ℝ), 1 ≤ H₀ → (∀ ν ≤ T, ActiveKeysBounded H₀ (C.Y ν)) →
    ∃ (H : ℝ) (u : ℕ → GL (Fin 2) K), 1 ≤ H ∧ H * lam ^ T ≤ c * (finrank ℚ K : ℝ) ^ c * H₀ ∧
      ∀ ν ≤ T, ∀ x ∈ C.Y ν, ht ((u ν).1.mulVec x) ≤ lam ^ ν * H
def chainFromManyPoints : Prop := ∀ δ, 2 ≤ δ → ∃ q c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K δ) (D n : ℕ)
  (S : Finset (Projectivization K (Fin 3 → K))), ¬ GeneralPosition2 D {x : CoordSpace K 2 | x ≠ 0 ∧ f.FrameReduction x} → (∀ P ∈ S, f.IsPeriodic3 P.rep) →
  c * (D + n + 1) ^ c < S.card → ∃ H₀ : ℝ, ∀ T, ∃ C : ImportedChain K q n T, ∀ ν ≤ T, ActiveKeysBounded H₀ (C.Y ν)

def OnCurveStatement : Prop := BoundedOrbitsDegenerate → OrbitRigidity 2 → GaloisAnnihilatorHeightBound → boundedCommonFieldExtension → ReducedLocusInCurve
def secondReduction : Prop := ReducedLocusInCurve → chainFromManyPoints → chainHeightDecay → ApproxPrimeShiftPointCountBound

end
end SupplementaryConditions
