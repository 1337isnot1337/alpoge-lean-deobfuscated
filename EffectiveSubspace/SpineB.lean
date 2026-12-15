import EffectiveSubspace.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.ConvexBody

/-!
# Spine B: Geometry-of-Numbers Successive Minima Pipeline and Computable Bounds

Reading edition of project 11:
- `P.M77914` (lines 11–88): adelic matrix frames, lattices, weighted sup-norms, successive minima
  bases, compound matrices, Plücker coordinates, subspace heights, and exceptional subspaces
- `P.M30141` (lines 10–175): geometry-of-numbers pipeline specifications (`SuccessiveMinimaExists`,
  `SuccessiveMinimaProductBound`, `IntegralApproximationBound`, `PerturbedBasisBound`,
  `CompoundMatrixCauchyBinet`, determinant bounds, `PluckerDualBasisExists`,
  `SuccessiveMinimaGapHeightBound`, `GapHeightReduction`, `ExceptionalGapCriterion`,
  `SubspaceExplicitReduction`, Galois closure and rational descent reductions to
  `ArchimedeanExplicitReduction`)
- `P.M92319` (lines 9–32): bundled height and successive-minima monotonicity properties
  (`HeightAndMinimaProperties`)
- `P.M41242` (lines 6–17): explicit polynomial/exponential constant functions
  (`approxExpConst`, `perturbedBasisConst`, `exceptionalGapConst`, `augmentedProductConst`,
  `pointScalingConst`, `galoisDiscrConst`)
- `P.M07678` (lines 6–35): composed explicit subspace and archimedean bounds and their reduction
  theorems (`subspace_explicit_bound_of_specs`, `archimedean_explicit_bound_of_specs`)
- `P.M70091` (lines 11–176, with `P.M19983` computability helpers inlined): computability calculus
  and reductions of `SubspaceComputableBound` and `ArchimedeanComputableBound` to their input specs
- `P.M16428` (lines 10–96): decoupled subspace alternative and computable decoupled bound
  (`subspace_decoupled_of_alternative`, `subspace_decoupled_bound_of_specs`,
  `subspace_decoupled_computable_bound_of_specs`)
- `P.M05519` (lines 9–190): Minkowski primitive-element integral approximation bound
  (`integral_approximation_bound`)
-/

open scoped BigOperators
open Matrix Module NumberField

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Adelic Frames, Successive Minima, and Exterior Algebra (`P.M77914`) -/

section AdelicFrames

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M77914 · lines 11–20
structure AdelicFrame (K : Type) [Field K] [NumberField K] (n : ℕ) where
  T : Finset (FinitePlace K)
  inf : InfinitePlace K → Matrix (Fin n) (Fin n) K
  fin : FinitePlace K → Matrix (Fin n) (Fin n) K

def AdelicFrame.ofLinearForms {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) :
    AdelicFrame K n where
  T := T
  inf w := Matrix.of fun i j => L (fI w i) j
  fin v := Matrix.of fun i j => L (fF v i) j

-- Project 11 · P.M77914 · lines 22–49
def IntegralBoundedForms {R : ℕ} (L : Fin R → Fin n → K) (h₁ : ℝ) : Prop :=
  ∀ r j, IsIntegral ℤ (L r j) ∧ house (L r j) ≤ Real.exp h₁

def fieldHeightOverhead (K : Type) [Field K] [NumberField K] (h₁ : ℝ) : ℝ :=
  1 + h₁ + Real.log |(discr K : ℝ)|

def finitePlaceNorm (v : FinitePlace K) : ℝ :=
  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def adelicLattice (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ) : Set (Fin n → K) :=
  {z | (∀ j, IsIntegral ℤ (z j)) ∧
    ∀ v ∈ A.T, ∀ i, v ((A.fin v *ᵥ z) i) ≤ finitePlaceNorm v ^ (-(a v i : ℤ))}

def weightedSupNorm (A : AdelicFrame K n) (b : InfinitePlace K → Fin n → ℝ) (z : Fin n → K) : ℝ :=
  ⨆ w : InfinitePlace K, ⨆ i : Fin n, Real.exp (-b w i) * w ((A.inf w *ᵥ z) i)

def adelicLogVolume (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) : ℝ :=
  (∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, b w i) -
    ∑ v ∈ A.T, ∑ i, (a v i : ℝ) * Real.log (finitePlaceNorm v)

def prefixSpan (x : Fin n → Fin n → K) (k : ℕ) : Submodule K (Fin n → K) :=
  Submodule.span K (x '' {j | j.val < k})

def SuccessiveMinimaBasis (A : AdelicFrame K n) (a : FinitePlace K → Fin n → ℕ)
    (b : InfinitePlace K → Fin n → ℝ) (x : Fin n → Fin n → K) (lam : Fin n → ℝ) : Prop :=
  LinearIndependent K x ∧ ∀ k, x k ∈ adelicLattice A a ∧ lam k = weightedSupNorm A b (x k) ∧
    ∀ z ∈ adelicLattice A a, z ∉ prefixSpan x k.val → lam k ≤ weightedSupNorm A b z

def prefixVectors (x : Fin n → Fin n → K) (k : ℕ) (hk : k ≤ n) : Fin k → Fin n → K :=
  fun a => x (Fin.castLE hk a)

-- Project 11 · P.M77914 · lines 51–88
abbrev SubsetCard (n s : ℕ) := {I : Finset (Fin n) // I.card = s}

def subsetCardEquiv (n s : ℕ) : SubsetCard n s ≃ Fin (n.choose s) :=
  Fintype.equivFinOfCardEq (by rw [Fintype.card_finset_len, Fintype.card_fin])

def subsetEmb (n s : ℕ) (I : Fin (n.choose s)) : Fin s → Fin n :=
  ((subsetCardEquiv n s).symm I).1.orderEmbOfFin ((subsetCardEquiv n s).symm I).2

def compoundMatrix {R : Type} [CommRing R] (s : ℕ) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n.choose s)) (Fin (n.choose s)) R :=
  fun I J => (M.submatrix (subsetEmb n s I) (subsetEmb n s J)).det

def pluckerCoords {R : Type} [CommRing R] {s : ℕ} (u : Fin s → Fin n → R) : Fin (n.choose s) → R :=
  fun I => (Matrix.of fun a b => u b (subsetEmb n s I a)).det

def subspaceBasis (U : Submodule K (Fin n → K)) : Fin (Module.finrank K U) → Fin n → K :=
  fun j => ((Module.finBasisOfFinrankEq K U rfl j : U) : Fin n → K)

def subspaceHeight (U : Submodule K (Fin n → K)) : ℝ :=
  affineHeight (pluckerCoords (subspaceBasis U))

def frameMinorVector {R k : ℕ} (L : Fin R → Fin n → K) (J : Fin k → Fin R) : Fin (n.choose k) → K :=
  pluckerCoords fun a => L (J a)

def orthFrameMinorSubmodule {R k : ℕ} (L : Fin R → Fin n → K) (om : Fin (n.choose k) → K) :
    Submodule K (Fin (n.choose k) → K) where
  carrier := {w | ∀ J : Fin k → Fin R, frameMinorVector L J ⬝ᵥ om = 0 → frameMinorVector L J ⬝ᵥ w = 0}
  add_mem' := by
    intro p q hp hq J hJ
    simp [dotProduct_add, hp J hJ, hq J hJ]
  zero_mem' := by
    intro J _
    simp
  smul_mem' := by
    intro t p hp J hJ
    simp [dotProduct_smul, hp J hJ]

def IsExceptionalSubspace {R : ℕ} (L : Fin R → Fin n → K) (T : Submodule K (Fin n → K)) : Prop :=
  T ≠ ⊥ ∧ T ≠ ⊤ ∧
    orthFrameMinorSubmodule L (pluckerCoords (subspaceBasis T)) =
      Submodule.span K {pluckerCoords (subspaceBasis T)}

end AdelicFrames

/-! ## Geometry-of-Numbers and Subspace Reduction Specs (`P.M30141`) -/

-- Project 11 · P.M30141 · lines 10–51
def SuccessiveMinimaExists : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
    (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ),
        SuccessiveMinimaBasis (AdelicFrame.ofLinearForms L T fI fF) a b x lam

def TriangularPermBound : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def SuccessiveMinimaProductBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntegralBoundedForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ),
      SuccessiveMinimaBasis (AdelicFrame.ofLinearForms L T fI fF) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b| ≤
        C n R d * fieldHeightOverhead K h₁

def IntegralApproximationBound (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def PerturbedBasisBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntegralBoundedForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ),
      SuccessiveMinimaBasis (AdelicFrame.ofLinearForms L T fI fF) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ adelicLattice (AdelicFrame.ofLinearForms L T fI fF) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j,
          Real.exp (-b w (π w i)) *
              w (((AdelicFrame.ofLinearForms L T fI fF).inf w *ᵥ g j) (π w i)) ≤
            Real.exp (C n R d * fieldHeightOverhead K h₁) * min (lam i) (lam j)

-- Project 11 · P.M30141 · lines 52–100
def CompoundMatrixCauchyBinet : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    compoundMatrix s (M * N) = compoundMatrix s M * compoundMatrix s N ∧
      compoundMatrix s (1 : Matrix (Fin n) (Fin n) A) = 1 ∧
      ∀ u : Fin s → Fin n → A, pluckerCoords (fun b => M *ᵥ u b) = compoundMatrix s M *ᵥ pluckerCoords u

def DetMinRowColBound : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def UltrametricDetBound : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def PluckerDualBasisExists : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K)
      (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → K),
      ξ ≠ 0 ∧ affineHeight ξ = affineHeight (pluckerCoords (prefixVectors u k hk.le)) ∧
      LinearIndependent K y ∧ (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ hJ : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = pluckerCoords (fun a : Fin (n - k) => u (J.orderEmbOfFin hJ a))

def SuccessiveMinimaGapHeightBound (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntegralBoundedForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ),
      SuccessiveMinimaBasis (AdelicFrame.ofLinearForms L T fI fF) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (fieldHeightOverhead K h₁ + Real.log (placeNormProduct T) + S₀) ≤ h →
      affineHeight (pluckerCoords (prefixVectors x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def gapHeightConst (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₄ : ℕ → ℕ → ℕ → ℕ)
    (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + C₄ n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, bound (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def GapHeightReduction : Prop :=
  ∀ (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₄ : ℕ → ℕ → ℕ → ℕ),
    IntegralOrthogonalVectorBound bound → SuccessiveMinimaProductBound C₃ →
    PerturbedBasisBound C₄ → CompoundMatrixCauchyBinet → DetMinRowColBound → UltrametricDetBound →
    PluckerDualBasisExists → SuccessiveMinimaGapHeightBound (gapHeightConst bound C₃ C₄)

-- Project 11 · P.M30141 · lines 102–146
def ExceptionalGapCriterion (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntegralBoundedForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ),
      SuccessiveMinimaBasis (AdelicFrame.ofLinearForms L T fI fF) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * affineHeight (pluckerCoords (prefixVectors x k hk.le)) +
          C n R d * fieldHeightOverhead K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      orthFrameMinorSubmodule L (pluckerCoords (prefixVectors x k hk.le)) =
        Submodule.span K {pluckerCoords (prefixVectors x k hk.le)}

def ExceptionalSubspaceHeightBound : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    IntegralBoundedForms L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), IsExceptionalSubspace L T →
      subspaceHeight T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def SubspaceOrthogonalVectorBound : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ affineHeight y ≤ subspaceHeight T

def ClearFormDenominatorsBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      IntegralBoundedForms (fun r j => (m r : K) * L r j) (C n R d * (1 + listHeight L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + listHeight L)

def IntegralPointScalingBound (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K,
        infiniteNorm w (μ • x) ≤ Real.exp (affineHeight x + C d * (1 + Real.log |(discr K : ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x)

def subspaceBoundFn (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (Cₚ : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + Cₚ d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def SubspaceExplicitReduction : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ),
    SuccessiveMinimaExists → SuccessiveMinimaProductBound C₃ → ExceptionalGapCriterion C₇ →
    ExceptionalSubspaceHeightBound → SubspaceOrthogonalVectorBound →
    ClearFormDenominatorsBound Cₛ → IntegralPointScalingBound Cₚ →
    SuccessiveMinimaGapHeightBound G → SubspaceExplicitBound (subspaceBoundFn G C₃ C₇ Cₛ Cₚ)

-- Project 11 · P.M30141 · lines 148–175
def GaloisClosureBound (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def HeightEmbeddingInvariance : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affineHeight (fun i => ι (x i)) = affineHeight x

def HeightAutomorphismInvariance : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    affineHeight (fun i => g (x i)) = affineHeight x

def RationalDescentBound : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (intSupNorm z) ≤ (Module.finrank ℚ M : ℝ) * affineHeight y + Real.log (Module.finrank ℚ M)

def archimedeanBoundFn (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e t) +
    d.factorial + 1

def ArchimedeanExplicitReduction : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ),
    SubspaceExplicitBound A → GaloisClosureBound C → HeightEmbeddingInvariance →
    HeightAutomorphismInvariance → RationalDescentBound →
    ArchimedeanExplicitBound (archimedeanBoundFn A C)

/-! ## Bundled Height and Minima Properties (`P.M92319`) -/

-- Project 11 · P.M92319 · lines 9–32
def HeightAndMinimaProperties : Prop :=
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (μ : K), μ ≠ 0 →
      affineHeight (μ • x) = affineHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R) (x : Fin n → K) (μ : K), μ ≠ 0 →
      leftHandSide L T fI fF (μ • x) = leftHandSide L T fI fF x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
      0 < relativeLogHeight x ∧ 0 ≤ affineHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (m n : ℕ) (x : Fin n → K) (e : Fin m ↪ Fin n),
      (fun i => x (e i)) ≠ 0 → affineHeight (fun i => x (e i)) ≤ affineHeight x) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K) (h : ℝ), x ≠ 0 →
      (∀ j, IsIntegral ℤ (x j)) → (∀ j, house (x j) ≤ Real.exp h) → affineHeight x ≤ h) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K) (r : Fin R),
      L r ≠ 0 → affineHeight (L r) ≤ formHeight (L r) ∧ formHeight (L r) ≤ listHeight L) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)), 0 ≤ Real.log |(discr K : ℝ)| ∧ 0 ≤ Real.log (placeNormProduct T) ∧
      0 ≤ listHeight L ∧ 1 ≤ subspaceOverhead L T) ∧
  (∀ (K : Type) [Field K] [NumberField K] (n R : ℕ) (L : Fin R → Fin n → K)
      (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
      ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
        (x : Fin n → Fin n → K) (lam : Fin n → ℝ),
        SuccessiveMinimaBasis (AdelicFrame.ofLinearForms L T fI fF) a b x lam →
        (∀ k, 0 < lam k) ∧ Monotone lam)

/-! ## Explicit Constants (`P.M41242`) -/

-- Project 11 · P.M41242 · lines 6–17
def approxExpConst (d : ℕ) : ℕ := 2 * d * (d + 1)

def perturbedBasisConst (C : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ := fun n _ d => 2 ^ n * n + n ^ 2 + n * C d

def exceptionalGapConst (n R d : ℕ) : ℕ := 6 * ((n + 1) ^ 2 * (d + 1) ^ 2 * (R ^ n + d + 2))

def augmentedProductConst (C₃ : ℕ → ℕ → ℕ → ℕ) (n R d : ℕ) : ℕ :=
  n * C₃ n R d + 16 * (R ^ n + 1) * 2 ^ n * (n + 1) ^ 3

def pointScalingConst (d : ℕ) : ℕ := 2 * d + 2

def galoisDiscrConst (d : ℕ) : ℕ := 2 * d.factorial ^ 2 + 2 * d.factorial * d ^ 2 * (d + 2)

/-! ## Composed Explicit Bounds (`P.M07678`) -/

-- Project 11 · P.M07678 · lines 6–12
def composedSubspaceBound (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (Cₚ : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  subspaceBoundFn (gapHeightConst bound C₃ C₄) C₃ C₇ Cₛ Cₚ

def composedArchimedeanBound (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (Cₚ C_G : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  archimedeanBoundFn (composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ) C_G

-- Project 11 · P.M07678 · lines 14–35
theorem subspace_explicit_bound_of_specs {bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hOrth : IntegralOrthogonalVectorBound bound) (hGapRed : GapHeightReduction)
    (hSubRed : SubspaceExplicitReduction) (hMin : SuccessiveMinimaExists)
    (hProd : SuccessiveMinimaProductBound C₃) (hPert : PerturbedBasisBound C₄)
    (hCB : CompoundMatrixCauchyBinet) (hDetInf : DetMinRowColBound) (hDetFin : UltrametricDetBound)
    (hDual : PluckerDualBasisExists) (hGap : ExceptionalGapCriterion C₇)
    (hExc : ExceptionalSubspaceHeightBound) (hOrthVec : SubspaceOrthogonalVectorBound)
    (hClear : ClearFormDenominatorsBound Cₛ) (hScale : IntegralPointScalingBound Cₚ) :
    SubspaceExplicitBound (composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ) :=
  hSubRed _ C₃ C₇ Cₛ Cₚ hMin hProd hGap hExc hOrthVec hClear hScale
    (hGapRed bound C₃ C₄ hOrth hProd hPert hCB hDetInf hDetFin hDual)

theorem archimedean_explicit_bound_of_specs {bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ C_G : ℕ → ℕ}
    (hOrth : IntegralOrthogonalVectorBound bound) (hGapRed : GapHeightReduction)
    (hSubRed : SubspaceExplicitReduction) (hMin : SuccessiveMinimaExists)
    (hProd : SuccessiveMinimaProductBound C₃) (hPert : PerturbedBasisBound C₄)
    (hCB : CompoundMatrixCauchyBinet) (hDetInf : DetMinRowColBound) (hDetFin : UltrametricDetBound)
    (hDual : PluckerDualBasisExists) (hGap : ExceptionalGapCriterion C₇)
    (hExc : ExceptionalSubspaceHeightBound) (hOrthVec : SubspaceOrthogonalVectorBound)
    (hClear : ClearFormDenominatorsBound Cₛ) (hScale : IntegralPointScalingBound Cₚ)
    (hArchRed : ArchimedeanExplicitReduction) (hGal : GaloisClosureBound C_G)
    (hEmb : HeightEmbeddingInvariance) (hAut : HeightAutomorphismInvariance)
    (hDesc : RationalDescentBound) :
    ArchimedeanExplicitBound (composedArchimedeanBound bound C₃ C₄ C₇ Cₛ Cₚ C_G) :=
  hArchRed _ C_G
    (subspace_explicit_bound_of_specs hOrth hGapRed hSubRed hMin hProd hPert hCB hDetInf hDetFin hDual
      hGap hExc hOrthVec hClear hScale)
    hGal hEmb hAut hDesc

/-! ## Computability Calculus and Computable Bounds (`P.M70091`, `P.M19983`) -/

section ComputabilityCalculus

variable {α : Type} [Primcodable α]

-- Project 11 · P.M19983 · lines 11–17 (inlined helpers)
private theorem computable_nat_add {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_nat_mul {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_nat_pow {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_nat_const (c : ℕ) : Computable fun _ : α => c := Computable.const c

-- Project 11 · P.M70091 · lines 11–58
theorem computable_sub {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a - g a :=
  Primrec.nat_sub.to_comp.comp hf hg

theorem computable_div {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a / g a :=
  Primrec.nat_div.to_comp.comp hf hg

theorem factorial_eq_natRec (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y IH => (y + 1) * IH) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

theorem computable_factorial {f : α → ℕ} (hf : Computable f) : Computable fun a => (f a).factorial :=
  (Computable.nat_rec (σ := ℕ) (h := fun _ p => (p.1 + 1) * p.2) hf (Computable.const 1)
    (computable_nat_mul (computable_nat_add (Computable.fst.comp Computable.snd) (computable_nat_const 1))
      (Computable.snd.comp Computable.snd)).to₂).of_eq fun a => (factorial_eq_natRec (f a)).symm

theorem sum_range_eq_natRec (F : ℕ → ℕ) (m : ℕ) :
    ∑ k ∈ Finset.range m, F k = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + F y) m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]

theorem computable_sum_range {m : α → ℕ} {F : α → ℕ → ℕ} (hm : Computable m) (hF : Computable₂ F) :
    Computable fun a => ∑ k ∈ Finset.range (m a), F a k :=
  (Computable.nat_rec (σ := ℕ) (h := fun a p => p.2 + F a p.1) hm (Computable.const 0)
    (computable_nat_add (Computable.snd.comp Computable.snd)
      (hF.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq
    fun a => (sum_range_eq_natRec (F a) (m a)).symm

theorem computable_comp₃ {C : ℕ → ℕ → ℕ → ℕ} (hC : Computable fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2)
    {a b c : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c) :
    Computable fun x => C (a x) (b x) (c x) :=
  hC.comp (ha.pair (hb.pair hc))

theorem computable_comp₄ {C : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2)
    {a b c e : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) : Computable fun x => C (a x) (b x) (c x) (e x) :=
  hC.comp (ha.pair (hb.pair (hc.pair he)))

theorem computable_comp₅ {C : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    {a b c e f : α → ℕ} (ha : Computable a) (hb : Computable b) (hc : Computable c)
    (he : Computable e) (hf : Computable f) : Computable fun x => C (a x) (b x) (c x) (e x) (f x) :=
  hC.comp (ha.pair (hb.pair (hc.pair (he.pair hf))))

end ComputabilityCalculus

section ComputableBounds

variable {bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ C_G : ℕ → ℕ}

-- Project 11 · P.M70091 · lines 64–176
theorem computable_gapHeightConst {α : Type} [Primcodable α]
    (hbound : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    {n R d s u : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (hs : Computable s) (hu : Computable u) :
    Computable fun a => gapHeightConst bound C₃ C₄ (n a) (R a) (d a) (s a) (u a) := by
  have hsum : Computable fun a => ∑ k ∈ Finset.range (n a),
      bound ((n a).choose k) (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a) := by
    have hF : Computable fun p : α × ℕ =>
        bound ((n p.1).factorial / (p.2.factorial * (n p.1 - p.2).factorial)) (R p.1 ^ n p.1) (d p.1)
          (2 * (n p.1 + R p.1 + 1) * (s p.1 + 1) - 1) (u p.1) :=
      computable_comp₅ hbound
        (computable_div (computable_factorial (hn.comp Computable.fst))
          (computable_nat_mul (computable_factorial Computable.snd)
            (computable_factorial (computable_sub (hn.comp Computable.fst) Computable.snd))))
        (computable_nat_pow (hR.comp Computable.fst) (hn.comp Computable.fst)) (hd.comp Computable.fst)
        (computable_sub
          (computable_nat_mul
            (computable_nat_mul (computable_nat_const 2)
              (computable_nat_add (computable_nat_add (hn.comp Computable.fst) (hR.comp Computable.fst))
                (computable_nat_const 1)))
            (computable_nat_add (hs.comp Computable.fst) (computable_nat_const 1)))
          (computable_nat_const 1))
        (hu.comp Computable.fst)
    refine (computable_sum_range (F := fun a k => bound ((n a).factorial / (k.factorial * (n a - k).factorial))
      (R a ^ n a) (d a) (2 * (n a + R a + 1) * (s a + 1) - 1) (u a)) hn hF).of_eq fun a => ?_
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Nat.choose_eq_factorial_div_factorial (Nat.le_of_lt (Finset.mem_range.1 hk))]
  unfold gapHeightConst
  exact computable_nat_mul
    (computable_nat_mul
      (computable_nat_mul
        (computable_nat_mul
          (computable_nat_mul
            (computable_nat_add (computable_nat_add (computable_comp₃ h₃ hn hR hd) (computable_comp₃ h₄ hn hR hd))
              (computable_nat_const 1))
            (computable_nat_pow (computable_nat_add (computable_nat_add hn hR) (computable_nat_const 2))
              (computable_nat_const 2)))
          (computable_nat_add hd (computable_nat_const 1)))
        (computable_nat_add (computable_factorial hn) (computable_nat_const 1)))
      (computable_nat_add hs (computable_nat_const 1)))
    (computable_nat_add (computable_nat_const 1) hsum)

theorem computable_composedSubspaceBound {α : Type} [Primcodable α]
    (hbound : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hₛ : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hₚ : Computable Cₚ)
    {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R) (hd : Computable d)
    (ht : Computable t) :
    Computable fun a => composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ (n a) (R a) (d a) (t a) := by
  unfold composedSubspaceBound subspaceBoundFn
  have hG := computable_gapHeightConst hbound h₃ h₄ hn hR hd
    (computable_sub
      (computable_nat_mul (computable_nat_pow hn (computable_nat_const 2))
        (computable_nat_add ht (computable_nat_const 1)))
      (computable_nat_const 1))
    (computable_sub
      (computable_nat_mul
        (computable_nat_mul
          (computable_nat_mul (computable_nat_mul (computable_nat_const 2) (computable_nat_pow hR hn))
            (computable_nat_pow hn (computable_nat_const 2)))
          (computable_nat_add (computable_nat_add hn hR) (computable_nat_const 1)))
        (computable_nat_add ht (computable_nat_const 1)))
      (computable_nat_const 1))
  exact computable_nat_add
    (computable_nat_mul
      (computable_nat_mul
        (computable_nat_mul (computable_nat_mul (computable_nat_const 8) (computable_nat_pow hn (computable_nat_const 2)))
          (computable_nat_add ht (computable_nat_const 1)))
        (computable_nat_mul
          (computable_nat_mul
            (computable_nat_mul
              (computable_nat_mul
                (computable_nat_add
                  (computable_nat_add (computable_nat_add (computable_comp₃ h₃ hn hR hd) (computable_comp₃ h₇ hn hR hd))
                    (hₚ.comp hd))
                  (computable_nat_const 1))
                (computable_nat_add (computable_comp₃ hₛ hn hR hd) (computable_nat_const 1)))
              (computable_nat_add (computable_nat_add hn hR) (computable_nat_const 1)))
            (computable_nat_add hd (computable_nat_const 1)))
          (computable_nat_add (computable_nat_pow hR hn) (computable_nat_const 1))))
      (computable_nat_add hG (computable_nat_const 1)))
    (computable_nat_mul
      (computable_nat_mul (computable_nat_pow (computable_nat_const 4) hn) hn)
      (computable_nat_add
        (computable_nat_add (computable_nat_mul (computable_nat_const 2) (computable_comp₃ hₛ hn hR hd)) hn)
        (computable_nat_const 1)))

theorem computable_composedArchimedeanBound {α : Type} [Primcodable α]
    (hbound : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hₛ : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hₚ : Computable Cₚ)
    (hG : Computable C_G) {n R d t : α → ℕ} (hn : Computable n) (hR : Computable R)
    (hd : Computable d) (ht : Computable t) :
    Computable fun a => composedArchimedeanBound bound C₃ C₄ C₇ Cₛ Cₚ C_G (n a) (R a) (d a) (t a) := by
  unfold composedArchimedeanBound archimedeanBoundFn
  have hsum : Computable fun a => ∑ e ∈ Finset.range ((d a).factorial + 1),
      composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ (n a) (R a * e) e (t a) := by
    have hF : Computable fun p : α × ℕ =>
        composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ (n p.1) (R p.1 * p.2) p.2 (t p.1) :=
      computable_composedSubspaceBound hbound h₃ h₄ h₇ hₛ hₚ (hn.comp Computable.fst)
        (computable_nat_mul (hR.comp Computable.fst) Computable.snd) Computable.snd (ht.comp Computable.fst)
    exact computable_sum_range (F := fun a e => composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ (n a) (R a * e) e (t a))
      (computable_nat_add (computable_factorial hd) (computable_nat_const 1)) hF
  exact computable_nat_add
    (computable_nat_add
      (computable_nat_mul
        (computable_nat_mul (computable_factorial hd) (computable_nat_add (hG.comp hd) (computable_nat_const 1)))
        hsum)
      (computable_factorial hd))
    (computable_nat_const 1)

theorem subspace_computable_bound_of_specs
    (hbound : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hₛ : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hₚ : Computable Cₚ)
    (hOrth : IntegralOrthogonalVectorBound bound) (hGapRed : GapHeightReduction)
    (hSubRed : SubspaceExplicitReduction) (hMin : SuccessiveMinimaExists)
    (hProd : SuccessiveMinimaProductBound C₃) (hPert : PerturbedBasisBound C₄)
    (hCB : CompoundMatrixCauchyBinet) (hDetInf : DetMinRowColBound) (hDetFin : UltrametricDetBound)
    (hDual : PluckerDualBasisExists) (hGap : ExceptionalGapCriterion C₇)
    (hExc : ExceptionalSubspaceHeightBound) (hOrthVec : SubspaceOrthogonalVectorBound)
    (hClear : ClearFormDenominatorsBound Cₛ) (hScale : IntegralPointScalingBound Cₚ) :
    SubspaceComputableBound :=
  ⟨fun p => composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_composedSubspaceBound hbound h₃ h₄ h₇ hₛ hₚ Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    subspace_explicit_bound_of_specs hOrth hGapRed hSubRed hMin hProd hPert hCB hDetInf hDetFin hDual
      hGap hExc hOrthVec hClear hScale⟩

theorem archimedean_computable_bound_of_specs
    (hbound : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hₛ : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hₚ : Computable Cₚ)
    (hG : Computable C_G)
    (hOrth : IntegralOrthogonalVectorBound bound) (hGapRed : GapHeightReduction)
    (hSubRed : SubspaceExplicitReduction) (hMin : SuccessiveMinimaExists)
    (hProd : SuccessiveMinimaProductBound C₃) (hPert : PerturbedBasisBound C₄)
    (hCB : CompoundMatrixCauchyBinet) (hDetInf : DetMinRowColBound) (hDetFin : UltrametricDetBound)
    (hDual : PluckerDualBasisExists) (hGap : ExceptionalGapCriterion C₇)
    (hExc : ExceptionalSubspaceHeightBound) (hOrthVec : SubspaceOrthogonalVectorBound)
    (hClear : ClearFormDenominatorsBound Cₛ) (hScale : IntegralPointScalingBound Cₚ)
    (hArchRed : ArchimedeanExplicitReduction) (hGal : GaloisClosureBound C_G)
    (hEmb : HeightEmbeddingInvariance) (hAut : HeightAutomorphismInvariance)
    (hDesc : RationalDescentBound) :
    ArchimedeanComputableBound :=
  ⟨fun p => composedArchimedeanBound bound C₃ C₄ C₇ Cₛ Cₚ C_G p.1 p.2.1 p.2.2.1 p.2.2.2,
    computable_composedArchimedeanBound hbound h₃ h₄ h₇ hₛ hₚ hG Computable.fst
      (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    archimedean_explicit_bound_of_specs hOrth hGapRed hSubRed hMin hProd hPert hCB hDetInf hDetFin hDual
      hGap hExc hOrthVec hClear hScale hArchRed hGal hEmb hAut hDesc⟩

end ComputableBounds

/-! ## Decoupled Subspace Bound (`P.M16428`) -/

-- Project 11 · P.M16428 · lines 10–30
def ExceptionalSubspaceListHeightBound : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)),
    IsExceptionalSubspace L U → subspaceHeight U ≤ (4 : ℝ) ^ n * n * (listHeight L + n)

def SubspaceAlternativeBound (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R),
      Frames L T fI fF →
    ∀ x : Fin n → K, x ≠ 0 →
      leftHandSide L T fI fF x ≤ relativeLogHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) →
      (A n R d t : ℝ) * subspaceOverhead L T < affineHeight x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), IsExceptionalSubspace L U ∧ x ∈ U

def SubspaceAlternativeReduction : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ),
    SuccessiveMinimaExists → SuccessiveMinimaProductBound C₃ → ExceptionalGapCriterion C₇ →
    ClearFormDenominatorsBound Cₛ → IntegralPointScalingBound Cₚ →
    SuccessiveMinimaGapHeightBound G → SubspaceAlternativeBound (subspaceBoundFn G C₃ C₇ Cₛ Cₚ)

def decoupledFactor (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

-- Project 11 · P.M16428 · lines 32–96
theorem subspace_decoupled_of_alternative {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hAlt : SubspaceAlternativeBound A)
    (hExc : ExceptionalSubspaceListHeightBound) (hOrth : SubspaceOrthogonalVectorBound)
    (hProps : HeightAndMinimaProperties) :
    SubspaceDecoupledBound A decoupledFactor := by
  intro n R d t hn K _ _ hd L T fI fF hF x hx hl hA
  have hListNonneg : 0 ≤ listHeight L := (hProps.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (decoupledFactor n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold decoupledFactor
    push_cast
    ring
  have hFourPow : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hNnonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hAlt n R d t hn K hd L T fI fF hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := hProps.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hOrth n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := hExc n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (listHeight L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + listHeight L) := by
      nlinarith [mul_nonneg (mul_nonneg hNnonneg hNnonneg) hListNonneg, mul_nonneg hNnonneg hListNonneg]
    calc affineHeight y ≤ subspaceHeight U := hyh
      _ ≤ 4 ^ n * n * (listHeight L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (listHeight L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + listHeight L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + listHeight L) := by ring

theorem subspace_decoupled_bound_of_specs {bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ}
    {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hOrth : IntegralOrthogonalVectorBound bound) (hGapRed : GapHeightReduction)
    (hAltRed : SubspaceAlternativeReduction) (hMin : SuccessiveMinimaExists)
    (hProd : SuccessiveMinimaProductBound C₃) (hPert : PerturbedBasisBound C₄)
    (hCB : CompoundMatrixCauchyBinet) (hDetInf : DetMinRowColBound) (hDetFin : UltrametricDetBound)
    (hDual : PluckerDualBasisExists) (hGap : ExceptionalGapCriterion C₇)
    (hExc : ExceptionalSubspaceListHeightBound) (hOrthVec : SubspaceOrthogonalVectorBound)
    (hClear : ClearFormDenominatorsBound Cₛ) (hScale : IntegralPointScalingBound Cₚ)
    (hProps : HeightAndMinimaProperties) :
    SubspaceDecoupledBound (composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ) decoupledFactor :=
  subspace_decoupled_of_alternative
    (hAltRed _ C₃ C₇ Cₛ Cₚ hMin hProd hGap hClear hScale
      (hGapRed bound C₃ C₄ hOrth hProd hPert hCB hDetInf hDetFin hDual))
    hExc hOrthVec hProps

theorem subspace_decoupled_computable_bound_of_specs
    {bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ C₄ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ} {Cₚ : ℕ → ℕ}
    (hbound : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => bound p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (h₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (h₄ : Computable fun p : ℕ × ℕ × ℕ => C₄ p.1 p.2.1 p.2.2)
    (h₇ : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hₛ : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hₚ : Computable Cₚ)
    (hOrth : IntegralOrthogonalVectorBound bound) (hGapRed : GapHeightReduction)
    (hAltRed : SubspaceAlternativeReduction) (hMin : SuccessiveMinimaExists)
    (hProd : SuccessiveMinimaProductBound C₃) (hPert : PerturbedBasisBound C₄)
    (hCB : CompoundMatrixCauchyBinet) (hDetInf : DetMinRowColBound) (hDetFin : UltrametricDetBound)
    (hDual : PluckerDualBasisExists) (hGap : ExceptionalGapCriterion C₇)
    (hExc : ExceptionalSubspaceListHeightBound) (hOrthVec : SubspaceOrthogonalVectorBound)
    (hClear : ClearFormDenominatorsBound Cₛ) (hScale : IntegralPointScalingBound Cₚ)
    (hProps : HeightAndMinimaProperties) :
    SubspaceDecoupledComputableBound :=
  ⟨fun p => composedSubspaceBound bound C₃ C₄ C₇ Cₛ Cₚ p.1 p.2.1 p.2.2.1 p.2.2.2, decoupledFactor,
    computable_composedSubspaceBound hbound h₃ h₄ h₇ hₛ hₚ Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (computable_nat_mul (computable_nat_pow (computable_nat_const 4) Computable.id)
        (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 1)) (computable_nat_const 2))).of_eq
      fun _ => rfl,
    subspace_decoupled_bound_of_specs hOrth hGapRed hAltRed hMin hProd hPert hCB hDetInf hDetFin hDual
      hGap hExc hOrthVec hClear hScale hProps⟩

/-! ## Minkowski Primitive-Element Integral Approximation (`P.M05519`) -/

section IntegralApproximation

open NumberField.InfinitePlace NumberField.mixedEmbedding

-- Project 11 · P.M05519 · lines 9–45
theorem approx_archimedean_exp_bound {d : ℕ} (hd : 1 ≤ d) {D : ℝ} (hD : 1 ≤ D) :
    (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ Real.exp (approxExpConst d * (1 + Real.log D)) := by
  have hs : Real.sqrt D ≤ D := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hTwoPow : (2 : ℝ) ≤ 2 ^ d := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
  have hpos : (0 : ℝ) ≤ 2 ^ d := by positivity
  have hH : Real.sqrt D * 2 ^ d + 2 ≤ 2 ^ (d + 1) * D := by
    have h1 : Real.sqrt D * 2 ^ d ≤ 2 ^ d * D := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hs hpos
    have h2 : (2 : ℝ) ≤ 2 ^ d * D := hTwoPow.trans (le_mul_of_one_le_right hpos hD)
    rw [pow_succ]; linarith
  have hX2 : (2 : ℝ) ≤ 2 ^ (d + 1) * D := by
    have : (2 : ℝ) ≤ 2 ^ (d + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact this.trans (le_mul_of_one_le_right (by positivity) hD)
  have hDimLe : (d : ℝ) ≤ (2 ^ (d + 1) * D) ^ d := by
    have hdLePow : (d : ℝ) ≤ 2 ^ d := by
      have := @Nat.lt_two_pow_self d
      exact_mod_cast this.le
    exact hdLePow.trans (pow_le_pow_left₀ (by norm_num) hX2 d)
  have hProd : (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ (2 ^ (d + 1) * D) ^ (2 * d) := by
    rw [two_mul, pow_add]
    exact mul_le_mul hDimLe (pow_le_pow_left₀ (by positivity) hH d) (by positivity) (by positivity)
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hXe : 2 ^ (d + 1) * D ≤ (Real.exp 1 * D) ^ (d + 1) := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by norm_num) he _) (le_self_pow₀ hD (by omega))
      (by linarith) (by positivity)
  calc (d : ℝ) * (Real.sqrt D * 2 ^ d + 2) ^ d ≤ (2 ^ (d + 1) * D) ^ (2 * d) := hProd
    _ ≤ ((Real.exp 1 * D) ^ (d + 1)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hXe _
    _ = Real.exp (approxExpConst d * (1 + Real.log D)) := by
      rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log (by linarith), ← pow_mul]
      congr 1
      unfold approxExpConst
      ring

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M05519 · lines 49–190
theorem exists_primitive_integral_element_bound :
    ∃ θ : 𝓞 K, (minpoly ℚ (θ : K)).natDegree = finrank ℚ K ∧
      ∀ w : InfinitePlace K,
        w (θ : K) ≤ Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 := by
  classical
  set B : NNReal := NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K + 1 with hBdef
  have hBval : (B : ℝ) = Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 1 := by
    simp [hBdef, Int.norm_eq_abs]
  have hB1 : (1 : ℝ) ≤ B := by
    rw [hBval]
    exact le_add_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
  have hB1NN : (1 : NNReal) ≤ B := by exact_mod_cast hB1
  have hMink : minkowskiBound K ↑1 < (B : ENNReal) := by
    have h1 : minkowskiBound K ↑1 ≤
        ((NNReal.sqrt ‖discr K‖₊ * 2 ^ finrank ℚ K : NNReal) : ENNReal) := by
      rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis, Units.val_one,
        FractionalIdeal.absNorm_one, Rat.cast_one, ENNReal.ofReal_one, one_mul,
        mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis, ENNReal.coe_mul,
        ENNReal.coe_pow, ENNReal.coe_ofNat]
      gcongr ?_ * _
      exact mul_le_of_le_one_left zero_le
        (pow_le_one₀ zero_le (ENNReal.inv_le_one.mpr one_le_two))
    refine lt_of_le_of_lt h1 (ENNReal.coe_lt_coe.mpr ?_)
    rw [hBdef]
    exact lt_add_one _
  have hfac : ∀ c : NNReal, 1 ≤ c → minkowskiBound K ↑1 < ((c * B : NNReal) : ENNReal) :=
    fun c hc => lt_of_lt_of_le hMink (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_left zero_le hc))
  have hH : (B : ℝ) + 1 = Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 := by
    rw [hBval]; ring
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rcases w₀.isReal_or_isComplex with hw₀ | hw₀
  · obtain ⟨θ, hθ, hw⟩ :=
      exists_primitive_element_lt_of_isReal K hw₀ (hfac _ (one_le_convexBodyLTFactor K))
    refine ⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ,
      fun w => ?_⟩
    rw [← hH]
    have h := hw w
    rw [max_eq_left hB1NN] at h
    linarith
  · obtain ⟨θ, hθ, hw⟩ :=
      exists_primitive_element_lt_of_isComplex K hw₀ (hfac _ (one_le_convexBodyLT'Factor K))
    refine ⟨θ, (Field.primitive_element_iff_minpoly_natDegree_eq ℚ (θ : K)).mp hθ,
      fun w => ?_⟩
    rw [← hH]
    have h := hw w
    have hsq : Real.sqrt (1 + (B : ℝ) ^ 2) ≤ B + 1 :=
      Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
    linarith

omit [NumberField K] in
theorem normAtPlace_sum_smul_le {ι : Type*} (w : InfinitePlace K) (s : Finset ι) (e : ι → ℝ)
    (v : ι → mixedSpace K) :
    normAtPlace w (∑ i ∈ s, e i • v i) ≤ ∑ i ∈ s, |e i| * normAtPlace w (v i) := by
  classical
  refine Finset.induction_on s (by simp) (fun j s hj ih => ?_)
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (normAtPlace_add_le _ _ _).trans (by rw [normAtPlace_smul]; linarith)

theorem span_real_mixedEmbedding_eq_top {ι : Type*} (b : ι → K)
    (hb : Submodule.span ℚ (Set.range b) = ⊤) :
    Submodule.span ℝ (Set.range fun i => mixedEmbedding K (b i)) = ⊤ := by
  have hmem : ∀ x : K, mixedEmbedding K x ∈
      Submodule.span ℝ (Set.range fun i => mixedEmbedding K (b i)) := by
    intro x
    have hx : x ∈ Submodule.span ℚ (Set.range b) := by rw [hb]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul q y _ hy =>
      have hq : mixedEmbedding K (q • y) = (q : ℝ) • mixedEmbedding K y := by
        refine Prod.ext (funext fun w => ?_) (funext fun w => ?_) <;>
          simp [Rat.smul_def, map_mul, map_ratCast, Complex.real_smul, smul_eq_mul]
      rw [hq]
      exact Submodule.smul_mem _ _ hy
  rw [eq_top_iff, ← (latticeBasis K).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [latticeBasis_apply]
  exact hmem _

theorem integral_approximation_bound : IntegralApproximationBound approxExpConst := by
  intro d K _ _ hd ξ hξ
  subst hd
  classical
  obtain ⟨θ, hθDeg, hθ⟩ := exists_primitive_integral_element_bound (K := K)
  set m := (minpoly ℚ (θ : K)).natDegree with hm
  have hSpanQ : Submodule.span ℚ (Set.range fun i : Fin m => (θ : K) ^ (i : ℕ)) = ⊤ :=
    (linearIndependent_pow (K := ℚ) (S := K) (θ : K)).span_eq_top_of_card_eq_finrank'
      (by simpa using hθDeg)
  set v : Fin m → mixedSpace K := fun i => mixedEmbedding K ((θ : K) ^ (i : ℕ)) with hvdef
  have htop : Submodule.span ℝ (Set.range v) = ⊤ := span_real_mixedEmbedding_eq_top _ hSpanQ
  let z : mixedSpace K := (fun w => (ξ w.1).re, fun w => ξ w.1)
  have hzMem : z ∈ Submodule.span ℝ (Set.range v) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hzMem
  set a : K := ∑ i, round (c i) • (θ : K) ^ (i : ℕ) with hadef
  have ha : IsIntegral ℤ a := by
    have hO : a = ((∑ i, round (c i) • θ ^ (i : ℕ) : 𝓞 K) : K) := by
      rw [hadef]; push_cast; rfl
    rw [hO]
    exact RingOfIntegers.isIntegral_coe _
  refine ⟨a, ha, fun w => ?_⟩
  have hφa : mixedEmbedding K a = ∑ i, ((round (c i) : ℤ) : ℝ) • v i := by
    rw [hadef, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Int.cast_smul_eq_zsmul]
  have hdiff : z - mixedEmbedding K a = ∑ i, (c i - round (c i)) • v i := by
    rw [← hc, hφa, ← Finset.sum_sub_distrib]
    simp_rw [sub_smul]
  have hnorm : ‖ξ w - w.embedding a‖ = normAtPlace w (z - mixedEmbedding K a) := by
    rcases w.isReal_or_isComplex with hw | hw
    · rw [normAtPlace_apply_of_isReal hw]
      have hre : ξ w = ((ξ w).re : ℂ) := Complex.ext rfl (by simp [hξ w hw])
      rw [hre, ← embedding_of_isReal_apply hw, ← Complex.ofReal_sub, Complex.norm_real]
      simp [z]
    · rw [normAtPlace_apply_of_isComplex hw]
      simp [z]
  have hvNorm : ∀ i : Fin m, normAtPlace w (v i) = w (θ : K) ^ (i : ℕ) := fun i => by
    show normAtPlace w (mixedEmbedding K ((θ : K) ^ (i : ℕ))) = _
    rw [map_pow, map_pow, normAtPlace_apply]
  have hw0 : 0 ≤ w (θ : K) := by simp
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  set H : ℝ := Real.sqrt |(discr K : ℝ)| * 2 ^ finrank ℚ K + 2 with hHdef
  have hH1 : 1 ≤ H := by
    rw [hHdef]
    have := mul_nonneg (Real.sqrt_nonneg |(discr K : ℝ)|) (pow_nonneg zero_le_two (finrank ℚ K))
    linarith
  rw [hnorm, hdiff]
  calc normAtPlace w (∑ i, (c i - round (c i)) • v i)
      ≤ ∑ i, |c i - round (c i)| * normAtPlace w (v i) := normAtPlace_sum_smul_le w _ _ _
    _ ≤ ∑ _i : Fin m, 1 * H ^ finrank ℚ K := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul ((abs_sub_round _).trans (by norm_num)) ?_
        (normAtPlace_nonneg _ _) zero_le_one
      rw [hvNorm i]
      have hi : (i : ℕ) ≤ finrank ℚ K := by have := i.2; omega
      exact (pow_le_pow_left₀ hw0 (hθ w) _).trans (pow_le_pow_right₀ hH1 hi)
    _ = (finrank ℚ K : ℝ) * H ^ finrank ℚ K := by simp [hθDeg]
    _ ≤ Real.exp (approxExpConst (finrank ℚ K) * (1 + Real.log |(discr K : ℝ)|)) :=
      approx_archimedean_exp_bound Module.finrank_pos hD

end IntegralApproximation

end EffectiveSubspaceReading
