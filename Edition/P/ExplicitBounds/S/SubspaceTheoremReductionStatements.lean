/- Reading edition
States the ingredient propositions for an explicit subspace theorem over number fields,
covering successive minima, Minkowski-type bounds, determinant estimates, wedge heights
and Galois descent, plus constants and implications assembling them.
-/

import P.ExplicitBounds.L.LocalSchemesAndExteriorCoordinates
import P.Roth.O.OrthogonalVectorHeightSpecifications
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
open ArithmeticCore ArithmeticCore.Roth2.Subspace2
open _root_.NumberField Matrix

def SuccessiveMinimaExist2 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (infiniteRowIndex : InfinitePlace K → Fin n → Fin R)
    (finiteRowIndex : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccessiveMinimaFamily (LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex) a b x lam

def ExistsPermDominatingCoords : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def SecondMinkowskiBound (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), HasIntegralHouseBound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infiniteRowIndex : InfinitePlace K → Fin n → Fin R)
      (finiteRowIndex : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccessiveMinimaFamily (LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + logVolume (LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex) a b| ≤ C n R d * heightDiscriminantBound K h₁

def IntegerApproxAtInfinitePlaces (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def AlmostOrthogonalBasisExists (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), HasIntegralHouseBound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infiniteRowIndex : InfinitePlace K → Fin n → Fin R)
      (finiteRowIndex : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccessiveMinimaFamily (LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ locallyAdmissibleVectors (LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * heightDiscriminantBound K h₁) * min (lam i) (lam j)

def CompoundMatrixFunctorial : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    compoundMatrix s (M * N) = compoundMatrix s M * compoundMatrix s N ∧ compoundMatrix s (1 : Matrix (Fin n) (Fin n)
        A) = 1 ∧
    ∀ u : Fin s → Fin n → A, wedge2 (fun b => M *ᵥ u b) = compoundMatrix s M *ᵥ wedge2 u

def ArchimedeanDetBound : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def UltrametricDetBound : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def WedgeOrthogonalComplementBasis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) →
        K),
      ξ ≠ 0 ∧ absoluteLogProjectiveHeight ξ = absoluteLogProjectiveHeight (wedge2 (initialFamily u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ hIndexJ : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = wedge2 (fun a : Fin (n - k) => u (J.orderEmbOfFin hIndexJ a))

def GapImpliesWedgeHeightBound (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), HasIntegralHouseBound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infiniteRowIndex : InfinitePlace K → Fin n → Fin R)
      (finiteRowIndex : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccessiveMinimaFamily (LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -logVolume (LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (heightDiscriminantBound K h₁ + Real.log (placesNormProduct T) + S₀) ≤ h →
      absoluteLogProjectiveHeight (wedge2 (initialFamily x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def importedKappa37 (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + degreeBound9 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, growthFn (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def GapBoundFromIngredients : Prop :=
  ∀ (growthFn : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ degreeBound9 : ℕ → ℕ → ℕ → ℕ), OrthogonalHeightBoundWith growthFn → SecondMinkowskiBound C₃ →
    AlmostOrthogonalBasisExists degreeBound9 → CompoundMatrixFunctorial → ArchimedeanDetBound → UltrametricDetBound →
        WedgeOrthogonalComplementBasis → GapImpliesWedgeHeightBound (importedKappa37 growthFn C₃ degreeBound9)

def LargeGapForcesRigidWedge (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), HasIntegralHouseBound L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infiniteRowIndex : InfinitePlace K → Fin n → Fin R)
      (finiteRowIndex : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T infiniteRowIndex finiteRowIndex →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), IsSuccessiveMinimaFamily (LocalFormMatrices.ofLinearForms L T infiniteRowIndex finiteRowIndex) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * absoluteLogProjectiveHeight (wedge2 (initialFamily x k hk.le)) + C n R d * heightDiscriminantBound K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      wedgeRelationSpace L (wedge2 (initialFamily x k hk.le)) = Submodule.span K {wedge2 (initialFamily x k hk.le)}

def RigidSubspaceHeightBound2 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    HasIntegralHouseBound L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), IsDeterminedByWedgeRelations L T →
      subspaceAffineHeight T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def OrthogonalVectorSmallHeight : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ absoluteLogProjectiveHeight y ≤ subspaceAffineHeight T

def IntegralRowScalingExists (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      HasIntegralHouseBound (fun r j => (m r : K) * L r j) (C n R d * (1 + listHeight2 L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + listHeight2 L)

def IntegralRescalingWithNormBounds (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infiniteNorm2 w (μ • x) ≤ Real.exp (absoluteLogProjectiveHeight x + C d * (1 + Real.log |(discr K :
          ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finiteNorm2 v (μ • x)

def exceptionalSubspaceThreshold (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (pointScalingFactor : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + pointScalingFactor d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def SubspaceTheoremFromIngredients : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (pointScalingFactor : ℕ → ℕ), SuccessiveMinimaExist2 →
    SecondMinkowskiBound C₃ → LargeGapForcesRigidWedge C₇ → RigidSubspaceHeightBound2 → OrthogonalVectorSmallHeight →
        IntegralRowScalingExists Cₛ → IntegralRescalingWithNormBounds pointScalingFactor →
    GapImpliesWedgeHeightBound G → SubspaceGapWith (exceptionalSubspaceThreshold G C₃ C₇ Cₛ pointScalingFactor)

def GaloisClosureDiscBound (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def HeightInvariantUnderEmbedding : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), absoluteLogProjectiveHeight (fun i => ι (x i)) = absoluteLogProjectiveHeight x

def HeightInvariantUnderAutomorphism : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    absoluteLogProjectiveHeight (fun i => g (x i)) = absoluteLogProjectiveHeight x

def IntegerRelationFromFieldRelation : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (intSupNorm z) ≤ (Module.finrank ℚ M : ℝ) * absoluteLogProjectiveHeight y + Real.log (Module.finrank ℚ M)

def rationalSubspaceConstant (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e
      t) + d.factorial + 1

def RationalReductionFromIngredients : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ →
      ℕ), SubspaceGapWith A → GaloisClosureDiscBound C → HeightInvariantUnderEmbedding →
    HeightInvariantUnderAutomorphism → IntegerRelationFromFieldRelation → IntegerSubspaceGapWith (rationalSubspaceConstant A C)

end ArithBounds.SubspaceTheorem2
