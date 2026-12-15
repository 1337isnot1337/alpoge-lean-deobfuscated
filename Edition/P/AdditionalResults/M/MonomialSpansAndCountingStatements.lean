/- Reading edition
Defines monomials in eight integer coordinates, low-rank exponent sets, monomial spans,
block matrices, quadratic relations, analytic approximations, and the counting
propositions for pairs of isogenies used in the main point-counting argument.
-/

import Mathlib
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections
import P.AdditionalResults.M.ModularUnlikelyIntersectionsSetup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H

open Metric Finset

noncomputable section

def monomialEval4 (x : Fin 8 → ℤ) (β : Fin 8 → ℕ) : ℂ := ∏ j, ((x j : ℂ)) ^ (β j)

def ω (δ : ℕ) (β : Fin 8 → ℕ) : ℕ := ∑ j, β j * (δ + 1) ^ (j : ℕ)

def IntegralChangeOfBasis (y δ D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter
    (fun β => (Finset.univ.filter (fun j => δ ≤ β j)).card ≤ y)

def supportedTuples (J : Finset (Fin 8)) (D : ℕ) : Finset (Fin 8 → ℕ) :=
  (Finset.Nat.antidiagonalTuple 8 D).filter (fun β => ∀ j, j ∉ J → β j = 0)

def HasHomogeneousProjectionRelations (z δ : ℕ) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : Prop :=
  ∀ J : Finset (Fin 8), J.card = z + 1 →
    ∃ G : MvPolynomial (Fin 8) ℂ, G ≠ 0 ∧ G.IsHomogeneous δ ∧
      G ∈ MvPolynomial.supported ℂ (J : Set (Fin 8)) ∧
        ∀ u ∈ U, MvPolynomial.eval (fun j => (x u j : ℂ)) G = 0

def mono {n : ℕ} (τ : ℂ → Fin n → ℂ) (x : ℂ → Fin 8 → ℤ) (β : Fin 8 → ℕ) (a : Fin n → ℕ)
    (u : ℂ) : ℂ :=
  monomialEval4 (x u) β * ∏ k, τ u k ^ a k

def monomialSpan4 {n : ℕ} (τ : ℂ → Fin n → ℂ) (CellAssignment : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (D E : ℕ)
    (S' : Finset (Fin n)) : Submodule ℂ (CellAssignment → ℂ) :=
  Submodule.span ℂ {f | ∃ β ∈ Finset.Nat.antidiagonalTuple 8 D, ∃ a : Fin n → ℕ,
    (∀ k, k ∉ S' → a k = 0) ∧ (∀ k, a k ≤ E) ∧ f = fun u : CellAssignment => mono τ x β a (u : ℂ)}

def blockMatrix2 (s : Fin 2) (x : Fin 8 → ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun a b => x ⟨4 * s.val + 2 * a.val + b.val, by
    have := s.isLt; have := a.isLt; have := b.isLt; omega⟩

def nonScalar (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop := ¬ ∃ m : ℤ, g = Matrix.scalar (Fin 2) m

def quadraticRelation3 {n : ℕ} (τ : ℂ → Fin n → ℂ) (CellAssignment : Finset ℂ) (x : ℂ → Fin 8 → ℤ)
    (S' : Finset (Fin n)) (v : Fin n) : Prop :=
  ∃ p p' p'' : CellAssignment → ℂ, p ∈ monomialSpan4 τ CellAssignment x 1 1 S' ∧ p' ∈ monomialSpan4 τ CellAssignment x 1 1 S' ∧
    p'' ∈ monomialSpan4 τ CellAssignment x 1 1 S' ∧ (∀ u, p u ≠ 0) ∧
      ∀ u : CellAssignment, p u * τ u v ^ 2 = p' u * τ u v + p'' u

def LogarithmicSupports {n : ℕ} (S : Finset (Fin n)) (i k i' k' : Fin n) : Finset (Fin n) := S ∩ {i, k, i', k'}

abbrev CardSubsets (m : ℕ) : Type := {J : Finset (Fin 8) // J.card = m}

abbrev SupportedIndex (J : Finset (Fin 8)) (d : ℕ) : Type := ↥(supportedTuples J d)

def vanishingRelations (z δ' : ℕ) (c : (J' : CardSubsets (z - 1)) → ℂ → SupportedIndex J'.1 δ' → ℂ) (x : ℂ → Fin 8 → ℤ)
    (U : Set ℂ) : Prop :=
  ∀ J' : CardSubsets (z - 1), ∀ u ∈ U, ∑ α : SupportedIndex J'.1 δ', c J' u α * monomialEval4 (x u) α.1 = 0

def analyticApprox {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (t : ℂ → ℂ)
    (ch : (a : ι) → ℂ → κ a → ℂ) : Prop :=
  (∀ u ∈ U, ‖t u‖ ≤ r) ∧
    (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
      (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
        (∀ a, ‖ch a 0‖ = 1) ∧
          ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def scaledMonomial2 (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (u : ℂ) (β : Fin 8 → ℕ) : ℂ :=
  ∏ j, ((x u j : ℂ) / (lam j : ℂ)) ^ (β j)

def inverseEpsCeil (ε : ℝ) : ℕ := ⌈16 / ε⌉₊
def auxDegree3 (δ' : ℕ) (ε : ℝ) : ℕ := 2 ^ 26 * δ' ^ 8 * inverseEpsCeil ε - 1
def degreeBound20 (δ' : ℕ) (ε : ℝ) : ℕ := 8 * auxDegree3 δ' ε

def isogenyPairSet {n : ℕ} (P : UpperHalfPlaneParametrization n) (i k i' k' : Fin n) (X : ℝ) : Set ℂ :=
  {u | u ∈ R ∧ ∃ g g' : Matrix (Fin 2) (Fin 2) ℤ, (g.det : ℝ) ≤ X ∧ (g'.det : ℝ) ≤ X ∧
    IsPosDetMobiusImage g (P.β u i) (P.β u k) ∧ IsPosDetMobiusImage g' (P.β u i') (P.β u k') ∧
      (i = k → nonScalar g) ∧ (i' = k' → nonScalar g')}

def digitEncodingInjective : Prop :=
  ∀ (δ : ℕ) (β β' : Fin 8 → ℕ), (∀ j, β j ≤ δ) → (∀ j, β' j ≤ δ) → ω δ β = ω δ β' → β = β'

def lowRankCountBound : Prop :=
  ∀ y δ D : ℕ, 1 ≤ y → y ≤ 8 → 1 ≤ δ → (IntegralChangeOfBasis y δ D).card ≤ 2 ^ 8 * δ ^ 8 * (D + 1) ^ (y - 1)

def supportedCountLower : Prop :=
  ∀ (J : Finset (Fin 8)) (E : ℕ), J.Nonempty → (E + 1) ^ (J.card - 1) ≤ (supportedTuples J (8 * E)).card

def HeightBoundStatement6 : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (CellAssignment : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (z δ D : ℕ), 1 ≤ δ →
    HasHomogeneousProjectionRelations z δ (CellAssignment : Set ℂ) x → Module.finrank ℂ (monomialSpan4 τ CellAssignment x D 0 ∅) ≤ (IntegralChangeOfBasis z δ D).card

def quadraticExtensionDim : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (CellAssignment : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (S' : Finset (Fin n))
    (v : Fin n) (D E : ℕ), quadraticRelation3 τ CellAssignment x S' v →
      Module.finrank ℂ (monomialSpan4 τ CellAssignment x D E (insert v S')) ≤
        2 * Module.finrank ℂ (monomialSpan4 τ CellAssignment x (D + E) (2 * E) S')

def quadraticRelationExists : Prop :=
  ∀ (n : ℕ) (τ : ℂ → Fin n → ℂ) (CellAssignment : Finset ℂ) (x : ℂ → Fin 8 → ℤ) (s : Fin 2)
    (i k v : Fin n) (S' : Finset (Fin n)),
    (v = i ∨ v = k) →
    (∀ u ∈ CellAssignment, 0 < (τ u i).im ∧ 0 < (τ u k).im) →
    (∀ u ∈ CellAssignment, IsPosDetMobiusImage (blockMatrix2 s (x u)) (τ u i) (τ u k)) →
    (i = k → ∀ u ∈ CellAssignment, nonScalar (blockMatrix2 s (x u))) →
    (i ≠ k → v = k → i ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ CellAssignment, τ u i = w) →
    (i ≠ k → v = i → k ∈ S' ∨ ∃ w : ℂ, ∀ u ∈ CellAssignment, τ u k = w) →
      quadraticRelation3 τ CellAssignment x S' v

def HeightBoundStatement4 : Prop :=
  ∀ (n : ℕ) (P : UpperHalfPlaneParametrization n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n) (CellAssignment : Finset ℂ)
    (x : ℂ → Fin 8 → ℤ) (z δ : ℕ),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ upperHalf, P.β u k₀ = w) →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    (CellAssignment : Set ℂ) ⊆ upperHalf →
    (∀ u ∈ CellAssignment, IsPosDetMobiusImage (blockMatrix2 0 (x u)) (P.β u i) (P.β u k)) →
    (∀ u ∈ CellAssignment, IsPosDetMobiusImage (blockMatrix2 1 (x u)) (P.β u i') (P.β u k')) →
    (i = k → ∀ u ∈ CellAssignment, nonScalar (blockMatrix2 0 (x u))) →
    (i' = k' → ∀ u ∈ CellAssignment, nonScalar (blockMatrix2 1 (x u))) →
    2 ≤ z → z ≤ 8 → 1 ≤ δ → HasHomogeneousProjectionRelations z δ (CellAssignment : Set ℂ) x →
    ∀ J' : Finset (Fin 8), J'.card = z - 1 →
      ∃ Q : (Fin 8 → ℕ) → MvPolynomial (LogarithmicSupports S i k i' k') ℂ,
        (∃ α ∈ supportedTuples J' (8 * (2 ^ 39 * δ ^ 8)), Q α ≠ 0) ∧
        (∀ α s, (Q α).degreeOf s ≤ 2 ^ 39 * δ ^ 8) ∧
        ∀ u ∈ CellAssignment, ∑ α ∈ supportedTuples J' (8 * (2 ^ 39 * δ ^ 8)),
          MvPolynomial.eval (fun s : LogarithmicSupports S i k i' k' => P.β u s) (Q α) * monomialEval4 (x u) α = 0

def UniformPolynomialEstimates : Prop :=
  ∀ δ' m : ℕ, 1 ≤ δ' → ∃ Λ radius20 : ℝ, 1 ≤ Λ ∧ 0 < radius20 ∧
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℝ) (U : Set ℂ)
      (c : (J' : CardSubsets (z - 1)) → ℂ → SupportedIndex J'.1 δ' → ℂ) (r η : ℝ) (t : ℂ → ℂ)
      (ch : (J' : CardSubsets (z - 1)) → ℂ → SupportedIndex J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardSubsets (z - 1), Fintype.card (SupportedIndex J'.1 δ') ≤ m) →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ T) → vanishingRelations z δ' c x U → analyticApprox c r η U t ch →
      r ≤ radius20 / 2 →
        ∃ lam : Fin 8 → ℝ, (∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) ∧
          ∀ (D n' : ℕ), ∀ β ∈ Finset.Nat.antidiagonalTuple 8 D,
            ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
              (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 radius20)) ∧
              (∀ w ∈ ball (0 : ℂ) radius20, ∑ γ ∈ IntegralChangeOfBasis (z - 2) δ' D, ‖φ γ w‖ ≤ 1) ∧
              ∀ u ∈ U, ‖scaledMonomial2 x lam u β - ∑ γ ∈ IntegralChangeOfBasis (z - 2) δ' D, φ γ (t u) * scaledMonomial2 x lam u γ‖ ≤
                ((1 / 2 : ℝ) ^ n' + 4 * m * η) * T ^ D

def EqualizerValuationBound : Prop :=
  ∀ δ' m : ℕ, ∀ ε : ℝ, 1 ≤ δ' → 0 < ε → ∃ radius20 : ℝ, 0 < radius20 ∧ ∃ ten_pow_eight_le_T : ℕ,
    ∀ (z : ℕ) (x : ℂ → Fin 8 → ℤ) (T : ℕ) (U : Set ℂ)
      (c : (J' : CardSubsets (z - 1)) → ℂ → SupportedIndex J'.1 δ' → ℂ) (t : ℂ → ℂ)
      (ch : (J' : CardSubsets (z - 1)) → ℂ → SupportedIndex J'.1 δ' → ℂ),
      3 ≤ z → z ≤ 8 → (∀ J' : CardSubsets (z - 1), Fintype.card (SupportedIndex J'.1 δ') ≤ m) → ten_pow_eight_le_T ≤ T →
      (∀ u ∈ U, ∀ j, |(x u j : ℝ)| ≤ (T : ℝ)) → vanishingRelations z δ' c x U →
      analyticApprox c (radius20 * (T : ℝ) ^ (-ε) / 2) ((T : ℝ) ^ (-(2 * (degreeBound20 δ' ε : ℝ) + 2))) U t ch →
        HasHomogeneousProjectionRelations (z - 1) (degreeBound20 δ' ε) U x

def matrixEntryBound : Prop :=
  ∀ (n : ℕ) (P : UpperHalfPlaneParametrization n), ∃ C : ℝ, ∀ (X : ℝ) (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ) (i k : Fin n),
    1 ≤ X → u ∈ R → IsPosDetMobiusImage g (P.β u i) (P.β u k) → (g.det : ℝ) ≤ X →
      ∀ a b, |(g a b : ℝ)| ≤ C * X ^ 2

def highPointsFinite : Prop :=
  ∀ (n : ℕ) (P : UpperHalfPlaneParametrization n) (S₀ : Finset (Fin n)) (i k : Fin n), Indep P S₀ →
    (i ∈ S₀ ∨ P.e i = 0) → (k ∈ S₀ ∨ P.e k = 0) → (0 < P.e i ∨ 0 < P.e k) →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
        {u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            IsPosDetMobiusImage g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → nonScalar g)}.Finite ∧
        ({u | u ∈ R ∧ C * X < u.im ∧ ∃ g : Matrix (Fin 2) (Fin 2) ℤ,
            IsPosDetMobiusImage g (P.β u i) (P.β u k) ∧ (g.det : ℝ) ≤ X ∧ (i = k → nonScalar g)}.ncard : ℝ) ≤ C

def SubpolynomialPairCount : Prop :=
  ∀ (n : ℕ) (P : UpperHalfPlaneParametrization n) (S : Finset (Fin n)) (i k i' k' v1 v2 : Fin n),
    (∀ k₀, k₀ ∉ S → ∃ w : ℂ, ∀ u ∈ upperHalf, P.β u k₀ = w) → Indep P (LogarithmicSupports S i k i' k') →
    v1 ∈ S → (v1 = i ∨ v1 = k) → v1 ≠ i' → v1 ≠ k' → v2 ∈ S → (v2 = i' ∨ v2 = k') →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
      (isogenyPairSet P i k i' k' X).Finite ∧ ((isogenyPairSet P i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

theorem approxRelation_iff {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) :
    HasApproximateProjectiveChart c r η U ↔ ∃ t ch, analyticApprox c r η U t ch := Iff.rfl

theorem vanishing_empty (z δ : ℕ) (x : ℂ → Fin 8 → ℤ) : HasHomogeneousProjectionRelations z δ ∅ x := by
  intro J hIndexJ
  have hJNonempty : J.Nonempty := by
    rw [← Finset.card_pos, hIndexJ]; omega
  obtain ⟨j, hj⟩ := hJNonempty
  refine ⟨MvPolynomial.X j ^ δ, ?_, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  · simpa using (MvPolynomial.isHomogeneous_X ℂ j).pow δ
  · exact Subalgebra.pow_mem _ (MvPolynomial.X_mem_supported.2 (by simpa using hj)) _
  · intro u hu; exact absurd hu (Set.notMem_empty u)

theorem vanishing_of_eight_le (z δ : ℕ) (hz : 8 ≤ z) (U : Set ℂ) (x : ℂ → Fin 8 → ℤ) : HasHomogeneousProjectionRelations z δ U x := by
  intro J hIndexJ
  have := J.card_le_univ
  simp at this
  omega

theorem supportedTuples_nonempty (J : Finset (Fin 8)) (hIndexJ : J.Nonempty) (E : ℕ) :
    (supportedTuples J (8 * E)).Nonempty := by
  obtain ⟨j, hj⟩ := hIndexJ
  refine ⟨Pi.single j (8 * E), ?_⟩
  simp only [supportedTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple]
  refine ⟨by simp, fun i hi => ?_⟩
  have : i ≠ j := fun h => hi (h ▸ hj)
  simp [this]

example (x : Fin 8 → ℤ) : blockMatrix2 1 x 1 0 = x 6 := rfl

end

end ModularUnlikelyIntersections.H
