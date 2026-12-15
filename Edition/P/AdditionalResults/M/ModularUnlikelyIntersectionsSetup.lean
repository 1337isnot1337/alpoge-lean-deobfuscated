/- Reading edition
Sets up the modular unlikely intersections framework with the j-function on ℂ,
q-parametrized curve pieces, saturated algebraic curves, modular relations, cover-counting
predicates, and basic lemmas such as |e^{2πiu}| = e^{-2π Im u}.
-/

import Mathlib
import P.AdditionalResults.M.ModularCurveUnlikelyIntersections

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections

open UpperHalfPlane Metric

noncomputable section

def expTwoPiI (u : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * u)

def upperHalf : Set ℂ := {u | 0 < u.im}

def R : Set ℂ := {u | 0 ≤ u.re ∧ u.re ≤ 1 ∧ 1 ≤ u.im}

def jComplex (z : ℂ) : ℂ := jScaled (UpperHalfPlane.ofComplex z)

def jMap {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun k => jComplex (z k)

def taylorCoeff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] (l : ℕ) (f : ℂ → F) (ζ : ℂ) : F :=
  ((l.factorial : ℂ)⁻¹) • iteratedDeriv l f ζ

structure UpperHalfPlaneParametrization (n : ℕ) where
  e : Fin n → ℕ
  φ : Fin n → ℂ → ℂ
  B : ℝ
  hyPos : ℝ
  diff : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1)
  bound : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B
  hBoundPos : 0 < hyPos
  hBoundSpec : ∀ k, ∀ q ∈ ball (0 : ℂ) 1, hyPos ≤ (φ k q).im

def UpperHalfPlaneParametrization.β {n : ℕ} (P : UpperHalfPlaneParametrization n) (u : ℂ) : Fin n → ℂ :=
  fun k => (P.e k : ℂ) * u + P.φ k (expTwoPiI u)

def commonZeros {n : ℕ} (G : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {x | ∀ F ∈ G, MvPolynomial.eval x F = 0}

structure AlgebraicCurveData (n : ℕ) where
  G : Finset (MvPolynomial (Fin n) ℂ)
  S : Finset (Fin n)
  c : Fin n → ℂ
  relationPoly3 : Fin n → Fin n → Polynomial (Polynomial ℂ)
  const : ∀ k, k ∉ S → ∀ x ∈ commonZeros G, x k = c k
  relationPolyNeZero : ∀ i ∈ S, ∀ k ∈ S, relationPoly3 i k ≠ 0
  relationPolyEval : ∀ i ∈ S, ∀ k ∈ S, ∀ x ∈ commonZeros G, Polynomial.evalEval (x i) (x k) (relationPoly3 i k) = 0
  fibre : ∀ i ∈ S, ∀ a : ℂ, {x | x ∈ commonZeros G ∧ x i = a}.Finite

def AlgebraicCurveData.V {n : ℕ} (C : AlgebraicCurveData n) : Set (Fin n → ℂ) := commonZeros C.G

def Over {n : ℕ} (P : UpperHalfPlaneParametrization n) (C : AlgebraicCurveData n) : Prop :=
  (∀ u ∈ upperHalf, jMap (P.β u) ∈ C.V) ∧
    (∀ k, k ∉ C.S → P.e k = 0 ∧ ∃ z : ℂ, ∀ u ∈ upperHalf, P.β u k = z) ∧
      ∀ k ∈ C.S, ¬ ∃ z : ℂ, ∀ u ∈ upperHalf, P.β u k = z

def IsAlgIndepOnUpper {n : ℕ} (f : ℂ → Fin n → ℂ) (S : Finset (Fin n)) : Prop :=
  ∀ Q : MvPolynomial S ℂ, (∀ u ∈ upperHalf, MvPolynomial.eval (fun k : S => f u k) Q = 0) → Q = 0

def Indep {n : ℕ} (P : UpperHalfPlaneParametrization n) (S : Finset (Fin n)) : Prop := IsAlgIndepOnUpper P.β S

def IsPosDetMobiusImage (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ) : Prop :=
  0 < g.det ∧ (g 0 0 : ℂ) * z + (g 0 1 : ℂ) = w * ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def HasApproximateProjectiveChart {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) : Prop :=
  ∃ (t : ℂ → ℂ) (ch : (a : ι) → ℂ → κ a → ℂ),
    (∀ u ∈ U, ‖t u‖ ≤ r) ∧
      (∀ a, DifferentiableOn ℂ (ch a) (ball 0 1)) ∧
        (∀ a, ∀ q ∈ ball (0 : ℂ) 1, ‖ch a q‖ ≤ 2) ∧
          (∀ a, ‖ch a 0‖ = 1) ∧
            ∀ u ∈ U, ∀ a, ∃ l : ℂ, ‖l • c a u - ch a (t u)‖ ≤ η

def RestrictsWithDiagonal {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) (U : Set ℂ) (N : ℝ) : Prop :=
  ∃ (m : ℕ) (W : Fin m → Set ℂ), (m : ℝ) ≤ N ∧ U ⊆ ⋃ j, W j ∧
    ∀ j, HasApproximateProjectiveChart c r η (W j) ∨ (W j).Subsingleton

def RelationIndexMonotone : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ), r ≤ r' → η ≤ η' → U' ⊆ U → HasApproximateProjectiveChart c r η U → HasApproximateProjectiveChart c r' η' U'

def RestrictsWithDiagonalMono : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r r' η η' : ℝ) (U U' : Set ℂ) (N N' : ℝ), r ≤ r' → η ≤ η' → U' ⊆ U → N ≤ N' →
      RestrictsWithDiagonal c r η U N → RestrictsWithDiagonal c r' η' U' N'

def RestrictsWithDiagonalUnion : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (U U' : Set ℂ) (N N' : ℝ), RestrictsWithDiagonal c r η U N → RestrictsWithDiagonal c r η U' N' →
      RestrictsWithDiagonal c r η (U ∪ U') (N + N')

def RestrictsWithDiagonalIUnion : Prop :=
  ∀ (ι : Type) [Fintype ι] (κ : ι → Type) [∀ a, Fintype (κ a)] (c : (a : ι) → ℂ → κ a → ℂ)
    (r η : ℝ) (m : ℕ) (U : Fin m → Set ℂ) (N : Fin m → ℝ), (∀ j, RestrictsWithDiagonal c r η (U j) (N j)) →
      RestrictsWithDiagonal c r η (⋃ j, U j) (∑ j, N j)

def mobius_action (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

def act2 {n : ℕ} (γ : Fin n → Matrix.SpecialLinearGroup (Fin 2) ℤ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun k => mobius_action (γ k) (z k)

def IsTranslationBound {n : ℕ} (N : ℕ) (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  IsModularRelated N (x i) (x k) ∧ (i = k → 2 ≤ N)

def doublyModularPoints {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (i k i' k' : Fin n) (X : ℝ) : Set (Fin n → ℂ) :=
  {x | x ∈ complexZeroLocus p ∧ ∃ N N' : ℕ, (N : ℝ) ≤ X ∧ (N' : ℝ) ≤ X ∧ IsTranslationBound N x i k ∧ IsTranslationBound N' x i' k'}

def IsModularlyGeneric {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (T : Finset (Fin n))
    (p : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  (∀ i ∈ T, ∀ c : ℂ, IsCM2 c → ∃ x ∈ zeroLocus2 p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ i ∈ T, ∀ k ∈ T, ∀ N : ℕ, i ≠ k →
      ∃ x ∈ zeroLocus2 p, ¬ IsModularRelated N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def CountingImpliesAnalyticArc : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ) (p : Ideal (MvPolynomial (Fin n) K)),
    p.IsPrime → ringKrullDim (MvPolynomial (Fin n) K ⧸ p) ≤ 1 →
      ∀ i k i' k' : Fin n, s(i, k) ≠ s(i', k') → IsModularlyGeneric {i, k, i', k'} p → ∀ ε : ℝ, 0 < ε →
        ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X →
          (doublyModularPoints p i k i' k' X).Finite ∧ ((doublyModularPoints p i k i' k' X).ncard : ℝ) ≤ C * X ^ ε

def unitCombination : Prop :=
  ∀ B : ℕ, ∃ κ : ℝ, 1 ≤ κ ∧ ∀ A : ℝ, 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B → ∃ c : ℝ, 1 ≤ c ∧
    ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F →
      (∀ (x y : ℂ) (N : ℕ), x ∈ F → y ∈ F → ¬ IsCM2 x → IsModularRelated N x y →
          (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ) ∧
        ∀ x : ℂ, x ∈ F → IsCM2 x →
          ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (Module.finrank ℚ F : ℝ) ^ κ ∧ IsModularRelated N x x

theorem norm_expTwoPiI2 (u : ℂ) : ‖expTwoPiI u‖ = Real.exp (-2 * Real.pi * u.im) := by
  unfold expTwoPiI
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem expTwoPiI_add_one (u : ℂ) : expTwoPiI (u + 1) = expTwoPiI u := by
  unfold expTwoPiI
  rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, mul_one]

theorem expTwoPiI_eq_qParam (u : ℂ) : expTwoPiI u = Function.Periodic.qParam 1 u := by
  unfold expTwoPiI Function.Periodic.qParam
  congr 1
  push_cast
  ring

theorem I_mem_fundStrip : Complex.I ∈ R := by
  simp [R]

theorem fundStrip_subset_upper : R ⊆ upperHalf := fun u hu => by
  have h : 1 ≤ u.im := hu.2.2
  show 0 < u.im
  linarith

theorem jComplex_coe (τ : ℍ) : jComplex (τ : ℂ) = jScaled τ := by
  unfold jComplex
  rw [UpperHalfPlane.ofComplex_apply]

theorem pi_norm_le_iff {ι : Type} [Fintype ι] (v : ι → ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖v‖ ≤ C ↔ ∀ k, ‖v k‖ ≤ C :=
  pi_norm_le_iff_of_nonneg hC

theorem UpperHalfPlaneParametrization.beta_add_one {n : ℕ} (P : UpperHalfPlaneParametrization n) (u : ℂ) (k : Fin n) :
    P.β (u + 1) k = P.β u k + P.e k := by
  simp only [UpperHalfPlaneParametrization.β, expTwoPiI_add_one]
  ring

def UpperHalfPlaneParametrization.trivialPiece (n : ℕ) : UpperHalfPlaneParametrization n where
  e := fun _ => 0
  φ := fun _ _ => Complex.I
  B := 1
  hyPos := 1
  diff := fun _ => differentiableOn_const _
  bound := fun _ _ _ => by simp
  hBoundPos := one_pos
  hBoundSpec := fun _ _ _ => by simp

instance (n : ℕ) : Inhabited (UpperHalfPlaneParametrization n) := ⟨UpperHalfPlaneParametrization.trivialPiece n⟩

theorem posDetMobius_one_self (z : ℂ) : IsPosDetMobiusImage 1 z z := by
  refine ⟨by simp, ?_⟩
  simp

theorem IsTranslationBound.one_le_one_add_norm3 {n : ℕ} {N : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsTranslationBound N x i k) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h.1 (not_isModularRelated_zero _ _)
  · exact h0

theorem restrictsWithDiagonal_of_subsingleton {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) {U : Set ℂ} (hU : U.Subsingleton) : RestrictsWithDiagonal c r η U 1 :=
  ⟨1, fun _ => U, by simp, fun u hu => Set.mem_iUnion.2 ⟨0, hu⟩, fun _ => Or.inr hU⟩

theorem restrictsWithDiagonal_empty {ι : Type} [Fintype ι] {κ : ι → Type} [∀ a, Fintype (κ a)]
    (c : (a : ι) → ℂ → κ a → ℂ) (r η : ℝ) : RestrictsWithDiagonal c r η ∅ 0 :=
  ⟨0, Fin.elim0, by simp, Set.empty_subset _, fun j => Fin.elim0 j⟩

theorem map_mem_complexZeroLocus {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (x : Fin n → K) (hx : x ∈ zeroLocus2 p) : (fun k => algebraMap K ℂ (x k)) ∈ complexZeroLocus p := by
  intro F hF
  have h := hx F hF
  have : MvPolynomial.aeval (fun k => algebraMap K ℂ (x k)) F = algebraMap K ℂ (MvPolynomial.eval x F) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left]
    rfl
  rw [this, h, map_zero]

end

end ModularUnlikelyIntersections
