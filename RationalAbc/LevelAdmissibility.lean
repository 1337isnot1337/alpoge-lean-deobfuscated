import RationalAbc.ResidueTests
import RationalAbc.LevelSystems

/-!
# Admissible lifts at a single level

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M28597.
The archived estimate is indexed by a natural number k. To produce
the lift for j : Fin n, take k = j + 1. A radius t + 1 in that
estimate gives cutoffs at both endpoints of radius t + 2. The upper
cutoff needs the strict inequality between the two radii.
-/

open scoped NNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Levels
open ResidueSampling

variable {A : ArithmeticData} {G : Geometry A} {n : ℕ} {J t l : ℝ}

/-- Only the top and bottom tests of the filtration are needed here.
Antitonicity of the steps propagates the first test left and the second right.
P.M26432:33–35 and P.M27798:62–64. -/
structure Cutoffs (G : Geometry A) where
  top : A.Global → ℝ → Prop
  bottom : A.Global → ℝ → Prop
  left : ∀ {y a b}, a ≤ b → top y b → top y a
  right : ∀ {y a b}, a ≤ b → bottom y a → bottom y b
  bounded : ∀ y r, (∀ a ≤ -r, top y a) → (∀ a > r, bottom y a) → G.bounded y r

theorem Cutoffs.of_endpoints (R : Cutoffs G) {y : A.Global} {r : ℝ}
    (top : R.top y (-r)) (bottom : R.bottom y r) : G.bounded y r :=
  R.bounded y r (fun _ h => R.left h top) (fun _ h => R.right h.le bottom)

-- P.M89781:21–25 and P.M47483:13.
structure Candidate (R : Cutoffs G) (y : A.Global) (r D : ℝ) : Prop where
  regular : A.regular y
  mean : G.mean y = 0
  range : R.top y (-r) ∧ ∀ a > r, R.bottom y a
  degree : A.degree y ≤ D

-- P.M50577:21–24. This is the image of the local target in its fibre.
abbrev Target (A : ArithmeticData) (n : ℕ) (J : ℝ) :=
  ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    ℕ → (A.Ω → ZMod ((P : ℕ) ^ n)) → A.Fibre P

-- P.M59837:20–22, P.M62159:142–143. The same ε bounds the fraction of
-- excluded primes and the distance. The discrepancy in the input is separate.
def Fits (R : Cutoffs G) (T : Target A n J) (t : ℝ) (k : ℕ) (z ε D : ℝ) : Prop :=
  ∀ L : A.Ω → ℤ, (fromArithmetic A).BoxTest J z L →
    ∃ (y : A.Global) (bad : Finset ℕ), Candidate R y (t + 1) D ∧
      (bad.card : ℝ) ≤ ε * primeCount J ∧ ∀ (P : Nat.Primes) h₁ h₂, P.1 ∉ bad →
        ∀ E : A.Ω → ZMod ((P : ℕ) ^ n), A.uniform E →
        A.probability (fun ω => E ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 →
        A.distance P (A.reduce P y) (T P h₁ h₂ k E) ≤ ε

-- P.M72616:16–18 and P.M50577:28–29.
theorem Fits.mono {R : Cutoffs G} {T : Target A n J} {k : ℕ} {z ε D ε' D' : ℝ}
    (a : Fits R T t k z ε D) (he : ε ≤ ε') (hd : D ≤ D') : Fits R T t k z ε' D' := by
  intro L test
  obtain ⟨y, bad, cand, card, red⟩ := a L test
  exact ⟨y, bad, {cand with degree := cand.degree.trans hd},
    card.trans (mul_le_mul_of_nonneg_right he (by positivity)),
    fun P h₁ h₂ hP E hE hm => (red P h₁ h₂ hP E hE hm).trans he⟩

-- P.M54950:143–148. A separate quantitative argument produces this bound.
def AllSizes (R : Cutoffs G) (T : Target A n J) (t l : ℝ) : Prop :=
  ∀ k ≤ n, ∀ z : ℝ, 10 * threshold n J ≤ z → z ≤ 2 * J →
    Fits R T t k z ((5 * (2 * Real.log J + 4) ^ k - 4) * errorUnit t)
      (slope t l * k * z + (2 * (2 * Real.log J + 4) ^ k - 1) * l ^ 256)

abbrev SystemsAt {G : Geometry A} (D : LocalModel G) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) :=
  ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    Exchange.LevelSystem (D.fibre P) n (mesh t) Λ

variable {D : LocalModel G} {Λ : Finset ℝ} {R : Cutoffs G}
  {X : fromArithmetic A = Coordinates.experiment}

/-- P.M40786:53–64. The prime test reads the sample and residue on a
common support. Existence of such a support is part of FiniteMismatch. -/
structure FiniteLift (R : Cutoffs G) (X : fromArithmetic A = Coordinates.experiment)
    (F : SystemsAt D n J t Λ) (C : ℕ) (i : Λ) (j : Fin n)
    (z : ℝ) (L : A.Ω → ℤ) (y : A.Global) (bad : Finset ℕ) : Prop where
  regular : A.regular y
  mean : G.mean y = 0
  upper : R.bottom y (t + 2)
  lower : R.top y (-(t + 2))
  degree : A.degree y ≤ (1 + 3 / √t) * (j + 1) * levelLo (mesh t) i * logRatio (mesh t) * z + t ^ C
  exceptional_card : (bad.card : ℝ) ≤ t⁻¹ ^ 5 * primeCount J
  red : ∀ (P : Nat.Primes) h₁ h₂, P.1 ∉ bad →
    ∀ E : A.Ω → ZMod ((P : ℕ) ^ n), A.uniform E → Experiment.FiniteMismatch X E L (J⁻¹ ^ 4) →
    A.distance P (A.reduce P y) ((F P h₁ h₂).comb (fun _ : Unit => E) (basis i j)) ≤ 2 * t⁻¹ ^ 5

-- P.M27798:62–78. This direction constructs a support for each test residue.
theorem FiniteLift.single {W : SizeWindow A n} {F : Systems D W} {i : W.Λ} {j : Fin n}
    {z : ℝ} {L : A.Ω → ℤ} {y : A.Global} {bad : Finset ℕ}
    (h : FiniteLift R X F.atPrime W.C i j z L y bad) (localL : A.localMap L) :
    SingleLift G W F.combinations i j z L y bad :=
  ⟨h.regular, h.mean, R.of_endpoints h.lower h.upper, h.degree, h.exceptional_card,
    fun P h₁ h₂ hP E hE hm => h.red P h₁ h₂ hP E hE
      ((Experiment.finite_mismatch_iff X hE.1 localL).2 hm)⟩

-- P.M28597:80–111. The hypothesis on the local basis is the identity
-- supplied by P.M62188:107–110 after transporting to the residue fibre.
theorem finite_lift_of_sizes (X : fromArithmetic A = Coordinates.experiment) (S : ScaleRange n J t)
    {F : SystemsAt D n J t Λ} (i : Λ) (j : Fin n) (lo : t ^ growthParameter n / 2 ≤ i.1)
    (hi : i.1 ≤ t ^ growthParameter n) {T : Target A n J}
    (basis_eq : ∀ (P : Nat.Primes) h₁ h₂ (E : A.Ω → ZMod ((P : ℕ) ^ n)), A.uniform E →
      (F P h₁ h₂).comb (fun _ : Unit => E) (basis i j) = T P h₁ h₂ ((j : ℕ) + 1) E)
    (sizes : AllSizes R T t i) {z : ℝ} {L : A.Ω → ℤ}
    (hz : (growthParameter n * 530 : ℕ) * t ≤ z) (hz' : z ≤ 2 * J)
    (test : (fromArithmetic A).BoxTest J z L) :
    ∃ y bad, FiniteLift R X F (growthParameter n * 530) i j z L y bad := by
  have adm := S.admissible lo hi
  obtain ⟨ht, _, hl, hJ, _⟩ := adm.basic
  have t1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hj : (j : ℕ) + 1 ≤ n := j.2
  have small := growth_at (by linarith : 1 ≤ J) hj S.growth
  obtain ⟨y, bad, candidate, card, red⟩ := sizes _ hj z (adm.size_lower hz) hz' L test
  have error := error_budget t1 small
  refine ⟨y, bad, candidate.regular, candidate.mean, candidate.range.2 _ (by linarith),
    R.left (by linarith) candidate.range.1, candidate.degree.trans ?_,
    card.trans (mul_le_mul_of_nonneg_right error (by positivity)), fun P h₁ h₂ hP E hE count => ?_⟩
  · have cost := degree_budget t1 small (by linarith : 0 ≤ i.1) hi (by unfold growthParameter; omega)
    unfold slope
    push_cast
    linarith
  · rw [basis_eq P h₁ h₂ E hE]
    exact (red P h₁ h₂ hP E hE ((Experiment.finite_mismatch_iff X hE.1 test.1).1 count)).trans
      (error.trans (by linarith [show 0 ≤ t⁻¹ ^ 5 by positivity]))

end RationalAbcReading.Preliminary.Levels
