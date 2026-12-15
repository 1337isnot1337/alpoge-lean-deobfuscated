import RationalAbc.ExchangeWeights
import RationalAbc.SizeFamilies
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# From level systems to the first residue family

Each input weight is multiplied by the left endpoint of each level.
The Gram pairing picks up a quadratic factor. The mixed moment picks
up only a linear one. The fourth moment controls the error of truncating
the level distribution.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators
open MeasureTheory

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Exchange

-- Operations of the local arithmetic space used by the level and
-- collapsed systems. No normed-space axioms are implicitly assumed.
structure Geometry (A : ArithmeticData) (P : Nat.Primes) where
  add : A.Fibre P → A.Fibre P → A.Fibre P
  scale : ℝ≥0 → A.Fibre P → A.Fibre P
  inner : A.Fibre P → A.Fibre P → ℝ
  norm : A.Fibre P → ℝ
  mean : A.Fibre P → ℝ
  truncate : A.Fibre P → ℝ≥0 → A.Fibre P
  vector : ∀ {Δ : Type}, (A.Ω → Δ) → A.Fibre P
  normalized : A.Fibre P → Prop
  measurable : ∀ {Δ : Type}, (A.Ω → Δ) → A.Fibre P → Prop
  indep : ∀ {Γ Δ : Type}, (A.Ω → Γ) → (A.Ω → Δ) → Prop
  entropy : ∀ {Γ : Type}, (A.Ω → Γ) → ℝ
  Symmetry : Type
  act : Symmetry → A.Fibre P → A.Fibre P
  reindex : Symmetry → A.Ω → A.Ω

variable {A : ArithmeticData} {P : Nat.Primes}

-- Project 11 · P.M89833 · lines 18–29, 34–41, 44–50
structure LevelSystem (G : Geometry A P) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) where
  comb : ∀ {σ : Type} [Fintype σ], (σ → A.Ω → ZMod ((P : ℕ) ^ n)) → (σ × Λ × Fin n → ℝ≥0) → A.Fibre P
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a b,
    A.uniform (fun ω α => E α ω) → comb E (a + b) = G.add (comb E a) (comb E b)
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (t : ℝ≥0) a,
    A.uniform (fun ω α => E α ω) → comb E (t • a) = G.scale t (comb E a)
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a b, A.uniform (fun ω α => E α ω) →
    G.inner (comb E a) (comb E b) = ∑ α, ∑ l, ∑ j, ∑ j', (a (α, l, j) * b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (i : τ ↪ σ) a,
    A.uniform (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → comb E a = comb (E ∘ i) fun q => a (i q.1, q.2)
  equivariant : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a (g : G.Symmetry),
    A.uniform (fun ω α => E α ω) → G.act g (comb E a) = comb (fun α => E α ∘ G.reindex g) a
  shear : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a (α γ : σ) (β : (ZMod ((P : ℕ) ^ n))ˣ)
    (χ : ZMod ((P : ℕ) ^ n)) (i : Fin 2), α ≠ γ → A.uniform (fun ω α => E α ω) →
    (∀ l (m : ℕ), ∑ j : Fin n, (if m + i ≤ (j : ℕ) then a (α, l, j) else 0) ≤
      ∑ j : Fin n, if m ≤ (j : ℕ) then a (γ, l, j) else 0) →
    comb (Function.update E α fun ω => β * E α ω + ((P : ℕ) : ZMod ((P : ℕ) ^ n)) ^ (i : ℕ) * χ * E γ ω) a = comb E a
  translate : ∀ {Δ : Type} (E : A.Ω → ZMod ((P : ℕ) ^ n)) (Z : A.Ω → Δ) (κ : Δ → ZMod ((P : ℕ) ^ n)) a (ϱ : ℝ≥0),
    A.uniform E → G.indep E Z → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    G.add (comb (fun _ : Unit => fun ω => E ω + κ (Z ω)) a) (G.scale ϱ (G.vector Z)) =
      G.add (comb (fun _ : Unit => E) a) (G.scale ϱ (G.vector Z))
  moment_linear : ∀ {Δ : Type} (E : A.Ω → ZMod ((P : ℕ) ^ n)) (Z : A.Ω → Δ) a, A.uniform E → G.indep E Z →
    G.inner (comb (fun _ : Unit => E) a) (G.vector fun ω => (E ω, Z ω)) = ∑ l, ∑ j, (a ((), l, j) : ℝ) * (j + 1) * logRatio η
  normalized : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a,
    A.uniform (fun ω α => E α ω) → G.normalized (comb E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (Z : A.Ω → Δ) a b
    (y y' : A.Fibre P), A.uniform (fun ω α => E α ω) → G.indep (fun ω α => E α ω) Z → G.measurable Z y → G.measurable Z y' →
    A.distance P (G.add (comb E a) y) (G.add (comb E b) y') ^ 2 = A.distance P (comb E a) (comb E b) ^ 2 + A.distance P y y' ^ 2
  -- Project 11 · P.M89833 · lines 56–61
  distance_le : ∀ (E E' : A.Ω → ZMod ((P : ℕ) ^ n)) a (ϱ : ℝ≥0), A.uniform E → A.uniform E' → (∀ l, ∑ j, a ((), l, j) ≤ ϱ) →
    A.distance P (comb (fun _ : Unit => E) a) (comb (fun _ : Unit => E') a) ≤ 4 * ϱ * √(G.entropy fun ω => E ω - E' ω)
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a,
    A.uniform (fun ω α => E α ω) → G.mean (comb E a) = 0
  unit : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
    A.uniform (fun ω α => E α ω) → comb (fun α ω => β α * E α ω) a = comb E a
  -- Project 11 · P.M89833 · lines 53–55, k = 2
  -- Project 11 · P.M99878 · lines 38–39
  fourth : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a,
    A.uniform (fun ω α => E α ω) → ∃ μ : Measure ℝ,
      (∀ R : ℝ≥0, A.distance P (comb E a) (G.truncate (comb E a) R) ^ 2 =
        ∫ t, (max (|t| - R) 0) ^ 2 ∂μ) ∧
      Integrable (fun t : ℝ => t ^ (2 * 2)) μ ∧
      ∫ t, t ^ (2 * 2) ∂μ ≤ 3 * G.norm (comb E a) ^ 4

-- Project 11 · P.M36592 · lines 47–63
theorem truncation_le_fourth {μ : Measure ℝ} {d : ℝ} (A : ℝ≥0)
    (hd : d ^ 2 = ∫ t, (max (|t| - A) 0) ^ 2 ∂μ)
    (int : Integrable (fun t : ℝ => t ^ (2 * 2)) μ) :
    (A * d) ^ 2 ≤ ∫ t, t ^ (2 * 2) ∂μ := by
  rw [mul_pow, hd, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => by positivity) int (ae_of_all _ fun t => ?_)
  have hA : (0 : ℝ) ≤ A := A.2
  have h : A * max (|t| - A) 0 ≤ t ^ 2 := by
    rw [← sq_abs]
    rcases le_total (|t| - A) 0 with h | h
    · rw [max_eq_right h, mul_zero]
      positivity
    · rw [max_eq_left h]
      nlinarith [abs_nonneg t]
  have h0 : 0 ≤ A * max (|t| - A) 0 := by positivity
  dsimp only
  rw [← mul_pow, pow_mul]
  exact pow_le_pow_left₀ h0 h 2

variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A P}

-- Project 11 · P.M46990 · lines 37–67
structure FamilyRules (G : Geometry A P) (ζ : ResidueFamily A.Ω (A.Fibre P) P n) (κ κ₁ : ℝ) (l : ℝ≥0) : Prop where
  add : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a b,
    A.uniform (fun ω α => E α ω) → ζ E (a + b) = G.add (ζ E a) (ζ E b)
  smul : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (t : ℝ≥0) a,
    A.uniform (fun ω α => E α ω) → ζ E (t • a) = G.scale t (ζ E a)
  gram : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a b, A.uniform (fun ω α => E α ω) →
    G.inner (ζ E a) (ζ E b) = ∑ x, ∑ y, (a x : ℝ) * gramKernel σ n κ x y * b y
  sub : ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (i : τ ↪ σ) a,
    A.uniform (fun ω α => E α ω) → (∀ q, q.1 ∉ Set.range i → a q = 0) → ζ E a = ζ (E ∘ i) fun q => a (i q.1, q.2)
  equivariant : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a (g : G.Symmetry),
    A.uniform (fun ω α => E α ω) → G.act g (ζ E a) = ζ (fun α => E α ∘ G.reindex g) a
  shear : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a (α γ : σ) (β χ : ZMod ((P : ℕ) ^ n)),
    α ≠ γ → IsUnit β → A.uniform (fun ω α => E α ω) → (∀ m, tailWeight (fun j => a (α, j)) m ≤ tailWeight (fun j => a (γ, j)) m) →
    ζ (Function.update E α fun ω => β * E α ω + χ * E γ ω) a = ζ E a
  translate : ∀ {Δ : Type} (E : A.Ω → ZMod ((P : ℕ) ^ n)) (Z : A.Ω → Δ) (f : Δ → ZMod ((P : ℕ) ^ n)) a, A.uniform E → G.indep E Z →
    ∑ j, a ((), j) ≤ 1 →
    G.add (ζ (fun _ : Unit => fun ω => E ω + f (Z ω)) a) (G.scale l (G.vector Z)) =
      G.add (ζ (fun _ : Unit => E) a) (G.scale l (G.vector Z))
  distance_le : ∀ (E E' : A.Ω → ZMod ((P : ℕ) ^ n)) a, A.uniform E → A.uniform E' →
    A.distance P (ζ (fun _ : Unit => E) a) (ζ (fun _ : Unit => E') a) ≤
      4 * (l * ∑ j, a ((), j)) * √(G.entropy fun ω => E ω - E' ω)
  moment_linear : ∀ {Δ : Type} (E : A.Ω → ZMod ((P : ℕ) ^ n)) (Z : A.Ω → Δ) a, A.uniform E → G.indep E Z →
    G.inner (ζ (fun _ : Unit => E) a) (G.vector fun ω => (E ω, Z ω)) = weightedMoment n κ₁ fun j => a ((), j)
  normalized : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a,
    A.uniform (fun ω α => E α ω) → G.normalized (ζ E a)
  prod : ∀ {σ Δ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (Z : A.Ω → Δ) a b
    (y y' : A.Fibre P), A.uniform (fun ω α => E α ω) → G.indep (fun ω α => E α ω) Z → G.measurable Z y → G.measurable Z y' →
    A.distance P (G.add (ζ E a) y) (G.add (ζ E b) y') ^ 2 = A.distance P (ζ E a) (ζ E b) ^ 2 + A.distance P y y' ^ 2
  mean : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a,
    A.uniform (fun ω α => E α ω) → G.mean (ζ E a) = 0
  tail : ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) a (R : ℝ≥0),
    A.uniform (fun ω α => E α ω) → (R * A.distance P (ζ E a) (G.truncate (ζ E a) R)) ^ 2 ≤ 3 * G.norm (ζ E a) ^ 4

-- Project 11 · P.M46990 · lines 78–79
def collapse (U : LevelSystem G n η Λ) : ResidueFamily A.Ω (A.Fibre P) P n :=
  fun E a => U.comb E (spread η Λ a)

-- Project 11 · P.M36592 · lines 118–119
theorem collapsed_apply {σ : Type} [Fintype σ] (U : LevelSystem G n η Λ)
    (E : σ → A.Ω → ZMod ((P : ℕ) ^ n)) (a : σ × Fin n → ℝ≥0) :
    collapse U E a = U.comb E (spread η Λ a) := rfl

-- Project 11 · P.M36592 · lines 121–146
theorem collapse_rules (U : LevelSystem G n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x ∧ levelHi η x ≤ l) :
    FamilyRules G (collapse U) (∑ x ∈ Λ, levelLo η x ^ 2 * logRatio η) (∑ x ∈ Λ, levelLo η x * logRatio η) l where
  add E a b hE := by rw [collapsed_apply, spread_add, U.add E _ _ hE]; rfl
  smul E t a hE := by rw [collapsed_apply, spread_smul, U.smul E _ _ hE]; rfl
  gram E a b hE := (U.gram E _ _ hE).trans (gram_spread hη.2 (fun x hx => (hl x hx).1) a b)
  sub E i a hE h := U.sub E i _ hE fun q hq => by rw [spread, h (q.1, q.2.2) hq, zero_mul]
  equivariant E a g hE := U.equivariant E _ g hE
  shear E a α γ β χ hne hβ hE h := by
    obtain ⟨β, rfl⟩ := hβ
    have := U.shear E (spread η Λ a) α γ β χ 0 hne hE fun x m => by
      have := mul_le_mul_left (h m) (levelLo η x).toNNReal
      rwa [← tailWeight_spread, ← tailWeight_spread] at this
    simpa [collapsed_apply] using this
  translate E Z f a hE independent h := U.translate E Z f _ l hE independent fun x =>
    (spread_row_le hη.1 hl a () x).trans (mul_le_of_le_one_right' h)
  distance_le E E' a hE hE' := U.distance_le E E' (spread η Λ a) _ hE hE' (spread_row_le hη.1 hl a ())
  moment_linear E Z a hE independent := by
    exact (U.moment_linear E Z _ hE independent).trans (moment_spread hη.2 (fun x hx => (hl x hx).1) a)
  normalized E a hE := U.normalized E _ hE
  prod E Z a b y y' hE independent hy hy' := U.prod E Z _ _ y y' hE independent hy hy'
  mean E a hE := U.mean E _ hE
  tail E a R hE := by
    obtain ⟨μ, distance_sq, integrable, bound⟩ := U.fourth E (spread η Λ a) hE
    exact (truncation_le_fourth R (distance_sq R) integrable).trans bound

-- Project 11 · P.M27798 · line 43
-- Project 11 · P.M33051 · lines 16–32
-- A realization exhibits the level system used to define the first
-- family and explains how to read the abstract family predicate.
def Realized (A : ArithmeticData) : Prop :=
  ∀ {n : ℕ} (W : SizeWindow A n) (P : Nat.Primes), W.J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * W.J ^ 10 →
    ∃ (G : Geometry A P) (U : LevelSystem G n (mesh W.t) W.Λ), @Eq (ResidueFamily A.Ω (A.Fibre P) P n) (W.ζ P) (collapse U) ∧
      ∀ (ξ : ResidueFamily A.Ω (A.Fibre P) P n) (κ κ₁ : ℝ) (l : ℝ≥0),
        FamilyRules G ξ κ κ₁ l → A.familyRules P ξ κ κ₁ l

theorem first_family_laws {A : ArithmeticData} (realized : Realized A) : FirstFamilyLaws A := by
  intro n W P hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
  obtain ⟨G, U, he, interpret⟩ := realized W P (Nat.ceil_le.1 h₁) ((Nat.le_floor_iff (by positivity)).1 h₂)
  rw [he]
  refine ⟨interpret _ _ _ _ (collapse_rules U _ (mesh_bounds W.liftData.t_large) ?_), ?_⟩
  · intro x hx
    exact ⟨(W.liftData.mem x hx).1, (W.liftData.mem x hx).2.trans (by exact_mod_cast le_ceilingScale)⟩
  · intro σ _ _ E a β hE
    have eval (X : σ → A.Ω → ZMod ((P : ℕ) ^ n)) :
        W.ζ P X a = U.comb X (spread (mesh W.t) W.Λ a) :=
      congrArg (fun ξ : ResidueFamily A.Ω (A.Fibre P) P n => ξ X a) he
    rw [eval, eval]
    exact U.unit E (spread (mesh W.t) W.Λ a) β hE

end Exchange

end RationalAbcReading.Preliminary
