import RationalAbc.LevelAdmissibility

/-!
# From the prime systems to the simultaneous level supply

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M28597.
For fixed n, t and Λ, choose a system per prime before any sample, level
or coordinate is tested. The individual lifts may have different sets
of bad primes. Later arguments must therefore still take a union.
-/

open scoped NNReal
noncomputable section
namespace RationalAbcReading.Preliminary.Levels
open ResidueSampling

variable {A : ArithmeticData} {G : Geometry A} {D : LocalModel G} {R : Cutoffs G}
  {X : fromArithmetic A = Coordinates.experiment} {n : ℕ} {J t l : ℝ}

/-- The selected local inputs from P.M62188:107–110. A Model represents
a source system satisfying the compatibility test there. Only its image
in the residue fibre is used. The approximation law is projected to the
collapsed family as in P.M06879 and the size construction. -/
structure PrimeSystems (D : LocalModel G) where
  Model : Nat.Primes → ℕ → ℝ → ℝ → Type 1
  eval : ∀ {P n t l}, Model P n t l → ℕ → (A.Ω → ZMod ((P : ℕ) ^ n)) → A.Fibre P
  system : ∀ (P : Nat.Primes) (n : ℕ) (t : ℝ) (Λ : Finset ℝ), 0 < mesh t → mesh t < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ (P : ℕ)) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → levelHi (mesh t) l ≤ levelLo (mesh t) l') →
    7 ≤ (P : ℕ) → ∃ F : Exchange.LevelSystem (D.fibre P) n (mesh t) Λ,
      SquaredApproximation A P (mesh t) Λ (Exchange.collapse F) ∧
      ∀ i : Λ, ∃ M : Model P n t i, ∀ j : Fin n, ∀ E : A.Ω → ZMod ((P : ℕ) ^ n), A.uniform E →
        F.comb (fun _ : Unit => E) (basis i j) = eval M ((j : ℕ) + 1) E

abbrev PrimeSystems.Models (U : PrimeSystems D) (n : ℕ) (J t l : ℝ) :=
  ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → U.Model P n t l

def PrimeSystems.target (U : PrimeSystems D) (M : U.Models n J t l) : Target A n J :=
  fun P h₁ h₂ => U.eval (M P h₁ h₂)

-- The estimate of P.M54950:143–148 at the scales used by P.M28597.
def QuantitativeLifts (R : Cutoffs G) (U : PrimeSystems D) : Prop :=
  ∀ {n J t l}, A.heightBound 2000 → Admissible n J t l → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    ∀ M : U.Models n J t l, AllSizes R (U.target M) t l

/-- P.M40786:45–64, specialized to exponents 10 and 2 and with the
approximation predicate kept separately in LevelSupply. -/
def DetailedLifts (D : LocalModel G) (R : Cutoffs G) (X : fromArithmetic A = Coordinates.experiment)
    (n C : ℕ) (J t : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) P n) : Prop :=
  ∃ F : SystemsAt D n J t Λ,
    (∀ P h₁ h₂, @Eq (ResidueFamily A.Ω (A.Fibre P) P n) (ζ P) (Exchange.collapse (F P h₁ h₂))) ∧
    ∀ (i : Λ) (j : Fin n) (z : ℝ) (L : A.Ω → ℤ), C * t ≤ z → z ≤ 2 * J →
      (fromArithmetic A).BoxTest J z L → ∃ y bad, FiniteLift R X F C i j z L y bad

-- The meaning of the opaque field in ArithmeticData. The forward
-- direction opens an existing window. The reverse direction packages a
-- newly constructed level family for the downstream size argument.
def ReadsLevels (D : LocalModel G) (R : Cutoffs G) (X : fromArithmetic A = Coordinates.experiment) : Prop :=
  ∀ {n C J t Λ} (ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) P n),
    A.levelLifts C J t Λ ζ ↔ DetailedLifts D R X n C J t Λ ζ

theorem ReadsLevels.common (read : ReadsLevels D R X) : CommonSupply D := by
  intro n W witness
  obtain ⟨F, eq, perLevel⟩ := (read W.ζ).1 witness
  let S : Systems D W := ⟨F, eq⟩
  refine ⟨S, fun i j z L hz hz' test => ?_⟩
  obtain ⟨y, bad, h⟩ := perLevel i j z L hz hz' test
  exact ⟨y, bad, FiniteLift.single (F := S) h test.1⟩

-- P.M28597:38–111. Outside the prime interval a dummy family suffices.
theorem arithmetic_supply (read : ReadsLevels D R X) (U : PrimeSystems D)
    (sizes : QuantitativeLifts R U) : ArithmeticSupply A := by
  classical
  intro height n J t hn hT hJ growth Λ levels separated
  have S : ScaleRange n J t := ⟨hn, hT, hJ, growth⟩
  have ht : 3 ≤ t := by linarith [S.bounds.parameters.2.1, Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hη, hη'⟩ := mesh_bounds ht
  have adm : ∀ i : Λ, Admissible n J t i := fun i =>
    S.admissible (levels i i.2).1 (levels i i.2).2
  have existsAt := fun (P : Nat.Primes) (h₁ : J ^ 10 ≤ (P : ℕ)) (_ : (P : ℕ) ≤ 2 * J ^ 10) =>
    U.system P n t Λ hη hη' (fun l hl => ((adm ⟨l, hl⟩).prime_bounds h₁).2) separated
      (by
        have h : 20 ≤ J := S.bounds.J_large
        have h' := le_self_pow₀ (by linarith : 1 ≤ J) (by norm_num : (10 : ℕ) ≠ 0)
        exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith))
  choose F squared M basis_eq using existsAt
  let ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) P n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then
      Exchange.collapse (F P h.1 h.2) else fun _ _ => A.reduce P G.origin
  have eq : ∀ P h₁ h₂, @Eq (ResidueFamily A.Ω (A.Fibre P) P n) (ζ P) (Exchange.collapse (F P h₁ h₂)) := by
    intro P h₁ h₂
    funext σ _
    exact dite_eq_left ⟨h₁, h₂⟩
  refine ⟨ζ, fun P h₁ h₂ => ?_, (read ζ).2 ⟨F, eq, fun i j z L hz hz' test => ?_⟩⟩
  · rw [eq P h₁ h₂]
    exact squared P h₁ h₂
  · let family : U.Models n J t i := fun P h₁ h₂ => M P h₁ h₂ i
    exact finite_lift_of_sizes X S i j (levels i i.2).1 (levels i i.2).2
      (fun P h₁ h₂ => basis_eq P h₁ h₂ i j) (sizes height (adm i) growth family) hz hz' test

theorem size_construction_of_quantitative_lifts (read : ReadsLevels D R X) (U : PrimeSystems D)
    (sizes : QuantitativeLifts R U) (hc : A.heightBound 2000)
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y) (exchange : ExchangeLaw A) :
    SizeConstruction (CertifiedSizes A) :=
  size_construction_of_systems X hc (arithmetic_supply read U sizes) degree_nn read.common exchange

end RationalAbcReading.Preliminary.Levels
