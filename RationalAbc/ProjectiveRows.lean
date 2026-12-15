import RationalAbc.ProjectiveExchange
import RationalAbc.Lifts.PreOperator

/-!
# Two rows of a projective pair

For the coordinate experiment, a shear or swap preserves uniformity.
This uses only the first conclusion of P.M07926 lines 320–329. We
split the combination using its own single-row values. The archive
also identifies those values with a separately given level family.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

-- Project 11 · P.M07926 · lines 314–319
def firstRow {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω

def secondRow {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂

open ResidueSampling

variable {A : ArithmeticData} {P : Nat.Primes} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A P}

-- Project 11 · P.M07926 · lines 320–329
-- Project 11 · P.M99009 · lines 61–65
/-- A shear or swap followed by the conversion from a pair to a two-row tuple. -/
theorem uniform_projective_rows (h : fromArithmetic A = Coordinates.experiment)
    {p : ℕ} {R : Type} [CommRing R] [Fintype R] {E₁ E₂ : A.Ω → R}
    (hE : A.uniform fun ω => (E₁ ω, E₂ ω)) (s : OnePoint (ZMod p)) :
    A.uniform fun ω i => ![firstRow E₁ E₂ s, secondRow E₁ E₂ s] i ω := by
  have transport : ∀ {E : (fromArithmetic A).Ω → R × R}, (fromArithmetic A).uniform E →
      ∀ e : R × R ≃ (Fin 2 → R), (fromArithmetic A).uniform (e ∘ E) := by
    rw [h]
    exact fun hu e => Coordinates.Uniform.equiv hu e
  let e : R × R ≃ R × R := match s with
    | OnePoint.infty => Equiv.prodComm _ _
    | (t : ZMod p) => Equiv.prodCongrLeft fun y => Equiv.addRight (t.val * y)
  have eq : (fun ω i => ![firstRow E₁ E₂ s, secondRow E₁ E₂ s] i ω) =
      (e.trans (finTwoArrowEquiv _).symm) ∘ (fun ω => (E₁ ω, E₂ ω)) := by
    funext ω i
    cases s <;> fin_cases i <;> rfl
  rw [eq]
  exact transport hE _

namespace LevelSystem

variable (U : LevelSystem G n η Λ)

-- Project 11 · P.M99009 · lines 104–109
/-- Read a single level operator from the combination by a unit spike.
Index zero has no active coordinate, since the generator uses one-based indices. -/
def unitValue (l : Λ) (m : ℕ) : LevelOperator A.Ω (A.Fibre P) P n :=
  fun E => U.comb (fun _ : Unit => E) (generator () l m)

theorem unitValue_succ (l : Λ) (j : Fin n) (E : A.Ω → ZMod ((P : ℕ) ^ n)) :
    U.unitValue l (j + 1) E =
      U.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) := by
  classical
  unfold unitValue
  congr 1
  funext ⟨_, l', i⟩
  simp [generator, spike, Prod.mk.injEq, ite_and, Fin.val_inj]

private theorem restrict_generator (l : Λ) (m : ℕ) (E : Fin 2 → A.Ω → ZMod ((P : ℕ) ^ n))
    (hE : A.uniform fun ω δ => E δ ω) (δ : Fin 2) :
    U.comb E (generator δ l m) = U.unitValue l m (E δ) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => δ, fun _ _ _ => Subsingleton.elim _ _⟩
  rw [U.sub E i (generator δ l m) hE fun q hq => by
    have hne : q.1 ≠ δ := fun e => hq ⟨(), e.symm⟩
    simp [generator, hne]]
  change U.comb (fun _ : Unit => E δ) _ = _
  unfold unitValue
  congr 1
  funext ⟨u, l', j⟩
  change generator δ l m (δ, l', j) = generator () l m (u, l', j)
  cases u
  simp [generator]

-- Project 11 · P.M89833 · lines 64–70
private theorem as_pair (l : Λ) (j : Fin n) (E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n))
    (s : OnePoint (ZMod (P : ℕ))) :
    shiftedPairCombination U l j E₁ E₂ s =
      U.comb ![firstRow E₁ E₂ s, secondRow E₁ E₂ s] (pairWeight (0 : Fin 2) 1 l j) := by
  have weights : (fun q : Fin 2 × Λ × Fin n =>
        if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then (1 : ℝ≥0) else 0) =
      pairWeight (0 : Fin 2) 1 l j := by
    funext ⟨i, l', j'⟩
    fin_cases i
    · simp [pairWeight_left zero_ne_one, spike, ite_and]
    · simp [pairWeight_right zero_ne_one, spike, ite_and]
  rw [← weights]
  cases s <;> rfl

variable [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]
  (h : fromArithmetic A = Coordinates.experiment)
  (add_eq : ∀ x y, G.add x y = x ⊞₂ y) (cone : ConeOperations G)

-- Project 11 · P.M99009 · lines 57–79
-- This is the internal splitting for U. The stronger archived result
-- uses the external operators (T l).G, including their zero operator.
include h add_eq in
theorem split_pair (l : Λ) (j : Fin n) {E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n)}
    (hE : A.uniform fun ω => (E₁ ω, E₂ ω)) (s : OnePoint (ZMod (P : ℕ))) :
    shiftedPairCombination U l j E₁ E₂ s =
      U.unitValue l (j + 1) (firstRow E₁ E₂ s) ⊞₂ U.unitValue l j (secondRow E₁ E₂ s) := by
  have hu := uniform_projective_rows h hE s
  rw [U.as_pair, pairWeight, U.add _ _ _ hu, add_eq, U.restrict_generator _ _ _ hu,
    U.restrict_generator _ _ _ hu]
  rfl

-- Project 11 · P.M99009 · lines 90–97
-- Instead of separate single-row norm and orthogonality calculations,
-- evaluate the diagonal of the level Gram form on the two spikes.
include h cone in
omit [HadamardSpace (A.Fibre P)] in
theorem pair_norm_sq (l : Λ) (j : Fin n) {E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n)}
    (hE : A.uniform fun ω => (E₁ ω, E₂ ω)) (s : OnePoint (ZMod (P : ℕ))) :
    coneNorm (shiftedPairCombination U l j E₁ E₂ s) ^ 2 = (2 * j + 1) * logRatio η := by
  have hu := uniform_projective_rows h hE s
  rw [U.as_pair, ← coneInner_self, ← cone.inner_eq, U.gram _ _ _ hu]
  exact levelGram_pairWeight (η := η) (α := (0 : Fin 2)) (γ := 1) zero_ne_one l j

end LevelSystem

end RationalAbcReading.Preliminary.Exchange
