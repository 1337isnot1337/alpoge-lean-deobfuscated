import RationalAbc.LocalEstimate.SlotError
import RationalAbc.ExchangeUniformity
import RationalAbc.FrameAgreement
import RationalAbc.LevelSystems
import RationalAbc.SampleTransport

/-!
# Testing one active coordinate against a full tuple

For the single active label of P.M40186:68–87 we specialize the
comparison problem in P.M87778:14–25. A uniform tuple has a uniform
active coordinate. The restriction rule of P.M46990:47–63 deletes
the other coordinates, independently of how they are coupled.

At each selected prime assume a uniform F with mismatch probability
at most S.mismatch + 2J⁻⁵ and target distance at most S.residueError.
The same F works for every tuple test E there. The entropy bound
on F − Eᵢ and the family rules give a comparison without exceptional
primes when the weights consist of a single unit entry.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.Preliminary.Selection
open IntegerFrame ResidueSampling

variable {A : ArithmeticData} {n b C Q : ℕ} {S : SizeWitness A n} {J t : ℝ}
  {σ : Type} [Fintype σ] [DecidableEq σ] {L : Levels.Geometry A}

theorem uniform_row {X : Experiment} (h : X = Coordinates.experiment)
    {R : Type} [AddCommGroup R] [Fintype R] (E : σ → X.Ω → R)
    (i : σ) (hu : X.uniform fun ω a => E a ω) : X.uniform (E i) := by
  subst X
  exact Coordinates.laws.uniform_addHom hu (Pi.evalAddMonoidHom (fun _ => R) i)
    fun x => ⟨fun _ => x, rfl⟩

private theorem active_row (model : Levels.LocalModel L) (i : σ) (j : Fin n)
    {P : Nat.Primes} (hp : P ∈ S.primes) (E : σ → A.Ω → ZMod ((P : ℕ) ^ n))
    (hu : A.uniform fun ω a => E a ω) :
    S.ζ P E (Pi.single (i, j) 1) =
      S.ζ P (fun _ : Unit => E i) (Pi.single ((), j) 1) := by
  let u : Unit ↪ σ := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have support : ∀ q : σ × Fin n, q.1 ∉ Set.range u →
      (Pi.single (i, j) 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q outside
    exact Pi.single_eq_of_ne (fun eq => outside ⟨(), by rw [eq]; rfl⟩) _
  have eq : (fun q : Unit × Fin n =>
      (Pi.single (i, j) 1 : σ × Fin n → ℝ≥0) (u q.1, q.2)) = Pi.single ((), j) 1 := by
    apply funext
    rintro ⟨⟨⟩, l⟩
    change (Pi.single (i, j) 1 : σ × Fin n → ℝ≥0) (i, l) =
      (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), l)
    simp [Pi.single_apply]
  exact ((model.witness_rules S hp).sub E u _ hu support).trans
    (congrArg (S.ζ P (fun _ : Unit => E i)) eq)

/-- At each P ∈ S.primes assume this bound for all pairs of uniform
residue maps and every τ from their mismatch probability to 1/2. -/
def DifferenceEntropy (S : SizeWitness A n) (model : Levels.LocalModel L) : Prop :=
  ∀ P ∈ S.primes, ∀ F E : A.Ω → ZMod ((P : ℕ) ^ n),
    A.uniform F → A.uniform E → ∀ τ : ℝ,
    A.probability (fun ω => F ω ≠ E ω) ≤ τ → τ ≤ 1 / 2 →
    (model.fibre P).entropy (fun ω => F ω - E ω) ≤ Real.binEntropy τ + τ * (n * S.logCap)

theorem close_of_active_test (pre : Preconditions S b C J t Q)
    (h : fromArithmetic A = Coordinates.experiment) (model : Levels.LocalModel L)
    (entropy : DifferenceEntropy S model) (Z : σ → A.Ω → ℤ) (i : σ) (j : Fin n)
    (source : A.Global)
    (test : ∀ P ∈ S.primes, ∃ F : A.Ω → ZMod ((P : ℕ) ^ n), A.uniform F ∧
      A.probability (fun ω => F ω ≠ (Z i ω : ZMod ((P : ℕ) ^ n))) ≤ S.mismatch + 2 * J⁻¹ ^ 5 ∧
      A.distance P (A.reduce P source) (S.ζ P (fun _ : Unit => F) (Pi.single ((), j) 1)) ≤
        S.residueError) :
    CloseOn S Z (Pi.single (i, j) 1) source ((S.lam : ℝ) / (Q : ℝ) ^ 60)
      (100 * tolerance J) (J ^ 6) := by
  refine ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; positivity, ?_⟩
  intro P hp _ E he
  obtain ⟨F, hF, mismatch, close⟩ := test P hp
  have hu : A.uniform (E i) := uniform_row h E i he.1
  have small : A.probability (fun ω => F ω ≠ E i ω) ≤ slotMismatch t := by
    refine le_trans ?_ (slot_mismatch_bound pre).1
    refine Experiment.union_bound h mismatch he.2 ?_
    intro ω goodF goodE diff
    exact goodE ⟨i, fun eq => diff ((not_not.mp goodF).trans eq.symm)⟩
  have cost := entropy P hp F (E i) hF hu _ small (slot_mismatch_bound pre).2
  let w : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  have total : (∑ l, w ((), l)) = 1 := by simp [w, Pi.single_apply]
  have dist := (model.witness_rules S hp).distance_le F (E i) w hF hu
  rw [total, NNReal.coe_one, mul_one] at dist
  rw [active_row model i j hp E he.1]
  refine le_trans ?_ (slot_distance_budget pre)
  refine (L.local_triangle P _ (S.ζ P (fun _ : Unit => F) w) _).trans (add_le_add close ?_)
  exact dist.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt cost) (by positivity))

end RationalAbcReading.Preliminary.Selection
