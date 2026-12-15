import RationalAbc.LocalEstimate.BoxNodeShift
import RationalAbc.SampleTransport

/-!
# One exceptional set for all interpolation nodes

Project 11, P.M14673:78–101, P.M93939:60–78 and P.M56624:67–79.
We assume one identity of distances from P.M14673:93–101 for every
permutation reindexing in both directions. The parameter action
assigns a lift to each permutation. With an exact box law, choose
one relabeling per node before choosing the prime. Pulling a coupling
back through its inverse costs 2k exp(z γ − z α) in failure probability
and preserves the original exceptional set of primes.
-/

noncomputable section
open scoped NNReal
namespace RationalAbcReading.Preliminary.Selection
open ResidueSampling IntegerFrame LocalGeometry.PrimeCosts.Congruence

variable {σ : Type} [Fintype σ] [DecidableEq σ] {A : ArithmeticData} {z : σ → ℝ}
  {Z Z' : σ → A.Ω → ℤ} {α γ : σ} {q n k : ℕ} {S : SizeWitness A n} {p e m δ : ℝ}

private theorem box_local {X : Experiment} {h : X = Coordinates.experiment}
    {Z : σ → X.Ω → ℤ} (box : BoxTuple h Z z) (i : σ) : X.localMap (Z i) := by
  subst X
  exact box.1 i

theorem coupled_after_alignment [NeZero q]
    {h : fromArithmetic A = Coordinates.experiment}
    {r : Equiv.Perm A.Ω} (hr : Reindexes h r) (hi : Reindexes h r.symm)
    (loc : ∀ i, A.localMap (Z i)) (agree : Agrees A (fun i => Z i ∘ r) Z' δ)
    {E : σ → A.Ω → ZMod q} (sample : A.coupled q Z' E (p - δ)) :
    A.coupled q Z (fun i => E i ∘ r.symm) p := by
  have mismatch : A.probability (fun ω => ∃ i, E i ω ≠ (Z i (r ω) : ZMod q)) ≤ p := by
    refine (Experiment.union_bound h sample.2 agree ?_).trans_eq (sub_add_cancel p δ)
    rintro ω he ha ⟨i, bad⟩
    have hZ : Z i (r ω) = Z' i ω := of_not_not fun ne => ha ⟨i, ne⟩
    exact he ⟨i, by rwa [hZ] at bad⟩
  have moved := @Reindexes.coupled (fromArithmetic A) h r.symm σ _ _ q _
    (fun i => Z i ∘ r) E p hi (fun i => hr.local_map (Z := Z i) (loc i)) sample.1 mismatch
  exact ⟨moved.1, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using moved.2⟩

/-- Use k both as the number of nodes and as a bound on their magnitudes.
Apply the universal distance identity to the permutations chosen below. -/
theorem BoxTuple.node_comparison {h : fromArithmetic A = Coordinates.experiment}
    (box : BoxTuple h Z z) (ne : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    {y : A.Global} (close : CloseOn S Z a y e p m)
    (action : Equiv.Perm A.Ω → A.Global)
    (equivariant : ∀ r : Equiv.Perm A.Ω, Reindexes h r → Reindexes h r.symm →
      ∀ P ∈ S.primes, ∀ E : σ → A.Ω → ZMod ((P : ℕ) ^ n), A.uniform (fun ω i => E i ω) →
        A.distance P (A.reduce P (action r)) (S.ζ P E a) =
          A.distance P (A.reduce P y) (S.ζ P (fun i => E i ∘ r.symm) a))
    (N : Fin k → ℤ) (bound : ∀ v, |N v| ≤ k) :
    ∃ r : Fin k → Equiv.Perm A.Ω,
      (∀ v, Reindexes h (r v) ∧ Reindexes h (r v).symm) ∧
      S.exceptAtMost m fun P => ∀ v E,
        A.coupled ((P : ℕ) ^ n) (undo Z α γ (-N v)) E (p - 2 * k * Real.exp (z γ - z α)) →
        A.distance P (A.reduce P (action (r v))) (S.ζ P E a) ≤ e := by
  choose r hr hi agree using fun v => box.align_shear ne (bound v)
  obtain ⟨bad, count, good⟩ := close
  refine ⟨r, fun v => ⟨hr v, hi v⟩, bad, count, ?_⟩
  intro P hp outside v E sample
  rw [equivariant _ (hr v) (hi v) P hp E sample.1]
  exact good P hp outside _ (coupled_after_alignment (hr v) (hi v)
    (box_local box) (agree v) sample)

end RationalAbcReading.Preliminary.Selection
