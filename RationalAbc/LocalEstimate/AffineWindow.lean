import RationalAbc.LocalEstimate.SectionNullity
import RationalAbc.LocalEstimate.SectionLevels

/-!
# A dimension bound in a finite affine chart

Place the query at zero and the nodes at distinct nonzero field elements.
Multiplication by X sends every length-e constrained column into the
constraints at length e+1, inside the kernel of evaluation at zero.
Thus the length of the output step is bounded above by the gain
in constraint length, even for nodes that do not come from integers.
Summing gives a lower bound on the final constraint length.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial RationalAbcReading.LocalGeometry.LinearSystems
open RationalAbcReading.LocalGeometry.PrimeCosts.Congruence.SectionCosts
open SubmoduleModel ValuedSpace
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation

open JetSteps GapFrame
variable {K : Type} [Field K] {M : ValuedSpace.{0} K} {k R : ℕ}
  {N : Finset (OnePoint K)} {z : OnePoint K → M.UnitFiltration}
  {b : Fin k → K} (inj : Function.Injective b)
  (cover : ∀ v, v ∈ N ↔ ∃ i, (b i : OnePoint K) = v)
  (levels : ∀ i, IntegralLevels (z (b i)) R)
  (away : ∀ i, (0 : K) ≠ b i)

-- Project 11 · P.M49581 · lines 34–47, multiplication direction
include cover away in
theorem multiply_at_zero_le (e : ℕ) :
    constraints N id R ⊥ (fun v => (z v).step) e ≤
      (constraints N id R ⊥ (fun v => (z v).step) (e + 1)).comap2 (multiply (X - C (0 : K)) e (e + 1)) := by
  intro x hx
  rw [Sub.mem_comap2, constraint_test (z := z) cover]
  intro v
  obtain ⟨u, hu, he⟩ := (constraint_test (z := z) cover).1 hx v
  let Z := nodeLevels b z v
  have anti : Antitone Z := fun _ _ le => Submodule.comap_mono ((z (b v)).anti (Int.cast_le.2 le))
  have mono : Monotone (fun i : ℕ => Z (R - i : ℤ)) :=
    fun _ _ le => anti (sub_le_sub_left (Int.ofNat_le.mpr le) _)
  refine ⟨_, (bidiagonal_test (sub_ne_zero.mpr (away v).symm) mono u).mpr hu, ?_⟩
  rw [← matrixAction_mul_apply, ← multiply_origin, matrixAction_mul_apply, he]

-- Project 11 · P.M49581 · lines 78–82, P.M07097 · lines 46–50
-- Keep the inequality supplied by multiplication, without requiring division.
include inj cover levels away in
theorem dimension_at_zero_le {x : M.UnitFiltration} (jet : ReadsJet N z (0 : K) R x) (e : ℕ) :
    ∑ j ∈ Finset.range e, subspaceLength (x.step ((k * R : ℕ) - j)) ≤
      subspaceLength (constraints N id R ⊥ (fun v => (z v).step) e) := by
  induction e with
  | zero => rw [Finset.range_zero, Finset.sum_empty]; exact length_nonneg _
  | succ j ih =>
    have index : (((N.card * R : ℕ) : ℤ) - ⌈((k * R : ℕ) : ℝ) - j⌉ + 1).toNat = j + 1 := by
      rw [node_count inj cover,
        show ((k * R : ℕ) : ℝ) - j = ((((k * R : ℕ) : ℤ) - j : ℤ) : ℝ) by push_cast; rfl,
        Int.ceil_intCast]
      omega
    rw [Finset.sum_range_succ, jet _, JetSteps.output, index]
    simp only [id_eq, sup_bot_eq, show representative ((0 : K) : OnePoint K) = ((0 : K), 1) from rfl]
    rw [off_node_evaluation inj cover levels away]
    have count := evaluation_length (M := M) (0 : ℤ)
      (constraints N id R ⊥ (fun v => (z v).step) (j + 1))
    rw [Int.cast_zero] at count
    rw [count, add_comm, sub_add_eq_add_sub, sub_le_iff_le_add]
    exact add_le_add le_rfl (ih.trans (length_mono (multiply_at_zero_le cover away j)))

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
