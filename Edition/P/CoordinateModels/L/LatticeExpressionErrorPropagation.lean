/- Reading edition
Defines the atom count of lattice expressions and shows approximate meet-preserving maps
propagate distance errors linearly in atom count when evaluating sup and inf expressions,
bounding relative value differences.
-/

module

public import P.Analytic.L.LibraryRootAggregator
public import P.CoordinateModels.L.LatticeExpressionsAndStageDataPart2

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open FiniteRankModel SubmoduleModel

def atomCount {α : Type} : LatticeExpression α → ℕ
  | .atom _ => 1
  | .sup x y => atomCount x + atomCount y
  | .inf x y => atomCount x + atomCount y
theorem atomCount_map {α β : Type} (f : α → β) (x : LatticeExpression α) : atomCount (x.map f) = atomCount x := by
  induction x <;> simp_all [atomCount, LatticeExpression.map, LatticeExpression.compose_sum]

variable {L L' : Type} [CompleteValuedLattice L] [CompleteValuedLattice L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type}
  {s : α → L} {b : α → L'}

theorem one_le_atomCount (x : LatticeExpression α) : 1 ≤ atomCount x := by
  induction x <;> simp only [atomCount] <;> omega

private theorem dist_sup_le_add2 (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊔ b) (a' ⊔ b') ≤ ValuedLattice.dist2 a a' + ValuedLattice.dist2 b b' := by
  have h := ValuedLattice.valDist_sup_le b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [ValuedLattice.valDist_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), ValuedLattice.valDist_sup_le a a' b]

private theorem dist_inf_le_add2 (a a' b b' : L) :
    ValuedLattice.dist2 (a ⊓ b) (a' ⊓ b') ≤ ValuedLattice.dist2 a a' + ValuedLattice.dist2 b b' := by
  have h := ValuedLattice.valDist_inf_le b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [ValuedLattice.valDist_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), ValuedLattice.valDist_inf_le a a' b]

private theorem abs_rel_sub_rel_le_dist_add (a a' b b' : L) :
    |ValuedLattice.rel a b - ValuedLattice.rel a' b'| ≤ ValuedLattice.dist2 a a' + ValuedLattice.dist2 b b' := by
  rw [abs_le, ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.valDist_eq_rel_add_rel]
  constructor <;> linarith [ValuedLattice.rel_triangle a a' b, ValuedLattice.rel_triangle a' b' b,
    ValuedLattice.rel_triangle a' a b', ValuedLattice.rel_triangle a b b', ValuedLattice.rel_nonneg a a',
    ValuedLattice.rel_nonneg a' a, ValuedLattice.rel_nonneg b b', ValuedLattice.rel_nonneg b' b]

private theorem dist_map_sup_le_four_mul (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L}
    (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) :
    ValuedLattice.dist2 (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  obtain ⟨⟨hO, hM⟩, hOLe, hM'⟩ := And.intro h h'
  have mono : ∀ {T U : L}, T ≤ U → O ≤ U → f T ≤ f U := fun hTU hU =>
    inf_eq_left.1 (by rw [← inf _ _ hU, inf_eq_left.2 hTU])
  have hU : O ≤ S ⊔ S' := le_sup_of_le_left hO
  rw [ValuedLattice.valDist_comm, ValuedLattice.valDist_of_le (sup_le (mono le_sup_left hU) (mono le_sup_right hU))]
  have m₁ := ValuedLattice.val_sup_add_val_inf2 (f S) (f S')
  have m₂ := ValuedLattice.val_sup_add_val_inf2 S S'
  rw [← inf S S' hOLe] at m₁
  obtain ⟨-, l₁⟩ := abs_le.1 (len _ hU (sup_le hM hM'))
  obtain ⟨-, l₂⟩ := abs_le.1 (len _ (le_inf hO hOLe) (inf_le_left.trans hM))
  obtain ⟨l₃, -⟩ := abs_le.1 (len _ hO hM)
  obtain ⟨l₄, -⟩ := abs_le.1 (len _ hOLe hM')
  linarith

private theorem nonneg_of_everyAtom_dist_le {x : LatticeExpression α}
    (hx : x.everyAtom fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValuedLattice.dist2 (f (s a)) (b a) ≤ e) : 0 ≤ e := by
  induction x with
  | atom a => exact (ValuedLattice.valDist_nonneg _ _).trans hx.2
  | sup x y ih _ | inf x y ih _ => exact ih hx.1

theorem eval_bounds_and_dist_le (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : LatticeExpression α}
    (hx : x.everyAtom fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValuedLattice.dist2 (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧
      ValuedLattice.dist2 (f (x.eval s)) (x.eval b) ≤ (5 * atomCount x - 4) * e := by
  induction x with
  | atom a => exact ⟨hx.1, by simp only [LatticeExpression.eval, atomCount]; push_cast; linarith [hx.2]⟩
  | sup x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, hxBound3⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, hDegY4⟩ := ihy hx.2
    refine ⟨⟨le_sup_of_le_left hX, sup_le hX' hY'⟩, ?_⟩
    simp only [LatticeExpression.eval, atomCount]; push_cast
    linarith [dist_map_sup_le_four_mul inf len ⟨hX, hX'⟩ ⟨hY, hY'⟩, dist_sup_le_add2 (f (x.eval s)) (x.eval b)
      (f (y.eval s)) (y.eval b), ValuedLattice.valDist_triangle (f (x.eval s ⊔ y.eval s))
      (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)]
  | inf x y ihx ihy =>
    obtain ⟨⟨hX, hX'⟩, hxBound3⟩ := ihx hx.1
    obtain ⟨⟨hY, hY'⟩, hDegY4⟩ := ihy hx.2
    have := dist_inf_le_add2 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have := nonneg_of_everyAtom_dist_le hx.1
    refine ⟨⟨le_inf hX hY, inf_le_left.trans hX'⟩, ?_⟩
    simp only [LatticeExpression.eval, atomCount]; rw [inf _ _ hY]; push_cast; linarith

theorem abs_rel_eval_sub_le (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : LatticeExpression α}
    (hx : x.everyAtom fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValuedLattice.dist2 (f (s a)) (b a) ≤ e)
    (hy : y.everyAtom fun a => (O ≤ s a ∧ s a ≤ M) ∧ ValuedLattice.dist2 (f (s a)) (b a) ≤ e) :
    |ValuedLattice.rel (x.eval s) (y.eval s) - ValuedLattice.rel (x.eval b) (y.eval b)| ≤
      5 * (atomCount x + atomCount y) * e := by
  obtain ⟨⟨hX, hX'⟩, hxBound3⟩ := eval_bounds_and_dist_le inf len hx
  obtain ⟨⟨hY, hY'⟩, hDegY4⟩ := eval_bounds_and_dist_le inf len hy
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_rel_sub_rel_le_dist_add (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  obtain ⟨l₁, l₂⟩ := abs_le.1 (len _ hX hX')
  obtain ⟨l₃, l₄⟩ := abs_le.1 (len _ (le_inf hX hY) (inf_le_left.trans hX'))
  have := nonneg_of_everyAtom_dist_le hx
  rw [abs_le]; unfold ValuedLattice.rel at *; rw [← inf _ _ hY] at h₁ h₂; push_cast
  constructor <;> linarith

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
