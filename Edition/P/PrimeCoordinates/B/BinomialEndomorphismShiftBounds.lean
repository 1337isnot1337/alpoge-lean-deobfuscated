/- Reading edition
Defines filtration shift bounds for endomorphisms and uses binomial identities to transfer
bounds from coefficients at −i−1 to those at −i and i+1.
-/

module
public import P.PrimeCoordinates.G.GradedSL2ModelData
public import P.Auxiliary.I.InvariantSubspacesAndIdempotents

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def HasShiftBound (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toSubmoduleModel.endomorphismAlgebra) : Prop := ∀ j, (P j).mapEnd f ≤ P (j - n)

namespace HasShiftBound
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem mono (anti : Antitone P) (h : HasShiftBound P m f) (hmn : m ≤ n) : HasShiftBound P n f :=
  fun j => (h j).trans (anti (by omega))

theorem one2 : HasShiftBound P 0 1 := fun j => by rw [(P j).mapEnd_one, Nat.cast_zero, sub_zero]

theorem topPath : HasShiftBound P n 0 := fun j => (P j).mapEnd_zero.trans_le bot_le

theorem add (hf : HasShiftBound P n f) (hg : HasShiftBound P n g) : HasShiftBound P n (f + g) :=
  fun j => ((P j).mapEnd_add_le f g).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : HasShiftBound P n f) : HasShiftBound P n (c • f) := fun j => by
  rintro _ ⟨x, hx, rfl⟩
  exact (P (j - n)).1.smul_mem c (hf j ⟨x, hx, rfl⟩)

theorem mul (hf : HasShiftBound P m f) (hg : HasShiftBound P n g) : HasShiftBound P (m + n) (f * g) := fun j => by
  rw [(P j).mapEnd_mul, show j - ((m + n : ℕ) : ℤ) = j - n - m by push_cast; ring]
  exact (SubmoduleModel.Sub.map_end_mono f (hg j)).trans (hf (j - n))
end HasShiftBound

variable (G : IntegerGrading M) {P : ℤ → M.Sub Unit}

theorem graded_sum {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, HasShiftBound P n (G.subst_computed_inputs (f a))) :
    HasShiftBound P n (G.subst_computed_inputs (∑ a ∈ s, f a)) := by
  have h0 : G.subst_computed_inputs 0 = 0 := by simpa using G.diagonal_smul2 0 0
  exact Finset.sum_induction f (fun g => HasShiftBound P n (G.subst_computed_inputs g))
    (fun a b ha hb => G.diagonal_add2 a b ▸ ha.add hb) (h0 ▸ HasShiftBound.topPath) h

theorem affine_choose_zero (a b : ℤ) : binomialSequence K a b 0 = 1 :=
  funext fun i => by delta binomialSequence; simp

theorem neg_choose_succ_eq_add (n : ℕ) : binomialSequence K (-1) 0 (n + 1) = binomialSequence K (-1) (-1) n + binomialSequence K (-1) (-1) (n + 1) :=
  funext fun i => by
    delta binomialSequence
    simp only [Pi.add_apply]
    rw [show -1 * i + 0 = -1 * i + -1 + 1 by ring, Ring.choose_succ_succ, Int.cast_add]

theorem pos_shift_choose_succ_eq_neg_sum (n : ℕ) : binomialSequence K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), binomialSequence K 1 1 a * binomialSequence K (-1) (-1) (n + 1 - a) := funext fun i => by
  have v := Ring.add_choose_eq (R := ℤ) (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Ring.choose (1 * i + 1) a * Ring.choose (-1 * i + -1) b),
    Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right, mul_one] at v
  delta binomialSequence
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, smul_eq_mul]
  rw [eq_neg_of_add_eq_zero_right v.symm]
  push_cast
  ring

theorem neg_choose_shift_bound (anti : Antitone P) (h : ∀ n, HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n))) (n : ℕ) :
    HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) := by
  cases n with
  | zero => rw [affine_choose_zero, G.diagonal_one2]; exact HasShiftBound.one2
  | succ n => rw [neg_choose_succ_eq_add, G.diagonal_add2]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem pos_shift_choose_shift_bound (h : ∀ n, HasShiftBound P n (G.subst_computed_inputs (binomialSequence K (-1) (-1) n))) (n : ℕ) :
    HasShiftBound P n (G.subst_computed_inputs (binomialSequence K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [affine_choose_zero, G.diagonal_one2]; exact HasShiftBound.one2
    | succ n =>
      rw [pos_shift_choose_succ_eq_neg_sum, G.diagonal_smul2]
      refine HasShiftBound.smul _ (graded_sum G _ fun a ha => ?_)
      have ha := Finset.mem_range.1 ha
      have := (ih a (by omega)).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' (by omega : a ≤ n + 1), ← G.diagonal_mul2] at this

end AuxiliaryTheory.PrimeCoordinates.FiltrationSteps
