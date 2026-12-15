import RationalAbc.LocalEstimate.BinomialShears

/-!
# Deducing both binomial shift estimates from one family

On the flag P, assume the diagonal with entries binom(−i−1,n)
loses at most n levels. Pascal's rule gives the bound for binom(−i,n).
For binom(i+1,n), use the coefficient of degree n in the product of
the two mutually inverse binomial series. Each lower-order product
loses at most n levels in total.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

-- Project 11 · P.M54098 · lines 13–42

def ShiftsFlag (P : ℤ → M.Sub Unit) (n : ℕ) (f : M.toSubmoduleModel.endomorphismAlgebra) : Prop := ∀ j, (P j).mapEnd f ≤ P (j - n)

namespace ShiftsFlag
variable {P : ℤ → M.Sub Unit} {m n : ℕ} {f g : M.toSubmoduleModel.endomorphismAlgebra}

theorem mono (anti : Antitone P) (h : ShiftsFlag P m f) (hmn : m ≤ n) : ShiftsFlag P n f :=
  fun j => (h j).trans (anti (by omega))

theorem one : ShiftsFlag P 0 1 := by
  intro j
  simp [Sub.mapEnd_one]

theorem zero : ShiftsFlag P n 0 := fun _ => (Sub.mapEnd_zero _).trans_le bot_le

theorem add (hf : ShiftsFlag P n f) (hg : ShiftsFlag P n g) : ShiftsFlag P n (f + g) :=
  fun j => (Sub.mapEnd_add_le _ _ _).trans (sup_le (hf j) (hg j))

theorem smul (c : K) (hf : ShiftsFlag P n f) : ShiftsFlag P n (c • f) :=
  fun j => (Sub.mapEnd_smul_le _ _ _).trans (hf j)

theorem mul (hf : ShiftsFlag P m f) (hg : ShiftsFlag P n g) : ShiftsFlag P (m + n) (f * g) := by
  intro j
  rw [Sub.mapEnd_mul, show j - (m + n : ℕ) = j - n - m by omega]
  exact (Sub.mapEnd_mono f (hg j)).trans (hf _)
end ShiftsFlag

-- Project 11 · P.M54098 · lines 44–91
variable (G : IntegerResolution M) {P : ℤ → M.Sub Unit}

theorem shifts_diagonal_sum {n : ℕ} {J : Type} (s : Finset J) {f : J → ℤ → K} (h : ∀ a ∈ s, ShiftsFlag P n (G.diagonal (f a))) :
    ShiftsFlag P n (G.diagonal (∑ a ∈ s, f a)) := by
  refine Finset.sum_induction f (fun g => ShiftsFlag P n (G.diagonal g)) (fun g g' hg hg' => ?_) ?_ h
  · rw [G.diagonal_map_add]; exact hg.add hg'
  · rw [← zero_smul K (0 : ℤ → K), G.diagonal_map_smul, zero_smul]; exact ShiftsFlag.zero

theorem chooseWeight_zero (a b : ℤ) : chooseWeight K a b 0 = 1 := by
  funext i; simp [chooseWeight]

theorem chooseWeight_succ (n : ℕ) : chooseWeight K (-1) 0 (n + 1) = chooseWeight K (-1) (-1) n + chooseWeight K (-1) (-1) (n + 1) := by
  funext i
  simp only [chooseWeight, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ]
  congr 2
  ring

theorem chooseWeight_opposite (n : ℕ) : chooseWeight K 1 1 (n + 1) =
    (-1 : K) • ∑ a ∈ Finset.range (n + 1), chooseWeight K 1 1 a * chooseWeight K (-1) (-1) (n + 1 - a) := by
  funext i
  have h := Ring.add_choose_eq (r := 1 * i + 1) (s := -1 * i + -1) (n + 1) (Commute.all _ _)
  rw [show 1 * i + 1 + (-1 * i + -1) = 0 by ring, Ring.choose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
    mul_one] at h
  simp only [chooseWeight, Pi.smul_apply, Finset.sum_apply, Pi.mul_apply, neg_one_smul]
  rw [eq_neg_of_add_eq_zero_right h.symm]
  push_cast
  rfl

theorem shifts_negative (anti : Antitone P) (h : ∀ n, ShiftsFlag P n (G.diagonal (chooseWeight K (-1) (-1) n))) (n : ℕ) :
    ShiftsFlag P n (G.diagonal (chooseWeight K (-1) 0 n)) := by
  cases n with
  | zero => rw [chooseWeight_zero, G.diagonal_one]; exact ShiftsFlag.one
  | succ n => rw [chooseWeight_succ, G.diagonal_map_add]; exact ((h n).mono anti n.le_succ).add (h (n + 1))

theorem shifts_positive (h : ∀ n, ShiftsFlag P n (G.diagonal (chooseWeight K (-1) (-1) n))) (n : ℕ) :
    ShiftsFlag P n (G.diagonal (chooseWeight K 1 1 n)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => rw [chooseWeight_zero, G.diagonal_one]; exact ShiftsFlag.one
    | succ n =>
      rw [chooseWeight_opposite, G.diagonal_map_smul]
      refine (shifts_diagonal_sum G _ fun a ha => ?_).smul _
      have ha := Finset.mem_range.1 ha
      have := (ih a ha).mul (h (n + 1 - a))
      rwa [Nat.add_sub_cancel' ha.le, ← G.diagonal_map_mul] at this

-- Project 11 · P.M81604 · lines 31–35
theorem shifts_both (G : IntegerResolution M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (h : ∀ (n : ℕ) j, (P j).mapEnd (G.diagonal (chooseWeight K (-1) (-1) n)) ≤ P (j - n)) :
    (∀ (n : ℕ) j, (P j).mapEnd (G.diagonal (chooseWeight K (-1) 0 n)) ≤ P (j - n)) ∧
      ∀ (n : ℕ) j, (P j).mapEnd (G.diagonal (chooseWeight K 1 1 n)) ≤ P (j - n) :=
  ⟨shifts_negative G anti h, shifts_positive G h⟩

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
