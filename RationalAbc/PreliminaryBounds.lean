import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import RationalAbc.Height
import RationalAbc.Weights.Coordinates

/-!
# Choosing the size and grid for preliminary prime selection

The auxiliary system uses a grid of integer points. Two bounds suffice for
extending vanishing from the grid. Taking their minimum lets us use the
factorial bound to count the points and the recursive bound to index them.

With base 2k + 2, every cost below is paid for by an explicit exponent.
The largest count has one factor for each Witt coordinate in an enlarged
set of slots. The final two estimates pay for the error 1 / inputScale
and for s iterations of the local argument.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M35199 · lines 9–13
def gridRecurrence : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, M => 2 * M + gridRecurrence l (8 * (2 * M + 1) ^ 2)

def recursiveGridBound (d n M : ℕ) : ℕ := gridRecurrence (n * d) M

-- Project 11 · P.M18430 · line 7
def factorialGridBound (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

-- Project 11 · P.M09895 · lines 16–23
def lossRate (k : ℕ) : ℝ := 1 / (12 * (k : ℝ) ^ 2)

def stageCost (k : ℕ) : ℝ := (k : ℝ) ^ 2 + k

-- The stage scale is zero at the initial step. The subsequent scales
-- form a geometric progression indexed backwards from the final step.
def stageScale (k s j : ℕ) : ℝ := if j = 0 then 0 else 1 / (4 * stageCost k) *
    (lossRate k / (k : ℝ) ^ 2) ^ (s - j)

def slack (k s : ℕ) : ℝ := stageScale k s 1 * lossRate k / (20 * (k : ℝ) ^ 2)

-- Project 11 · P.M09895 · lines 38–43
def gridOrder (k s : ℕ) : ℕ := ⌈(k : ℝ) / slack k s⌉₊

def recursiveGridSize (d n k s : ℕ) : ℕ := recursiveGridBound d n (gridOrder k s)

def countFactor (k s j : ℕ) : ℝ :=
    ((k : ℝ) ^ 2 / (3 * lossRate k) + 2) ^ (j + 1) / (stageScale k s 1 * lossRate k)

-- Project 11 · P.M09895 · line 48
-- Variables, relations, factors at each stage, copies of variables, and one extra slot.
abbrev Slot (ι κ φ : Type) (s : ℕ) : Type := ι ⊕ κ ⊕ (Fin s × φ) ⊕ (Fin s × ι) ⊕ Unit

section
-- Project 11 · P.M09895 · lines 56–59
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)
def slotDepth : Slot ι κ φ s → ℕ
  | .inr (.inr (.inl _)) => 1
  | _ => n
end

-- Project 11 · P.M71072 · lines 10–14
class Parameters where
  sz : ℕ → ℕ
  size_lower : ∀ k, 100 * k ^ 3 + 24 ≤ sz k
  grid : ℕ → ℕ → ℕ → ℕ
  grid_le : ∀ d n M, grid d n M ≤ recursiveGridBound d n M

section
variable [Parameters]

-- Project 11 · P.M71072 · lines 22–23
def chosenGrid (ι : Type) [Fintype ι] (n s k : ℕ) : ℕ := Parameters.grid (Fintype.card ι) n
    (gridOrder k s)

-- Project 11 · P.M71072 · lines 29–40
variable (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ)

-- The count uses all Witt coordinates. The logarithmic cost uses the full
-- recursive grid, whereas the final complexity uses only the chosen grid.
structure LocalBounds : Prop where
  le : s ≤ k
  pos : 0 < slack k s
  count : countFactor k s s / Parameters.sz k < (slack k s / 2) ^ Fintype.card (WittCoordIdx
      (slotDepth ι κ φ n s))
  theta : 3 ≤ slack k s * Parameters.sz k
  grid : chosenGrid ι n s k < Parameters.sz k
  log : (k + 1 : ℝ) * Real.log ((recursiveGridSize (Fintype.card ι) n k s + 2) *
      (k + 1)) + 2 ≤ lossRate k / k * Parameters.sz k
  complexity : (k + 2) ^ s * ((1 + (chosenGrid ι n s k + 1) ^ Fintype.card ι) + 4) ≤ Parameters.sz k
end

-- Project 11 · P.M20129 · lines 7–32
private theorem gridRecurrence_mono_input {l M M' : ℕ} (hM : M ≤ M') :
    gridRecurrence l M ≤ gridRecurrence l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem gridRecurrence_mono_steps (M : ℕ) : Monotone fun l => gridRecurrence l M :=
  monotone_nat_of_le_succ fun l =>
    (gridRecurrence_mono_input (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem gridRecurrence_mono {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    gridRecurrence l M ≤ gridRecurrence l' M' :=
  (gridRecurrence_mono_input hM).trans (gridRecurrence_mono_steps M' hl)

-- One recursive step raises the upper bound to a cube.
theorem gridRecurrence_le (l M : ℕ) : gridRecurrence l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc gridRecurrence (l + 1) M = 2 * M + gridRecurrence l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

-- Project 11 · P.M20664 · lines 7–77
-- Write the slack as the reciprocal of an integer. In particular the
-- ceiling in gridOrder is exact, so there is no rounding loss.
theorem slack_eq (k s : ℕ) (hk : 1 ≤ k) :
    slack k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : lossRate k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold lossRate; field_simp
  unfold slack stageScale stageCost
  rw [ite_eq_right one_ne_zero, hr, div_pow, one_pow]
  unfold lossRate
  push_cast
  field_simp
  ring

theorem denominator_ge_two (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem gridOrder_eq (k s : ℕ) (hk : 1 ≤ k) :
    gridOrder k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold gridOrder
  rw [slack_eq k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem slack_pos (k s : ℕ) (hk : 1 ≤ k) : 0 < slack k s := by
  have hX2 := denominator_ge_two k s hk
  have hden_pos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [slack_eq k s hk]
  exact one_div_pos.mpr hden_pos

section powers
variable {a k s : ℕ}

theorem quartic_le (k : ℕ) : 16 * k ^ 4 + 16 * k ^ 3 + 16 ≤ (2 * k + 2) ^ 4 := by
  have : (2 * k + 2) ^ 4 = 16 * k ^ 4 + 16 * k ^ 3 + 16 + (48 * k ^ 3 + 96 * k ^ 2 + 64 * k) :=
      by ring
  omega

theorem denominator_le (hk : 1 ≤ k) (hs : s ≤ a) :
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) ≤ (2 * k + 2) ^ (4 * a + 11) := by
  have q := quartic_le k
  have h₁ : 960 ≤ (2 * k + 2) ^ 5 := le_trans
      (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ 2 * k + 2 by omega) 5)
  have h₂ : k ^ 2 + k ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ a :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  calc _ ≤ (2 * k + 2) ^ 5 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 2 * ((2 * k + 2) ^ 4) ^ a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
    _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * a)]

theorem countFactor_le (hk : 1 ≤ k) (hs : s ≤ a) : countFactor k s s ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (4 * (a + 1) +
    (4 * a + 11)) := by
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he : (k : ℝ) ^ 2 / (3 * lossRate k) = 4 * (k : ℝ) ^ 4 := by
    unfold lossRate; field_simp; ring
  have hc : stageScale k s 1 * lossRate k = 20 * (k : ℝ) ^ 2 * slack k s := by
    unfold slack; field_simp
  have q := quartic_le k
  have hN : (4 * k ^ 4 + 2) ^ (s + 1) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤
      (2 * k + 2) ^ (4 * (a + 1) + (4 * a + 11)) := by
    rw [pow_add (2 * k + 2) (4 * (a + 1)), pow_mul]
    exact Nat.mul_le_mul
      ((Nat.pow_le_pow_left
          (by omega) _).trans (Nat.pow_le_pow_right
          (by positivity) (by omega))) (denominator_le hk hs)
  unfold countFactor
  rw [he, hc, slack_eq k s hk, mul_one_div, div_div_eq_mul_div]
  refine (div_le_self (by positivity) (by nlinarith)).trans ?_
  exact_mod_cast hN
end powers

-- Project 11 · P.M96034 · lines 12–197
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}

theorem slot_card_le (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a) :
    Fintype.card (Slot ι κ φ s) ≤ (2 * s + 3) * a := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  nlinarith [Nat.mul_le_mul_left s hφ, Nat.mul_le_mul_left s hι]

-- Inject each coordinate into the product of the slots with Fin n.
theorem witt_card_le (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a)
    (ha : 1 ≤ a)
    (hn : 0 < n) : Fintype.card (WittCoordIdx (slotDepth ι κ φ n s)) ≤ (2 * s + 3) * a * n := by
  have dep : ∀ l, slotDepth ι κ φ n s l ≤ n := fun l => by unfold slotDepth; split <;> omega
  have h := Fintype.card_le_of_injective
    (fun v : WittCoordIdx (slotDepth ι κ φ n s) => (v.1.1,
        (⟨v.1.2, lt_of_lt_of_le v.2 (dep _)⟩ : Fin n))) (by
      rintro ⟨⟨l, i⟩, hi⟩ ⟨⟨l', j⟩, hj⟩ h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right n (slot_card_le hι hκ hφ ha))
end

theorem factorialGrid_le {k s d n : ℕ} (hk : 1 ≤ k) (hd : d ≤ k) (hn : n ≤ k) :
    factorialGridBound d n (gridOrder k s) ≤ (2 * k + 2) ^ (n + (4 * s + 15) * n) := by
  have h₁ : (n - 1).factorial ≤ (2 * k + 2) ^ n :=
    (Nat.factorial_le_pow _).trans ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have h₂ : n * d * gridOrder k s ≤ (2 * k + 2) ^ (4 * s + 14) := by
    rw [gridOrder_eq k s hk]
    calc _ ≤ (2 * k + 2) * (2 * k + 2) * ((2 * k + 2) * (2 * k + 2) ^ (4 * s + 11)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega))
              (Nat.mul_le_mul (by omega) (denominator_le hk le_rfl))
      _ = _ := by rw [← pow_succ', mul_assoc, ← pow_succ', ← pow_succ']
  have h₃ : 2 * n * d * gridOrder k s + 1 ≤ (2 * k + 2) ^ (4 * s + 15) := by
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 14) := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_right ((2 * k + 2) ^ (4 * s + 14)) (show 4 ≤ 2 * k + 2 by omega)
    rw [mul_assoc 2 n, mul_assoc 2, show 4 * s + 15 = 4 * s + 14 + 1 from rfl, pow_succ']
    omega
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₃ _)

theorem recursiveGrid_le {k s d n a : ℕ} (hk : 1 ≤ k) (hd : d ≤ a) :
    recursiveGridSize d n k s ≤ (2 * k + 2) ^ ((4 * s + 14) * 3 ^ (n * a)) := by
  have h₁ : recursiveGridSize d n k s ≤ gridRecurrence (n * a) (gridOrder k s) :=
      gridRecurrence_mono (Nat.mul_le_mul_left n hd) le_rfl
  have h₂ : 8 * gridOrder k s + 8 ≤ (2 * k + 2) ^ (4 * s + 14) := by
    have hX := Nat.mul_le_mul_left k (denominator_le (s := s) hk le_rfl)
    have h1 : 1 ≤ (2 * k + 2) ^ (4 * s + 11) := Nat.one_le_pow _ _ (by omega)
    have h3 : 8 * k + 8 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 8 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2 + 16 * k) := by ring
      omega
    rw [gridOrder_eq k s hk, show 4 * s + 14 = 3 + (4 * s + 11) by ring, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_right _ h3)
    rw [add_mul, mul_assoc 8 k]
    omega
  rw [pow_mul]
  exact (h₁.trans (gridRecurrence_le _ _)).trans (Nat.pow_le_pow_left h₂ _)

-- Taking logs turns the exponential dependence on 3^(n*a) into a
-- quantity bounded by a power with exponent n*a + 4.
theorem recursiveGrid_log_le {a k s d n : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) (hd : d ≤ a) :
    Real.log ((recursiveGridSize d n k s + 2) * (k + 1)) ≤ (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) := by
  have hg := recursiveGrid_le (s := s) (n := n) hk hd
  have hG : (4 * s + 14) * 3 ^ (n * a) + 2 ≤ (2 * k + 2) ^ (n * a + 3) := by
    have h1 : 1 ≤ 3 ^ (n * a) := Nat.one_le_pow _ _ (by norm_num)
    have h3 : 4 * s + 16 ≤ (2 * k + 2) ^ 3 := by
      have : (2 * k + 2) ^ 3 = 24 * k + 8 + (8 * k ^ 3 + 24 * k ^ 2) := by ring
      omega
    calc _ ≤ 3 ^ (n * a) * (4 * s + 16) := by nlinarith
      _ ≤ (2 * k + 2) ^ (n * a) * (2 * k + 2) ^ 3 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) h3
      _ = _ := (pow_add _ _ _).symm
  generalize (4 * s + 14) * 3 ^ (n * a) = G at hg hG
  have h₁ : (recursiveGridSize d n k s + 2) * (k + 1) ≤ (2 * k + 2) ^ (G + 2) := by
    have h1 : 1 ≤ (2 * k + 2) ^ G := Nat.one_le_pow _ _ (by omega)
    have h4 := Nat.mul_le_mul_left ((2 * k + 2) ^ G) (show 4 ≤ 2 * k + 2 by omega)
    rw [pow_succ, pow_succ]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h₂ : ((recursiveGridSize d n k s : ℝ) + 2) * (k + 1) ≤ ((2 * k + 2 : ℕ) : ℝ) ^ (G + 2) := by
    exact_mod_cast h₁
  have h₃ : Real.log ((2 * k + 2 : ℕ) : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) :=
      Real.log_le_self (Nat.cast_nonneg _)
  refine (Real.log_le_log (by positivity) h₂).trans ?_
  rw [Real.log_pow, show n * a + 4 = n * a + 3 + 1 from rfl, pow_succ, Nat.cast_mul]
  exact mul_le_mul (Nat.cast_le.2 hG) h₃ (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

-- Split the exponent budget into a count inequality and a bound on
-- the remaining costs. These are he and hw in the proof.
theorem localBounds_of_exponent [Parameters] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k E : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 1 ≤ a)
    (hak : a ≤ k)
    (hn_pos : 0 < n) (hn : n ≤ k) (hs : s ≤ k) (hR : Parameters.sz k = (2 * k + 2) ^ E)
    (hE : (4 * s + 14) * ((2 * s + 3) * a * n) + 10 * (s + 2) ≤ E)
    (hgrid : chosenGrid ι n s k ≤ factorialGridBound (Fintype.card ι) n (gridOrder k s)) :
        LocalBounds ι κ φ n s k := by
  have hk : 1 ≤ k := ha.trans hak
  have q := quartic_le k
  have hX := denominator_le (s := s) hk le_rfl
  have hg := hgrid.trans (factorialGrid_le hk (hι.trans hak) hn)
  have hw : s + ((n + (4 * s + 15) * n + 1) * a + 2) + n * a + 18 + 4 * s ≤ E := by
    have h₁ : a ≤ n * a := Nat.le_mul_of_pos_left a hn_pos
    have h₂ : (4 * s + 14) * ((2 * s + 3) * a * n) = (n + (4 * s + 15) * n) * a + 2 * (n * a) +
      (8 * s ^ 2 + 36 * s + 24) * (n * a) := by ring
    rw [add_mul _ 1]
    omega
  have he : 4 * (s + 1) + (4 * s + 11) + (4 * s + 11 + 1) * ((2 * s + 3) * a * n) < E := by
    have := Nat.mul_le_mul_right ((2 * s + 3) * a * n) (show 4 * s + 11 + 1 ≤ 4 * s + 14 by omega)
    omega
  clear hE hgrid
  generalize n + (4 * s + 15) * n = G at hg hw
  have hG_le : G + 1 ≤ (G + 1) * a := Nat.le_mul_of_pos_right _ ha
  have up : ∀ {e : ℕ}, e ≤ E → (2 * k + 2) ^ e ≤ Parameters.sz k := fun h =>
    hR ▸ Nat.pow_le_pow_right (by omega) h
  have one : ∀ e : ℕ, 1 ≤ (2 * k + 2) ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have four : ∀ e : ℕ, 4 * (2 * k + 2) ^ e ≤ (2 * k + 2) ^ (e + 1) := fun e => by
    rw [pow_succ']
    exact Nat.mul_le_mul_right _ (by omega)
  have hg1 : chosenGrid ι n s k + 1 ≤ (2 * k + 2) ^ (G + 1) := by
    have := four G
    have := one G
    omega
  have hden_pos : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le two_pos (denominator_ge_two k s hk))
  have hden_four := (Nat.mul_le_mul_left 4 hX).trans (four _)
  refine ⟨hs, slack_pos k s hk, ?_, ?_, ?_, ?_, ?_⟩
  -- Strict count inequality, using the lower bound for slack / 2.
  · have hB : (1 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 < 2 * k + 2 by omega)
    have hB0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := one_pos.trans hB
    have hθ : 1 / ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) ≤ slack k s / 2 := by
      rw [slack_eq k s hk, div_div]
      refine one_div_le_one_div_of_le (mul_pos hden_pos two_pos) ?_
      have h4 : (4 : ℝ) * ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) ≤
          ((2 * k + 2 : ℕ) : ℝ) ^ (4 * s + 11 + 1) := by exact_mod_cast hden_four
      linarith
    have hc := Nat.mul_le_mul_left (4 * s + 11 + 1) (witt_card_le (s := s) hι hκ hφ ha hn_pos)
    refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (by positivity) hθ _)
    rw [hR, Nat.cast_pow, div_pow, one_pow, ← pow_mul,
        div_lt_div_iff₀ (pow_pos hB0 _) (pow_pos hB0 _), one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (countFactor_le hk le_rfl) (pow_pos hB0 _).le) ?_
    rw [← pow_add]
    exact pow_lt_pow_right₀ hB (by omega)
  -- The size times the slack is at least three.
  · rw [slack_eq k s hk, div_mul_eq_mul_div, one_mul, le_div_iff₀ hden_pos]
    have h3 : 3 * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ Parameters.sz k :=
      (Nat.mul_le_mul_right _ (by norm_num)).trans (hden_four.trans (up (by omega)))
    exact_mod_cast h3
  · exact lt_of_lt_of_le (by omega) (hg1.trans (up (by omega)))
  -- Pay for the logarithmic term after clearing the denominator 12 k³.
  · have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog := recursiveGrid_log_le (n := n) hk hs hι
    have heq : lossRate k / k * (Parameters.sz k : ℝ) = (Parameters.sz k : ℝ) / (12 * (k : ℝ) ^ 3) := by
      unfold lossRate; field_simp
    have h₁ : (k + 1) * (2 * k + 2) ^ (n * a + 4) ≤ (2 * k + 2) ^ (n * a + 4 + 1) := by
      rw [pow_succ' _ (n * a + 4)]
      exact Nat.mul_le_mul_right _ (by omega)
    have h₂ : ((k + 1) * (2 * k + 2) ^ (n * a + 4) + 2) * (12 * k ^ 3) ≤ Parameters.sz k := by
      have h4 := four (n * a + 4 + 1)
      have h1 := one (n * a + 4 + 1)
      refine le_trans ?_ (up (e := n * a + 4 + 1 + 1 + 4) (by omega))
      rw [pow_add _ (n * a + 4 + 1 + 1)]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h₃ : (((k : ℝ) + 1) * (((2 * k + 2) ^ (n * a + 4) : ℕ) : ℝ) + 2) * (12 * (k : ℝ) ^ 3) ≤
        Parameters.sz k := by
      exact_mod_cast h₂
    rw [heq, le_div_iff₀ (by positivity)]
    refine le_trans ?_ h₃
    gcongr
  -- Count possible grid points and the extra terms at each stage.
  · have h₁ : (k + 2) ^ s ≤ (2 * k + 2) ^ s := Nat.pow_le_pow_left (by omega) _
    have h₂ : (chosenGrid ι n s k + 1) ^ Fintype.card ι ≤ (2 * k + 2) ^ ((G + 1) * a) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_left hg1 _).trans (Nat.pow_le_pow_right (one _) hι)
    have h₃ := four ((G + 1) * a)
    have h₄ := four ((G + 1) * a + 1)
    have h₅ := one ((G + 1) * a)
    refine le_trans ?_ (up (e := s + ((G + 1) * a + 2)) (by omega))
    rw [pow_add _ s]
    exact Nat.mul_le_mul h₁ (le_trans (by omega) h₄)

-- Use the size already present in amplifiedGrowth. The grid is small
-- enough to fit in both finite index sets.
@[reducible] def explicitParameters (a s n : ℕ) : Parameters where
  sz := amplificationFactor a s n
  size_lower k := by
    have h : (2 * k + 2) ^ 8 ≤ amplificationFactor a s n k := Nat.pow_le_pow_right (by omega) (by omega)
    have h₁ : (2 * k) ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₂ : 2 ^ 3 ≤ (2 * k + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h₃ : 2 ^ 5 ≤ (2 * k + 2) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h₄ : (2 * k + 2) ^ 3 * 2 ^ 5 ≤ (2 * k + 2) ^ 8 :=
        (Nat.mul_le_mul_left _ h₃).trans_eq (by ring)
    rw [mul_pow] at h₁
    omega
  grid d n M := min (factorialGridBound d n M) (recursiveGridBound d n M)
  grid_le _ _ _ := min_le_right _ _

-- Project 11 · P.M86123 · lines 170–218
theorem scaled_error_le_slack {k s : ℕ} (hk : 1 ≤ k) (hs : s ≤ k) : (2 * s + 8) * (1 / (inputScale s k : ℝ)) ≤
    slack k s := by
  have q := quartic_le k
  have h₁ : (2 * s + 8) * 15 ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 :=
      Nat.mul_le_mul (by nlinarith) (by omega)
  have h₂ : 4 * (k ^ 2 + k) ≤ (2 * k + 2) ^ 2 := by nlinarith
  have h₃ : (12 * k ^ 4) ^ (s - 1) ≤ ((2 * k + 2) ^ 4) ^ s :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
  have h : (2 * s + 8) * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) ≤ inputScale s k :=
    calc _ = (2 * s + 8) * 15 * (16 * k ^ 4) * (4 * (k ^ 2 + k)) * (12 * k ^ 4) ^ (s - 1) := by
          generalize (12 * k ^ 4) ^ (s - 1) = w
          ring
      _ ≤ (2 * k + 2) ^ 2 * (2 * k + 2) ^ 4 * (2 * k + 2) ^ 4 * (2 * k +
          2) ^ 2 * ((2 * k + 2) ^ 4) ^ s :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁ (by omega)) h₂) h₃
      _ = _ := by
        rw [inputScale, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add, add_comm _ (4 * s)]
  have pos : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by positivity
  rw [slack_eq k s hk, mul_one_div, div_le_div_iff₀
      (Nat.cast_pos.2 (by unfold inputScale; positivity))
    (Nat.cast_pos.2 pos), one_mul]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at h
  exact_mod_cast h

-- The growth over s iterations fits inside the amplification factor.
theorem iteration_cost_le_amplification {k : ℕ} (hk : 1 ≤ k) (a s n : ℕ) :
    (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / slack k s) ≤
        amplificationFactor a s n k := by
  have q := quartic_le k
  have hX := denominator_le (s := s) hk le_rfl
  rw [slack_eq k s hk, one_div_one_div]
  generalize 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) = w at hX
  have h₁ : (2 * k + 2) ^ 4 ≤ (2 * k + 2) ^ (4 * s + 11) :=
      Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : 4 * (2 * k + 2) ^ (4 * s + 11) ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    rw [pow_succ' _ (4 * s + 11)]
    exact Nat.mul_le_mul_right _ (by omega)
  have h₃ : 8 * k ^ 4 + 2 ≤ (2 * k + 2) ^ 4 := by omega
  have h₄ : 32 * k ^ 4 + 1 + w ≤ (2 * k + 2) ^ (4 * s + 11 + 1) := by
    generalize (2 * k + 2) ^ (4 * s + 11 + 1) = y at h₂
    generalize (2 * k + 2) ^ (4 * s + 11) = x at hX h₁ h₂
    omega
  have h₅ := Nat.mul_le_mul (Nat.pow_le_pow_left h₃ s) h₄
  rw [← pow_mul, ← pow_add] at h₅
  have h : (8 * k ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + w) ≤
      amplificationFactor a s n k :=
    h₅.trans (Nat.pow_le_pow_right (by omega)
        (le_trans (by omega) (Nat.le_add_left (10 * (s + 2)) _)))
  generalize amplificationFactor a s n k = R at h
  exact_mod_cast h

end RationalAbcReading.Preliminary
