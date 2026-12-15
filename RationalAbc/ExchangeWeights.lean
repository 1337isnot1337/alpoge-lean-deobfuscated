import RationalAbc.SizeMass

/-!
# Splitting interlaced rows into elementary exchanges

The two interlaced rows are differences of overlapping tail sums.
Subtracting a common nonnegative row leaves two successive shifts of
the same bounded sequence. Splitting over geometric levels preserves
this decomposition and turns the Gram kernel into a sum of level kernels.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators
open Finset

noncomputable section

namespace RationalAbcReading.Preliminary

namespace Exchange

-- Project 11 · P.M68977 · lines 29–30
def gramKernel (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (p q : σ × Fin n) : ℝ :=
  if p.1 = q.1 then (min (p.2 : ℕ) q.2 + 1) * κ else 0

-- Project 11 · P.M68977 · line 33
def weightedMoment (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) : ℝ := ∑ j, (a j : ℝ) * ((j : ℕ) + 1) * κ

section Weights

-- Project 11 · P.M36592 · lines 65–81
variable {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {σ : Type}

def spread (η : ℝ) (Λ : Finset ℝ) (a : σ × Fin n → ℝ≥0) (q : σ × Λ × Fin n) : ℝ≥0 :=
  a (q.1, q.2.2) * (levelLo η q.2.1).toNNReal

theorem spread_add (a b : σ × Fin n → ℝ≥0) : spread η Λ (a + b) = spread η Λ a + spread η Λ b :=
  funext fun _ => add_mul _ _ _

theorem spread_smul (t : ℝ≥0) (a : σ × Fin n → ℝ≥0) : spread η Λ (t • a) = t • spread η Λ a :=
  funext fun _ => mul_assoc _ _ _

theorem tailWeight_spread (a : σ × Fin n → ℝ≥0) (α : σ) (l : Λ) (m : ℕ) :
    tailWeight (fun j => spread η Λ a (α, l, j)) m = tailWeight (fun j => a (α, j)) m * (levelLo η l).toNNReal := by
  simp only [tailWeight, spread, Finset.sum_mul, ite_mul, zero_mul]

theorem levelLo_coe (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (l : Λ) : ((levelLo η l).toNNReal : ℝ) = levelLo η l :=
  Real.coe_toNNReal _ (levelLo_pos hη (hl l l.2)).le

-- Project 11 · P.M36592 · lines 83–88
theorem spread_row_le {l : ℝ≥0} (hη : 0 < η) (hl : ∀ x ∈ Λ, 0 < x ∧ levelHi η x ≤ l) (a : σ × Fin n → ℝ≥0) (α : σ)
    (x : Λ) : ∑ j, spread η Λ a (α, x, j) ≤ l * ∑ j, a (α, j) := by
  have : (levelLo η x).toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.2 ((levelLo_le_levelHi hη (hl x x.2).1).trans (hl x x.2).2)
  simp only [spread, ← Finset.sum_mul]
  rw [mul_comm]
  exact mul_le_mul_left this _

-- Project 11 · P.M36592 · lines 90–104
theorem gram_spread [Fintype σ] [DecidableEq σ] (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a b : σ × Fin n → ℝ≥0) :
    ∑ α, ∑ l : Λ, ∑ j : Fin n, ∑ j' : Fin n,
      (spread η Λ a (α, l, j) * spread η Λ b (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η =
    ∑ x, ∑ y, (a x : ℝ) * gramKernel σ n (∑ x ∈ Λ, levelLo η x ^ 2 * logRatio η) x y * b y := by
  simp only [Fintype.sum_prod_type, gramKernel, mul_ite, ite_mul, mul_zero, zero_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := σ))]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), ← Finset.sum_coe_sort Λ, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [spread, NNReal.coe_mul, levelLo_coe hη hl]
  ring

-- Project 11 · P.M36592 · lines 106–114
theorem moment_spread (hη : η < 1 / 4) (hl : ∀ x ∈ Λ, 0 < x) (a : Unit × Fin n → ℝ≥0) :
    ∑ l : Λ, ∑ j : Fin n, (spread η Λ a ((), l, j) : ℝ) * (j + 1) * logRatio η =
      weightedMoment n (∑ x ∈ Λ, levelLo η x * logRatio η) fun j => a ((), j) := by
  rw [Finset.sum_comm, weightedMoment]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_coe_sort Λ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [spread, NNReal.coe_mul, levelLo_coe hη hl]
  ring

end Weights

-- Project 11 · P.M72296 · lines 13–36
variable {n : ℕ}

theorem tailWeight_add (a b : Fin n → ℝ≥0) (m : ℕ) : tailWeight (fun j => a j + b j) m = tailWeight a m + tailWeight b m := by
  simp only [tailWeight, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem tailWeight_mul (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : tailWeight (fun j => t * a j) m = t * tailWeight a m := by
  simp only [tailWeight, mul_sum, mul_ite, mul_zero]

theorem tailWeight_sum {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    tailWeight (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, tailWeight (a i) m := by
  simp only [tailWeight]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem tailWeight_step (a : Fin n → ℝ≥0) (j : Fin n) : tailWeight a j = a j + tailWeight a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, tailWeight, tailWeight, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem tailWeight_end (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : tailWeight a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

-- Project 11 · P.M72296 · lines 38–55
/-- Mass one at index m−1. The zero shift m = 0 gives zero everywhere. -/
def spike (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem sum_spike {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (spike n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [spike, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [spike]
    · intro j hj
      simp [spike, Fin.val_ne_of_ne hj]

theorem tailWeight_spike {m : ℕ} (hm : m ≤ n) (i : ℕ) : tailWeight (spike n m) i = if i < m then 1 else 0 := by
  have := sum_spike hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [tailWeight, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

-- Project 11 · P.M72296 · lines 57–82
/-- The common part b is the gap between the two staggered tails.
The remainder c is their difference at matching indices. -/
theorem split_interlaced {a a' : Fin n → ℝ≥0} (h : interlaced a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * spike n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * spike n j i := by
  have hc : ∀ m, tailWeight a m = tailWeight a' m + (tailWeight a m - tailWeight a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, tailWeight a' m = tailWeight a (m + 1) + (tailWeight a' m - tailWeight a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => tailWeight a' j - tailWeight a (j + 1), fun j => tailWeight a j - tailWeight a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (tailWeight a j - tailWeight a' j) * spike n (j + 1) i = tailWeight a i - tailWeight a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [spike]
      · intro j hj
        simp [spike, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := tailWeight a (i + 1)) ?_
    rw [← tailWeight_step, add_right_comm, add_comm _ (tailWeight a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (tailWeight a j - tailWeight a' j) * spike n j i = tailWeight a (i + 1) - tailWeight a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [spike]
        · intro j hj
          simp [spike, Fin.val_ne_of_ne hj.symm]
      · rw [tailWeight_end a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [spike, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := tailWeight a' (i + 1)) ?_
    rw [← tailWeight_step, add_assoc, add_comm _ (tailWeight a' (i + 1)), ← hc, add_comm, ← hb]

-- Project 11 · P.M72296 · lines 84–98
theorem moment_difference {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * spike n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * spike n j i) (κ : ℝ) : weightedMoment n κ a - weightedMoment n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (spike n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using sum_spike (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (spike n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using sum_spike (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [weightedMoment, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

-- Project 11 · P.M72296 · lines 100–117
variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def generator (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then spike n m q.2.2 else 0
/-- At one level, put spikes at j on the first label and j−1 on the second. -/
def pairWeight (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := generator α l (j + 1) + generator γ l j

theorem pairWeight_swap (l : Λ) (j : Fin n) : (fun q => pairWeight α γ l j (Equiv.swap α γ q.1, q.2)) = pairWeight γ α l j := by
  funext q
  simp only [pairWeight, generator, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem pairWeight_left (hne : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    pairWeight α γ l j (α, l', i) = if l' = l then spike n (j + 1) i else 0 := by simp [pairWeight, generator, hne]

theorem pairWeight_right (hne : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    pairWeight α γ l j (γ, l', i) = if l' = l then spike n j i else 0 := by simp [pairWeight, generator, hne.symm]

theorem pairWeight_other {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : pairWeight α γ l j (δ, l', i) = 0 := by
  simp [pairWeight, generator, h, h']

-- Project 11 · P.M72296 · lines 119–150
def tailGap (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (tailWeight (fun j => w (α, l, j)) m : ℝ) - tailWeight (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem tailGap_add (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    tailGap α γ (w + w') l m = tailGap α γ w l m + tailGap α γ w' l m := by
  simp only [tailGap, Pi.add_apply, tailWeight_add, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem tailGap_smul (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    tailGap α γ (t • w) l m = t * tailGap α γ w l m := by
  simp only [tailGap, Pi.smul_apply, smul_eq_mul, tailWeight_mul, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem tailGap_sum {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    tailGap α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, tailGap α γ (w i) l m := by
  simp only [tailGap, Finset.sum_apply, tailWeight_sum, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem tailGap_nonneg {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ tailGap α γ w l m ↔ tailWeight (fun j => w (γ, l, j)) m ≤ tailWeight (fun j => w (α, l, j)) m := by
  rw [tailGap, sub_nonneg, NNReal.coe_le_coe]

theorem tailGap_pairWeight (hne : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    tailGap α γ (pairWeight α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [tailGap, pairWeight_left hne, pairWeight_right hne]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [tailWeight_spike (m := j + 1) j.2, tailWeight_spike j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, tailWeight]

-- Project 11 · P.M72296 · lines 152–176
variable [Fintype σ] {η : ℝ}

def levelGram (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η

omit [DecidableEq σ] in
theorem levelGram_add (w w' u : σ × Λ × Fin n → ℝ≥0) : levelGram η (w + w') u = levelGram η w u + levelGram η w' u := by
  simp only [levelGram, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem levelGram_smul (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : levelGram η (t • w) u = t * levelGram η w u := by
  simp only [levelGram, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem levelGram_comm (w u : σ × Λ × Fin n → ℝ≥0) : levelGram η w u = levelGram η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem levelGram_sum {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    levelGram η (∑ i ∈ S, w i) u = ∑ i ∈ S, levelGram η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [levelGram]
  | cons i S hi ih => rw [sum_cons, sum_cons, levelGram_add, ih]

-- Project 11 · P.M72296 · lines 178–187
theorem levelGram_generator (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    levelGram η (generator δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * logRatio η := by
  rw [levelGram, Fintype.sum_eq_single δ fun _ h => by simp [generator, h], Fintype.sum_eq_single l fun _ h => by simp [generator, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_spike hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * logRatio η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [generator, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

-- Project 11 · P.M72296 · lines 189–202
theorem levelGram_swap (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    levelGram η (pairWeight γ α l j) u = levelGram η (pairWeight α γ l j) u - tailGap α γ u l j * logRatio η := by
  have step : ∀ δ, levelGram η (generator δ l (j + 1)) u = levelGram η (generator δ l j) u + tailWeight (fun i => u (δ, l, i)) j * logRatio η := by
    intro δ
    rw [levelGram_generator δ l (m := j + 1) j.2, levelGram_generator δ l j.2.le, tailWeight, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [pairWeight, pairWeight, levelGram_add, levelGram_add, step, step, tailGap]
  ring

-- Project 11 · P.M72296 · lines 204–212
theorem levelGram_pairWeight (hne : α ≠ γ) (l : Λ) (j : Fin n) :
    levelGram η (pairWeight α γ l j) (pairWeight α γ l j) = (2 * j + 1) * logRatio η := by
  have up := sum_spike (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * logRatio η) (by simp)
  have down := sum_spike (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * logRatio η) (by simp)
  nth_rw 1 [pairWeight]
  rw [levelGram_add, levelGram_generator α l (m := j + 1) j.2, levelGram_generator γ l j.2.le]
  simp only [pairWeight_left hne, pairWeight_right hne, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

-- Project 11 · P.M72296 · lines 214–235
omit [DecidableEq σ] in
theorem levelGram_self_le (h0 : 0 ≤ logRatio η) (h1 : logRatio η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    levelGram η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * logRatio η ≤
      w (α, l, j) * (n ^ 2 * ∑ q, (w q : ℝ)) := by
    intro α l j
    have part : ∑ j', (w (α, l, j') : ℝ) ≤ ∑ q, (w q : ℝ) :=
      (sum_map univ ⟨fun j' => (α, l, j'), fun _ _ h => by simpa using h⟩ fun q => (w q : ℝ)).ge.trans
        (sum_le_univ_sum_of_nonneg fun q => (w q).2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left part (sq_nonneg (n : ℝ))) (w _).2)
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun j' _ => ?_
    have hm : ((min (j : ℕ) j' + 1 : ℕ) : ℝ) ≤ (n ^ 2 : ℕ) :=
      Nat.cast_le.2 ((Nat.succ_le_of_lt ((min_le_left _ _).trans_lt j.2)).trans (Nat.le_self_pow two_ne_zero n))
    push_cast at hm ⊢
    have hw : (0 : ℝ) ≤ w (α, l, j) * w (α, l, j') := by positivity
    have := mul_le_mul hm h1 h0 (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left this hw]
  refine (sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => row α l j).trans_eq ?_
  simp only [← sum_mul, ← Fintype.sum_prod_type' (fun l j => (w (_, l, j) : ℝ)),
    ← Fintype.sum_prod_type' (fun α q => (w (α, q) : ℝ))]
  ring

-- Project 11 · P.M72296 · lines 237–248
theorem pairWeight_mass_le (l : Λ) (j : Fin n) : ∑ q, (pairWeight α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (generator δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [generator, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [generator, h]]
    have := sum_spike hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [generator, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [pairWeight, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

-- Project 11 · P.M72296 · lines 250–269
-- Only the two specified labels change. The common part has zero tail gap
-- and all the exchange cost comes from the explicitly weighted pairs.
omit [Fintype σ] in
theorem decompose_exchange (hne : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : interlaced (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, weightedMoment n κ (fun j => a (α, j)) - weightedMoment n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), spread η Λ a =
      spread η Λ b + ∑ x : Λ × Fin n, c x.2 • (levelLo η x.1).toNNReal • pairWeight α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := split_interlaced ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, moment_difference h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have sum_level : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((levelLo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (levelLo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [spread, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [pairWeight_left hne, sum_level, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [pairWeight_right hne, sum_level, or_true, ite_true, h', add_mul]
  · simp [pairWeight_other hα hγ, hα, hγ]

end Exchange

end RationalAbcReading.Preliminary
