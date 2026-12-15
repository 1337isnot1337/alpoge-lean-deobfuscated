/- Reading edition
Develops tail sums of weight vectors, unit slot weights, and paired weights on two
coordinates. Proves linearity, symmetry and evaluation identities for a min-index bilinear
form, then decomposes interlaced weight pairs into common and paired parts.
-/

module

public import P.Auxiliary.S.ScaleParametersAndPatchWeights

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
open PrimeCoordinates Finset

variable {n : ℕ}

theorem filtration_add (a b : Fin n → ℝ≥0) (m : ℕ) : level2 (fun j => a j + b j) m = level2 a m + level2 b m := by
  simp only [level2, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem tail_sum_mul_left (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : level2 (fun j => t * a j) m = t * level2 a m := by
  simp only [level2, mul_sum, mul_ite, mul_zero]

theorem tail_sum_finset_sum {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    level2 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, level2 (a i) m := by
  simp only [level2]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by split_ifs <;> simp

theorem tail_sum_eq_add_succ (a : Fin n → ℝ≥0) (j : Fin n) : level2 a j = a j + level2 a (j + 1) := by
  have single : a j = ∑ i : Fin n, if i = j then a i else 0 := by simp
  rw [single, level2, level2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | simp

theorem tail_sum_eq_zero_of_le (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : level2 a m = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (by omega)

def slotCompression (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem sum_unit_slot_mul_shift_eq {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (slotCompression n m j : ℝ) * f (j + 1) = f m := by
  rcases m with _ | m
  · simp [slotCompression, h0]
  · rw [Fintype.sum_eq_single (⟨m, hm⟩ : Fin n)]
    · simp [slotCompression]
    · intro j hj
      simp [slotCompression, Fin.val_ne_of_ne hj]

theorem tail_sum_unit_slot {m : ℕ} (hm : m ≤ n) (i : ℕ) : level2 (slotCompression n m) i = if i < m then 1 else 0 := by
  have := sum_unit_slot_mul_shift_eq hm (fun k => if i < k then 1 else 0) (by simp)
  apply NNReal.coe_injective
  rw [level2, NNReal.coe_sum, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero, ← this]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.lt_succ_iff]
  split_ifs <;> simp

theorem exists_slot_decomposition_of_interlace {a a' : Fin n → ℝ≥0} (h : InterlacingTails a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * slotCompression n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * slotCompression n j i := by
  have hc : ∀ m, level2 a m = level2 a' m + (level2 a m - level2 a' m) := fun m => (add_tsub_cancel_of_le (h m).1).symm
  have hb : ∀ m, level2 a' m = level2 a (m + 1) + (level2 a' m - level2 a (m + 1)) := fun m =>
    (add_tsub_cancel_of_le (h m).2.2).symm
  refine ⟨fun j => level2 a' j - level2 a (j + 1), fun j => level2 a j - level2 a' j, fun j => tsub_le_iff_left.2 (h j).2.1,
    fun i => ?_, fun i => ?_⟩
  · have single : ∑ j : Fin n, (level2 a j - level2 a' j) * slotCompression n (j + 1) i = level2 a i - level2 a' i := by
      rw [Fintype.sum_eq_single i]
      · simp [slotCompression]
      · intro j hj
        simp [slotCompression, Fin.val_ne_of_ne hj.symm]
    rw [single]
    refine add_right_cancel (b := level2 a (i + 1)) ?_
    rw [← tail_sum_eq_add_succ, add_right_comm, add_comm _ (level2 a (i + 1)), ← hb, ← hc]
  · have single : ∑ j : Fin n, (level2 a j - level2 a' j) * slotCompression n j i = level2 a (i + 1) - level2 a' (i + 1) := by
      rcases lt_or_ge ((i : ℕ) + 1) n with hi | hi
      · rw [Fintype.sum_eq_single (⟨i + 1, hi⟩ : Fin n)]
        · simp [slotCompression]
        · intro j hj
          simp [slotCompression, Fin.val_ne_of_ne hj.symm]
      · rw [tail_sum_eq_zero_of_le a hi, zero_tsub]
        exact sum_eq_zero fun j _ => by rw [slotCompression, ite_eq_right (by omega), mul_zero]
    rw [single]
    refine add_right_cancel (b := level2 a' (i + 1)) ?_
    rw [← tail_sum_eq_add_succ, add_assoc, add_comm _ (level2 a' (i + 1)), ← hc, add_comm, ← hb]

theorem mass_sub_of_slot_decomposition {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * slotCompression n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * slotCompression n j i) (κ : ℝ) : mass2 n κ a - mass2 n κ a' = (∑ j, c j : ℝ) * κ := by
  have up : ∀ j : Fin n, ∑ i : Fin n, (slotCompression n (j + 1) i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) + 1 := fun j => by
    simpa using sum_unit_slot_mul_shift_eq (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
  have down : ∀ j : Fin n, ∑ i : Fin n, (slotCompression n j i : ℝ) * ((i : ℕ) + 1) = (j : ℕ) := fun j => by
    simpa using sum_unit_slot_mul_shift_eq (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
  have split : ∀ d : Fin n → Fin n → ℝ≥0, ∑ i : Fin n, ((b i + ∑ j, c j * d j i : ℝ≥0) : ℝ) * ((i : ℕ) + 1) =
      ∑ i : Fin n, (b i : ℝ) * ((i : ℕ) + 1) + ∑ j, (c j : ℝ) * ∑ i : Fin n, (d j i : ℝ) * ((i : ℕ) + 1) := by
    intro d
    push_cast
    simp only [add_mul (b _ : ℝ), sum_add_distrib, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  simp only [mass2, ← sum_mul, h, h', split, up, down]
  simp only [mul_add, sum_add_distrib, mul_one]
  ring

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then slotCompression n m q.2.2 else 0
def squareInterp (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem pair_weight_swap (l : Λ) (j : Fin n) : (fun q => squareInterp α γ l j (Equiv.swap α γ q.1, q.2)) = squareInterp γ α l j := by
  funext q
  simp only [squareInterp, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem pair_weight_apply_left (hNonzero : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    squareInterp α γ l j (α, l', i) = if l' = l then slotCompression n (j + 1) i else 0 := by simp [squareInterp, gen, hNonzero]

theorem pair_weight_apply_right (hNonzero : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    squareInterp α γ l j (γ, l', i) = if l' = l then slotCompression n j i else 0 := by simp [squareInterp, gen, hNonzero.symm]

theorem pair_weight_apply_other {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : squareInterp α γ l j (δ, l', i) = 0 := by
  simp [squareInterp, gen, h, h']

def importedHeightGapProof (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (level2 (fun j => w (α, l, j)) m : ℝ) - level2 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem tail_diff_add (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    importedHeightGapProof α γ (w + w') l m = importedHeightGapProof α γ w l m + importedHeightGapProof α γ w' l m := by
  simp only [importedHeightGapProof, Pi.add_apply, filtration_add, NNReal.coe_add]
  ring

omit [DecidableEq σ] in
theorem tail_diff_smul (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    importedHeightGapProof α γ (t • w) l m = t * importedHeightGapProof α γ w l m := by
  simp only [importedHeightGapProof, Pi.smul_apply, smul_eq_mul, tail_sum_mul_left, NNReal.coe_mul, mul_sub]

omit [DecidableEq σ] in
theorem tail_diff_finset_sum {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    importedHeightGapProof α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, importedHeightGapProof α γ (w i) l m := by
  simp only [importedHeightGapProof, Finset.sum_apply, tail_sum_finset_sum, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem tail_diff_nonneg_iff {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ importedHeightGapProof α γ w l m ↔ level2 (fun j => w (γ, l, j)) m ≤ level2 (fun j => w (α, l, j)) m := by
  rw [importedHeightGapProof, sub_nonneg, NNReal.coe_le_coe]

theorem tail_diff_pair_weight (hNonzero : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    importedHeightGapProof α γ (squareInterp α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  simp only [importedHeightGapProof, pair_weight_apply_left hNonzero, pair_weight_apply_right hNonzero]
  rcases eq_or_ne l' l with rfl | hl
  · simp only [ite_true, true_and]
    rw [tail_sum_unit_slot (m := j + 1) j.2, tail_sum_unit_slot j.2.le]
    split_ifs <;> first | omega | simp
  · simp [hl, level2]

variable [Fintype σ] {η : ℝ}

def tripleForm (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η

omit [DecidableEq σ] in
theorem triple_form_add_left (w w' u : σ × Λ × Fin n → ℝ≥0) : tripleForm η (w + w') u = tripleForm η w u + tripleForm η w' u := by
  simp only [tripleForm, Pi.add_apply, NNReal.coe_add, add_mul _ _ (u _ : ℝ), add_mul (_ * (u _ : ℝ)),
    add_mul (_ * (u _ : ℝ) * _), sum_add_distrib]

omit [DecidableEq σ] in
theorem triple_form_smul_left (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : tripleForm η (t • w) u = t * tripleForm η w u := by
  simp only [tripleForm, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, mul_sum, mul_assoc]

omit [DecidableEq σ] in
theorem triple_form_comm (w u : σ × Λ × Fin n → ℝ≥0) : tripleForm η w u = tripleForm η u w := by
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_comm.trans ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [min_comm, mul_comm (w _ : ℝ)]

omit [DecidableEq σ] in
theorem triple_form_finset_sum_left {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    tripleForm η (∑ i ∈ S, w i) u = ∑ i ∈ S, tripleForm η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [tripleForm]
  | cons i S hi ih => rw [sum_cons, sum_cons, triple_form_add_left, ih]

theorem triple_form_gen_left (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    tripleForm η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * dyadicScale η := by
  rw [tripleForm, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_eq_single l fun _ h => by simp [gen, h],
    sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_unit_slot_mul_shift_eq hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * dyadicScale η) (by simp)]
  refine sum_congr rfl fun i _ => ?_
  simp only [gen, and_self, ite_true, Nat.succ_min_succ]
  push_cast
  ring

theorem triple_form_pair_swap (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    tripleForm η (squareInterp γ α l j) u = tripleForm η (squareInterp α γ l j) u - importedHeightGapProof α γ u l j * dyadicScale η := by
  have step : ∀ δ, tripleForm η (gen δ l (j + 1)) u = tripleForm η (gen δ l j) u + level2 (fun i => u (δ, l, i)) j * dyadicScale η := by
    intro δ
    rw [triple_form_gen_left δ l (m := j + 1) j.2, triple_form_gen_left δ l j.2.le, level2, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [squareInterp, squareInterp, triple_form_add_left, triple_form_add_left, step, step, importedHeightGapProof]
  ring

theorem triple_form_pair_self (hNonzero : α ≠ γ) (l : Λ) (j : Fin n) :
    tripleForm η (squareInterp α γ l j) (squareInterp α γ l j) = (2 * j + 1) * dyadicScale η := by
  have up := sum_unit_slot_mul_shift_eq (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * dyadicScale η) (by simp)
  have down := sum_unit_slot_mul_shift_eq (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * dyadicScale η) (by simp)
  nth_rw 1 [squareInterp]
  rw [triple_form_add_left, triple_form_gen_left α l (m := j + 1) j.2, triple_form_gen_left γ l j.2.le]
  simp only [pair_weight_apply_left hNonzero, pair_weight_apply_right hNonzero, ite_true, mul_assoc, up, down, min_self]
  push_cast
  ring

omit [DecidableEq σ] in
theorem triple_form_self_le (h0 : 0 ≤ dyadicScale η) (h1 : dyadicScale η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    tripleForm η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have row : ∀ α l (j : Fin n), ∑ j' : Fin n, (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η ≤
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

theorem pair_weight_total_le_two (l : Λ) (j : Fin n) : ∑ q, (squareInterp α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) {m : ℕ}, m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun _ h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun _ h => by simp [gen, h]]
    have := sum_unit_slot_mul_shift_eq hm (fun k => if k = 0 then 0 else 1) (by simp)
    simp only [gen, and_self, ite_true]
    simp only [Nat.succ_ne_zero, ite_false, mul_one] at this
    rw [this]
    split_ifs <;> simp
  simp only [squareInterp, Pi.add_apply, NNReal.coe_add, sum_add_distrib]
  linarith [one α (m := j + 1) j.2, one γ j.2.le]

omit [Fintype σ] in
theorem exists_pair_decomposition_of_interlace (hNonzero : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, mass2 n κ (fun j => a (α, j)) - mass2 n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), patchState η Λ a =
      patchState η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • squareInterp α γ x.1 x.2 := by
  obtain ⟨b, c, hc, h, h'⟩ := exists_slot_decomposition_of_interlace ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, by simp, mass_sub_of_slot_decomposition h h', fun η Λ => ?_⟩
  funext ⟨δ, l, i⟩
  have projectiveGauge : ∀ d : Fin n → ℝ≥0, ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun d => by
    rw [Fintype.sum_eq_single l fun _ h => by simp [h.symm], sum_mul]
    exact sum_congr rfl fun j _ => by rw [ite_eq_left rfl]; ring
  simp only [patchState, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rcases eq_or_ne δ α with rfl | hα
  · simp only [pair_weight_apply_left hNonzero, projectiveGauge, true_or, ite_true, h, add_mul]
  rcases eq_or_ne δ γ with rfl | hγ
  · simp only [pair_weight_apply_right hNonzero, projectiveGauge, or_true, ite_true, h', add_mul]
  · simp [pair_weight_apply_other hα hγ, hα, hγ]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ElementaryShear
