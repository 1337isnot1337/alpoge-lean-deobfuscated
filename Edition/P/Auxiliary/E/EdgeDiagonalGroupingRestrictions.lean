/- Reading edition
Shows T^m restricts to smaller powers when T y0 = 1, proves edgeDiagonal is an
integral restriction of pair-diagonal tensors when E covers non-loop edges with fiber
products at most N^m, and gives log-sum product and nonnegative fiber-sum bounds.
-/

module

public import P.Auxiliary.D.DominationOfRationalTensors

@[expose] public section

open Finset

namespace AuxiliaryTheory.AsympRestriction

set_option linter.unusedSectionVars false

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

theorem intRestricts_bigTensor_of_eq_one {κ : Type} [Fintype κ] [DecidableEq κ] {T : (∀ v, X v) → ℚ} (y₀ : ∀ v, X v) (h₀ : T y₀ = 1)
    {m : ℕ} (hm : Fintype.card κ ≤ m) : IntRestricts (bigTensor (X := fun _ : κ => X) fun _ => T) (tensorPow m T) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin m) (by simpa using hm)
  refine IntRestricts.sub' (fun v x => Function.extend e x fun _ => y₀ v) fun x => ?_
  refine Fintype.prod_of_injective e e.injective _ _ (fun i hi => ?_) fun k => ?_
  · simp only [Function.extend_apply' _ _ _ hi, h₀]
  · simp only [e.injective.extend_apply]

variable {W : Type} [Fintype W] [DecidableEq W] (A : W → Type) [∀ w, Fintype (A w)]

theorem exists_encode_finset_prod (s : Finset W) {B : Type} [Fintype B] (h : ∏ w ∈ s, Fintype.card (A w) ≤ Fintype.card B) :
    ∃ c : (∀ w, A w) → B, ∀ x y, c x = c y ↔ ∀ w ∈ s, x w = y w := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := ∀ w : s, A w) (β := B)
    (by rwa [Fintype.card_pi, prod_coe_sort s fun w => Fintype.card (A w)])
  refine ⟨fun x => e fun w => x w, fun x y => ?_⟩
  simp [funext_iff]

def edgesAt (en : W → Bool → V) (e : V × V) : Finset W :=
  {w | en w false ≠ en w true ∧ (en w false, en w true) = e}

private theorem pair_indicator_eq {B : Type} [DecidableEq B] (u v : V) (y : V → B) :
    diagonalIndicator {u, v} y = if y u = y v then 1 else 0 := by
  by_cases h : y u = y v <;> simp [diagonalIndicator, h]

theorem intRestricts_edgeDiagonal_bigTensor [∀ w, DecidableEq (A w)] (en : W → Bool → V) (E : Finset (V × V)) (m N : E → ℕ)
    (hE : ∀ w, en w false = en w true ∨ (en w false, en w true) ∈ E)
    (h : ∀ e : E, ∏ w ∈ edgesAt en e, Fintype.card (A w) ≤ N e ^ m e) :
    IntRestricts (edgeDiagonal en A) (bigTensor (ι := Σ e : E, Fin (m e)) (X := fun k _ => Fin (N k.1))
      fun k => diagonalIndicator {k.1.1.1, k.1.1.2}) := by
  choose c hc using fun e : E => exists_encode_finset_prod A (edgesAt en e) (B := Fin (m e) → Fin (N e)) (by simpa using h e)
  refine IntRestricts.sub' (fun _ x k => c k.1 x k.2) fun z => ?_
  have key : (∀ w, z (en w false) w = z (en w true) w) ↔ ∀ e : E, c e (z e.1.1) = c e (z e.1.2) := by
    simp only [hc, edgesAt, mem_filter, mem_univ, true_and]
    refine ⟨fun H e w hw => ?_, fun H w => ?_⟩
    · rw [← hw.2]
      exact H w
    · by_cases hw : en w false = en w true
      · rw [hw]
      · exact H ⟨_, (hE w).resolve_left hw⟩ w ⟨hw, rfl⟩
  by_cases hz : ∀ e : E, c e (z e.1.1) = c e (z e.1.2)
  · rw [edgeDiagonal, ite_eq_left (key.2 hz)]
    exact (prod_eq_one fun k _ => (pair_indicator_eq _ _ _).trans (ite_eq_left (congrFun (hz k.1) k.2))).symm
  · rw [edgeDiagonal, ite_eq_right (mt key.1 hz)]
    simp only [funext_iff, not_forall] at hz
    obtain ⟨e, i, hi⟩ := hz
    exact (prod_eq_zero (mem_univ (Sigma.mk e i)) ((pair_indicator_eq _ _ _).trans (ite_eq_right hi))).symm

theorem prod_card_le_ceil_exp_pow [∀ w, Nonempty (A w)] (s : Finset W) {x : ℝ} {m : ℕ}
    (h : ∑ w ∈ s, Real.log (Fintype.card (A w)) ≤ m * x) :
    ∏ w ∈ s, Fintype.card (A w) ≤ ⌈Real.exp x⌉₊ ^ m := by
  have hpos : ∀ w ∈ s, (0 : ℝ) < Fintype.card (A w) := fun w _ => Nat.cast_pos.2 Fintype.card_pos
  have h1 : (∏ w ∈ s, (Fintype.card (A w) : ℝ)) ≤ Real.exp x ^ m := by
    rw [← Real.exp_nat_mul, ← Real.log_le_iff_le_exp (prod_pos hpos), Real.log_prod fun w hw => (hpos w hw).ne']
    exact h
  exact_mod_cast h1.trans (pow_le_pow_left₀ (Real.exp_pos x).le (Nat.le_ceil _) m)

theorem sum_edgesAt_le_sum (en : W → Bool → V) (E : Finset (V × V)) {f : W → ℝ} (hf : ∀ w, 0 ≤ f w) :
    ∑ e : E, ∑ w ∈ edgesAt en e, f w ≤ ∑ w, f w := by
  rw [sum_coe_sort E fun e => ∑ w ∈ edgesAt en e, f w, ← sum_biUnion]
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ => hf w
  · intro e _ e' _ hIndicesNe
    exact disjoint_left.2 fun w hw hw' => hIndicesNe ((mem_filter.1 hw).2.2.symm.trans (mem_filter.1 hw').2.2)

end AuxiliaryTheory.AsympRestriction
