/- Reading edition
Defines restriction of a scaled tensor by an integer matrix with scaling height bounded by
H, and proves monotonicity, transitivity with multiplied heights, compatibility with
products and powers, and comparison of tensor powers.
-/

module

public import P.Auxiliary.D.DominationOfRationalTensorsPart2

@[expose] public section


open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def HeightRestricts (H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ H ∧ IntRestricts ((q : ℚ) • S) T

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} {H H' : ℝ}

theorem IntRestricts.intSmul_self [Nonempty V] (c : ℤ) (S : (∀ v, X v) → ℚ) : IntRestricts ((c : ℚ) • S) S := by
  obtain ⟨o⟩ := ‹Nonempty V›
  exact IntRestricts.sub2 (fun v _ => if v = o then c else 1) (fun _ x => x) fun x => by
    simp [apply_ite (Int.cast : ℤ → ℚ), Finset.prod_ite_eq']

theorem HeightRestricts.one_le_height (h : HeightRestricts H S T) : 1 ≤ H := by
  obtain ⟨q, hq, hH, -⟩ := h
  exact le_trans (by exact_mod_cast hq) hH

theorem IntRestricts.toHeightRestricts2 (h : IntRestricts S T) (hH : 1 ≤ H) : HeightRestricts H S T :=
  ⟨1, one_pos, by simpa using hH, by simpa using h⟩

theorem RatRestricts.exists_height [Nonempty V] (h : RatRestricts S T) : ∃ H, HeightRestricts H S T := by
  obtain ⟨q, hq, h⟩ := h.exists_scaled_integral
  exact ⟨_, q ^ Fintype.card V, pow_pos hq _, le_rfl, by rwa [Nat.cast_pow]⟩

theorem HeightRestricts.mono (h : HeightRestricts H S T) (hH : H ≤ H') : HeightRestricts H' S T := by
  obtain ⟨q, hq, hLe19, h⟩ := h
  exact ⟨q, hq, hLe19.trans hH, h⟩

protected theorem HeightRestricts.trans (h : HeightRestricts H S T) (h' : HeightRestricts H' T U) : HeightRestricts (H * H') S U := by
  obtain ⟨q, hq, hH, A, hA⟩ := h
  obtain ⟨q', hq', hLe19, h'⟩ := h'
  have h1 : IntRestricts ((q' : ℚ) • (q : ℚ) • S) ((q' : ℚ) • T) :=
    ⟨A, fun x => by rw [Pi.smul_apply, hA x, localApply_smul, Pi.smul_apply]⟩
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH hLe19 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · simpa [smul_smul, mul_comm] using h1.trans h'

theorem HeightRestricts.trans_intRestricts (h : HeightRestricts H S T) (h' : IntRestricts T U) : HeightRestricts H S U := by
  simpa using h.trans (h'.toHeightRestricts2 le_rfl)

theorem IntRestricts.trans_height_restriction (h : IntRestricts S T) (h' : HeightRestricts H T U) : HeightRestricts H S U := by
  simpa using (h.toHeightRestricts2 le_rfl).trans h'

protected theorem HeightRestricts.tensor2 {X' Y' : V → Type} [∀ v, Fintype (Y' v)] {S' : (∀ v, X' v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} (h : HeightRestricts H S T) (h' : HeightRestricts H' S' T') :
    HeightRestricts (H * H') (tensor2 S S') (tensor2 T T') := by
  obtain ⟨q, hq, hH, h⟩ := h
  obtain ⟨q', hq', hLe19, h'⟩ := h'
  refine ⟨q * q', by positivity, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hH hLe19 (by positivity) ((Nat.cast_nonneg _).trans hH)
  · convert IntRestricts.tensor2 h h' using 1
    funext z
    simp [tensor2]
    ring

protected theorem HeightRestricts.bigTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → V → Type}
    [∀ i v, Fintype (Y i v)] {S : ∀ i, (∀ v, X i v) → ℚ} {T : ∀ i, (∀ v, Y i v) → ℚ}
    {H : ι → ℝ} (h : ∀ i, HeightRestricts (H i) (S i) (T i)) :
    HeightRestricts (∏ i, H i) (bigTensor S) (bigTensor T) := by
  choose q hq hH h using h
  refine ⟨∏ i, q i, Finset.prod_pos fun i _ => hq i, ?_, ?_⟩
  · push_cast
    exact Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => hH i
  · convert IntRestricts.bigTensor h using 1
    funext z
    simp [bigTensor, Finset.prod_mul_distrib]

protected theorem HeightRestricts.scale2 (h : HeightRestricts H S T) (n : ℕ) : HeightRestricts (H ^ n) (scale2 n S) (scale2 n T) := by
  have := HeightRestricts.bigTensor (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y) fun _ => h
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this

theorem HeightRestricts.power_le_power [Nonempty V] (hT : Integral T) (h0 : T ≠ 0) (hH : ∀ y, |(T y : ℝ)| ≤ H)
    {m n : ℕ} (h : m ≤ n) : HeightRestricts (H ^ (n - m)) (scale2 m T) (scale2 n T) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := Function.ne_iff.mp h0
  obtain ⟨t, ht⟩ := hT y
  have hTNeZero : t ≠ 0 := by rintro rfl; simp [ht] at hy
  have hTensorRestricts : IntRestricts ((t : ℚ) ^ k • scale2 m T) (tensor2 (scale2 m T) (scale2 k T)) :=
    IntRestricts.sub' (fun v z => (z, fun _ => y v)) fun x => by simp [tensor2, scale2, ht, mul_comm]
  have e : ((t.sign ^ k : ℤ) : ℚ) * (t : ℚ) ^ k = ((t.natAbs ^ k : ℕ) : ℚ) := by
    rw [← Int.cast_pow, ← Int.cast_mul, ← mul_pow, Int.sign_mul_self_eq_natAbs]
    norm_cast
  refine ⟨t.natAbs ^ k, pow_pos (Int.natAbs_pos.mpr hTNeZero) k, ?_, ?_⟩
  · rw [Nat.add_sub_cancel_left]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by simpa [ht] using hH y) k
  · rw [← e, ← smul_smul]
    exact (IntRestricts.intSmul_self _ _).trans (hTensorRestricts.trans (tensorPow_add T m k).2)

theorem localApply_tensor_diagonal [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (B : ∀ v, X v → A × Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    localApply B (tensor2 (diagonalIndicator (A := A) univ) T) x = ∑ a, localApply (fun v x y => B v x (a, y)) T x := by
  obtain ⟨o⟩ := ‹Nonempty V›
  simp only [localApply, tensor2]
  rw [← Fintype.sum_prod_type']
  symm
  refine Fintype.sum_of_injective (fun p v => (p.1, p.2 v)) ?_ _ _ ?_ fun p => ?_
  · intro p p' hp
    exact Prod.ext (congrArg Prod.fst (congrFun hp o) :)
      (funext fun v => (congrArg Prod.snd (congrFun hp v) :))
  · intro z hz
    have hc : ¬∀ u ∈ univ, ∀ v ∈ univ, (z u).1 = (z v).1 := fun hFstConstant => hz ⟨((z o).1,
      fun v => (z v).2), funext fun v => Prod.ext (hFstConstant o (mem_univ _) v (mem_univ _)) rfl⟩
    simp only [diagonalIndicator, hc, ite_false, zero_mul, mul_zero]
  · simp [diagonalIndicator]

theorem IntRestricts.of_tensor_diagonal [Nonempty V] {A : Type} [Fintype A] [DecidableEq A]
    (h : IntRestricts S (tensor2 (diagonalIndicator (A := A) univ) T)) :
    ∃ R : A → (∀ v, X v) → ℚ, S = ∑ a, R a ∧ ∀ a, IntRestricts (R a) T := by
  obtain ⟨B, hB⟩ := h
  refine ⟨fun a => localApply (fun v x y => (B v x (a, y) : ℚ)) T, funext fun x => ?_,
    fun a => ⟨fun v x y => B v x (a, y), fun _ => rfl⟩⟩
  rw [hB x, localApply_tensor_diagonal, Finset.sum_apply]

end AuxiliaryTheory
