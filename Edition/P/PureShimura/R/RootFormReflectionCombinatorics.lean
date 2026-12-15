/- Reading edition
Develops a positive integer quadratic form from weight vectors, reflection data for coroot
pairs, and minuscule-type counting conditions, deriving rigidity and reflection lemmas and
producing a structured weight configuration.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.R
open Finset
attribute [-simp] zsmul_eq_mul
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] (ω : κ → ι → ℤ)

def Q : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) →ₗ[ℤ] ℤ := LinearMap.mk₂ ℤ (fun x y => ∑ k, (ω k ⬝ᵥ x) * (ω k ⬝ᵥ y))
  (fun _ _ _ => by simp [add_mul, sum_add_distrib]) (fun _ _ _ => by simp only [dotProduct_smul, smul_eq_mul, mul_sum, mul_assoc])
  (fun _ _ _ => by simp [mul_add, sum_add_distrib]) fun _ _ _ => by simp only [dotProduct_smul, smul_eq_mul, mul_sum, mul_left_comm]
def IsBoundedVector (x : ι → ℤ) : Prop := ∀ k, -1 ≤ ω k ⬝ᵥ x ∧ ω k ⬝ᵥ x ≤ 1
def indicator2 (p : Prop) : ℤ := open Classical in if p then 1 else 0
theorem boolIndicator_nonneg (p : Prop) : 0 ≤ indicator2 p := by unfold indicator2; split_ifs <;> omega
def left_independent_input_proof (p : κ → Prop) : ℤ := ∑ k, indicator2 (p k)
def IsReflectionPair (T : AddSubgroup (ι → ℤ)) (v y : ι → ℤ) : Prop := y ∈ T ∧ v ⬝ᵥ y = 2 ∧ ∀ x ∈ T, 2 * Q ω y x = Q ω y y * v ⬝ᵥ x
structure ExponentVector (g d : ℤ) : Prop where
  coordStepRel_spec : ∀ k, ω k ≠ 0 → ∃ c, IsReflectionPair ω ⊤ (ω k) c ∧ Q ω c c = 2 * g
  neg : ∀ k, ∃ k', ω k' = -ω k
  min : ∀ x, x ≠ 0 → IsBoundedVector ω x → left_independent_input_proof (fun k => ω k ⬝ᵥ x = 1) = d
  num : g = 24 ∧ d = 16 ∧ Fintype.card κ = 78 ∨ g = 36 ∧ d = 27 ∧ Fintype.card κ = 133
structure ShiftedBaseIndex (T : AddSubgroup (ι → ℤ)) (Ψ : (ι → ℤ) → (ι → ℤ) → Prop) : Prop where
  du : ∀ v y, Ψ v y → IsReflectionPair ω T v y ∧ Ψ (-v) (-y) ∧ ∃ k, ∀ x ∈ T, ω k ⬝ᵥ x = v ⬝ᵥ x
  rw : ∀ v y, Ψ v y → ∀ k, ∃ k', ∀ x ∈ T, ω k' ⬝ᵥ x = (ω k - (ω k ⬝ᵥ y) • v) ⬝ᵥ x
  hReduceClosed : ∀ v y v' y', Ψ v y → Ψ v' y' → ∃ z, Ψ (v' - (v' ⬝ᵥ y) • v) z
  exists_torsion_mul_eval_ne_zero : ∀ Y : Set (ι → ℤ), Y ⊆ T → (∃ y ∈ Y, y ≠ 0) → (∀ v y, Ψ v y → ∀ x ∈ Y, x - (v ⬝ᵥ x) • y ∈ Y) →
    ∀ u, (∀ x ∈ Y, u ⬝ᵥ x = 0) → ∀ x ∈ T, u ⬝ᵥ x = 0
variable {ω} {T : AddSubgroup (ι → ℤ)} {Ψ : (ι → ℤ) → (ι → ℤ) → Prop} {g d : ℤ} {v v' y y' x μ μ' : ι → ℤ}
omit [DecidableEq ι] in
theorem form_symm (x y : ι → ℤ) : Q ω x y = Q ω y x := sum_congr rfl fun _ _ => mul_comm _ _
omit [DecidableEq ι] in
theorem quadratic_nonneg2 (x : ι → ℤ) : 0 ≤ Q ω x x := sum_nonneg fun _ _ => mul_self_nonneg _
omit [DecidableEq ι] in
theorem quadratic_sub_expand (x y : ι → ℤ) (a b : ℤ) : Q ω (a • x - b • y) (a • x - b • y) = a * a * Q ω x x - 2 * a * b * Q ω y x + b * b * Q ω y y := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, form_symm x y]; ring
omit [DecidableEq ι] in
theorem exists_dual2 (y : ι → ℤ) : ∃ u, ∀ x, u ⬝ᵥ x = Q ω y x := ⟨∑ k, (ω k ⬝ᵥ y) • ω k, fun x => by
  simp only [sum_dotProduct, smul_dotProduct]; rfl⟩
omit [DecidableEq ι] in
theorem IsReflectionPair.reflection2 (a : IsReflectionPair ω T v y) (m : x ∈ T) : Q ω (x - (v ⬝ᵥ x) • y) (x - (v ⬝ᵥ x) • y) = Q ω x x := by
  have := quadratic_sub_expand (ω := ω) x y 1 (v ⬝ᵥ x)
  rw [one_smul] at this
  linear_combination this - (v ⬝ᵥ x) * a.2.2 x m
variable (s : ∀ i, ∃ k, ω k = Pi.single i 1)
include s
theorem posDef2 (h : Q ω x x ≤ 0) : x = 0 := funext fun i => by
  obtain ⟨k, e⟩ := s i
  simpa [e] using (sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).1 (h.antisymm (quadratic_nonneg2 x)) k (mem_univ _)
theorem IsReflectionPair.scaled_adjoint_product_nonneg (a : IsReflectionPair ω T v y) : 0 < Q ω y y := not_le.1 fun h => by simpa [posDef2 s h] using a.2.1
theorem IsReflectionPair.eq (a : IsReflectionPair ω T v y) (m : x ∈ T) (n : Q ω x x ≤ Q ω y y) (h : 2 ≤ v ⬝ᵥ x) : x = y := by
  have := quadratic_sub_expand (ω := ω) x y 1 1
  simp only [one_smul] at this
  exact sub_eq_zero.1 (posDef2 s (by nlinarith [a.2.2 x m, quadratic_nonneg2 (ω := ω) y]))
theorem IsReflectionPair.modular_uniform_below_budget (a : IsReflectionPair ω T v y) (b : IsReflectionPair ω T v y') : y = y' :=
  (le_total _ _).elim (b.eq s a.1 · a.2.1.ge) fun h => (a.eq s b.1 h b.2.1.ge).symm
theorem ShiftedBaseIndex.reflection2 (h : ShiftedBaseIndex ω T Ψ) (a : Ψ v y) (b : Ψ v' y') : Ψ (v' - (v' ⬝ᵥ y) • v) (y' - (v ⬝ᵥ y') • y) := by
  obtain ⟨z, c⟩ := h.hReduceClosed _ _ _ _ a b
  have a := (h.du _ _ a).1
  have b := (h.du _ _ b).1
  refine (h.du _ _ c).1.modular_uniform_below_budget s ⟨sub_mem b.1 (zsmul_mem a.1 _), ?_, fun x m => ?_⟩ ▸ c
  · simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, a.2.1, b.2.1]; ring
  rw [a.reflection2 b.1]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_dotProduct, smul_dotProduct]
  linear_combination b.2.2 x m - (v ⬝ᵥ y') * a.2.2 x m + (v ⬝ᵥ x) * (a.2.2 _ b.1 - b.2.2 _ a.1 + 2 * form_symm (ω := ω) y' y)
omit s [DecidableEq ι] in
theorem ShiftedBaseIndex.reflect_bounded (h : ShiftedBaseIndex ω T Ψ) (a : Ψ v y) (m : x ∈ T) (n : IsBoundedVector ω x) : IsBoundedVector ω (x - (v ⬝ᵥ x) • y) ∧ -1 ≤ v ⬝ᵥ x ∧ v ⬝ᵥ x ≤ 1 := by
  obtain ⟨k, e⟩ := (h.du _ _ a).2.2
  refine ⟨fun k => ?_, e x m ▸ n k⟩
  obtain ⟨k', e⟩ := h.rw _ _ a k
  simpa [e x m, mul_comm] using n k'
variable (E : ExponentVector ω g d)
include E
omit s [DecidableEq ι] in
theorem ExponentVector.norm2 (n : IsBoundedVector ω x) (z : x ≠ 0) : Q ω x x = 2 * d := by
  rw [two_mul]
  nth_rw 1 [← E.min x z n, ← E.min (-x) (neg_ne_zero.2 z) fun k => by have := n k; rw [dotProduct_neg]; omega]
  rw [left_independent_input_proof, left_independent_input_proof, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨a, b⟩ := n k
  rw [dotProduct_neg]
  generalize ω k ⬝ᵥ x = t at *
  interval_cases t <;> simp [indicator2]
omit s [DecidableEq ι] in
theorem ExponentVector.joint_consequence_of_inputs (h : Q ω x x < 2 * g) : x = 0 ∨ Q ω x x = 2 * d := (eq_or_ne x 0).imp_right (E.norm2 fun k => by
  rcases eq_or_ne (ω k) 0 with z | z
  · simp [z]
  obtain ⟨c, a, b⟩ := E.coordStepRel_spec k z
  have p := quadratic_nonneg2 (ω := ω) ((2 : ℤ) • x - (ω k ⬝ᵥ x) • c)
  have q := a.2.2 x trivial
  rw [quadratic_sub_expand, b, show Q ω c x = g * ω k ⬝ᵥ x by rw [b] at q; linarith] at p
  have : 0 < g := by have := E.num; omega
  have : ω k ⬝ᵥ x * ω k ⬝ᵥ x < 4 := by nlinarith
  constructor <;> nlinarith)
omit s [DecidableEq ι] in
theorem ExponentVector.sum2 (n : IsBoundedVector ω μ) (n' : IsBoundedVector ω μ') (h : Q ω (μ + μ') (μ + μ') ≤ 4 * d) :
    IsBoundedVector ω (μ + μ') ∨ ∃ k, IsReflectionPair ω ⊤ (ω k) (μ + μ') ∧ Q ω (μ + μ') (μ + μ') = 2 * g := by
  refine or_iff_not_imp_left.2 fun a => ?_
  obtain ⟨k, e⟩ : ∃ k, ω k ⬝ᵥ (μ + μ') = 2 := by
    obtain ⟨k, a⟩ := not_forall.1 a
    obtain ⟨k', e⟩ := E.neg k
    have := n k; have := n' k; have := dotProduct_add (ω k) μ μ'
    rcases (by omega : ω k ⬝ᵥ (μ + μ') = 2 ∨ -(ω k ⬝ᵥ (μ + μ')) = 2) with q | q
    exacts [⟨k, q⟩, ⟨k', by rw [e, neg_dotProduct, q]⟩]
  obtain ⟨c, c1, c2⟩ := E.coordStepRel_spec k fun z => by simp [z] at e
  have p := quadratic_sub_expand (ω := ω) (μ + μ') c 1 1
  have q := c1.2.2 (μ + μ') trivial
  simp only [one_smul] at p
  rw [e] at q
  have := E.num
  obtain z | z := E.joint_consequence_of_inputs (x := μ + μ' - c) (by omega)
  · exact ⟨k, sub_eq_zero.1 z ▸ ⟨c1, c2⟩⟩
  omega

section
variable (h : ShiftedBaseIndex ω T Ψ) {n : ℤ} (hn : 4 * d < n) (m : μ ∈ T ∧ IsBoundedVector ω μ ∧ μ ≠ 0)
include h m
omit s [DecidableEq ι] in
theorem ExponentVector.reflect_mem_bounded (a : Ψ v y) : μ - (v ⬝ᵥ μ) • y ∈ T ∧ IsBoundedVector ω (μ - (v ⬝ᵥ μ) • y) ∧ μ - (v ⬝ᵥ μ) • y ≠ 0 :=
  ⟨sub_mem m.1 (zsmul_mem (h.du _ _ a).1.1 _), (h.reflect_bounded a m.1 m.2.1).1, fun z => by
    have := (h.du _ _ a).1.reflection2 m.1
    rw [z, map_zero, E.norm2 m.2.1 m.2.2] at this
    have := E.num
    omega⟩
include hn
theorem ExponentVector.pair2 (a : Ψ v y) (b : Ψ v' y') (a1 : Q ω y y = n) (b1 : Q ω y' y' = n) (a2 : v ⬝ᵥ μ = 1) (b2 : v' ⬝ᵥ μ = 1)
    (e : y ≠ y') : v ⬝ᵥ y' = 1 := by
  have p := (h.reflect_bounded (h.reflection2 s b a) m.1 m.2.1).2.2
  have a := (h.du _ _ a).1
  have b := (h.du _ _ b).1
  have q := mt (a.eq s b.1 (b1.trans a1.symm).le) e.symm
  rw [sub_dotProduct, smul_dotProduct, a2, b2, smul_eq_mul] at p
  have r := quadratic_nonneg2 (ω := ω) ((2 : ℤ) • μ - (1 : ℤ) • (y + y'))
  have := a.2.2 _ m.1; have := b.2.2 _ m.1; have t := a.2.2 _ b.1
  rw [quadratic_sub_expand, E.norm2 m.2.1 m.2.2] at r
  simp only [map_add, LinearMap.add_apply, form_symm y' y, a1, b1, a2, b2] at *
  by_contra c
  rw [show v ⬝ᵥ y' = 0 by omega] at t
  omega
theorem ExponentVector.exists_finset_sum (e : ∃ v y, Ψ v y ∧ Q ω y y = n) : ∃ J : Finset (ι → ℤ), (∀ y, y ∈ J ↔ ∃ v, Ψ v y ∧ Q ω y y = n ∧ v ⬝ᵥ μ = 1) ∧
    ((#J : ℤ) + 1) • μ = ∑ y ∈ J, y ∧ ∀ u, (∀ y ∈ J, u ⬝ᵥ y = 0) → (∀ v y, Ψ v y → Q ω y y = n → v ⬝ᵥ μ = 0 →
      (∀ y' ∈ J, v ⬝ᵥ y' = 0) → u ⬝ᵥ y = 0) → ∀ x ∈ T, u ⬝ᵥ x = 0 := by
  have f : {y | ∃ v, Ψ v y ∧ Q ω y y = n ∧ v ⬝ᵥ μ = 1}.Finite := (Set.finite_Icc (fun _ => -2) fun _ => 2).subset (by
    rintro y ⟨v, a, -, b⟩
    refine forall_and.1 fun i => ?_
    obtain ⟨k, e⟩ := s i
    have p := m.2.1 k
    have q := (E.reflect_mem_bounded h m a).2.1 k
    simp [e, b] at p q ⊢
    omega)
  obtain ⟨J, j⟩ : ∃ J : Finset (ι → ℤ), ∀ y, y ∈ J ↔ ∃ v, Ψ v y ∧ Q ω y y = n ∧ v ⬝ᵥ μ = 1 := ⟨_, fun _ => f.mem_toFinset⟩
  have sp : ∀ u, (∀ y ∈ J, u ⬝ᵥ y = 0) → (∀ v y, Ψ v y → Q ω y y = n → v ⬝ᵥ μ = 0 →
      (∀ y' ∈ J, v ⬝ᵥ y' = 0) → u ⬝ᵥ y = 0) → ∀ x ∈ T, u ⬝ᵥ x = 0 := fun u u1 hOrthJ => by
    refine h.exists_torsion_mul_eval_ne_zero {y | ∃ v, Ψ v y ∧ Q ω y y = n} (fun y ⟨v, a, _⟩ => (h.du _ _ a).1.1) ?_ (fun v y a x ⟨v', b, c⟩ =>
      ⟨_, h.reflection2 s a b, ((h.du _ _ a).1.reflection2 (h.du _ _ b).1.1).trans c⟩) u fun y ⟨v, a, b⟩ => ?_
    · obtain ⟨v, y, a, b⟩ := e
      exact ⟨y, ⟨v, a, b⟩, fun z => by simpa [z] using (h.du _ _ a).1.2.1⟩
    obtain c | c | c : v ⬝ᵥ μ = 1 ∨ v ⬝ᵥ μ = -1 ∨ v ⬝ᵥ μ = 0 := by have := (h.reflect_bounded a m.1 m.2.1).2; omega
    · exact u1 y ((j y).2 ⟨v, a, b, c⟩)
    · simpa using u1 _ ((j _).2 ⟨_, (h.du _ _ a).2.1, by simpa using b, by simp [c]⟩)
    by_contra z
    refine z (hOrthJ v y a b c fun y' k => ?_)
    obtain ⟨v', a', b', c'⟩ := (j _).1 k
    simpa [u1 _ k, z] using u1 _ ((j _).2 ⟨_, h.reflection2 s a a', ((h.du _ _ a).1.reflection2 (h.du _ _ a').1.1).trans b', by simp [c, c']⟩)
  refine ⟨J, j, sub_eq_zero.1 (posDef2 s (le_of_eq ?_)), sp⟩
  have t : ((#J : ℤ) + 1) • μ - ∑ y ∈ J, y ∈ T :=
    sub_mem (zsmul_mem m.1 _) (sum_mem fun y k => let ⟨_, a, _⟩ := (j y).1 k; (h.du _ _ a).1.1)
  obtain ⟨u, q⟩ := exists_dual2 (ω := ω) (((#J : ℤ) + 1) • μ - ∑ y ∈ J, y)
  have z : ∀ v y, Ψ v y → ((#J : ℤ) + 1) * v ⬝ᵥ μ = ∑ y ∈ J, v ⬝ᵥ y → u ⬝ᵥ y = 0 := fun v y a b => by
    have := (h.du _ _ a).1.2.2 _ t
    rw [dotProduct_sub, dotProduct_smul, dotProduct_sum, smul_eq_mul, b, form_symm, ← q] at this
    simpa using this
  refine q _ ▸ sp u (fun y k => ?_) (fun v y a _ b c => z v y a (by rw [b, sum_eq_zero c, mul_zero])) _ t
  obtain ⟨v, a, b, c⟩ := (j y).1 k
  refine z v y a ?_
  rw [c, ← add_sum_erase _ _ k, (h.du _ _ a).1.2.1, sum_congr rfl fun y' k' => let ⟨_, a', b', c'⟩ := (j y').1 (mem_of_mem_erase k')
    E.pair2 s h hn m a a' b b' c c' (ne_of_mem_erase k').symm, ← card_erase_add_one k]
  simp; ring
end
omit s E [Fintype ι] [DecidableEq ι] in
theorem one_le_count_of_holds {p : κ → Prop} {k : κ} (h : p k) : 1 ≤ left_independent_input_proof p :=
  (if_pos h).ge.trans (single_le_sum (f := fun k => indicator2 (p k)) (fun _ _ => boolIndicator_nonneg _) (mem_univ k))
omit s E
def CoordinateFamily (J : Finset (ι → ℤ)) (y u : ι → ℤ) : Prop := ∀ y' ∈ J, u ⬝ᵥ y' = if y = y' then 2 else 1
variable (ω T Ψ g) in
structure SegmentOutputs (μ : ι → ℤ) (J : Finset (ι → ℤ)) : Prop where
  mem : μ ∈ T ∧ IsBoundedVector ω μ ∧ μ ≠ 0
  psi : ∀ y ∈ J, ∃ v, Ψ v y ∧ CoordinateFamily J y v
  height_bound_of_growth_and_placement : ∀ u, (∀ y ∈ J, u ⬝ᵥ y = 0) → ∀ x ∈ T, u ⬝ᵥ x = 0
  bounded_equiv_of_indep_specialization : ∀ k, ω k ⬝ᵥ μ = 1 → (∃ y ∈ J, CoordinateFamily J y (ω k)) ∨ ∃ c ∈ T, ω k ⬝ᵥ c = 2 ∧ Q ω c c = 2 * g ∧ (2 : ℤ) • c ∈ Submodule.span ℤ J
  num : ∃ y ∈ J, ∑ y ∈ J, left_independent_input_proof (fun k => CoordinateFamily J y (ω k)) + max (left_independent_input_proof (fun k => CoordinateFamily J y (ω k)) - 2) 3 <
    left_independent_input_proof fun k => ∀ y ∈ J, ω k ⬝ᵥ y = 0
include s E
theorem ExponentVector.exists_segment (h : ShiftedBaseIndex ω T Ψ) (m : x ∈ T ∧ IsBoundedVector ω x ∧ x ≠ 0) (a : Ψ v y) (e : Q ω y y ≠ 2 * g) : ∃ μ J, SegmentOutputs ω T Ψ g μ J := by
  have al : ∀ v y, Ψ v y → ∃ μ, (μ ∈ T ∧ IsBoundedVector ω μ ∧ μ ≠ 0) ∧ v ⬝ᵥ μ = 1 := fun v y a => by
    by_contra! c
    have := h.exists_torsion_mul_eval_ne_zero {μ | μ ∈ T ∧ IsBoundedVector ω μ ∧ μ ≠ 0} (fun _ a => a.1) ⟨x, m, m.2.2⟩ (fun v y a x m => E.reflect_mem_bounded h m a) v (fun μ m => by
      have := c μ m
      have := c (-μ) ⟨neg_mem m.1, fun k => by have := m.2.1 k; rw [dotProduct_neg]; omega, neg_ne_zero.2 m.2.2⟩
      have := (h.reflect_bounded a m.1 m.2.1).2
      rw [dotProduct_neg] at *
      omega) y (h.du _ _ a).1.1
    simp [(h.du _ _ a).1.2.1] at this
  have N := E.num
  have hn : 4 * d < Q ω y y := by
    obtain ⟨⟨t, t2, -⟩, -, k, q⟩ := h.du _ _ a
    obtain ⟨c, c1, c2⟩ := E.coordStepRel_spec k fun z => by simpa [z, t2] using q y t
    have p := quadratic_sub_expand (ω := ω) y c 1 1
    have r := c1.2.2 y trivial
    simp only [one_smul] at p
    rw [q y t, t2] at r
    by_contra
    obtain z | z := E.joint_consequence_of_inputs (x := y - c) (by omega)
    · exact e (sub_eq_zero.1 z ▸ c2)
    omega
  generalize hy : Q ω y y = n at hn
  obtain ⟨μ, m, m1⟩ := al v y a
  obtain ⟨J, j, hFirstCond, hSum⟩ := E.exists_finset_sum s h hn m ⟨v, y, a, hy⟩
  have M := E.norm2 m.2.1 m.2.2
  have hExistsV : ∀ y ∈ J, ∃ v, Ψ v y ∧ CoordinateFamily J y v := fun y k => let ⟨v, a, b, c⟩ := (j y).1 k; ⟨v, a, fun y' k' => by
    obtain ⟨v', a', b', c'⟩ := (j y').1 k'
    split_ifs with q
    exacts [q ▸ (h.du _ _ a).1.2.1, E.pair2 s h hn m a a' b b' c c' q]⟩
  have v1 : ∀ y ∈ J, (μ - y ∈ T ∧ IsBoundedVector ω (μ - y) ∧ μ - y ≠ 0) ∧ 2 * Q ω y μ = n ∧ Q ω y y = n := fun y k => by
    obtain ⟨v, a, b, c⟩ := (j y).1 k
    exact ⟨by simpa [c] using E.reflect_mem_bounded h m a, by simpa [b, c] using (h.du _ _ a).1.2.2 μ m.1, b⟩
  have hCardEq : (#J + 1) * (4 * d) = #J * n := by
    have := congrArg (fun z => 2 * Q ω z μ) hFirstCond
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, mul_sum, M, smul_eq_mul] at this
    rw [sum_congr rfl fun y k => (v1 y k).2.1, sum_const, nsmul_eq_mul] at this
    linarith
  have hThreeLe : 3 ≤ #J → ∀ y ∈ J, ∃ k, IsReflectionPair ω ⊤ (ω k) (μ + (μ - y)) ∧ Q ω (μ + (μ - y)) (μ + (μ - y)) = 2 * g ∧ 8 * d - n = 2 * g :=
    fun l y k => by
    have q : Q ω (μ + (μ - y)) (μ + (μ - y)) = 8 * d - n := by
      have := quadratic_sub_expand (ω := ω) μ y 2 1
      rw [two_smul, one_smul, add_sub_assoc] at this
      linarith [(v1 y k).2.1, (v1 y k).2.2]
    have l : (3 : ℤ) ≤ #J := by exact_mod_cast l
    have : 3 * n ≤ 16 * d := by nlinarith
    obtain z | ⟨k, z⟩ := E.sum2 m.2.1 (v1 y k).1.2.1 (by omega)
    · have := E.norm2 z fun z => by rw [z, map_zero] at q; omega
      omega
    exact ⟨k, z.1, z.2, by omega⟩
  have hDotSum : ∀ k, ((#J : ℤ) + 1) * ω k ⬝ᵥ μ = ∑ y ∈ J, ω k ⬝ᵥ y ∧ (-1 ≤ ω k ⬝ᵥ μ ∧ ω k ⬝ᵥ μ ≤ 1) ∧
      ∀ y ∈ J, -1 ≤ ω k ⬝ᵥ μ - ω k ⬝ᵥ y ∧ ω k ⬝ᵥ μ - ω k ⬝ᵥ y ≤ 1 := fun k =>
    ⟨by rw [← dotProduct_sum, ← hFirstCond, dotProduct_smul, smul_eq_mul], m.2.1 k, fun y a => dotProduct_sub (ω k) μ y ▸ (v1 y a).1.2.1 k⟩
  have c0 := E.min μ m.2.2 m.2.1
  have c1 : ∀ y ∈ J, left_independent_input_proof (fun k => ω k ⬝ᵥ μ - ω k ⬝ᵥ y = 1) = d := fun y k => by
    simpa using E.min _ (v1 y k).1.2.2 (v1 y k).1.2.1
  suffices _ ∧ _ from ⟨μ, J, m, hExistsV, fun u u1 => hSum u u1 fun v y a b c q => by
    obtain ⟨μ', m', m1⟩ := al v y a
    obtain ⟨J', i, hFirstCond2, -⟩ := E.exists_finset_sum s h hn m' ⟨v, y, a, b⟩
    have := congrArg (fun z => Q ω z μ) hFirstCond2
    simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul] at this
    rw [sum_eq_zero fun y' k => ?_, mul_eq_zero] at this
    · have r : Q ω (μ + μ') (μ + μ') = 4 * d := by
        have := E.norm2 m'.2.1 m'.2.2
        simp only [map_add, LinearMap.add_apply, form_symm μ μ']
        omega
      obtain z | ⟨k, z⟩ := E.sum2 m.2.1 m'.2.1 r.le
      · have := E.norm2 z fun z => by rw [z, map_zero] at r; omega
        omega
      omega
    obtain ⟨v', a', b', c'⟩ := (i y').1 k
    have z : v ⬝ᵥ y' ≠ 0 := by
      rcases eq_or_ne y y' with rfl | q
      exacts [(h.du _ _ a).1.2.1 ▸ two_ne_zero, E.pair2 s h hn m' a a' b b' m1 c' q ▸ one_ne_zero]
    obtain c | c | c : v' ⬝ᵥ μ = 1 ∨ v' ⬝ᵥ μ = -1 ∨ v' ⬝ᵥ μ = 0 := by have := (h.reflect_bounded a' m.1 m.2.1).2; omega
    · exact (z (q _ ((j _).2 ⟨_, a', b', c⟩))).elim
    · exact (z (by simpa using q _ ((j _).2 ⟨_, (h.du _ _ a').2.1, by simpa using b', by simp [c]⟩))).elim
    simpa [c] using (h.du _ _ a').1.2.2 μ m.1, this.1, this.2⟩
  have p0 := card_pos.2 ⟨y, (j y).2 ⟨v, a, hy, m1⟩⟩
  obtain l | l | l : #J = 1 ∨ #J = 2 ∨ 3 ≤ #J := by omega
  · obtain ⟨y, rfl⟩ := card_eq_one.1 l
    simp only [CoordinateFamily, mem_singleton, forall_eq, exists_eq_left, sum_singleton, if_true, l, left_independent_input_proof] at hDotSum c0 c1 ⊢
    have := sum_le_sum (s := univ) fun k _ => show 1 + 2 * indicator2 (ω k ⬝ᵥ y = 2) ≤
      indicator2 (ω k ⬝ᵥ y = 0) + 3 * indicator2 (ω k ⬝ᵥ μ = 1) + indicator2 (ω k ⬝ᵥ μ - ω k ⬝ᵥ y = 1) by
        have := hDotSum k; unfold indicator2; split_ifs <;> omega
    have := sum_nonneg (s := univ) fun k _ => boolIndicator_nonneg (ω k ⬝ᵥ y = 2)
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at *
    exact ⟨fun k a => .inl (by have := hDotSum k; omega), by omega⟩
  · obtain ⟨y, z, q, rfl⟩ := card_eq_two.1 l
    simp only [CoordinateFamily, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, sum_pair q, if_true,
      if_neg q, if_neg q.symm, l, left_independent_input_proof] at hDotSum c0 c1 ⊢
    have := sum_le_sum (s := univ) fun k _ => show 1 ≤ indicator2 (ω k ⬝ᵥ y = 0 ∧ ω k ⬝ᵥ z = 0) + indicator2 (ω k ⬝ᵥ μ = 1) +
      indicator2 (ω k ⬝ᵥ μ - ω k ⬝ᵥ y = 1) + indicator2 (ω k ⬝ᵥ μ - ω k ⬝ᵥ z = 1) by have := hDotSum k; unfold indicator2; split_ifs <;> omega
    have := sum_le_sum (s := univ) fun k _ => show indicator2 (ω k ⬝ᵥ y = 2 ∧ ω k ⬝ᵥ z = 1) + indicator2 (ω k ⬝ᵥ y = 1 ∧ ω k ⬝ᵥ z = 2) ≤
      indicator2 (ω k ⬝ᵥ μ = 1) by have := hDotSum k; unfold indicator2; split_ifs <;> omega
    simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at *
    exact ⟨fun k a => .inl (by have := hDotSum k; omega), by omega⟩
  replace hThreeLe := hThreeLe l
  have l' : #J = 3 ∧ g = 36 := by
    obtain ⟨y, a, z, b, q⟩ := one_lt_card.1 (show 1 < #J by omega)
    obtain ⟨k, r1, r2, hKSpec⟩ := hThreeLe y a
    obtain ⟨v, p1, p2⟩ := hExistsV y a
    have t := r1.2.2 z trivial
    have u := (h.du _ _ p1).1.2.2 z (by simpa using sub_mem m.1 (v1 z b).1.1)
    have u' := r1.2.2 μ trivial
    have := (v1 y a).2; have := (v1 z b).2
    rw [p2 z b, if_neg q] at u
    rw [r2] at t u'
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, form_symm μ z] at t u'
    rcases N with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
    · omega
    obtain rfl : n = 144 := by omega
    omega
  have r1 : ∀ y ∈ J, 1 ≤ left_independent_input_proof (fun k => 2 * ω k ⬝ᵥ μ - ω k ⬝ᵥ y = 2) ∧ 1 ≤ left_independent_input_proof (fun k => 2 * ω k ⬝ᵥ μ - ω k ⬝ᵥ y = -2) := fun y a => by
    obtain ⟨k, ⟨-, r, -⟩, -⟩ := hThreeLe y a
    obtain ⟨k', q⟩ := E.neg k
    rw [dotProduct_add, dotProduct_sub] at r
    exact ⟨one_le_count_of_holds (k := k) (by omega), one_le_count_of_holds (k := k') (by simp only [q, neg_dotProduct]; omega)⟩
  have r2 : ∀ k, ∀ y ∈ J, ω k ⬝ᵥ μ = 1 → ω k ⬝ᵥ y = 0 →
      ∃ c ∈ T, ω k ⬝ᵥ c = 2 ∧ Q ω c c = 2 * g ∧ (2 : ℤ) • c ∈ Submodule.span ℤ (J : Set (ι → ℤ)) := fun k y a b c =>
    ⟨_, add_mem m.1 (v1 y a).1.1, by simp [b, c], (hThreeLe y a).elim fun _ r => r.2.1, by
      rw [show (2 : ℤ) • (μ + (μ - y)) = ((#J : ℤ) + 1) • μ - (2 : ℤ) • y by rw [l'.1]; module, hFirstCond]
      exact sub_mem (sum_mem fun _ a => Submodule.subset_span a) (Submodule.smul_mem _ _ (Submodule.subset_span a))⟩
  obtain ⟨y, z, w, hYNeZ, hYNeW, hZNeW, rfl⟩ := card_eq_three.1 l'.1
  simp only [CoordinateFamily, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, exists_eq_or_imp, exists_eq_left, sum_pair hZNeW, if_true,
    sum_insert (show y ∉ ({z, w} : Finset _) by simp [hYNeZ, hYNeW]), if_neg hYNeZ, if_neg hYNeW, if_neg hZNeW, if_neg hYNeZ.symm, if_neg hYNeW.symm,
    if_neg hZNeW.symm, l'.1, left_independent_input_proof] at hDotSum c0 c1 r1 r2 ⊢
  have t : ∀ A a b c : ℤ, ((3 : ℕ) + 1) * A = a + (b + c) ∧ (-1 ≤ A ∧ A ≤ 1) ∧ (-1 ≤ A - a ∧ A - a ≤ 1) ∧ (-1 ≤ A - b ∧ A - b ≤ 1) ∧
      -1 ≤ A - c ∧ A - c ≤ 1 → indicator2 (a = 2 ∧ b = 1 ∧ c = 1) + indicator2 (a = 1 ∧ b = 2 ∧ c = 1) + indicator2 (a = 1 ∧ b = 1 ∧ c = 2) +
      indicator2 (2 * A - a = 2) + indicator2 (2 * A - b = 2) + indicator2 (2 * A - c = 2) ≤ indicator2 (A = 1) ∧ 1 + indicator2 (2 * A - a = 2) +
      indicator2 (2 * A - b = 2) + indicator2 (2 * A - c = 2) + indicator2 (2 * A - a = -2) + indicator2 (2 * A - b = -2) + indicator2 (2 * A - c = -2) ≤
      indicator2 (a = 0 ∧ b = 0 ∧ c = 0) + indicator2 (A = 1) + indicator2 (A - a = 1) + indicator2 (A - b = 1) + indicator2 (A - c = 1) := by
    clear * -
    rintro A a b c ⟨e, ⟨_, _⟩, u⟩
    obtain rfl : c = 4 * A - a - b := by omega
    obtain ⟨_, _, _, _⟩ : -2 ≤ a ∧ a ≤ 2 ∧ -2 ≤ b ∧ b ≤ 2 := by omega
    interval_cases A <;> interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | simp [indicator2]
  have := sum_le_sum (s := univ) fun k _ => (t _ _ _ _ (hDotSum k)).1
  have := sum_le_sum (s := univ) fun k _ => (t _ _ _ _ (hDotSum k)).2
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at *
  refine ⟨fun k a => or_iff_not_imp_right.2 fun c => ?_, by omega⟩
  have := mt ((r2 k).1 a) c; have := mt ((r2 k).2.1 a) c; have := mt ((r2 k).2.2 a) c
  have := hDotSum k
  omega

end PureShimura2.LT.R
