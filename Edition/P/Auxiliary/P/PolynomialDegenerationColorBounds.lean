/- Reading edition
Shows polynomial degenerations bound valuations and survive tensor powers, then uses
color-constraint gadgets to bound valuations of colored tensors by g-value increments
times log alphabet size.
-/

module

public import P.Auxiliary.B.BasicPropertiesOfTensorValuations
import P.Auxiliary.P.PolynomialInterpolationOfTensorPowers
import P.Auxiliary.E.ExtendedLocalWeightPolynomialGadget

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

theorem DegeneratesWith.tensorPow_eq_sum_localApply (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (o : V) : ∃ D : ℕ, ∀ n : ℕ,
    ∃ B : Fin (D * n + 1) → ∀ v, (Fin n → X v) → (Fin n → Y v) → ℚ,
      (∀ j v, v ≠ o → ∀ a : X v → Y v → ℚ, (∀ x y, A v x y = Polynomial.C (a x y)) →
        ∀ x y, B j v x y = ∏ i, a (x i) (y i)) ∧
      ∀ S T, DegeneratesWith A e S T → scale2 n S = ∑ j, localApply (B j) (scale2 n T) := by
  refine ⟨Interpolation2.indexWeight A, fun n => ⟨fun j v a b => (if v = o then (Interpolation2.lagrangeBasis j).coeff (e * n) else 1) *
    ∏ i, (A v (a i) (b i)).eval (Interpolation2.branchSpace j), fun j v hWitness a ha x y => by simp [hWitness, ha], fun S T h =>
        ?_⟩⟩
  funext x
  rw [Finset.sum_apply, Interpolation2.tensor_pow_eq_interpolation_sum h n x]
  exact Finset.sum_congr rfl fun j _ => (Interpolation2.local_apply_scale_one_factor o _ _ _ x).symm

theorem TensorValuation.val_le_of_degenerates_with {P : Type} (F : TensorValuation P) {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : (∀ v, X
    v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (h : DegeneratesWith A e S T) (y : V → P) : F.val (mkLabeled S y) ≤ F.val (mkLabeled T y) := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨o⟩⟩
  · exact (F.preservesRelation2 S y fun u => isEmptyElim u).le.trans (F.nonneg2 _)
  obtain ⟨D, hD⟩ := DegeneratesWith.tensorPow_eq_sum_localApply A e o
  refine Interpolation2.le_of_mul_le_mul_add_log2 D (F.g_nonneg2 y) fun n => ?_
  obtain ⟨B, -, hB⟩ := hD n
  rw [← F.pow, ← F.pow, hB S T h]
  by_cases h0 : ∑ j, localApply (B j) (scale2 n T) = 0
  · rw [h0, F.zero]
    exact add_nonneg (F.nonneg2 _) (mul_nonneg (F.g_nonneg2 y)
      (Real.log_nonneg (le_add_of_nonneg_left (by positivity))))
  · simpa using
      F.val_sum_le_log_card (fun j => localApply (B j) (scale2 n T)) y (fun j _ => F.upper_companion ⟨B j, fun _ => rfl⟩ y) h0

def diagonalColorTensor {M : ℕ} (S : Finset V) (q : V) (c : ∀ v, X v → Fin M) (T : (∀ v, X v) → ℚ)
    (z : ∀ v, X v × Fin M) : ℚ :=
  if (∀ u ∈ S, c u (z u).1 = (z q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (z u).2 = (z v).2 then
    T fun v => (z v).1 else 0

theorem exists_diagonalColor_degeneration [∀ v, DecidableEq (X v)] (M : ℕ) [NeZero M] (S : Finset V) (hS : S.Nonempty)
    (q : V) (hq : q ∉ S) (c : ∀ v, X v → Fin M) :
    ∃ (A : ∀ v, X v × Fin M → X v × Fin (2 * S.card * M + 1) → Polynomial ℚ) (e : ℕ),
      (∀ v ∉ insert q S, ∀ a b, A v a b = if b = (a.1, 0) then 1 else 0) ∧
      ∀ T : (∀ v, X v) → ℚ, (∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) →
        DegeneratesWith A e (diagonalColorTensor S q c T)
          (tensor2 T (diagonalIndicator (A := Fin (2 * S.card * M + 1)) (insert q S))) := by
  obtain ⟨s₀, hs⟩ := hS
  refine ⟨Interpolation2.extendedLocalWeight (insert q S) (Interpolation2.degenerationFactor _ ((S.erase s₀).card * M) q s₀ c),
    2 * M * ((S.erase s₀).card * M) + M ^ 2, fun v hWitness a b => by simp [Interpolation2.extendedLocalWeight, hWitness],
    fun T hT x i hi => ?_⟩
  rw [Interpolation2.sum_extendedWeight_tensor_diagonal (mem_insert_self q S), Polynomial.coeff_mul_C]
  by_cases h0 : T (fun v => (x v).1) = 0
  · simp [diagonalColorTensor, h0]
  rw [Interpolation2.coeff_sum_prod_weights_eq_indicator hq hs c x (hT _ h0) rfl hi]
  simp only [diagonalColorTensor]
  split_ifs <;> simp_all

private def colorConstraintTensor {M : Type} [DecidableEq M] (S : Finset V) (q : V) (c : ∀ v, X v → M)
    (T : (∀ v, X v) → ℚ) (z : ∀ v, X v × M) : ℚ :=
  if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0

private theorem color_val_le_with_overhead {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M]
    [Nonempty M] (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty)
    {c : ∀ v, X v → M} (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V}
    (hq : q ∉ S) (h0 : colorConstraintTensor S q c T ≠ 0) :
    F.val (mkLabeled (colorConstraintTensor S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (mkLabeled T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (2 * S.card * Fintype.card M + 1 : ℕ) := by
  classical
  have : NeZero (Fintype.card M) := ⟨Fintype.card_ne_zero⟩
  let e := Fintype.equivFin M
  obtain ⟨A, k, -, hA⟩ := exists_diagonalColor_degeneration (Fintype.card M) S hS q hq fun v x => e (c v x)
  have hd := F.val_le_of_degenerates_with (hA T fun x hx u hu v hWitness => congrArg e (hc x hx u hu v hWitness)) y
  have hu : diagonalIndicator (A := Fin (Fintype.card M)) S ≠ 0 := fun h => by
    simpa [diagonalIndicator] using congrFun h fun _ => 0
  have hq' : ∀ u ∈ S, u ≠ q := fun u hu h => hq (h ▸ hu)
  have hr : RatRestricts (tensor2 (colorConstraintTensor S q c T) (diagonalIndicator (A := Fin (Fintype.card M)) S))
      (diagonalColorTensor S q (fun v x => e (c v x)) T) :=
    RatRestricts.sub' (fun v w => (w.1.1, if v = q then e w.1.2 else w.2)) fun w => by
      have e2 : ∀ u ∈ S, (if u = q then e (w u).1.2 else (w u).2) = (w u).2 := fun u hu =>
        by simp [hq' u hu]
      simp +contextual only [tensor2, colorConstraintTensor, diagonalColorTensor, diagonalIndicator, e2, ite_true, EmbeddingLike.apply_eq_iff_eq]
      rw [ite_and]
      split_ifs <;> first | contradiction | simp
  have h1 := F.mul _ _ y h0 hu
  have h2 := F.val_prod_le_add T (diagonalIndicator (A := Fin (2 * S.card * Fintype.card M + 1)) (insert q S)) y
  rw [F.val_uniform, Fintype.card_fin] at h1 h2
  linarith [F.upper_companion hr y]

private theorem log_mul_pow_add_one_le {s m : ℕ} (hm : 0 < m) (n : ℕ) :
    Real.log (2 * s * m ^ n + 1 : ℕ) ≤ Real.log (2 * s + 1) + n * Real.log m := by
  have hm' : (1 : ℝ) ≤ (m : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hm)
  rw [← Real.log_pow, ← Real.log_mul (by positivity) (pow_ne_zero _ (by exact_mod_cast hm.ne'))]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]

private theorem color_val_le_of_notMem {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M] [Nonempty M]
    (T : (∀ v, X v) → ℚ) (y : V → P) {S : Finset V} (hS : S.Nonempty) {c : ∀ v, X v → M}
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {q : V} (hq : q ∉ S)
    (h0 : colorConstraintTensor S q c T ≠ 0) :
    F.val (mkLabeled (colorConstraintTensor S q c T) y) + (F.g fun v : S => y v) * Real.log (Fintype.card M) ≤
      F.val (mkLabeled T y) + (F.g fun v : (insert q S : Finset V) => y v) *
        Real.log (Fintype.card M) := by
  classical
  refine Interpolation2.le_of_linear_const_bound
    (c := (F.g fun v : (insert q S : Finset V) => y v) * Real.log (2 * S.card + 1)) fun n => ?_
  have hp : scale2 n (colorConstraintTensor S q c T) ≠ 0 := by
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
    exact Function.ne_iff.2 ⟨fun v _ => x v, Finset.prod_ne_zero_iff.2 fun _ _ => by simpa using hx⟩
  have hr : RatRestricts (scale2 n (colorConstraintTensor S q c T))
      (colorConstraintTensor S q (fun v (x : Fin n → X v) i => c v (x i)) (scale2 n T)) :=
    RatRestricts.sub' (fun v z => (fun i => (z i).1, fun i => (z i).2)) fun z => by
      simp only [scale2, colorConstraintTensor, Fintype.prod_ite_zero, funext_iff]
      congr 1
      exact propext ⟨fun h u hu i => h i u hu, fun h i u hu => h u hu i⟩
  have h := color_val_le_with_overhead F (scale2 n T) y hS (c := fun v (x : Fin n → X v) i => c v (x i))
    (fun x hx u hu v hWitness => funext fun i => hc _ (prod_ne_zero_iff.1 hx i (mem_univ i)) u hu v hWitness)
    hq (hr.ne_zero_of_ne_zero hp)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, F.pow] at h
  have h3 := F.upper_companion hr y
  rw [F.pow] at h3
  have hl := mul_le_mul_of_nonneg_left (log_mul_pow_add_one_le (s := S.card) (Fintype.card_pos (α := M)) n)
    (F.g_nonneg2 fun v : (insert q S : Finset V) => y v)
  linarith

theorem TensorValuation.val_colorConstraint_le {P : Type} (F : TensorValuation P) {M : Type} [Fintype M] [DecidableEq M]
    (T : (∀ v, X v) → ℚ) (y : V → P) (S : Finset V) (hS : S.Nonempty) (c : ∀ v, X v → M)
    (hc : ∀ x, T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) (q : V) :
    F.val (mkLabeled (fun z : ∀ v, X v × M =>
        if ∀ u ∈ S, c u (z u).1 = (z q).2 then T fun v => (z v).1 else 0) y)
      ≤ F.val (mkLabeled T y) + ((F.g fun v : (insert q S : Finset V) => y v) - F.g fun v : S => y v) *
        Real.log (Fintype.card M) := by
  change F.val (mkLabeled (colorConstraintTensor S q c T) y) ≤ _
  have hg : (F.g fun v : S => y v) ≤ F.g fun v : (insert q S : Finset V) => y v :=
    F.g_mono_of_range_subset fun _ ⟨v, hWitness⟩ => ⟨⟨v, mem_insert_of_mem v.2⟩, hWitness⟩
  by_cases h0 : colorConstraintTensor S q c T = 0
  · have := mul_nonneg (sub_nonneg.2 hg) (Real.log_natCast_nonneg (Fintype.card M))
    rw [h0, F.zero]
    linarith [F.nonneg2 (mkLabeled T y)]
  obtain ⟨z, -⟩ := Function.ne_iff.1 h0
  have : Nonempty M := ⟨(z q).2⟩
  by_cases hq : q ∈ S
  · rw [insert_eq_of_mem hq, sub_self, zero_mul, add_zero]
    refine F.upper_companion (RatRestricts.sub2 (fun v x => if v = q then if c v x.1 = x.2 then 1 else 0 else 1)
      (fun _ x => x.1) fun x => ?_) y
    by_cases hT : T (fun v => (x v).1) = 0
    · simp [colorConstraintTensor, hT]
    have e : (∀ u ∈ S, c u (x u).1 = (x q).2) ↔ c q (x q).1 = (x q).2 :=
      ⟨fun h => h q hq, fun h u hu => (hc _ hT u hu q hq).trans h⟩
    simp [colorConstraintTensor, e]
  · linarith [color_val_le_of_notMem F T y hS hc hq h0]

end AuxiliaryTheory
