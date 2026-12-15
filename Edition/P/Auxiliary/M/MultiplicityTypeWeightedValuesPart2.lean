/- Reading edition
Studies tensor powers restricted to fixed letter multiplicities or weight sums, and bounds
the weighted value of a tensor by comparing restricted powers and pullbacks along
coordinate maps.
-/

module

public import P.Auxiliary.W.WeightedValuationBoundsAPIPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V A : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

namespace MultiplicitySlices

theorem le_of_mul_le_add_log {a b C : ℝ}
    (h : ∀ n : ℕ, n * a ≤ n * b + C * Real.log (n + 1)) : a ≤ b := by
  by_contra hab
  have ht := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul C
  obtain ⟨n, hn, hEventualAtN⟩ := ((ht.eventually (gt_mem_nhds (by linarith : C * 0 < a - b))).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp, pow_one, one_mul, add_neg_cancel_right] at hn
  rw [← mul_div_assoc, div_lt_iff₀ (by exact_mod_cast hEventualAtN)] at hn
  nlinarith [h n]

theorem sum_eq_sum_mul_fiber_card {ι : Type} [Fintype ι] [DecidableEq A] (w : A → ℝ) (a : ι → A) :
    ∑ i, w (a i) = ∑ l, w l * (#{i | a i = l} : ℕ) := by
  rw [← sum_fiberwise univ a fun i => w (a i)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_congr rfl (g := fun _ => w l) (by simp +contextual), sum_const, nsmul_eq_mul, mul_comm]

def HasMultiplicity {n : ℕ} (a : Fin n → A) (τ : A → ℕ) : Prop :=
  open Classical in ∀ l, #{i | a i = l} = τ l

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem multiplicity_slice_apply (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ)
    (z : ∀ v, Fin n → X v) :
    coordinateSubmodule (fun _ a => a) T n τ z =
      open Classical in if ∀ v, HasMultiplicity (z v) (τ v) then scale2 n T z else 0 := by
  unfold coordinateSubmodule HasMultiplicity; congr

theorem HasMultiplicity.sum_weights_eq {n : ℕ} {a : Fin n → A} {τ : A → ℕ} (h : HasMultiplicity a τ)
    (w : A → ℝ) : ∑ i, w (a i) = ∑ l, w l * τ l := by
  classical
  exact (sum_eq_sum_mul_fiber_card w a).trans (sum_congr rfl fun l _ => by rw [← h l])

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem of_multiplicity_slice_ne_zero {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : coordinateSubmodule (fun _ a => a) T n τ z ≠ 0) :
    (∀ v, HasMultiplicity (z v) (τ v)) ∧ ∀ i, T (fun v => z v i) ≠ 0 := by
  classical
  rw [multiplicity_slice_apply] at h
  split_ifs at h with hc
  · exact ⟨hc, fun i => prod_ne_zero_iff.1 h i (mem_univ i)⟩
  · exact (h rfl).elim

omit [DecidableEq V] in
theorem weight_sum_of_slice_ne_zero {T : (∀ v, X v) → ℚ} {n : ℕ} {τ : ∀ v, X v → ℕ}
    {z : ∀ v, Fin n → X v} (h : coordinateSubmodule (fun _ a => a) T n τ z ≠ 0) (wt : ∀ v, X v → ℝ) :
    ∑ v, ∑ i, wt v (z v i) = frequencyWeight wt τ :=
  sum_congr rfl fun v _ => ((of_multiplicity_slice_ne_zero h).1 v).sum_weights_eq (wt v)

def cut2 (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) (n : ℕ) (c : V → ℝ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v, ∑ i, wt v (z v i) = c v then scale2 n T z else 0

open Classical in
private theorem eval_eq_transfer_of_support {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {p : ∀ v, X v → Prop}
    {g : ∀ v, X v → Y v} (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (x : ∀ v, X v) :
    S x = localApply (fun v a b => if b = g v a then if p v a then 1 else 0 else 0) T x := by
  rw [localApply_functional, Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, h1 x hp]
  · rw [zero_mul]; exact by_contra fun hS => hp (h0 x hS)

theorem rat_restricts_of_masked_comap {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (p : ∀ v, X v → Prop)
    (g : ∀ v, X v → Y v) (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) : RatRestricts S T :=
  ⟨_, eval_eq_transfer_of_support h1 h0⟩

end MultiplicitySlices
open MultiplicitySlices

namespace WeightedValuationBounds
variable (φ : WeightedValuationBounds V)

theorem weighted_val_le_of_slice_bounds {T : (∀ v, X v) → ℚ} (h0 : T ≠ 0) (wt : ∀ v, X v → ℝ)
    {b : ℝ} (h : ∀ n τ, coordinateSubmodule (fun _ a => a) T n τ ≠ 0 →
      φ.val (coordinateSubmodule (fun _ a => a) T n τ) + frequencyWeight wt τ ≤ n * b) :
    φ.weightedValue T wt ≤ b := by
  refine le_of_mul_le_add_log (C := φ.G * ∑ v, (Fintype.card (X v) : ℝ)) fun n => ?_
  obtain ⟨τ, hτ, hle⟩ := φ.exists_typeClass_lower_bound (fun _ a => a) wt h0 n
  linarith [h n τ hτ, mul_assoc φ.G (∑ v, (Fintype.card (X v) : ℝ)) (Real.log (n + 1))]

theorem weighted_val_masked_comap_le {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0)
    (p : ∀ v, X v → Prop) (g : ∀ v, X v → Y v)
    (h1 : ∀ x, (∀ v, p v (x v)) → S x = T fun v => g v (x v))
    (h0 : ∀ x, S x ≠ 0 → ∀ v, p v (x v)) (wt : ∀ v, Y v → ℝ) :
    φ.weightedValue S (fun v a => wt v (g v a)) ≤ φ.weightedValue T wt := by
  classical
  refine φ.weighted_le_of_int_map (fun v a b => if b = g v a then if p v a then 1 else 0 else 0)
    (fun x => ?_) hS
    fun x z _ hA => le_of_eq (sum_congr rfl fun v _ => ?_)
  · push_cast; convert eval_eq_transfer_of_support h1 h0 x
  · have := hA v
    split_ifs at this with hb <;> first | rw [hb] | exact (this rfl).elim

theorem val_add_weight_le_tensor_pow {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {R : (∀ v, Z v) → ℚ} (hR : R ≠ 0) (p : ∀ v, Z v → Prop)
    (g : ∀ v, Z v → Fin n → X v)
    (h1 : ∀ z, (∀ v, p v (z v)) → R z = scale2 n T fun v => g v (z v))
    (h0 : ∀ z, R z ≠ 0 → ∀ v, p v (z v)) {w : ℝ}
    (hw : ∀ z, R z ≠ 0 → w ≤ ∑ v, ∑ i, wt v (g v (z v) i)) :
    φ.val R + w ≤ n * φ.weightedValue T wt := by
  have h2 := φ.weighted_val_masked_comap_le hR p g h1 h0 fun v a => ∑ i, wt v (a i)
  have h3 := φ.weighted_le_add_of_le hR (wt := 0) (weightFn2 := fun v a => ∑ i, wt v (g v a i)) (c := -w)
    fun z hz => by simpa using hw z hz
  rw [φ.weighted_tensorPow hT, ← φ.weighted_zero_eq_val hR] at *
  linarith

theorem weight_slice_val_add_sum_le {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (wt : ∀ v, X v → ℝ) {n : ℕ}
    {c : V → ℝ} (h : cut2 T wt n c ≠ 0) : φ.val (cut2 T wt n c) + ∑ v, c v ≤ n * φ.weightedValue T wt := by
  classical
  refine φ.val_add_weight_le_tensor_pow hT wt h (fun v a => ∑ i, wt v (a i) = c v) (fun _ a => a)
    (fun z hz => by simp [cut2, hz]) (fun z hz => by_contra fun hc => hz (by simp [cut2, hc]))
    fun z hz => ?_
  unfold cut2 at hz
  split_ifs at hz with hc
  · simp [hc]
  · exact (hz rfl).elim

end WeightedValuationBounds
end AuxiliaryTheory.PlanarValuation
