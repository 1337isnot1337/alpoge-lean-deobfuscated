/- Reading edition
Uses a weighted ordering of grid shifts and a product inequality for functions bounded in
[0,1] to bound the absolute value of a grid contraction exponentially in the grid size.
-/

module

public import P.Auxiliary.G.GridAssignmentContractionBasicsPart2
import P.Auxiliary.U.UpdateProductSumCounting

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PowerBounds
set_option linter.unusedSectionVars false
variable {V A : Type} {Z W : V → Type} [Fintype V] [DecidableEq V] [Fintype A]
  [∀ v, Fintype (Z v)] [∀ v, Fintype (W v)] {m : ℕ}

private def weightedOrder2 (ord : V → ℕ) (q : V → Fin m) : ℕ := ∑ w, q w * ord w

private theorem gridEmbedding_weighted_sum (ord : V → ℕ) (q : V → Fin m) (v : V) :
    ∑ w, gridEmbedding q v w * ord w + ord v = weightedOrder2 ord q + ∑ w, ord w := by
  have e (w : V) : (gridEmbedding q v w : ℕ) * ord w + (if w = v then ord w else 0) =
      q w * ord w + ord w := by
    by_cases h : w = v <;> simp [gridEmbedding, h] <;> ring
  simpa [weightedOrder2, sum_add_distrib] using sum_congr rfl fun w (_ : w ∈ univ) => e w

private theorem grid_weight_lt_of_collision {ord : V → ℕ} {q q' : V → Fin m} {u v : V}
    (h : gridEmbedding q' u = gridEmbedding q v) (huv : ord u < ord v) : weightedOrder2 ord q' < weightedOrder2 ord q := by
  have h1 := gridEmbedding_weighted_sum ord q' u
  have h2 := gridEmbedding_weighted_sum ord q v
  rw [h] at h1
  omega

private theorem prod_grid_le_prod_embedded {f : (V → Fin (m + 1)) → V → ℝ} (h0 : ∀ t v, 0 ≤ f t v)
    (h1 : ∀ t v, f t v ≤ 1) :
    ∏ t, ∏ v, f t v ≤ ∏ q : V → Fin m, ∏ v, f (gridEmbedding q v) v := by
  refine prod_comm.trans_le ((prod_le_prod₀ (fun v _ => prod_nonneg fun t _ => h0 t v)
    fun v _ => ?_).trans_eq prod_comm)
  rw [← prod_image (f := fun t => f t v) (grid_embedding_injective v).injOn]
  exact prod_le_prod_of_subset_of_le_one₀ (subset_univ _) (fun t _ => h0 t v) fun t _ _ => h1 t v

theorem gridContraction_le_of_sequential {G : (∀ v, Z v × W v) → ℚ} {ord : V → ℕ} {h c : ℝ}
    (hG : HasSequentialBound G ord h) (hc : 0 ≤ c)
    (r : (V → Fin m) → A → ∀ v, Z v × W v) {θ : (V → Fin m) → A → ℚ}
    (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1)
    (hr : ∀ q (f : ∀ v, Z v → ℝ), ∑ a, ∏ v, f v (r q a v).1 = c * ∏ v, ∑ b, f v b)
    (x) :
    |(siegelBlockMatrices r θ (fun _ => G) x : ℝ)| ≤
      Real.exp h ^ (m + 1) ^ Fintype.card V * c ^ m ^ Fintype.card V := by
  obtain ⟨p, hp0, hpd, hps, hPCond⟩ := hG
  have hp1 (v : V) (y) : p v y ≤ 1 := (hps v y).trans' (by
    simpa using single_le_sum (fun a _ => hp0 v (Function.update y v (a, (y v).2)))
      (mem_univ (y v).1))
  have hb := sum_prod_le_pow_of_ordered_dependence (weightedOrder2 ord) (fun q z => ∏ v, p v (gridAssignment r z x (gridEmbedding q v))) hc
    (fun _ _ => prod_nonneg fun _ _ => hp0 _ _)
    (fun q q' z a hACond hle => prod_congr rfl fun v _ => hpd v _ _
      (by rw [gridAssignment_update_of_ne r z x a fun e => hACond (grid_embedding_injective v e)])
      fun u hu => gridAssignment_update_of_ne r z x a fun e => absurd (grid_weight_lt_of_collision e hu) (not_lt.2 hle))
    fun q z => by
      let F (v : V) (b : Z v) := p v (Function.update (gridAssignment r z x (gridEmbedding q v)) v
        (b, (gridAssignment r z x (gridEmbedding q v) v).2))
      have e (a : A) (v : V) :
          p v (gridAssignment r (Function.update z q a) x (gridEmbedding q v)) = F v (r q a v).1 := by
        refine hpd v _ _ (by simp [F, gridAssignment_embedding]) fun u hu => ?_
        have huv := ne_of_apply_ne ord hu.ne
        rw [Function.update_of_ne huv]
        exact gridAssignment_update_of_ne r z x a fun e => by
          simpa [gridEmbedding, huv, Fin.ext_iff] using congrFun e u
      rw [sum_congr rfl fun a _ => prod_congr rfl fun v _ => e a v, hr q F]
      exact mul_le_of_le_one_right hc (prod_le_one₀ (fun v _ => sum_nonneg fun b _ => hp0 _ _)
        fun v _ => hps v _)
  rw [Fintype.card_fun, Fintype.card_fin] at hb
  calc _ ≤ _ := abs_gridContraction_le_sum_prod r hθ _ x
    _ ≤ ∑ z, Real.exp h ^ (m + 1) ^ Fintype.card V *
        ∏ q, ∏ v, p v (gridAssignment r z x (gridEmbedding q v)) :=
      sum_le_sum fun z _ => (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t _ => hPCond _).trans (by
        rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fun, Fintype.card_fin]
        exact mul_le_mul_of_nonneg_left (prod_grid_le_prod_embedded (f := fun t v => p v (gridAssignment r z x t))
          (fun _ _ => hp0 _ _) fun _ _ => hp1 _ _) (by positivity))
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hb (by positivity)

theorem sum_prod_replicated_coordinates {R ν : ℕ} (f : ∀ v, (Fin ν → Z v) → ℝ) :
    ∑ a : Fin ν → (∀ v, Z v) × Fin R, ∏ v, f v (fun i => (a i).1 v) =
      (R : ℝ) ^ ν * ∏ v, ∑ b, f v b := by
  calc _ = ∑ p : (Fin ν → ∀ v, Z v) × (Fin ν → Fin R), ∏ v, f v fun i => p.1 i v :=
        Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl
    _ = (R : ℝ) ^ ν * ∑ b : Fin ν → ∀ v, Z v, ∏ v, f v fun i => b i v := by
        simp [Fintype.sum_prod_type, mul_sum, Fintype.card_fun]
    _ = _ := by
        rw [Fintype.prod_sum]
        exact congrArg _ (Fintype.sum_equiv (Equiv.piComm _) _ _ fun _ => rfl)

end AuxiliaryTheory.PlanarValuation.PowerBounds
