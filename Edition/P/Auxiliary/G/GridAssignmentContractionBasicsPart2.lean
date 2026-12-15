/- Reading edition
Defines grid assignments and grid contractions over shifted vertex labelings, proving
evaluation identities, linearity in summed kernels, nonvanishing of factors, absolute
bounds, divisibility, and agreement with tensor-power contractions.
-/

module

public import P.Auxiliary.G.GridBoundaryFamilyLowerBoundPart2
public import P.Auxiliary.S.SequentialProbabilityBound

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PowerBounds
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def gridAssignment (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2) (t : V → Fin (m + 1))
    (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, gridEmbedding q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def siegelBlockMatrices (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : GridBoundary V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (gridAssignment r z x t)

theorem gridAssignment_embedding (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2) (q : V → Fin m)
    (v : V) :
    gridAssignment r z x (gridEmbedding q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, gridEmbedding q' v = gridEmbedding q v := ⟨q, rfl⟩
  rw [gridAssignment, dif_pos h, grid_embedding_injective v h.choose_spec]

theorem gridAssignment_boundary (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2) (s : GridBoundary V m) :
    gridAssignment r z x s.1.1 s.1.2 = x s :=
  dif_neg s.2

theorem gridAssignment_update_of_ne (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2) {q : V → Fin m}
    (a : A) {t : V → Fin (m + 1)} {v : V} (h : gridEmbedding q v ≠ t) :
    gridAssignment r (Function.update z q a) x t v = gridAssignment r z x t v := by
  unfold gridAssignment
  split_ifs with h'
  · rw [Function.update_of_ne (by rintro rfl; exact h h'.choose_spec)]
  · rfl

theorem gridContraction_sum_expansion {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    siegelBlockMatrices r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, siegelBlockMatrices r θ fun t => G (c t) := by
  funext x
  simp only [siegelBlockMatrices, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact Finset.sum_comm

theorem factor_ne_zero_of_contraction_ne_zero {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} (h : siegelBlockMatrices r θ G ≠ 0)
    (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun hG => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun hG _), mul_zero]

variable {θ}

theorem abs_gridContraction_le_sum_prod (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : GridBoundary V m, Ξ s.1.2) :
    |(siegelBlockMatrices r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (gridAssignment r z x t) : ℝ)| := by
  rw [siegelBlockMatrices, Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
  simp only [Rat.cast_mul, Rat.cast_prod, abs_mul, Finset.abs_prod]
  refine mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with h | h <;> simp [h]

theorem gridContraction_int_multiple (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ}
    {N : ℕ} {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n)
    (x : ∀ s : GridBoundary V m, Ξ s.1.2) :
    ∃ n : ℤ, siegelBlockMatrices r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hk : ∀ q a, ∃ k : ℤ, θ q a = k := fun q a =>
    (hθ q a).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
  choose k hk using hk
  refine ⟨∑ z, (∏ q, k q (z q)) * ∏ t, n t (gridAssignment r z x t), ?_⟩
  simp only [siegelBlockMatrices, hk, hn, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum,
    Int.cast_mul, Int.cast_prod, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable {Wi2 Wo : V → Type} [∀ v, Fintype (Wi2 v)] [∀ v, Fintype (Wo v)] {R ν : ℕ}
  (T : (∀ v, Wi2 v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, Wi2 v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, Wi2 v) × Fin R) → ℚ)

theorem weightedContraction_eq_grid : ((gridFamily T m R).scale2 ν).weightedContraction u θ =
    siegelBlockMatrices (Ξ := fun v => Fin ν → Wi2 v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ
      fun _ => scale2 ν T := by
  funext x
  simp only [StructuralData.weightedContraction, StructuralData.scale2, gridFamily, siegelBlockMatrices, AuxiliaryTheory.scale2]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold gridAssignment
  split_ifs <;> rfl

theorem weightedContraction_eq_grid_split (x) : ((gridFamily T m R).scale2 ν).weightedContraction u θ x =
    siegelBlockMatrices (Ξ := fun v => (Fin ν → Wi2 v) × (Fin ν → Wo v))
      (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => pairedTensorPow ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  simp only [StructuralData.weightedContraction, StructuralData.scale2, gridFamily, siegelBlockMatrices, pairedTensorPow]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.prod_comm]
  refine congrArg _ (prod_congr rfl fun t _ => prod_congr rfl fun i _ =>
    congrArg T (funext fun v => ?_))
  unfold gridAssignment
  split_ifs <;> rfl

end AuxiliaryTheory.PlanarValuation.PowerBounds
