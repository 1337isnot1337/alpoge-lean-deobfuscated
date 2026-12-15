/- Reading edition
Expresses operators in orthonormal frames as matrices, controls norms, extends operators
and adjoints to completions, and proves vanishing and multiplicativity results for matrix
representations of commuting operators.
-/

import Mathlib

noncomputable section
open Filter Topology UniformSpace Matrix
open scoped InnerProductSpace
namespace ProjectiveVarieties2.OperatorModel.filtrationModule

section frame
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ} {b : Fin r → H} (hb : Orthonormal ℂ b)

theorem inner_eq_zero_iff_mem_orthogonal (u : H) : (fun i => ⟪b i, u⟫_ℂ) = 0 ↔ u ∈ (Submodule.span ℂ (Set.range b))ᗮ := by
  refine ⟨fun h => (Submodule.mem_orthogonal _ _).2 fun v hv => ?_, fun h => funext fun i => (Submodule.mem_orthogonal _ _).1 h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hv
  rw [sum_inner]
  exact Finset.sum_eq_zero fun i _ => by rw [inner_smul_left, show ⟪b i, u⟫_ℂ = 0 from congrFun h i, mul_zero]

theorem sum_smul_mem_span2 (β : Fin r → ℂ) : ∑ i, β i • b i ∈ Submodule.span ℂ (Set.range b) := (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨β, rfl⟩

theorem inner_sum_eq_matrix_mulVec (T : H →L[ℂ] H) (β : Fin r → ℂ) : (fun i => ⟪b i, T (∑ j, β j • b j)⟫_ℂ) = (Matrix.of fun i j => ⟪b i, T (b j)⟫_ℂ) *ᵥ β := funext fun i => by
  rw [map_sum, inner_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, inner_smul_right, mul_comm]; rfl

theorem inner_apply_eq_matrix_mulVec (T : H →L[ℂ] H) (u : H) (h : ∀ i, ⟪b i, T (u - ∑ j, ⟪b j, u⟫_ℂ • b j)⟫_ℂ = 0) :
    (fun i => ⟪b i, T u⟫_ℂ) = (Matrix.of fun i j => ⟪b i, T (b j)⟫_ℂ) *ᵥ fun j => ⟪b j, u⟫_ℂ := by
  rw [← inner_sum_eq_matrix_mulVec]
  exact funext fun i => sub_eq_zero.1 (by rw [← inner_sub_right, ← map_sub, h])

include hb
theorem sub_sum_inner_mem_orthogonal (u : H) : u - ∑ j, ⟪b j, u⟫_ℂ • b j ∈ (Submodule.span ℂ (Set.range b))ᗮ :=
  (inner_eq_zero_iff_mem_orthogonal _).1 (funext fun i => by rw [inner_sub_right, hb.inner_right_fintype, sub_self]; rfl)

theorem sub_sum_inner_eq_zero_of_mem_span {u : H} (h : u ∈ Submodule.span ℂ (Set.range b)) : u - ∑ j, ⟪b j, u⟫_ℂ • b j = 0 :=
  inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 (sub_sum_inner_mem_orthogonal hb u) _ (sub_mem h (sum_smul_mem_span2 _)))

theorem sum_norm_sq_eq_norm_sum_sq (β : Fin r → ℂ) : ∑ i, ‖β i‖ ^ 2 = ‖∑ i, β i • b i‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hb.inner_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', ← Complex.ofReal_pow]; rfl

theorem size (u : H) : ∑ i, ‖⟪b i, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 ∧ (u ∈ Submodule.span ℂ (Set.range b) → ∑ i, ‖⟪b i, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2) :=
  ⟨hb.sum_inner_products_le u, fun h => by rw [sum_norm_sq_eq_norm_sum_sq hb, ← sub_eq_zero.1 (sub_sum_inner_eq_zero_of_mem_span hb h)]⟩

theorem bound (T : H →L[ℂ] H) (C : ℝ) (h : ∀ u, ‖T u‖ ≤ C * ‖u‖) (β : Fin r → ℂ) :
    ∑ i, ‖((Matrix.of fun i j => ⟪b i, T (b j)⟫_ℂ) *ᵥ β) i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖β i‖ ^ 2 := by
  rw [← inner_sum_eq_matrix_mulVec, sum_norm_sq_eq_norm_sum_sq hb β, ← mul_pow]
  exact (size hb _).1.trans (pow_le_pow_left₀ (norm_nonneg _) (h _) 2)
end frame

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
theorem completion_mul_apply5 (x y : S →L[ℂ] S) (u : Completion S) : (x * y).completion u = x.completion (y.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp
theorem completion_one_apply (u : Completion S) : (1 : S →L[ℂ] S).completion u = u := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a => simp
theorem norm_completion_apply_le (x : S →L[ℂ] S) (u : Completion S) : ‖x.completion u‖ ≤ ‖x‖ * ‖u‖ := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a => simpa using x.le_opNorm a
theorem completion_adjoint_inner {x x' : S →L[ℂ] S} (h : ∀ u v, ⟪x u, v⟫_ℂ = ⟪u, x' v⟫_ℂ) (u v : Completion S) : ⟪x.completion u, v⟫_ℂ = ⟪u, x'.completion v⟫_ℂ := by
  induction u, v using Completion.induction_on₂ with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih a c => simpa using h a c

variable {X X' : Module.End ℂ S} {k k' : Completion S}
theorem inner_range_eq_zero_of_tendsto (adj : ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, X' v⟫_ℂ) {s : ℕ → S} (h : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k))
    (h' : Tendsto (fun j => X' (s j)) atTop (𝓝 0)) (t : S) : ⟪((X t : S) : Completion S), k⟫_ℂ = 0 := by
  have a := (tendsto_const_nhds (x := ((X t : S) : Completion S))).inner (𝕜 := ℂ) h
  have c := (tendsto_const_nhds (x := t)).inner (𝕜 := ℂ) h'
  rw [inner_zero_right] at c
  exact tendsto_nhds_unique a (c.congr fun j => by rw [Completion.inner_coe, adj])

theorem null (p : ∀ t, ⟪((X t : S) : Completion S), k'⟫_ℂ = 0) {s : ℕ → S} (h : Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k))
    (h' : Tendsto (fun j => X (s j)) atTop (𝓝 0)) {y w : S →L[ℂ] S} (e : ∀ t, y t = X (w t) + w (X t)) : ⟪k', y.completion k⟫_ℂ = 0 := by
  have a := (tendsto_const_nhds (x := k')).inner (𝕜 := ℂ) ((y.completion.continuous.tendsto k).comp h)
  have c := (tendsto_const_nhds (x := k')).inner (𝕜 := ℂ) ((((Completion.continuous_coe S).comp w.continuous).tendsto 0).comp h')
  rw [Function.comp_apply, map_zero, Completion.coe_zero, inner_zero_right] at c
  refine tendsto_nhds_unique a (c.congr fun j => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.completion_apply_coe]
  rw [e, Completion.coe_add, inner_add_right, inner_eq_zero_symm.1 (p _), zero_add]

theorem inner_completion_eq_zero (p : ∀ t, ⟪((X t : S) : Completion S), k'⟫_ℂ = 0) {s : ℕ → S} (h : Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 k))
    {x : S →L[ℂ] S} (e : ∀ t, x (X t) = X (x t)) : ⟪k', x.completion k⟫_ℂ = 0 := by
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := k')).inner (𝕜 := ℂ) ((x.completion.continuous.tendsto k).comp h)) (tendsto_const_nhds.congr fun j => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.completion_apply_coe]
  rw [e, inner_eq_zero_symm.1 (p _)]

theorem inner_completion_eq_matrix_mulVec {r : ℕ} {b : Fin r → Completion S} (hb : Orthonormal ℂ b) (adj : ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, X' v⟫_ℂ)
    (st : ∀ k ∈ Submodule.span ℂ (Set.range b), ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 k) ∧ Tendsto (fun j => X (s j)) atTop (𝓝 0) ∧
      Tendsto (fun j => X' (s j)) atTop (𝓝 0))
    (hDenseApprox : ∀ a ∈ (Submodule.span ℂ (Set.range b))ᗮ, (∀ t, ⟪((X' t : S) : Completion S), a⟫_ℂ = 0) → ∃ s : ℕ → S, Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a)) :
    (∀ s : S, (fun i => ⟪b i, ((X s : S) : Completion S)⟫_ℂ) = 0) ∧
    (∀ y : S →L[ℂ] S, (∃ w : S →L[ℂ] S, y.toLinearMap = X * w.toLinearMap + w.toLinearMap * X) → (Matrix.of fun i j => ⟪b i, y.completion (b j)⟫_ℂ) = 0) ∧
    ∀ (x : S →L[ℂ] S) (s : S), Commute x.toLinearMap X → X s = 0 → (fun i => ⟪b i, ((x s : S) : Completion S)⟫_ℂ) =
      (Matrix.of fun i j => ⟪b i, x.completion (b j)⟫_ℂ) *ᵥ fun i => ⟪b i, (s : Completion S)⟫_ℂ := by
  have adj' : ∀ u v, ⟪X' u, v⟫_ℂ = ⟪u, X v⟫_ℂ := fun u v => by rw [← inner_conj_symm, ← adj v u, inner_conj_symm]
  have p : ∀ i t, ⟪((X t : S) : Completion S), b i⟫_ℂ = 0 := fun i => by
    obtain ⟨s, h1, -, h3⟩ := st _ (Submodule.subset_span ⟨i, rfl⟩)
    exact inner_range_eq_zero_of_tendsto adj h1 h3
  refine ⟨fun s => funext fun i => inner_eq_zero_symm.1 (p i s), fun y ⟨w, e⟩ => Matrix.ext fun i j => ?_, fun x s c z => ?_⟩
  · obtain ⟨s, h1, h2, -⟩ := st _ (Submodule.subset_span ⟨j, rfl⟩)
    exact null (p i) h1 h2 fun t => LinearMap.congr_fun e t
  · obtain ⟨t, ht⟩ := hDenseApprox _ (sub_sum_inner_mem_orthogonal hb (s : Completion S)) fun t => by
      obtain ⟨u, h1, h2, -⟩ := st _ (sum_smul_mem_span2 fun j => ⟪b j, (s : Completion S)⟫_ℂ)
      rw [inner_sub_right, inner_range_eq_zero_of_tendsto adj' h1 h2, Completion.inner_coe, adj', z, inner_zero_right, sub_self]
    rw [← inner_apply_eq_matrix_mulVec x.completion s fun i => inner_completion_eq_zero (p i) ht fun t => LinearMap.congr_fun c.eq t, ContinuousLinearMap.completion_apply_coe]

theorem mul {r : ℕ} {b : Fin r → Completion S} (hb : Orthonormal ℂ b) {y y' : S →L[ℂ] S} (adj : ∀ u v, ⟪y' u, v⟫_ℂ = ⟪u, y v⟫_ℂ)
    (h : ∀ i, y.completion (b i) ∈ Submodule.span ℂ (Set.range b)) (h' : ∀ i, y'.completion (b i) ∈ Submodule.span ℂ (Set.range b))
    (m : (S →L[ℂ] S) → Matrix (Fin r) (Fin r) ℂ) (hm : ∀ x, m x = Matrix.of fun i j => ⟪b i, x.completion (b j)⟫_ℂ) :
    (∀ x, m (y * x) = m y * m x ∧ m (x * y) = m x * m y) ∧ ∀ u, (fun i => ⟪b i, y.completion u⟫_ℂ) = m y *ᵥ fun i => ⟪b i, u⟫_ℂ := by
  have c := fun u => inner_apply_eq_matrix_mulVec y.completion u fun i => by
    rw [← completion_adjoint_inner adj]
    exact (Submodule.mem_orthogonal _ _).1 (sub_sum_inner_mem_orthogonal hb u) _ (h' i)
  simp only [hm]
  refine ⟨fun x => ⟨Matrix.ext fun i j => ?_, Matrix.ext fun i j => ?_⟩, c⟩
  · rw [Matrix.of_apply, completion_mul_apply5]
    exact congrFun (c _) i
  · rw [Matrix.of_apply, completion_mul_apply5]
    exact congrFun (inner_apply_eq_matrix_mulVec x.completion _ fun i => by rw [sub_sum_inner_eq_zero_of_mem_span hb (h j), map_zero, inner_zero_right]) i

theorem map_aeval_of_mul_hom {A B : Type} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B] (m : A →ₗ[ℂ] B) (h1 : m 1 = 1) {T : A} (h : ∀ x, m (x * T) = m x * m T) :
    (∀ n : ℕ, m (T ^ n) = m T ^ n) ∧ ∀ p : Polynomial ℂ, m (Polynomial.aeval T p) = Polynomial.aeval (m T) p := by
  have a : ∀ n : ℕ, m (T ^ n) = m T ^ n := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, h1]
    | succ n ih => rw [pow_succ, pow_succ, h, ih]
  refine ⟨a, fun p => ?_⟩
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | monomial n c => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, map_smul, a]

theorem inner_range_eq_zero_of_adjoint (adj : ∀ u v, ⟪X u, v⟫_ℂ = ⟪u, X' v⟫_ℂ) {s : S} (h : X' s = 0) (t : S) : ⟪((X t : S) : Completion S), (s : Completion S)⟫_ℂ = 0 := by
  rw [Completion.inner_coe, adj, h, inner_zero_right]

def toEndAlgHom : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S := { ContinuousLinearMap.toLinearMapRingHom with commutes' := fun _ => rfl }

end ProjectiveVarieties2.OperatorModel.filtrationModule
