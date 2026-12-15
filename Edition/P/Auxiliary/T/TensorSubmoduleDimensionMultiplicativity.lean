/- Reading edition
Characterizes membership in tensor submodules, relates swapped tensors by pullback, and
proves dimension multiplicativity propagates through kernels and images of Kronecker
matrix maps by rank-nullity decompositions.
-/

module

public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
public import P.Auxiliary.D.DimensionUnderSelectionComap

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SubFamily2
open SubmoduleModel SubmoduleModel.Sub FiniteRankModel
universe u

variable {R : Type} [CommRing R] {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

section Elements
variable {M : SubmoduleModel.{u} R}

theorem mem_tensor_iff {S : M.Sub ι} {T : M.Sub κ} {x : ι × κ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  classical
  have h : act2 M.W (fun (p : κ × ι) (q : ι × κ) => if p = q.swap then (1 : R) else 0) x =
      fun p => x p.swap :=
    arithmeticAction_of_selection_entries Prod.swap _ (fun _ => by simp) (fun p q h => by
      rw [ite_eq_right_iff]; rintro rfl; simp at h) x
  exact and_congr mem_pi2 (mem_comap2.trans (h ▸ mem_pi2))

theorem tensor_eq_comap_prod_comm (S : M.Sub ι) (T : M.Sub κ) :
    T.vectorTimesRow S = (S.vectorTimesRow T).comap2 (selectionMatrix R (Equiv.prodComm ι κ)) :=
  ext2 fun x => by rw [mem_comap_reindex, mem_tensor_iff, mem_tensor_iff]; exact and_comm

theorem bot_tensor (T : M.Sub κ) : (⊥ : M.Sub ι).vectorTimesRow T = ⊥ :=
  ext2 fun x => by
    simp only [mem_tensor_iff, mem_bot2]
    refine ⟨fun h => funext fun p => congrFun (h.1 p.2) p.1, ?_⟩
    rintro rfl
    exact ⟨fun _ => rfl, fun _ => T.1.zero_mem⟩

open Classical in
def kroneckerOne (κ : Type) (t : Matrix ι' ι R) : Matrix (ι' × κ) (ι × κ) R :=
  fun p q => if p.2 = q.2 then t p.1 q.1 else 0

omit [Fintype ι'] in
theorem action_kronecker_one_apply (t : Matrix ι' ι R) (x : ι × κ → M.W) (p : ι' × κ) :
    act2 M.W (kroneckerOne κ t) x p = act2 M.W t (fun i => x (i, p.2)) p.1 := by
  classical
  rw [arithmeticAction_apply, arithmeticAction_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kroneckerOne, ite_smul, zero_smul]
  exact (Finset.sum_eq_single p.2 (fun b _ hb => ite_eq_right_iff.2 fun h => (hb h.symm).elim)
    (by simp)).trans (ite_eq_left_iff.2 fun h => (h rfl).elim)

theorem map_kronecker_one_comp (s : Matrix μ ι' R) (t : Matrix ι' ι R) (X : M.Sub (ι × κ)) :
    (X.map (kroneckerOne κ t)).map (kroneckerOne κ s) = X.map (kroneckerOne κ (s * t)) := by
  have h (y : ι × κ → M.W) :
      act2 M.W (kroneckerOne κ s * kroneckerOne κ t) y = act2 M.W (kroneckerOne κ (s * t)) y := by
    funext p; simp only [arithmeticAction_mul_apply, action_kronecker_one_apply]
  rw [map_map2]
  exact ext2 fun y => by simp only [mem_map2, h]

theorem map_kronecker_one_tensor_le (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    (S.vectorTimesRow T).map (kroneckerOne κ t) ≤ (S.map t).vectorTimesRow T := by
  rw [le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map2.1 hy
  rw [mem_tensor_iff] at hx ⊢
  refine ⟨fun k => mem_map2.2 ⟨_, hx.1 k, funext fun j => (action_kronecker_one_apply t x (j, k)).symm⟩,
    fun j => ?_⟩
  have e : (fun k => act2 M.W (kroneckerOne κ t) x (j, k)) = ∑ i, t j i • fun k => x (i, k) := by
    funext k; rw [action_kronecker_one_apply, arithmeticAction_apply]; simp [Finset.sum_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx.2 i)

theorem tensor_inf_comap_kronecker_one_bot (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    S.vectorTimesRow T ⊓ comap2 (kroneckerOne κ t) ⊥ = (S ⊓ comap2 t ⊥).vectorTimesRow T :=
  ext2 fun x => by
    have h : act2 M.W (kroneckerOne κ t) x = 0 ↔ ∀ k, act2 M.W t (fun i => x (i, k)) = 0 := by
      simp only [funext_iff, Prod.forall, action_kronecker_one_apply, Pi.zero_apply]
      exact forall_comm
    simp only [mem_inf2, mem_tensor_iff, mem_comap2, mem_bot2, h, forall_and]
    tauto

theorem map_from_rows_inf_ker_fst [DecidableEq μ] [DecidableEq ι'] (k : Matrix μ ι R)
    (p : Matrix ι' ι R) (n : M.Sub ι) :
    n.map (Matrix.fromRows k p) ⊓ comap2 (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R)) ⊥ =
      ((n ⊓ comap2 k ⊥).map p).map (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) := by
  rw [← map_inf_comap, comap_comap2, Matrix.fromCols_mul_fromRows, map_map2, Matrix.fromRows_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.zero_mul, add_zero]
  refine ext2 fun y => ?_
  simp only [mem_map2]
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [arithmeticAction_fromRows, arithmeticAction_fromRows, mem_bot2.1 (mem_comap2.1 (mem_inf2.1 hx).2), arithmeticAction_zero_apply]

theorem inf_ker_inf_ker_eq_inf_ker_from_rows (k : Matrix μ ι R) (p : Matrix ι' ι R) (n : M.Sub ι) :
    n ⊓ comap2 k ⊥ ⊓ comap2 p ⊥ = n ⊓ comap2 (Matrix.fromRows k p) ⊥ :=
  ext2 fun x => by
    simp [arithmeticAction_fromRows, funext_iff, Sum.forall, and_assoc]

theorem ker_from_rows_zero_one [DecidableEq ι'] :
    comap2 (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) ⊥ = ⊥ :=
  ext2 fun x => by
    simp [arithmeticAction_fromRows, funext_iff, Sum.forall]

end Elements

section DimensionTheory2
variable {M : FiniteRankModel.{u} R}

theorem dim_tensor_comm (S : M.Sub ι) (T : M.Sub κ) :
    size2 (M := M) (T.vectorTimesRow S) = size2 (M := M) (S.vectorTimesRow T) := by
  rw [tensor_eq_comap_prod_comm]; exact dim_comap_selection_matrix _ _

def TensorDimMultiplicative (T : M.Sub κ) (S : M.Sub ι) : Prop := size2 (M := M) (S.vectorTimesRow T) = size2 S * size2 T

theorem dim_tensor_eq_map_add_kernel (t : Matrix ι' ι R) (S : M.Sub ι) (T : M.Sub κ) :
    size2 (M := M) (S.vectorTimesRow T) =
      size2 (M := M) ((S.vectorTimesRow T).map (kroneckerOne κ t)) + size2 (M := M) ((S ⊓ comap2 t ⊥).vectorTimesRow T) := by
  rw [← tensor_inf_comap_kronecker_one_bot]; exact dim_eq_map_add_ker _ _

variable {T : M.Sub κ}

theorem dim_map_tensor_of_multiplicative (t : Matrix ι' ι R) {S : M.Sub ι} (hS : TensorDimMultiplicative T S)
    (hK : TensorDimMultiplicative T (S ⊓ comap2 t ⊥)) :
    size2 (M := M) ((S.vectorTimesRow T).map (kroneckerOne κ t)) = size2 (M := M) (S.map t) * size2 T := by
  have h := congrArg (· * size2 T) (dim_eq_map_add_ker (M := M) t S)
  simp only [SubFamily2.TensorDimMultiplicative] at hS hK h
  linarith [dim_tensor_eq_map_add_kernel t S T]

theorem dim_tensor_kernel_of_composite (π : Matrix μ ι' R) (q : Matrix ι' ι R) {n : M.Sub ι} (hn : TensorDimMultiplicative T n)
    (hK : TensorDimMultiplicative T (n ⊓ comap2 (π * q) ⊥)) (hq : TensorDimMultiplicative T (n.map q)) :
    size2 (M := M) ((n.map q ⊓ comap2 π ⊥).vectorTimesRow T) ≤ size2 (M := M) (n.map q ⊓ comap2 π ⊥) * size2 T := by
  have h1 := dim_map_tensor_of_multiplicative (π * q) hn hK
  rw [← map_kronecker_one_comp] at h1
  have h2 := dim_strictMono.monotone (map_mono2 (kroneckerOne κ π) (map_kronecker_one_tensor_le q n T))
  have h3 := congrArg (· * size2 T) (dim_eq_map_add_ker (M := M) π (n.map q))
  simp only [SubFamily2.TensorDimMultiplicative, map_map2] at hq h3
  linarith [dim_tensor_eq_map_add_kernel π (n.map q) T]

theorem multiplicative_map_inf_kernel {n : M.Sub ι}
    (hMaps : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), TensorDimMultiplicative T (n.map t))
    (kernels : ∀ {ρ : Type} [Fintype ρ] (t : Matrix ρ ι R), TensorDimMultiplicative T (n ⊓ comap2 t ⊥))
    (k : Matrix μ ι R) (p : Matrix ι' ι R) : TensorDimMultiplicative T ((n ⊓ comap2 k ⊥).map p) := by
  classical
  set X := (n ⊓ comap2 k ⊥).map p
  have hn : TensorDimMultiplicative T n := by simpa [Sub.map_one2] using hMaps (1 : Matrix ι ι R)
  have hK := kernels (Matrix.fromRows k p)
  rw [← inf_ker_inf_ker_eq_inf_ker_from_rows] at hK
  have ge := dim_strictMono.monotone (map_kronecker_one_tensor_le p (n ⊓ comap2 k ⊥) T)
  rw [dim_map_tensor_of_multiplicative p (kernels k) hK] at ge
  have le := dim_tensor_kernel_of_composite (Matrix.fromCols (1 : Matrix μ μ R) (0 : Matrix μ ι' R))
    (Matrix.fromRows k p) hn (by simpa [Matrix.fromCols_mul_fromRows] using kernels k)
    (hMaps _)
  rw [map_from_rows_inf_ker_fst, dim_map_of_comap_bot ker_from_rows_zero_one] at le
  have e := dim_tensor_eq_map_add_kernel (M := M) (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T
  rw [ker_from_rows_zero_one, inf_bot_eq, bot_tensor, dim_bot, add_zero] at e
  have m := dim_strictMono.monotone
    (map_kronecker_one_tensor_le (Matrix.fromRows (0 : Matrix μ ι' R) (1 : Matrix ι' ι' R)) X T)
  exact le_antisymm (by linarith) ge

end DimensionTheory2

end AuxiliaryTheory.PlanarValuation.SubFamily2
