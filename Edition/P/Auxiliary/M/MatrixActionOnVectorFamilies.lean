/- Reading edition
The kth output of matrixAction W t on x is the sum of t k i • x i over the finite column
index. Proves rules for products, scalars, blocks, submatrices and selection matrices.
-/

module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

def matrixAction {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def blockSum {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem matrixAction_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) : matrixAction W t x k = ∑ i, t k i • x i := rfl
theorem matrixAction_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    matrixAction W (s * t) = matrixAction W s ∘ₗ matrixAction W t := by
  ext1 x; funext m
  simp only [matrixAction_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
theorem matrixAction_comp_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    matrixAction W s (matrixAction W t x) = matrixAction W (s * t) x := by rw [matrixAction_mul]; rfl
@[simp] theorem matrixAction_one [Fintype ι] [DecidableEq ι] : matrixAction W (1 : Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply, Matrix.one_apply]
@[simp] theorem matrixAction_zero [Fintype ι] : matrixAction W (0 : Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply]
theorem matrixAction_add [Fintype ι] (s t : Matrix κ ι R) : matrixAction W (s + t) = matrixAction W s + matrixAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply, add_smul, Finset.sum_add_distrib]
theorem matrixAction_neg [Fintype ι] (t : Matrix κ ι R) : matrixAction W (-t) = -matrixAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply]
theorem matrixAction_sub [Fintype ι] (s t : Matrix κ ι R) : matrixAction W (s - t) = matrixAction W s - matrixAction W t := by
  rw [sub_eq_add_neg, matrixAction_add, matrixAction_neg, sub_eq_add_neg]
theorem matrixAction_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : matrixAction W (c • t) = c • matrixAction W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [matrixAction_apply, Finset.smul_sum, mul_smul]
theorem matrixAction_zero_apply [Fintype ι] (x : ι → W) : matrixAction W (0 : Matrix κ ι R) x = 0 := by rw [matrixAction_zero]; rfl
theorem matrixAction_add_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : matrixAction W (s + t) x = matrixAction W s x + matrixAction W t x := by
  rw [matrixAction_add]; rfl
theorem matrixAction_neg_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : matrixAction W (-t) x =
    -matrixAction W t x := by rw [matrixAction_neg]; rfl
theorem matrixAction_sub_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) : matrixAction W (s - t) x = matrixAction W s x - matrixAction W t x := by
  rw [matrixAction_sub]; rfl
theorem matrixAction_smul_apply [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) : matrixAction W (c • t) x = c • matrixAction W t x := by
  rw [matrixAction_smul]; rfl
theorem matrixAction_one_apply [Fintype ι] [DecidableEq ι] (x : ι → W) : matrixAction W (1 : Matrix ι ι R) x =
    x := by rw [matrixAction_one]; rfl
theorem matrixAction_mul_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    matrixAction W (s * t) x = matrixAction W s (matrixAction W t x) := (matrixAction_comp_apply s t x).symm
theorem matrixAction_fromRows [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    matrixAction W (Matrix.fromRows s t) x = Sum.elim (matrixAction W s x) (matrixAction W t x) := by
  funext k; cases k <;> simp [matrixAction_apply]
theorem matrixAction_fromCols [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R) (x : ι ⊕ ι' → W) :
    matrixAction W (Matrix.fromCols s t) x = matrixAction W s (fun i => x (.inl i)) + matrixAction W t fun k => x (.inr k) := by
  funext k; simp [matrixAction_apply, Fintype.sum_sum_type]
theorem matrixAction_fromBlocks [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R) (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : matrixAction W (Matrix.fromBlocks a b c d) x =
      Sum.elim (matrixAction W a (fun i => x (.inl i)) + matrixAction W b fun k => x (.inr k))
        (matrixAction W c (fun i => x (.inl i)) + matrixAction W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [matrixAction_apply, Fintype.sum_sum_type]
theorem matrixAction_submatrix [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι) (x : ι' → W) :
    matrixAction W (t.submatrix f e) x = matrixAction W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [matrixAction_apply, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp

open Classical in
def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem matrixAction_selection [Fintype ι] (f : κ → ι) : matrixAction W (selectionMatrix R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [matrixAction_apply, Finset.sum_eq_single (f k) (fun i _ h => by simp [selectionMatrix, h]) (by simp)]
  simp [selectionMatrix, LinearMap.funLeft_apply]
theorem matrixAction_selection_apply [Fintype ι] (f : κ → ι) (x : ι → W) : matrixAction W (selectionMatrix R f) x = x ∘ f := by
  rw [matrixAction_selection]; rfl
theorem selection_mul_selection [Fintype κ] (g : μ → κ) (f : κ → ι) : selectionMatrix R g * selectionMatrix R f =
    selectionMatrix R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [selectionMatrix, h]) (by simp)]
  simp [selectionMatrix]
theorem selection_id [DecidableEq ι] : selectionMatrix R (id : ι → ι) = 1 := by
  ext i j; simp [selectionMatrix, Matrix.one_apply, eq_comm]
theorem selection_map {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (selectionMatrix R f).map φ = selectionMatrix S f := by
  ext k i; simp [selectionMatrix, apply_ite φ]
theorem mem_sumSubmodule {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ blockSum A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end AuxiliaryTheory
