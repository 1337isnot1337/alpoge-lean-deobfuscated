/- Reading edition
Proves map and comap facts for submodule systems under matrices and invertible matrices,
and defines block products whose dimension equals the sum of the dimensions of their
components.
-/

module
public import P.Auxiliary.G.GradedSubspaceFamiliesSaturationPart2
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace Truncation
open SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mem_iInf_iff {J : Type} [Fintype J] {A : J → M.Sub ι} {x} : x ∈ (⨅ j, A j).1 ↔ ∀ j, x ∈ (A j).1 := by
  rw [← Finset.inf_univ_eq_iInf, mem_finset_inf]; simp

theorem map_iSup2 {J : Type} (t : Matrix κ ι K) (A : J → M.Sub ι) :
    SubmoduleModel.Sub.map t (⨆ j, A j : M.Sub ι) = (⨆ j, (A j).map t : M.Sub κ) := FiniteRankModel.map_iSup2 t A

theorem eq_of_le_of_dim_le2 {A B : M.Sub ι} (h : A ≤ B) (h' : size2 B ≤ size2 A) : A = B := eq_of_le_of_dim_le h h'

theorem map_add_le_sup (s t : Matrix κ ι K) (A : M.Sub ι) : A.map (s + t) ≤ A.map s ⊔ A.map t := by
  rintro _ ⟨x, hx, rfl⟩
  exact mem_sup2.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, (arithmeticAction_add_apply s t x).symm⟩

theorem map_sum_le2 {J : Type} (s : Finset J) (t : J → Matrix κ ι K) {A : M.Sub ι} {B : M.Sub κ}
    (h : ∀ j ∈ s, A.map (t j) ≤ B) : A.map (∑ j ∈ s, t j) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (map_add_le_sup _ _ A).trans (sup_le (h j (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem dim_map_of_comap_bot {t : Matrix κ ι K} (ht : comap2 t (⊥ : M.Sub κ) = ⊥) (A : M.Sub ι) :
    size2 (M := M) (A.map t) = size2 A := by
  rw [eq_comm, dim_eq_map_add_ker t A, ht, inf_bot_eq, dim_bot, add_zero]

theorem comap_bot_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) : comap2 t (⊥ : M.Sub ι) = ⊥ :=
  comap_bot_of_leftInverse (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))

theorem comap_map_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.map t).comap2 t = A := by
  rw [comap_map_eq2, comap_bot_of_det_ne_zero ht, sup_bot_eq]

theorem comap_eq_map_inv_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    A.comap2 t = A.map t⁻¹ :=
  (map_eq_comap_of_inverse (Matrix.nonsing_inv_mul t (isUnit_iff_ne_zero.2 ht))
    (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)) A).symm

theorem map_comap_of_det_ne_zero [DecidableEq ι] {t : Matrix ι ι K} (ht : t.det ≠ 0) (A : M.Sub ι) :
    (A.comap2 t).map t = A := by
  rw [map_comap_eq2, map_top_of_rightInverse (Matrix.mul_nonsing_inv t (isUnit_iff_ne_zero.2 ht)), top_inf_eq]

theorem dim_eq_map_add_comap_of_exact {μ : Type} [Fintype μ] {J : Matrix μ κ K} {t : Matrix κ ι K}
    (ht : comap2 t (⊥ : M.Sub κ) = ⊥) (hIndexJ : comap2 J (⊥ : M.Sub μ) = (⊤ : M.Sub ι).map t) (B : M.Sub κ) :
    size2 B = size2 (M := M) (B.map J) + size2 (M := M) (B.comap2 t) := by
  rw [dim_eq_map_add_ker J B, hIndexJ, inf_comm, ← map_comap_eq2, dim_map_of_comap_bot ht]

section Blocks
variable {J : Type} [Fintype J] {τ : J → Type} [∀ j, Fintype (τ j)] (f : ∀ j, τ j → ι)

def blockProduct (A : ∀ j, M.Sub (τ j)) : M.Sub ι := ⨅ j, (A j).comap2 (selectionMatrix K (f j))

theorem mem_blockProduct {A : ∀ j, M.Sub (τ j)} {x} : x ∈ (blockProduct f A).1 ↔ ∀ j, x ∘ f j ∈ (A j).1 :=
  mem_iInf_iff.trans (forall_congr' fun _ => mem_comap_reindex)

theorem blockProduct_inf_blockProduct (A B : ∀ j, M.Sub (τ j)) :
    blockProduct f A ⊓ blockProduct f B = blockProduct f fun j => A j ⊓ B j :=
  ext2 fun x => by simp only [mem_inf2, mem_blockProduct, forall_and]

theorem map_le_blockProduct {t : Matrix ι κ K} {B : M.Sub κ} {A : ∀ j, M.Sub (τ j)}
    (h : ∀ j, B.map (t.submatrix (f j) id) ≤ A j) : B.map t ≤ blockProduct f A := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_blockProduct _).2 fun j => ?_
  convert h j ⟨x, hx, rfl⟩ using 1
  funext k; simp [arithmeticAction_apply]

variable {f} (hf : Function.Bijective fun p : Σ j, τ j => f p.1 p.2)
include hf

omit [Fintype κ] in
theorem arithmeticAction_eq_sum_blocks (t : Matrix κ ι K) (x : ι → M.W) :
    act2 M.W t x = ∑ j, act2 M.W (t.submatrix id (f j)) (x ∘ f j) := by
  funext k; simp only [arithmeticAction_apply, Finset.sum_apply, Matrix.submatrix_apply, id, Function.comp_apply]
  rw [← (Equiv.ofBijective _ hf).sum_comp, Fintype.sum_sigma]
  rfl

theorem map_blockProduct_le {t : Matrix κ ι K} {A : ∀ j, M.Sub (τ j)} {B : M.Sub κ}
    (h : ∀ j, (A j).map (t.submatrix id (f j)) ≤ B) : (blockProduct f A).map t ≤ B := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_eq_sum_blocks hf]
  exact B.1.sum_mem fun j _ => h j ⟨x ∘ f j, (mem_blockProduct _).1 hx j, rfl⟩

open Classical in
private theorem dim_blockProduct_insert (A : ∀ j, M.Sub (τ j)) (s : Finset J) {j : J} (hj : j ∉ s) :
    size2 (blockProduct f fun i => if i ∈ insert j s then A i else ⊥) =
      size2 (A j) + size2 (blockProduct f fun i => if i ∈ s then A i else ⊥) := by
  have inj : ∀ {a b : J} {k : τ a} {l : τ b}, f a k = f b l → a = b ∧ HEq k l := fun e =>
    Sigma.mk.inj_iff.1 (hf.1 e)
  have hIfEq : ∀ i, i ≠ j → (if i ∈ insert j s then A i else ⊥) = (if i ∈ s then A i else ⊥) :=
    fun i hij => by simp [Finset.mem_insert, hij]
  have hMapEq : (blockProduct f fun i => if i ∈ insert j s then A i else ⊥).map (selectionMatrix K (f j)) = A j := by
    refine le_antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      rw [arithmeticAction_selection_apply]; simpa using (mem_blockProduct _).1 hx j
    let x : ι → M.W := fun i => if h : ∃ k, f j k = i then y h.choose else 0
    have xj : x ∘ f j = y := funext fun k => by
      have h : ∃ k', f j k' = f j k := ⟨k, rfl⟩
      simpa [x, h] using congrArg y (eq_of_heq (inj h.choose_spec).2)
    have x0 : ∀ i, i ≠ j → x ∘ f i = 0 := fun i hij => funext fun k => by
      simp only [x, Function.comp_apply, Pi.zero_apply, dite_eq_right_iff]
      exact fun ⟨_, e⟩ => absurd (inj e).1.symm hij
    refine mem_map_reindex.2 ⟨x, (mem_blockProduct _).2 fun i => ?_, xj⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa [xj] using hy
    · simp [x0 i hij]
  have hInfEq : (blockProduct f fun i => if i ∈ insert j s then A i else ⊥) ⊓ comap2 (selectionMatrix K (f j)) ⊥ =
      blockProduct f fun i => if i ∈ s then A i else ⊥ := by
    refine ext2 fun x => ?_
    simp only [mem_inf2, mem_blockProduct, mem_comap_reindex, mem_bot2]
    refine ⟨fun ⟨h, h0⟩ i => ?_, fun h => ⟨fun i => ?_, by simpa [hj] using h j⟩⟩ <;>
      rcases eq_or_ne i j with rfl | hij
    · simp [hj, h0]
    · exact hIfEq i hij ▸ h i
    · simp [show x ∘ f i = 0 by simpa [hj] using h i]
    · exact (hIfEq i hij).symm ▸ h i
  rw [dim_eq_map_add_ker (selectionMatrix K (f j)), hMapEq, hInfEq]

theorem dim_blockProduct_eq_sum (A : ∀ j, M.Sub (τ j)) : size2 (blockProduct f A) = ∑ j, size2 (A j) := by
  classical
  have key : ∀ s : Finset J, size2 (blockProduct f fun i => if i ∈ s then A i else ⊥) = ∑ j ∈ s, size2 (A j) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : (blockProduct f fun i => if i ∈ (∅ : Finset J) then A i else ⊥) = ⊥ :=
        bot_unique fun x hx => mem_bot2.2 <| funext fun i => by
          obtain ⟨⟨a, k⟩, rfl⟩ := hf.2 i
          simpa using congrFun ((mem_blockProduct _).1 hx a) k
      rw [h0, dim_bot, Finset.sum_empty]
    | insert j s hj ih => rw [dim_blockProduct_insert hf A s hj, ih, Finset.sum_insert hj]
  simpa using key Finset.univ
end Blocks

section Hom
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
  (hφ : ∀ A : M.Sub Unit, size2 (M := N) (φ.app Unit A) = size2 A)
include hφ

theorem dim_app_eq (A : M.Sub ι) : size2 (M := N) (φ.app ι A) = size2 A := by
  classical
  obtain ⟨Z, hZDef⟩ : ∃ Z : Finset ι → M.Sub ι,
      ∀ s, Z s = (Finset.univ \ s).inf fun k => comap2 (selectionMatrix K fun _ : Unit => k) ⊥ := ⟨_, fun _ => rfl⟩
  have key : ∀ s, size2 (M := N) (φ.app ι (A ⊓ Z s)) = size2 (A ⊓ Z s) := by
    intro s; induction s using Finset.induction_on with
    | empty =>
      have h0 : Z ∅ = ⊥ := by
        rw [hZDef, Finset.sdiff_empty]
        exact bot_unique fun x hx => mem_bot2.2 <| funext fun k =>
          congrFun (mem_bot2.1 (mem_comap_reindex.1 (mem_finset_inf.1 hx k (Finset.mem_univ k)))) ()
      rw [h0, inf_bot_eq, φ.app_bot, dim_bot, dim_bot]
    | insert i s hi ih =>
      have hs : Finset.univ \ s = insert i (Finset.univ \ insert i s) := by
        ext k; by_cases hk : k = i <;> simp [hk, hi]
      have hY : A ⊓ Z (insert i s) ⊓ comap2 (selectionMatrix K fun _ : Unit => i) ⊥ = A ⊓ Z s := by
        rw [hZDef s, hs, Finset.inf_insert, ← hZDef, inf_comm (comap2 _ _) (Z _), inf_assoc]
      calc size2 (M := N) (φ.app ι (A ⊓ Z (insert i s)))
          = size2 (M := N) (φ.app Unit ((A ⊓ Z (insert i s)).map (selectionMatrix K fun _ : Unit => i))) +
              size2 (M := N) (φ.app ι (A ⊓ Z (insert i s) ⊓ comap2 (selectionMatrix K fun _ : Unit => i) ⊥)) := by
            rw [φ.mapComm, φ.app_inf (A ⊓ Z (insert i s)), φ.comapComm, φ.app_bot]; exact dim_eq_map_add_ker _ _
        _ = size2 (A ⊓ Z (insert i s)) := by rw [hφ, hY, ih, ← hY, ← dim_eq_map_add_ker]
  simpa [hZDef] using key Finset.univ

theorem app_iSup {J : Type} (A : J → M.Sub ι) :
    φ.app ι (⨆ j, A j : M.Sub ι) = (⨆ j, φ.app ι (A j) : N.Sub ι) :=
  FiniteRankModel.PreservesDim.app_iSup (fun _ _ B => dim_app_eq φ hφ B) A
end Hom

end Truncation
end LocalModels
end AuxiliaryTheory
