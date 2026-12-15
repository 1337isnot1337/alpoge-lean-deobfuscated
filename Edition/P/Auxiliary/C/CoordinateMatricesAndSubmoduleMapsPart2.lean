/- Reading edition
Defines 0/1 coordinate matrices from index maps and proves their algebraic identities,
together with map–comap adjunction lemmas, power and block-sum behaviour, and stacking
bounds for subobjects of a submodule system.
-/

module

public import P.Auxiliary.S.SubmoduleSystemMembershipBasics

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

open Classical in
def coordinateMatrix (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : Matrix κ ι R :=
  fun k i => if i = f k then 1 else 0
theorem coordinateMatrix_map {R S : Type} [CommRing R] [CommRing S] {ι κ : Type} (φ : R →+* S) (f : κ → ι) :
    (coordinateMatrix R f).map φ = coordinateMatrix S f := selection_map φ f
theorem coordinateMatrix_mul {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] (f : κ → ι)
    (t : Matrix ι μ R) :
    coordinateMatrix R f * t = t.submatrix f id := by
  classical
  ext k m
  simp [coordinateMatrix, Matrix.mul_apply]
theorem coordinateMatrix_mul_transpose {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [DecidableEq κ]
    {f : κ → ι}
    (hf : Function.Injective f) : coordinateMatrix R f * (coordinateMatrix R f).transpose = 1 := by
  ext k k'
  simp [coordinateMatrix_mul, coordinateMatrix, Matrix.one_apply, hf.eq_iff]
theorem sum_block_projection_eq_one (R : Type) [CommRing R] (ι J : Type) [Fintype ι] [Fintype J]
    [DecidableEq (ι × J)] :
    ∑ j : J, (coordinateMatrix R fun i : ι => (i, j)).transpose * coordinateMatrix R (fun i : ι => (i, j)) = 1 := by
  classical
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [Matrix.sum_apply, Matrix.mul_apply, coordinateMatrix, Matrix.one_apply, ite_and]
theorem sum_coordinate_projection_eq_one (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι] :
    ∑ j : ι, (coordinateMatrix R fun _ : Unit => j).transpose * coordinateMatrix R (fun _ : Unit => j) = 1 := by
  ext a c
  simp [Matrix.sum_apply, Matrix.mul_apply, coordinateMatrix, Matrix.one_apply]

section GroupAction2
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W]
  {ι κ μ : Type} [Fintype ι] [Fintype κ]
omit [Fintype κ] in
theorem coordinateMatrix_action (f : κ → ι) (x : ι → W) : act2 W (coordinateMatrix R f) x = fun k => x (f k) :=
  arithmeticAction_selection_apply f x
end GroupAction2

namespace SubmoduleModel.Sub
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem mem_finset_inf {J : Type} {s : Finset J} {A : J → M.Sub ι} {x} :
    x ∈ (s.inf A).1 ↔ ∀ j ∈ s, x ∈ (A j).1 := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.inf_empty]; exact iff_of_true (mem_top2 _) (by simp)
  | cons a s ha ih => rw [Finset.inf_cons, mem_inf2, ih]; simp

theorem map_comap_le2 (t : Matrix κ ι R) (B : M.Sub κ) : (B.comap2 t).map t ≤ B :=
  (gc_map_comap2 t).l_u_le B
theorem le_comap_map2 (t : Matrix κ ι R) (A : M.Sub ι) : A ≤ (A.map t).comap2 t :=
  (gc_map_comap2 t).le_u_l A
theorem map_inf_le2 (t : Matrix κ ι R) (A B : M.Sub ι) : (A ⊓ B).map t ≤ A.map t ⊓ B.map t :=
  le_inf (map_mono2 t inf_le_left) (map_mono2 t inf_le_right)
theorem map_smul_matrix_le (c : R) (t : Matrix κ ι R) (A : M.Sub ι) : A.map (c • t) ≤ A.map t := by
  rw [le_iff_mem]; rintro _ ⟨x, hx, rfl⟩
  exact mem_map2.2 ⟨c • x, A.1.smul_mem c hx, by rw [arithmeticAction_smul_apply, map_smul]⟩
theorem comap_bot_of_leftInverse [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) :
    comap2 t (⊥ : M.Sub κ) = ⊥ := by
  refine le_antisymm (le_iff_mem.2 fun x hx => ?_) bot_le
  rw [mem_comap2, mem_bot2] at hx
  rw [mem_bot2, ← arithmeticAction_one_apply (R := R) (W := M.W) x, ← h, arithmeticAction_mul_apply, hx, map_zero]
theorem map_top_of_rightInverse [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ := by
  refine le_antisymm le_top (le_iff_mem.2 fun y _ => ?_)
  exact mem_map2.2 ⟨act2 M.W s y, mem_top2 _, by rw [arithmeticAction_comp_apply, h, arithmeticAction_one_apply]⟩
theorem map_eq_inf_comap_of_leftInverse [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R}
    (h : s * t = 1)
    (A : M.Sub ι) : A.map t = comap2 (1 - t * s) ⊥ ⊓ A.comap2 s := by
  apply ext2; intro y
  rw [mem_inf2, mem_comap2, mem_comap2, mem_bot2, mem_map2, arithmeticAction_sub_apply, arithmeticAction_one_apply, arithmeticAction_mul_apply, sub_eq_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have e : act2 M.W s (act2 M.W t x) = x := by rw [arithmeticAction_comp_apply, h, arithmeticAction_one_apply]
    exact ⟨by rw [e], by rw [e]; exact hx⟩
  · rintro ⟨e, hs⟩
    exact ⟨_, hs, e.symm⟩

theorem mem_comap_coordinateMatrix {f : κ → ι} {B : M.Sub κ} {x} :
    x ∈ (B.comap2 (coordinateMatrix R f)).1 ↔ (fun k => x (f k)) ∈ B.1 :=
  mem_comap_reindex

theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (pow ι U).map t ≤ pow κ U := by
  rw [le_iff_mem]; intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map2.1 hy
  rw [mem_step_iff_fixed] at hx ⊢; intro k
  have e : (fun _ : Unit => act2 M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext u; simp [arithmeticAction_apply, Finset.sum_apply]
  rw [e]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hx i)
theorem map_pow_of_mul_eq_one [DecidableEq κ] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : t * s = 1)
    (U : M.Sub Unit) :
    (pow ι U).map t = pow κ U := by
  refine le_antisymm (map_pow_le t U) ?_
  calc pow κ U = ((pow κ U).map s).map t := by rw [map_map2, h, map_one2]
    _ ≤ (pow ι U).map t := map_mono2 t (map_pow_le   s U)
theorem pow_unit (U : M.Sub Unit) : pow Unit U = U :=
  ext2 fun x => by rw [mem_step_iff_fixed]; exact ⟨fun h => h (), fun h _ => h⟩
theorem map_blockSum_fromBlocks {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι R)
    (t' : Matrix κ' ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.blockSum A').map (Matrix.fromBlocks t 0 0 t') = (A.map t).blockSum (A'.map t') := by
  apply ext2; intro y
  simp only [mem_map2, mem_prod2, arithmeticAction_fromBlocks, arithmeticAction_zero_apply, add_zero, zero_add]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨⟨_, hl, rfl⟩, ⟨_, hr, rfl⟩⟩
  · rintro ⟨⟨a, ha, hFactorEq⟩, ⟨b, hb, hIdentity⟩⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, by ext (i | i); exacts [congrFun hFactorEq i, congrFun hIdentity i]⟩
theorem map_blockSum_fromCols {ι' : Type} [Fintype ι'] (t : Matrix κ ι R) (t' : Matrix κ ι' R)
    (A : M.Sub ι) (A' : M.Sub ι') :
    (A.blockSum A').map (Matrix.fromCols t t') = A.map t ⊔ A'.map t' := by
  apply ext2; intro w
  simp only [mem_map2, mem_prod2, mem_sup2, arithmeticAction_fromCols]
  constructor
  · rintro ⟨x, ⟨hl, hr⟩, rfl⟩
    exact ⟨_, ⟨_, hl, rfl⟩, _, ⟨_, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
theorem stack_eq_inf_comap {J : Type} [Fintype J] (A : J → M.Sub ι) :
    stack A = Finset.univ.inf fun j => (A j).comap2 (coordinateMatrix R fun i => (i, j)) :=
  pi_eq_finset_inf_comap A
theorem inf_comap_le_of_sum_eq_one [DecidableEq κ] {J : Type} [Fintype J] (P : J → Matrix ι κ R)
    (I : J → Matrix κ ι R)
    (h : ∑ j, I j * P j = 1) {A : J → M.Sub ι} {B : M.Sub κ} (hA : ∀ j, (A j).map (I j) ≤ B) :
    (Finset.univ.inf fun j => (A j).comap2 (P j)) ≤ B := by
  rw [le_iff_mem]; intro x hx
  rw [mem_finset_inf] at hx
  have key : act2 M.W (∑ j, I j * P j) x = ∑ j, act2 M.W (I j * P j) x :=
    map_sum (AddMonoidHom.mk' (fun t : Matrix κ κ R => act2 M.W t x) (arithmeticAction_add_apply · · x)) _ _
  rw [← arithmeticAction_one_apply (R := R) (W := M.W) x, ← h, key]
  exact B.1.sum_mem fun j _ => le_iff_mem.1 (hA j) _
    (mem_map2.2 ⟨_, mem_comap2.1 (hx j (Finset.mem_univ j)), (arithmeticAction_mul_apply _ _ _).symm⟩)
theorem map_coordinate_le_stack {J : Type} [Fintype J] (A : J → M.Sub ι) (j : J) :
    (A j).map (coordinateMatrix R fun i => (i, j)).transpose ≤ stack A := by
  rw [le_iff_mem]; intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map2.1 hy
  rw [mem_pi2]; intro j'
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext i; classical simp [arithmeticAction_apply, coordinateMatrix]
  · convert (A j').1.zero_mem using 1; funext i; simp [arithmeticAction_apply, coordinateMatrix, hj]
theorem map_coordinate_le_inf_comap (U : ι → M.Sub Unit) (j : ι) : (U j).map (coordinateMatrix R fun _ => j).transpose ≤
    Finset.univ.inf fun j' => (U j').comap2 (coordinateMatrix R fun _ => j') := by
  rw [le_iff_mem]; intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map2.1 hy
  rw [mem_finset_inf]; intro j' _
  rw [mem_comap_coordinateMatrix]
  by_cases hj : j' = j
  · subst hj; convert hx using 1; funext u; simp [arithmeticAction_apply, coordinateMatrix]
  · convert (U j').1.zero_mem using 1; funext u; simp [arithmeticAction_apply, coordinateMatrix, hj]
end SubmoduleModel.Sub

end AuxiliaryTheory
