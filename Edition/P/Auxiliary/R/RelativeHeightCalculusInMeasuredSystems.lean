/- Reading edition
Proves the basic calculus of relative heights in a measured system, including
monotonicity, triangle and lattice inequalities, transfer along matrix maps and
endomorphisms, and additivity over stacks, powers and block sums.
-/

module

public import P.Auxiliary.M.MeasuredSubmoduleSystemsPart2
public import P.Auxiliary.G.GeneratedSubspaceNormalForm
public import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MeasuredSystem2
universe u
open SubmoduleModel SubmoduleModel.Sub

variable {R : Type} [CommRing R] (M : MeasuredSystem.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_self (A : M.toSubmoduleModel.Sub ι) : M.rel A A = 0 := M.rel_eq_zero_of_le le_rfl

theorem rel_sup_left (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  rwa [Sub.map_one2, Sub.comap_one] at h

theorem rel_eq_of_inf_eq {A B B' : M.toSubmoduleModel.Sub ι} (h : A ⊓ B = A ⊓ B') : M.rel A B = M.rel A B' := by
  rw [← M.rel_refl A B, h, M.rel_refl]

theorem rel_mono_left {A A' : M.toSubmoduleModel.Sub ι} (h : A ≤ A') (B : M.toSubmoduleModel.Sub ι) :
    M.rel A B ≤ M.rel A' B := by
  rw [← rel_sup_left M A B, ← rel_sup_left M A' B, M.rel_add le_sup_right (sup_le_sup_right h B)]
  exact le_add_self

theorem rel_anti_right (A : M.toSubmoduleModel.Sub ι) {B B' : M.toSubmoduleModel.Sub ι} (h : B ≤ B') :
    M.rel A B' ≤ M.rel A B := by
  rw [← M.rel_refl A B, ← M.rel_refl A B', M.rel_add (inf_le_inf_left A h) inf_le_left]
  exact le_self_add

theorem rel_mono_antitone {A A' B B' : M.toSubmoduleModel.Sub ι} (hA : A ≤ A') (hB : B' ≤ B) :
    M.rel A B ≤ M.rel A' B' :=
  (rel_mono_left M hA B).trans (rel_anti_right M A' hB)

theorem rel_triangle (A B C : M.toSubmoduleModel.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := by
  calc M.rel A C ≤ M.rel A (A ⊓ B ⊓ C) := rel_anti_right M A inf_le_right
    _ = M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ B ⊓ C) := M.rel_add inf_le_left inf_le_left
    _ = M.rel A B + M.rel (A ⊓ B) C := by rw [M.rel_refl, M.rel_refl]
    _ ≤ M.rel A B + M.rel B C := add_le_add le_rfl (rel_mono_left M inf_le_right C)

theorem rel_inf_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := by
  rw [rel_eq_of_inf_eq M (by rw [← inf_inf_distrib_right, inf_right_comm] : A ⊓ C ⊓ (B ⊓ C) = A ⊓ C ⊓ B)]
  exact rel_mono_left M inf_le_left B

theorem rel_sup_le (A B C : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := by
  calc _ ≤ M.rel (A ⊔ (B ⊔ C)) (B ⊔ C) := rel_mono_left M (sup_le_sup_left le_sup_right A) _
    _ = M.rel A (B ⊔ C) := rel_sup_left M _ _
    _ ≤ M.rel A B := rel_anti_right M A le_sup_left

theorem rel_sup_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) :
    M.rel (A ⊔ B) (A' ⊔ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle M _ (A' ⊔ B) _).trans (add_le_add (rel_sup_le M A A' B) ?_)
  rw [sup_comm A' B, sup_comm A' B']
  exact rel_sup_le M B B' A'

theorem rel_inf_le_add (A A' B B' : M.toSubmoduleModel.Sub ι) :
    M.rel (A ⊓ B) (A' ⊓ B') ≤ M.rel A A' + M.rel B B' := by
  refine (rel_triangle M _ (A' ⊓ B) _).trans (add_le_add (rel_inf_le M A A' B) ?_)
  rw [inf_comm A' B, inf_comm A' B']
  exact rel_inf_le M B B' A'

theorem rel_map_eq_rel_comap (t : Matrix κ ι R) (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.map t) B = M.rel A (B.comap2 t) :=
  (rel_sup_left M _ _).symm.trans (M.rel_map t A B)

theorem rel_map_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.map t) (B.map t) ≤ M.rel A B := by
  rw [rel_map_eq_rel_comap]
  exact rel_anti_right M A (Sub.le_comap_map2 t B)

theorem rel_comap_le (t : Matrix κ ι R) (A B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.comap2 t) (B.comap2 t) ≤ M.rel A B := by
  rw [← rel_map_eq_rel_comap]
  exact rel_mono_left M (Sub.map_comap_le2 t A) B

theorem rel_comap_selectionMatrix_equiv (e : κ ≃ ι) (A B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.comap2 (selectionMatrix R e)) (B.comap2 (selectionMatrix R e)) = M.rel A B := by
  have key : ∀ C : M.toSubmoduleModel.Sub κ, (C.comap2 (selectionMatrix R e)).comap2 (selectionMatrix R e.symm) = C := fun C => by
    ext x
    rw [Sub.mem_comap_reindex, Sub.mem_comap_reindex, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  refine le_antisymm (rel_comap_le M _ A B) ?_
  have h := rel_comap_le M (selectionMatrix R e.symm) (A.comap2 (selectionMatrix R e)) (B.comap2 (selectionMatrix R e))
  rwa [key, key] at h

theorem map_stack_projection {J : Type} [Fintype J] {N : SubmoduleModel.{u} R} (C : J → N.Sub ι) (j : J) :
    (Sub.stack C).map (selectionMatrix R fun i => (i, j)) = C j := by
  classical
  ext y
  rw [Sub.mem_map_reindex]
  refine ⟨fun ⟨x, hx, e⟩ => e ▸ Sub.mem_pi2.1 hx j, fun hy => ⟨fun p => if p.2 = j then y p.1 else 0,
    Sub.mem_pi2.2 fun j' => ?_, by ext; simp⟩⟩
  by_cases h : j' = j
  · subst h
    simpa using hy
  · simp only [h, ↓reduceIte]
    exact (C j').1.zero_mem

theorem mem_stack_inf_on_finset {J : Type} [Fintype J] [DecidableEq J] {N : SubmoduleModel.{u} R}
    {A B : J → N.Sub ι} {s : Finset J} {x} :
    x ∈ (Sub.stack fun j => if j ∈ s then A j ⊓ B j else A j).1 ↔
      x ∈ (Sub.stack A).1 ∧ ∀ j ∈ s, (fun i => x (i, j)) ∈ (B j).1 := by
  simp only [Sub.mem_pi2, ← forall_and]
  refine forall_congr' fun j => ?_
  split_ifs with hs <;> simp [hs]

theorem rel_stack_inf_on_finset {J : Type} [Fintype J] [DecidableEq J] (A B : J → M.toSubmoduleModel.Sub ι)
    (s : Finset J) :
    M.rel (Sub.stack A) (Sub.stack fun j => if j ∈ s then A j ⊓ B j else A j) =
      ∑ j ∈ s, M.rel (A j) (B j) := by
  induction s using Finset.induction_on with
  | empty => simp [rel_self]
  | @insert a s ha ih =>
    set P : M.toSubmoduleModel.Sub (ι × J) := Sub.stack fun j => if j ∈ s then A j ⊓ B j else A j with hP
    have hStackEq : (Sub.stack fun j => if j ∈ insert a s then A j ⊓ B j else A j) =
        P ⊓ (B a).comap2 (selectionMatrix R fun i => (i, a)) := by
      ext x
      rw [hP]
      simp only [Sub.mem_inf2, mem_stack_inf_on_finset, Sub.mem_comap_reindex, Finset.forall_mem_insert,
        Function.comp_def]
      tauto
    have hPLeStack : P ≤ Sub.stack A := Sub.pi_mono2 fun j => by split_ifs <;> simp
    have hMapEq : P.map (selectionMatrix R fun i => (i, a)) = A a := by
      rw [hP, map_stack_projection]
      simp [ha]
    rw [Finset.sum_insert ha, hStackEq, M.rel_add inf_le_left hPLeStack, ih, M.rel_refl, ← rel_map_eq_rel_comap, hMapEq,
      add_comm]

theorem rel_stack {J : Type} [Fintype J] (A B : J → M.toSubmoduleModel.Sub ι) :
    M.rel (Sub.stack A) (Sub.stack B) = ∑ j, M.rel (A j) (B j) := by
  classical
  simpa [Sub.pi_inf, M.rel_refl] using rel_stack_inf_on_finset M A B Finset.univ

theorem rel_replicate (A B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.rowProductSubmodule ι) (B.rowProductSubmodule ι) = Fintype.card ι * M.rel A B := by
  refine (rel_comap_selectionMatrix_equiv M (Equiv.prodComm κ ι) _ _).trans ((rel_stack M _ _).trans ?_)
  simp

theorem rel_pow (ι : Type) [Fintype ι] (U V : M.toSubmoduleModel.Sub Unit) :
    M.rel (U.pow ι) (V.pow ι) = Fintype.card ι * M.rel U V := by
  have hp : ∀ X : M.toSubmoduleModel.Sub Unit,
      X.pow ι = (Sub.stack fun _ : ι => X).comap2 (selectionMatrix R (Equiv.punitProd ι)) := fun X => by
    ext x
    simp [Sub.mem_pi2, Sub.mem_step_iff_fixed]
  rw [hp, hp, rel_comap_selectionMatrix_equiv, rel_stack]
  simp

private theorem block_sum_map_inl {N : SubmoduleModel.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.blockSum B).map (selectionMatrix R (Sum.inl : ι → ι ⊕ κ)) = A := by
  ext y
  rw [Sub.mem_map_reindex]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.mem_prod2.1 hx).1,
    fun hy => ⟨Sum.elim y 0, Sub.mem_prod2.2 ⟨hy, B.1.zero_mem⟩, rfl⟩⟩

private theorem block_sum_map_inr {N : SubmoduleModel.{u} R} (A : N.Sub ι) (B : N.Sub κ) :
    (A.blockSum B).map (selectionMatrix R (Sum.inr : κ → ι ⊕ κ)) = B := by
  ext y
  rw [Sub.mem_map_reindex]
  exact ⟨fun ⟨x, hx, e⟩ => e ▸ (Sub.mem_prod2.1 hx).2,
    fun hy => ⟨Sum.elim 0 y, Sub.mem_prod2.2 ⟨A.1.zero_mem, hy⟩, rfl⟩⟩

private theorem comap_inl_bot_eq_block_sum {N : SubmoduleModel.{u} R} :
    (⊥ : N.Sub ι).comap2 (selectionMatrix R (Sum.inl : ι → ι ⊕ κ)) = (⊥ : N.Sub ι).blockSum (⊤ : N.Sub κ) := by
  rw [Sub.prod_eq_inf_comap, Sub.comap_top2, inf_top_eq]

private theorem comap_inr_bot_eq_block_sum {N : SubmoduleModel.{u} R} :
    (⊥ : N.Sub κ).comap2 (selectionMatrix R (Sum.inr : κ → ι ⊕ κ)) = (⊤ : N.Sub ι).blockSum (⊥ : N.Sub κ) := by
  rw [Sub.prod_eq_inf_comap, Sub.comap_top2, top_inf_eq]

theorem rel_blockSum_bot (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.blockSum B) ⊥ = M.rel A ⊥ + M.rel B ⊥ := by
  have h1 : M.rel (A.blockSum B) ((⊥ : M.toSubmoduleModel.Sub ι).blockSum B) = M.rel A ⊥ := by
    rw [rel_eq_of_inf_eq M (B' := (⊥ : M.toSubmoduleModel.Sub ι).comap2 (selectionMatrix R Sum.inl))
      (by rw [comap_inl_bot_eq_block_sum, Sub.prod_inf_prod, Sub.prod_inf_prod]; simp), ← rel_map_eq_rel_comap, block_sum_map_inl]
  have h2 : M.rel ((⊥ : M.toSubmoduleModel.Sub ι).blockSum B) ⊥ = M.rel B ⊥ := by
    rw [rel_eq_of_inf_eq M (B' := (⊥ : M.toSubmoduleModel.Sub κ).comap2 (selectionMatrix R Sum.inr))
      (by rw [comap_inr_bot_eq_block_sum, Sub.prod_inf_prod]; simp), ← rel_map_eq_rel_comap, block_sum_map_inr]
  rw [M.rel_add bot_le (Sub.prod_mono2 bot_le le_rfl), h1, h2]

theorem rel_map_eq_rel_comap_of_graph {g : (ι → M.W) →ₗ[R] (κ → M.W)} {Γ : M.toSubmoduleModel.Sub (ι ⊕ κ)}
    (hΓ : ∀ x, x ∈ Γ.1 ↔ (fun k => x (.inr k)) = g fun i => x (.inl i))
    {A B' : M.toSubmoduleModel.Sub ι} {A' B : M.toSubmoduleModel.Sub κ} (hA : A'.1 = A.1.map g)
    (hB : B'.1 = B.1.comap g) : M.rel A' B = M.rel A B' := by
  obtain ⟨G, hG⟩ : ∃ G : M.toSubmoduleModel.Sub (ι ⊕ κ),
      G = Γ ⊓ A.comap2 (selectionMatrix R (Sum.inl : ι → ι ⊕ κ)) := ⟨_, rfl⟩
  have h1 : A' = G.map (selectionMatrix R (Sum.inr : κ → ι ⊕ κ)) := by
    ext y
    rw [hA, Submodule.mem_map, Sub.mem_map_reindex, hG]
    exact ⟨fun ⟨x, hx, e⟩ =>
        ⟨Sum.elim x (g x), Sub.mem_inf2.2 ⟨(hΓ _).2 rfl, Sub.mem_comap_reindex.2 hx⟩, e⟩,
      fun ⟨z, hz, e⟩ => ⟨_, Sub.mem_comap_reindex.1 (Sub.mem_inf2.1 hz).2,
        ((hΓ z).1 (Sub.mem_inf2.1 hz).1).symm.trans e⟩⟩
  have h2 : A = G.map (selectionMatrix R (Sum.inl : ι → ι ⊕ κ)) := by
    ext y
    rw [Sub.mem_map_reindex, hG]
    exact ⟨fun hy => ⟨Sum.elim y (g y), Sub.mem_inf2.2 ⟨(hΓ _).2 rfl, Sub.mem_comap_reindex.2 hy⟩, rfl⟩,
      fun ⟨z, hz, e⟩ => e ▸ Sub.mem_comap_reindex.1 (Sub.mem_inf2.1 hz).2⟩
  have h3 : G ⊓ B'.comap2 (selectionMatrix R (Sum.inl : ι → ι ⊕ κ)) =
      G ⊓ B.comap2 (selectionMatrix R (Sum.inr : κ → ι ⊕ κ)) := by
    ext z
    rw [hG]
    simp only [Sub.mem_inf2, Sub.mem_comap_reindex, hB, Submodule.mem_comap]
    exact and_congr_right fun h => by rw [show z ∘ Sum.inr = g (z ∘ Sum.inl) from (hΓ z).1 h.1]
  calc M.rel A' B = M.rel (G.map (selectionMatrix R (Sum.inr : κ → ι ⊕ κ))) B := by rw [h1]
    _ = M.rel G (B.comap2 (selectionMatrix R (Sum.inr : κ → ι ⊕ κ))) := rel_map_eq_rel_comap M   _ _ _
    _ = M.rel G (B'.comap2 (selectionMatrix R (Sum.inl : ι → ι ⊕ κ))) := rel_eq_of_inf_eq M h3.symm
    _ = M.rel (G.map (selectionMatrix R (Sum.inl : ι → ι ⊕ κ))) B' := (rel_map_eq_rel_comap M     _ _ _).symm
    _ = M.rel A B' := by rw [← h2]

theorem rel_endMatrixMap_eq_rel_endMatrixComap (t : Matrix κ ι M.toSubmoduleModel.endomorphismAlgebra) (A : M.toSubmoduleModel.Sub ι) (B : M.toSubmoduleModel.Sub κ) :
    M.rel (A.mapEndMatrix t) B = M.rel A (B.comapEndMatrix t) := by
  obtain ⟨Γ, hGammaSpec12, hΓ⟩ := exists_endMatrixAction_graph (M := M.toSubmoduleModel) t
  exact rel_map_eq_rel_comap_of_graph M (Γ := ⟨Γ, hGammaSpec12⟩) hΓ rfl rfl

private theorem diagonal_endomorphism_eq_compLeft [DecidableEq ι] (f : M.toSubmoduleModel.endomorphismAlgebra) :
    endMatrixAction (Matrix.diagonal fun _ : ι => f) = LinearMap.compLeft f.1 ι := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [endMatrixAction_apply, Matrix.diagonal_apply, apply_ite, ite_apply]

theorem rel_endMap_eq_rel_endComap (f : M.toSubmoduleModel.endomorphismAlgebra) (A B : M.toSubmoduleModel.Sub ι) :
    M.rel (A.mapEnd f) B = M.rel A (B.comapEnd f) := by
  classical
  obtain ⟨Γ, hGammaSpec12, hΓ⟩ := exists_endMatrixAction_graph (M := M.toSubmoduleModel) (Matrix.diagonal fun _ : ι => f)
  refine rel_map_eq_rel_comap_of_graph M (Γ := ⟨Γ, hGammaSpec12⟩) (g := LinearMap.compLeft f.1 ι) (fun x => ?_) rfl rfl
  rw [← diagonal_endomorphism_eq_compLeft M f]
  exact hΓ x

end AuxiliaryTheory.MeasuredSystem2
