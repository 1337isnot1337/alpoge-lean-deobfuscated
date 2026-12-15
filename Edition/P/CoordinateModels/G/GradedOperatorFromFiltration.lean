/- Reading edition
Builds the graded operator from filtration projections, proves it is linear and
multiplicative on filtration-preserving maps, and shows graded submodules keep dimension
so growth rates cannot increase.
-/

module

public import P.CoordinateModels.C.ControlledApproximationOfFiltrations

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.FunctionalCalculus
open AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section SubLemmas
variable {e f g : Compatibility M} {A B : M.Sub Unit}

theorem endoMap_eq_of_le_idem_range (he : e * e = e) (h : A ≤ endoRange e) : A.mapEnd e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x :=
    fun x hx => funext ((SubmoduleModel.Sub.mem_endoMap_top_iff_fixed he).1 (h hx))
  exact le_antisymm (SubmoduleModel.Sub.endoMap_le_iff.2 fun x hx => by rw [fix x hx]; exact hx)
    fun x hx => ⟨x, hx, fix x hx⟩

theorem le_ker_iff_endoMap_eq_bot : A ≤ SubmoduleModel.Sub.comapEnd f ⊥ ↔ A.mapEnd f = ⊥ :=
  (SubmoduleModel.Sub.gc_mapEnd_comapEnd f A ⊥).symm.trans le_bot_iff

theorem dist_images_le_rank_sub (f : Compatibility M) (A B : M.Sub Unit) :
    ValuedLattice.dist2 (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ValuedLattice.dist2 A B := by
  have key : ∀ A B : M.Sub Unit, ValuedLattice.rel (A.mapEnd f) (B.mapEnd f) ≤ ValuedLattice.rel A B :=
    fun A B => by
      rw [ValuedLattice.rel_eq_val_sup_sub, ValuedLattice.rel_eq_val_sup_sub, ← SubmoduleModel.Sub.endoMap_sup]
      exact FiniteRankModel.dim_endoMap_sub_le f le_sup_right
  rw [ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.valDist_eq_rel_add_rel]
  exact add_le_add (key A B) (key B A)

theorem rel_le_dist4 (A B : M.Sub Unit) : ValuedLattice.rel A B ≤ ValuedLattice.dist2 A B := by
  rw [ValuedLattice.valDist_eq_rel_add_rel]
  linarith [ValuedLattice.rel_nonneg B A]

theorem dim_endoMap_le_rel_of_map_eq_bot (h : B.mapEnd g = ⊥) (A : M.Sub Unit) :
    FiniteRankModel.size2 (M := M) (A.mapEnd g) ≤ ValuedLattice.rel A B := by
  have h₁ := FiniteRankModel.dim_eq_endo_add_ker g A
  have h₂ := FiniteRankModel.dim_mono (inf_le_inf_left A (le_ker_iff_endoMap_eq_bot.2 h))
  show _ ≤ FiniteRankModel.size2 A - FiniteRankModel.size2 (A ⊓ B)
  linarith

theorem rank_sub_idem_le_rel_add_rel (he : e * e = e) (f : Compatibility M) :
    FiniteRankModel.growthRate (f - e) ≤ ValuedLattice.rel (endoRange f) (endoRange e) + ValuedLattice.rel (endoRange (1 - f)) (endoRange (1 - e)) := by
  have hEIdempotent : IsIdempotentElem e := he
  rw [show f - e = (1 - e) * f + -(e * (1 - f)) by noncomm_ring]
  refine (FiniteRankModel.rank_add_le _ _).trans ?_
  rw [FiniteRankModel.rank_neg, ← dim_endoRange, ← dim_endoRange, endoRange_mul, endoRange_mul]
  exact add_le_add (dim_endoMap_le_rel_of_map_eq_bot (by rw [← endoRange_mul, hEIdempotent.one_sub_mul_self, endoRange_eq_bot_iff]) _)
    (dim_endoMap_le_rel_of_map_eq_bot (by rw [← endoRange_mul, hEIdempotent.mul_one_sub_self, endoRange_eq_bot_iff]) _)

theorem growth_rate_sub_triangle (f g h : Compatibility M) : FiniteRankModel.growthRate (f - h) ≤ FiniteRankModel.growthRate (f - g) + FiniteRankModel.growthRate (g - h) := by
  have := FiniteRankModel.rank_add_le (f - g) (g - h)
  rwa [sub_add_sub_cancel] at this

theorem rank_sub_comm (f g : Compatibility M) : FiniteRankModel.growthRate (f - g) = FiniteRankModel.growthRate (g - f) := by
  rw [← neg_sub, FiniteRankModel.rank_neg]

theorem rank_smul_le (c : K) (f : Compatibility M) : FiniteRankModel.growthRate (c • f) ≤ FiniteRankModel.growthRate f :=
  FiniteRankModel.dim_mono (SubmoduleModel.Sub.endoMap_smul_le c f ⊤)
end SubLemmas

variable (G : IntegerGrading M) {φ ψ : Compatibility M} {S T : M.Sub Unit}

def gradedOperator (φ : Compatibility M) : Compatibility M := (G.exists_combined fun i => G.π i * φ).choose

theorem blockDiagonal_mul_proj (φ : Compatibility M) (i : ℤ) : gradedOperator G φ * G.π i = G.π i * φ * G.π i :=
  (G.exists_combined fun i => G.π i * φ).choose_spec i

theorem blockDiagonal_one2 : gradedOperator G 1 = 1 :=
  G.ext_mul_proj fun i => by simp [blockDiagonal_mul_proj, G.idem]

theorem blockDiagonal_zero2 : gradedOperator G 0 = 0 :=
  G.ext_mul_proj fun i => by simp [blockDiagonal_mul_proj]

theorem blockDiagonal_add2 (φ ψ : Compatibility M) : gradedOperator G (φ + ψ) = gradedOperator G φ + gradedOperator G ψ :=
  G.ext_mul_proj fun i => by simp [blockDiagonal_mul_proj, add_mul, mul_add]

theorem blockDiagonal_sub (φ ψ : Compatibility M) : gradedOperator G (φ - ψ) = gradedOperator G φ - gradedOperator G ψ :=
  G.ext_mul_proj fun i => by simp [blockDiagonal_mul_proj, sub_mul, mul_sub]

theorem blockDiagonal_smul2 (c : K) (φ : Compatibility M) : gradedOperator G (c • φ) = c • gradedOperator G φ :=
  G.ext_mul_proj fun i => by simp [blockDiagonal_mul_proj, smul_mul_assoc, mul_smul_comm]

theorem proj_mul_next_tail_eq_zero (i : ℤ) : G.π i * G.prob (Set.Ici (i + 1)) = 0 :=
  G.ext_mul_proj fun j => by
    rw [mul_assoc, G.setProj_mul_proj, zero_mul]
    split_ifs with h
    · exact G.trace_zero_on_real_span _ _ (by simp only [Set.mem_Ici] at h; omega)
    · exact mul_zero _

private theorem upper_tail_eq_proj_add_succ (i : ℤ) : G.prob (Set.Ici i) = G.π i + G.prob (Set.Ici (i + 1)) := by
  rw [← G.setProj_Ici_sub_succ, sub_add_cancel]

variable {G} in
theorem proj_mul_endo_mul_tail_of_stab (h : ∀ i, Stab φ (G.upperTail i)) (i : ℤ) :
    G.π i * φ * G.prob (Set.Ici i) = G.π i * φ * G.π i := by
  have fix : G.prob (Set.Ici (i + 1)) * (φ * G.prob (Set.Ici (i + 1))) =
      φ * G.prob (Set.Ici (i + 1)) := by
    rw [← endoRange_le_iff_mul_eq (G.setProj_idempotent _), endoRange_mul, ← G.upperTail_eq_range_setProj]
    exact h _
  rw [upper_tail_eq_proj_add_succ, mul_add, mul_assoc _ φ (G.prob _), ← fix, ← mul_assoc, ← mul_assoc,
    proj_mul_next_tail_eq_zero, zero_mul, zero_mul, add_zero]

variable {G} in
theorem graded_operator_mul (h : ∀ i, Stab φ (G.upperTail i)) (h' : ∀ i, Stab ψ (G.upperTail i)) :
    gradedOperator G (φ * ψ) = gradedOperator G φ * gradedOperator G ψ :=
  G.ext_mul_proj fun i => by
    have fix : G.prob (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
      rw [← endoRange_le_iff_mul_eq (G.setProj_idempotent _), endoRange_mul, ← G.upperTail_eq_range_setProj]
      exact (SubmoduleModel.Sub.map_end_mono ψ (G.range_proj_le_upperTail le_rfl)).trans (h' i)
    rw [mul_assoc, blockDiagonal_mul_proj, blockDiagonal_mul_proj]
    simp only [← mul_assoc]
    rw [blockDiagonal_mul_proj, ← proj_mul_endo_mul_tail_of_stab h]
    simp only [mul_assoc, fix]

def gradedPiece (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.upperTail i).mapEnd (G.π i)
def gradedSubmodule2 (S : M.Sub Unit) : M.Sub Unit := ⨆ i, gradedPiece G S i

theorem graded_submodule_mono (h : S ≤ T) : gradedSubmodule2 G S ≤ gradedSubmodule2 G T :=
  iSup_mono fun _ => SubmoduleModel.Sub.map_end_mono _ (inf_le_inf_right _ h)

theorem upperTail_inf_ker_proj (i : ℤ) : G.upperTail i ⊓ SubmoduleModel.Sub.comapEnd (G.π i) ⊥ = G.upperTail (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.upperTail_antitone (by omega)) (le_ker_iff_endoMap_eq_bot.2 ?_))
  · have hA : (G.upperTail i ⊓ SubmoduleModel.Sub.comapEnd (G.π i) ⊥).mapEnd (G.π i) = ⊥ := le_ker_iff_endoMap_eq_bot.1 inf_le_right
    refine (endoMap_eq_of_le_idem_range (G.setProj_idempotent _) (inf_le_left.trans (G.upperTail_eq_range_setProj i).le)).ge.trans ?_
    rw [upper_tail_eq_proj_add_succ, G.upperTail_eq_range_setProj (i + 1)]
    exact (SubmoduleModel.Sub.mapEnd_add_le _ _ _).trans (sup_le (hA.le.trans bot_le) (endoMap_le_endoRange _ _))
  · rw [G.upperTail_eq_range_setProj, ← endoRange_mul, proj_mul_next_tail_eq_zero, endoRange_eq_bot_iff]

theorem dim_graded_piece_eq_sub (S : M.Sub Unit) (i : ℤ) :
    FiniteRankModel.size2 (gradedPiece G S i) = FiniteRankModel.size2 (S ⊓ G.upperTail i) - FiniteRankModel.size2 (S ⊓ G.upperTail (i + 1)) := by
  have := FiniteRankModel.dim_eq_endo_add_ker (G.π i) (S ⊓ G.upperTail i)
  rw [inf_assoc, upperTail_inf_ker_proj] at this
  unfold gradedPiece
  linarith

theorem dim_iSup_gradedPiece_Ico (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    FiniteRankModel.size2 (⨆ i ∈ Set.Ico a b, gradedPiece G S i) = FiniteRankModel.size2 (S ⊓ G.upperTail a) - FiniteRankModel.size2 (S ⊓ G.upperTail b) := by
  induction b, h using Int.leInduction with
  | base => simp [FiniteRankModel.dim_bot]
  | succ b hab ih =>
    have e : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext; simp only [Set.mem_Ico, Set.mem_insert_iff]; omega
    have hd : gradedPiece G S b ⊓ (⨆ i ∈ Set.Ico a b, gradedPiece G S i) = ⊥ :=
      le_bot_iff.1 ((inf_le_inf ((endoMap_le_endoRange _ _).trans (G.range_proj_le_upperTail le_rfl))
        (iSup₂_le fun i hi => (endoMap_le_endoRange _ _).trans (G.range_proj_le_lowerTail hi.2))).trans
        (G.isCompl_step_of_no_atom b).inf_eq_bot.le)
    have := FiniteRankModel.dim_sup_add_dim_inf (gradedPiece G S b) (⨆ i ∈ Set.Ico a b, gradedPiece G S i)
    rw [hd, FiniteRankModel.dim_bot, dim_graded_piece_eq_sub, ih] at this
    rw [e, iSup_insert]
    linarith

theorem dim_graded_submodule (S : M.Sub Unit) : FiniteRankModel.size2 (gradedSubmodule2 G S) = FiniteRankModel.size2 S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-(n : ℤ)) n, gradedPiece G S i :=
    fun m n h => biSup_mono fun i hi => by simp only [Set.mem_Ico] at hi ⊢; omega
  have sup : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-(n : ℤ)) n, gradedPiece G S i = gradedSubmodule2 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup (gradedPiece G S) i)
      (iSup_le fun i => le_iSup_of_le (i.natAbs + 1)
        (le_iSup₂_of_le (f := fun i _ => gradedPiece G S i) i (by simp only [Set.mem_Ico]; omega) le_rfl))
  have top : ⨆ n : ℕ, G.upperTail (-(n : ℤ)) = ⊤ :=
    top_le_iff.1 (G.iSup_upperTail_eq_top.ge.trans
      (iSup_le fun i => le_iSup_of_le i.natAbs (G.upperTail_antitone (by omega))))
  have bot : ⨅ n : ℕ, G.upperTail n = ⊥ :=
    le_bot_iff.1 ((le_iInf fun i : ℤ => iInf_le_of_le i.toNat (G.upperTail_antitone (by omega)) :
      ⨅ n : ℕ, G.upperTail n ≤ ⨅ i : ℤ, G.upperTail i).trans G.iInf_upperTail_eq_bot.le)
  have dir : Monotone fun n : ℕ => G.upperTail (-(n : ℤ)) := fun m n h => G.upperTail_antitone (by omega)
  have hS : ⨆ n : ℕ, S ⊓ G.upperTail (-(n : ℤ)) = S := by
    rw [← CompleteValuedLattice.inf_iSup_directed dir.directed_le S, top, inf_top_eq]
  have hB : ⨅ n : ℕ, S ⊓ G.upperTail n = ⊥ := by rw [← inf_iInf, bot, inf_bot_eq]
  have t₁ := CompleteValuedLattice.tendsto_val_iSup mono
  have t₂ := CompleteValuedLattice.tendsto_val_iSup (fun m n h => inf_le_inf_left S (dir h) :
    Monotone fun n : ℕ => S ⊓ G.upperTail (-(n : ℤ)))
  have t₃ := CompleteValuedLattice.tendsto_val_iInf (fun m n h => inf_le_inf_left S (G.upperTail_antitone (by omega)) :
    Antitone fun n : ℕ => S ⊓ G.upperTail n)
  rw [sup] at t₁
  rw [hS] at t₂
  rw [hB] at t₃
  have := tendsto_nhds_unique t₁ ((t₂.sub t₃).congr fun n => (dim_iSup_gradedPiece_Ico G S (by omega)).symm)
  change FiniteRankModel.size2 _ = FiniteRankModel.size2 S - FiniteRankModel.size2 ⊥ at this
  rwa [FiniteRankModel.dim_bot, sub_zero] at this

variable {G} in
theorem graded_submodule_eq_of_cell_split (h : ∀ i, Stab (G.π i) S) : gradedSubmodule2 G S = S :=
  FiniteRankModel.eq_of_le_of_dim_le (iSup_le fun i => (SubmoduleModel.Sub.map_end_mono _ inf_le_left).trans (h i))
    (dim_graded_submodule G S).ge

variable {G} in
theorem map_graded_submodule_le (h : ∀ i, Stab φ (G.upperTail i)) (S : M.Sub Unit) :
    (gradedSubmodule2 G S).mapEnd (gradedOperator G φ) ≤ gradedSubmodule2 G (S.mapEnd φ) := by
  unfold gradedSubmodule2
  rw [FiniteRankModel.endoMap_iSup]
  refine iSup_mono fun i => ?_
  have fix := endoMap_eq_of_le_idem_range (G.setProj_idempotent (Set.Ici i))
    (inf_le_right.trans (G.upperTail_eq_range_setProj i).le : S ⊓ G.upperTail i ≤ _)
  simp only [gradedPiece]
  rw [← SubmoduleModel.Sub.mapEnd_mul, blockDiagonal_mul_proj, ← proj_mul_endo_mul_tail_of_stab h, SubmoduleModel.Sub.mapEnd_mul, fix, SubmoduleModel.Sub.mapEnd_mul]
  exact SubmoduleModel.Sub.map_end_mono _
    (le_inf (SubmoduleModel.Sub.map_end_mono _ inf_le_left) ((SubmoduleModel.Sub.map_end_mono _ inf_le_right).trans (h i)))

variable {G} in
theorem range_blockDiagonal_le_graded (h : ∀ i, Stab φ (G.upperTail i)) : endoRange (gradedOperator G φ) ≤ gradedSubmodule2 G (endoRange φ) := by
  have := map_graded_submodule_le h ⊤
  rwa [graded_submodule_eq_of_cell_split (S := ⊤) fun _ => le_top] at this

variable {G} in
theorem rank_blockDiagonal_le (h : ∀ i, Stab φ (G.upperTail i)) : FiniteRankModel.growthRate (gradedOperator G φ) ≤ FiniteRankModel.growthRate φ :=
  (FiniteRankModel.dim_mono (range_blockDiagonal_le_graded h)).trans (dim_graded_submodule G _).le

variable {G} in
theorem associatedGraded_map_unit {u : (Compatibility M)ˣ} (h : ∀ i, Stab u.1 (G.upperTail i))
    (h' : ∀ i, Stab u⁻¹.1 (G.upperTail i)) (S : M.Sub Unit) :
    (gradedSubmodule2 G S).mapEnd (gradedOperator G u.1) = gradedSubmodule2 G (S.mapEnd u.1) := by
  let v : (Compatibility M)ˣ := ⟨gradedOperator G u.1, gradedOperator G u⁻¹.1,
    by rw [← graded_operator_mul h h', u.mul_inv, blockDiagonal_one2], by rw [← graded_operator_mul h' h, u.inv_mul, blockDiagonal_one2]⟩
  refine FiniteRankModel.eq_of_le_of_dim_le (map_graded_submodule_le h S) ?_
  rw [dim_graded_submodule, dim_endoMap_unit u, ← dim_graded_submodule G S]
  exact (dim_endoMap_unit v _).ge

end AuxiliaryTheory.CoordinateModels.FunctionalCalculus
