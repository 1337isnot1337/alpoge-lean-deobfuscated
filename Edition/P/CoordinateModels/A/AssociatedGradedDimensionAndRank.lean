/- Reading edition
Proves mapEnd contracts rel and dist2 and bounds rank(f - e) for idempotent e. Defines
gradedOperator and gradedSubmodule2, proves relativeDimension invariance by telescoping,
and proves multiplicativity and rank bounds for upperTail-stable endomorphisms.
-/

module

public import P.CoordinateModels.S.ShiftedFiltrationApproximation

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.MeasurableFunctionalCalculus
open AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section ImportedGeneralCase
variable {e f g : EndomorphismAlgebra M} {A B : M.Sub Unit}

theorem endoMap_eq_of_le_idem_range (he : e * e = e) (h : A ≤ endoRange e) : A.mapEnd e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((SubmoduleModel.Sub.mem_endoMap_top_iff_fixed he).1 (h hx))
  exact le_antisymm (SubmoduleModel.Sub.endoMap_le_iff.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩

theorem le_ker_iff_endoMap_eq_bot : A ≤ SubmoduleModel.Sub.comapEnd f ⊥ ↔ A.mapEnd f = ⊥ := by
  rw [← le_bot_iff]
  exact ((SubmoduleModel.Sub.gc_mapEnd_comapEnd f) A ⊥).symm

theorem rel_endoMap_le (f : EndomorphismAlgebra M) (A B : M.Sub Unit) :
    ValuedLattice.rel (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ValuedLattice.rel A B := by
  rw [ValuedLattice.rel_eq_val_sup_sub, ValuedLattice.rel_eq_val_sup_sub, ← SubmoduleModel.Sub.endoMap_sup]
  exact FiniteRankModel.dim_endoMap_sub_le f le_sup_right

theorem dist_endoMap_le (f : EndomorphismAlgebra M) (A B : M.Sub Unit) :
    ValuedLattice.dist2 (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ValuedLattice.dist2 A B := by
  rw [ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.valDist_eq_rel_add_rel]
  exact add_le_add (rel_endoMap_le f A B) (rel_endoMap_le f B A)

theorem rel_le_dist4 (A B : M.Sub Unit) : ValuedLattice.rel A B ≤ ValuedLattice.dist2 A B := by
  rw [ValuedLattice.valDist_eq_rel_add_rel]
  exact le_add_of_nonneg_right (ValuedLattice.rel_nonneg B A)

theorem dim_endoMap_le_rel_of_map_eq_bot (h : B.mapEnd g = ⊥) (A : M.Sub Unit) : FiniteRankModel.relativeDimension (M := M) (A.mapEnd g) ≤ ValuedLattice.rel A B := by
  have ker := FiniteRankModel.dim_mono (inf_le_inf_left A (le_ker_iff_endoMap_eq_bot.2 h))
  rw [ValuedLattice.rel, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim]
  linarith [FiniteRankModel.dim_eq_endo_add_ker g A]

theorem rank_sub_idem_le_rel_add_rel (he : e * e = e) (f : EndomorphismAlgebra M) :
    FiniteRankModel.endoRank (f - e) ≤ ValuedLattice.rel (endoRange f) (endoRange e) + ValuedLattice.rel (endoRange (1 - f)) (endoRange (1 - e)) := by
  have hIdemE : IsIdempotentElem e := he
  have split : f - e = (1 - e) * f + -(e * (1 - f)) := by noncomm_ring
  rw [split]
  refine (FiniteRankModel.rank_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← dim_endoRange, endoRange_mul]
    exact dim_endoMap_le_rel_of_map_eq_bot (by rw [← endoRange_mul, hIdemE.one_sub_mul_self, endoRange_eq_bot_iff]) _
  · rw [FiniteRankModel.rank_neg, ← dim_endoRange, endoRange_mul]
    exact dim_endoMap_le_rel_of_map_eq_bot (by rw [← endoRange_mul, hIdemE.mul_one_sub_self, endoRange_eq_bot_iff]) _

theorem rank_sub_triangle (f g h : EndomorphismAlgebra M) : FiniteRankModel.endoRank (f - h) ≤ FiniteRankModel.endoRank (f - g) + FiniteRankModel.endoRank (g - h) := by
  simpa only [sub_add_sub_cancel] using FiniteRankModel.rank_add_le (f - g) (g - h)

theorem rank_sub_comm (f g : EndomorphismAlgebra M) : FiniteRankModel.endoRank (f - g) = FiniteRankModel.endoRank (g - f) := by rw [← neg_sub, FiniteRankModel.rank_neg]

theorem rank_smul_le (c : K) (f : EndomorphismAlgebra M) : FiniteRankModel.endoRank (c • f) ≤ FiniteRankModel.endoRank f :=
  FiniteRankModel.dim_mono (SubmoduleModel.Sub.endoMap_smul_le c f ⊤)
end ImportedGeneralCase

variable (G : IntegerGrading M) {φ ψ : EndomorphismAlgebra M} {S T : M.Sub Unit}

def gradedOperator (φ : EndomorphismAlgebra M) : EndomorphismAlgebra M := (G.exists_compatible_realization fun i => G.π i * φ).choose

theorem blockDiagonal_mul_proj (φ : EndomorphismAlgebra M) (i : ℤ) : gradedOperator G φ * G.π i = G.π i * φ * G.π i :=
  (G.exists_compatible_realization fun i => G.π i * φ).choose_spec i

theorem blockDiagonal_one2 : gradedOperator G 1 = 1 := G.ext_mul_proj fun i => by rw [blockDiagonal_mul_proj, mul_one, G.idem, one_mul]

theorem blockDiagonal_zero2 : gradedOperator G 0 = 0 := G.ext_mul_proj fun i => by simp [blockDiagonal_mul_proj]

theorem blockDiagonal_add2 (φ ψ : EndomorphismAlgebra M) : gradedOperator G (φ + ψ) = gradedOperator G φ + gradedOperator G ψ := G.ext_mul_proj fun i => by
  simp only [blockDiagonal_mul_proj, add_mul, mul_add]

theorem blockDiagonal_sub (φ ψ : EndomorphismAlgebra M) : gradedOperator G (φ - ψ) = gradedOperator G φ - gradedOperator G ψ := G.ext_mul_proj fun i => by
  simp only [blockDiagonal_mul_proj, sub_mul, mul_sub]

theorem blockDiagonal_smul2 (c : K) (φ : EndomorphismAlgebra M) : gradedOperator G (c • φ) = c • gradedOperator G φ := G.ext_mul_proj fun i => by
  simp only [blockDiagonal_mul_proj, smul_mul_assoc, mul_smul_comm]

theorem proj_mul_next_tail_eq_zero (i : ℤ) : G.π i * G.setProj (Set.Ici (i + 1)) = 0 := G.ext_mul_proj fun j => by
  rw [mul_assoc, G.setProj_mul_proj, zero_mul]
  split_ifs with h
  exacts [G.orthogonal_proj i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]

variable {G} in
theorem tail_mul_endo_mul_tail_of_stab {i : ℤ} (h : Stab φ (G.upperTail i)) :
    G.setProj (Set.Ici i) * (φ * G.setProj (Set.Ici i)) = φ * G.setProj (Set.Ici i) := by
  rw [← endoRange_le_iff_mul_eq (G.setProj_idempotent _), endoRange_mul, ← G.upperTail_eq_range_setProj]
  exact h

variable {G} in
theorem proj_mul_endo_mul_tail_of_stab (h : ∀ i, Stab φ (G.upperTail i)) (i : ℤ) : G.π i * φ * G.setProj (Set.Ici i) = G.π i * φ * G.π i := by
  have zero : G.π i * φ * G.setProj (Set.Ici (i + 1)) = 0 := by
    rw [mul_assoc, ← tail_mul_endo_mul_tail_of_stab (h (i + 1)), ← mul_assoc, proj_mul_next_tail_eq_zero, zero_mul]
  rw [← sub_zero (G.π i * φ * G.setProj (Set.Ici i)), ← zero, ← mul_sub, G.setProj_Ici_sub_succ]

variable {G} in
theorem graded_operator_mul (h : ∀ i, Stab φ (G.upperTail i)) (h' : ∀ i, Stab ψ (G.upperTail i)) :
    gradedOperator G (φ * ψ) = gradedOperator G φ * gradedOperator G ψ := G.ext_mul_proj fun i => by
  have up : G.setProj (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
    rw [← endoRange_le_iff_mul_eq (G.setProj_idempotent _), endoRange_mul, ← G.upperTail_eq_range_setProj]
    exact (SubmoduleModel.Sub.map_end_mono ψ (G.range_proj_le_upperTail le_rfl)).trans (h' i)
  calc gradedOperator G (φ * ψ) * G.π i = G.π i * φ * (ψ * G.π i) := by simp only [blockDiagonal_mul_proj, mul_assoc]
    _ = G.π i * φ * G.π i * (ψ * G.π i) := by rw [← proj_mul_endo_mul_tail_of_stab       h, mul_assoc _ (G.setProj _), up]
    _ = gradedOperator G φ * gradedOperator G ψ * G.π i := by rw [mul_assoc (gradedOperator G φ), blockDiagonal_mul_proj, ← blockDiagonal_mul_proj]; simp only [mul_assoc]

def gradedPiece (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.upperTail i).mapEnd (G.π i)
def gradedSubmodule2 (S : M.Sub Unit) : M.Sub Unit := ⨆ i, gradedPiece G S i

theorem graded_submodule_mono (h : S ≤ T) : gradedSubmodule2 G S ≤ gradedSubmodule2 G T :=
  iSup_mono fun _ => SubmoduleModel.Sub.map_end_mono _ (inf_le_inf_right _ h)

theorem gradedPiece_le_endoRange (S : M.Sub Unit) (i : ℤ) : gradedPiece G S i ≤ endoRange (G.π i) := endoMap_le_endoRange _ _

theorem upperTail_inf_ker_proj (i : ℤ) : G.upperTail i ⊓ SubmoduleModel.Sub.comapEnd (G.π i) ⊥ = G.upperTail (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.upperTail_antitone (by omega)) (le_ker_iff_endoMap_eq_bot.2 ?_))
  · set A := G.upperTail i ⊓ SubmoduleModel.Sub.comapEnd (G.π i) ⊥
    have fix : A.mapEnd (G.setProj (Set.Ici i)) = A := endoMap_eq_of_le_idem_range (G.setProj_idempotent _) (inf_le_left.trans (G.upperTail_eq_range_setProj i).le)
    rw [← fix, eq_add_of_sub_eq (G.setProj_Ici_sub_succ i), G.upperTail_eq_range_setProj (i + 1)]
    refine (SubmoduleModel.Sub.mapEnd_add_le _ _ A).trans (sup_le ?_ (endoMap_le_endoRange _ _))
    exact (le_ker_iff_endoMap_eq_bot.1 inf_le_right).trans_le bot_le
  · rw [G.upperTail_eq_range_setProj, ← endoRange_mul, proj_mul_next_tail_eq_zero, endoRange_eq_bot_iff]

theorem dim_graded_piece_eq_sub (S : M.Sub Unit) (i : ℤ) :
    FiniteRankModel.relativeDimension (gradedPiece G S i) = FiniteRankModel.relativeDimension (S ⊓ G.upperTail i) - FiniteRankModel.relativeDimension (S ⊓ G.upperTail (i + 1)) := by
  rw [FiniteRankModel.dim_eq_endo_add_ker (G.π i) (S ⊓ G.upperTail i), inf_assoc, upperTail_inf_ker_proj, add_sub_cancel_right, gradedPiece]

theorem dim_iSup_gradedPiece_Ico (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    FiniteRankModel.relativeDimension (⨆ i ∈ Set.Ico a b, gradedPiece G S i) = FiniteRankModel.relativeDimension (S ⊓ G.upperTail a) - FiniteRankModel.relativeDimension (S ⊓ G.upperTail b) := by
  induction b, h using Int.leInduction with
  | base => simp [FiniteRankModel.dim_bot]
  | succ b hb ih =>
    have ins : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have hGradedInfBot : gradedPiece G S b ⊓ ⨆ i ∈ Set.Ico a b, gradedPiece G S i = ⊥ :=
      ((G.isCompl_upperTail_lowerTail b).disjoint.mono ((gradedPiece_le_endoRange G S b).trans (G.range_proj_le_upperTail le_rfl))
        (iSup₂_le fun i hi => (gradedPiece_le_endoRange G S i).trans (G.range_proj_le_lowerTail hi.2))).eq_bot
    have add := FiniteRankModel.dim_sup_add_dim_inf (gradedPiece G S b) (⨆ i ∈ Set.Ico a b, gradedPiece G S i)
    rw [hGradedInfBot, FiniteRankModel.dim_bot, add_zero, ih, dim_graded_piece_eq_sub] at add
    rw [ins, iSup_insert, add]
    ring

theorem dim_graded_submodule (S : M.Sub Unit) : FiniteRankModel.relativeDimension (gradedSubmodule2 G S) = FiniteRankModel.relativeDimension S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-n : ℤ) n, gradedPiece G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-n : ℤ) n, gradedPiece G S i = gradedSubmodule2 G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs + 1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := CompleteValuedLattice.tendsto_val_iSup mono
  rw [all] at lim
  have anti : Antitone fun i => S ⊓ G.upperTail i := fun _ _ h => inf_le_inf_left S (G.upperTail_antitone h)
  have low : Tendsto (fun n : ℕ => val (S ⊓ G.upperTail (-n))) atTop (𝓝 (val S)) := by
    have mono' : Monotone fun n : ℕ => G.upperTail (-n) := fun _ _ h => G.upperTail_antitone (by omega)
    have top : ⨆ n : ℕ, G.upperTail (-n) = ⊤ := top_le_iff.1 (G.iSup_upperTail_eq_top.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.upperTail_antitone (by omega))))
    have := CompleteValuedLattice.tendsto_val_iSup (a := fun n : ℕ => S ⊓ G.upperTail (-n)) fun _ _ h => anti (by omega)
    rwa [← CompleteValuedLattice.inf_iSup_directed mono'.directed_le, top, inf_top_eq] at this
  have high : Tendsto (fun n : ℕ => val (S ⊓ G.upperTail n)) atTop (𝓝 0) := by
    have := CompleteValuedLattice.tendsto_val_iInf anti
    rw [← inf_iInf, G.iInf_upperTail_eq_bot, inf_bot_eq, CompleteValuedLattice.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, FiniteRankModel.val_eq_dim, ← dim_iSup_gradedPiece_Ico G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high

variable {G} in
theorem graded_submodule_eq_of_cell_split (h : ∀ i, Stab (G.π i) S) : gradedSubmodule2 G S = S :=
  FiniteRankModel.eq_of_le_of_dim_le (iSup_le fun i => (SubmoduleModel.Sub.map_end_mono _ inf_le_left).trans (h i)) (dim_graded_submodule G S).ge

theorem associatedGraded_top : gradedSubmodule2 G ⊤ = ⊤ := graded_submodule_eq_of_cell_split fun _ => le_top

variable {G} in
theorem map_graded_submodule_le (h : ∀ i, Stab φ (G.upperTail i)) (S : M.Sub Unit) :
    (gradedSubmodule2 G S).mapEnd (gradedOperator G φ) ≤ gradedSubmodule2 G (S.mapEnd φ) := by
  rw [gradedSubmodule2, FiniteRankModel.endoMap_iSup]
  refine iSup_mono fun i => ?_
  have fix : (S ⊓ G.upperTail i).mapEnd (G.setProj (Set.Ici i)) = S ⊓ G.upperTail i :=
    endoMap_eq_of_le_idem_range (G.setProj_idempotent _) (inf_le_right.trans (G.upperTail_eq_range_setProj i).le)
  rw [gradedPiece, ← SubmoduleModel.Sub.mapEnd_mul, blockDiagonal_mul_proj, ← proj_mul_endo_mul_tail_of_stab h, SubmoduleModel.Sub.mapEnd_mul, fix, SubmoduleModel.Sub.mapEnd_mul]
  exact SubmoduleModel.Sub.map_end_mono _ (le_inf (SubmoduleModel.Sub.map_end_mono φ inf_le_left)
    ((SubmoduleModel.Sub.map_end_mono φ inf_le_right).trans (h i)))

variable {G} in
theorem range_blockDiagonal_le_graded (h : ∀ i, Stab φ (G.upperTail i)) : endoRange (gradedOperator G φ) ≤ gradedSubmodule2 G (endoRange φ) := by
  simpa only [associatedGraded_top, endoRange] using map_graded_submodule_le h ⊤

variable {G} in
theorem rank_blockDiagonal_le (h : ∀ i, Stab φ (G.upperTail i)) : FiniteRankModel.endoRank (gradedOperator G φ) ≤ FiniteRankModel.endoRank φ :=
  (FiniteRankModel.dim_mono (range_blockDiagonal_le_graded h)).trans_eq (dim_graded_submodule G _)

variable {G} in
theorem associatedGraded_map_unit {u : (EndomorphismAlgebra M)ˣ} (h : ∀ i, Stab u.1 (G.upperTail i)) (h' : ∀ i, Stab u⁻¹.1 (G.upperTail i))
    (S : M.Sub Unit) : (gradedSubmodule2 G S).mapEnd (gradedOperator G u.1) = gradedSubmodule2 G (S.mapEnd u.1) := by
  let v : (EndomorphismAlgebra M)ˣ := ⟨gradedOperator G u.1, gradedOperator G u⁻¹.1, by rw [← graded_operator_mul h h', Units.mul_inv, blockDiagonal_one2],
    by rw [← graded_operator_mul h' h, Units.inv_mul, blockDiagonal_one2]⟩
  refine FiniteRankModel.eq_of_le_of_dim_le (map_graded_submodule_le h S) ?_
  rw [dim_graded_submodule, dim_endoMap_unit u, ← dim_graded_submodule G S]
  exact (dim_endoMap_unit v _).ge

end AuxiliaryTheory.CoordinateModels.MeasurableFunctionalCalculus
