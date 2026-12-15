import RationalAbc.LocalEstimate.ResolutionFiltrations
import RationalAbc.LocalEstimate.GridInputs

/-!
# Passing to diagonal blocks

Archive P.M62154. For an integer resolution G, the operator on the i-th
block is πᵢ φ πᵢ. These blocks always add linearly. For composition we
require both maps to preserve every upper step G.atLeast i.

For a subspace S, first intersect with G.atLeast i, then project onto
block i. The subspace lost in this projection is S intersected with
G.atLeast (i+1). Summing these length differences gives the full length
of S, even with infinitely many blocks. If φ preserves every upper step,
this bounds the rank of its block diagonal by the rank of φ. The opening
estimates compare the images of operators and their complements.
-/
noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts
open Filter Topology
namespace LinearSystems.Coordinates.GaussianGrid
open SubmoduleModel
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

section RankBounds
variable {e f g : SpectralOperator M} {A B : M.Sub Unit}

theorem mapEnd_of_le_projector (he : e * e = e) (h : A ≤ operatorImage e) : A.mapEnd e = A := by
  have fix : ∀ x ∈ A.1, (fun i => e.1 (x i)) = x := fun x hx =>
    funext ((SubmoduleModel.Sub.mem_mapEnd_top_iff_fixed he).1 (h hx))
  exact le_antisymm (SubmoduleModel.Sub.mapEnd_le_iff.2 fun x hx => (fix x hx).symm ▸ hx) fun x hx => ⟨x, hx, fix x hx⟩

theorem le_kernel_iff_mapEnd_eq_bot : A ≤ SubmoduleModel.Sub.comapEnd f ⊥ ↔ A.mapEnd f = ⊥ := by
  rw [← le_bot_iff]
  exact ((SubmoduleModel.Sub.gc_mapEnd_comapEnd f) A ⊥).symm

theorem rel_mapEnd_le (f : SpectralOperator M) (A B : M.Sub Unit) :
    ValuedLattice.rel (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ValuedLattice.rel A B := by
  rw [ValuedLattice.rel_eq_val_sup_sub, ValuedLattice.rel_eq_val_sup_sub, ← SubmoduleModel.Sub.mapEnd_sup]
  exact ValuedSpace.length_mapEnd_sub_le f le_sup_right

theorem latticeDistance_mapEnd_le (f : SpectralOperator M) (A B : M.Sub Unit) :
    ValuedLattice.latticeDistance (L := M.Sub Unit) (A.mapEnd f) (B.mapEnd f) ≤ ValuedLattice.latticeDistance A B := by
  rw [ValuedLattice.distance_eq_sum, ValuedLattice.distance_eq_sum]
  exact add_le_add (rel_mapEnd_le f A B) (rel_mapEnd_le f B A)

theorem rel_le_latticeDistance (A B : M.Sub Unit) : ValuedLattice.rel A B ≤ ValuedLattice.latticeDistance A B := by
  rw [ValuedLattice.distance_eq_sum]
  exact le_add_of_nonneg_right (ValuedLattice.rel_nonneg B A)

theorem length_mapEnd_le_rel_of_kills (h : B.mapEnd g = ⊥) (A : M.Sub Unit) : ValuedSpace.subspaceLength (M := M) (A.mapEnd g) ≤ ValuedLattice.rel A B := by
  have ker := ValuedSpace.length_mono (inf_le_inf_left A (le_kernel_iff_mapEnd_eq_bot.2 h))
  rw [ValuedLattice.rel, ValuedSpace.val_eq_dim, ValuedSpace.val_eq_dim]
  linarith [ValuedSpace.dim_eq_endo_add_ker g A]

theorem operatorRank_sub_projector_le (he : e * e = e) (f : SpectralOperator M) :
    ValuedSpace.operatorRank (f - e) ≤ ValuedLattice.rel (L := M.Sub Unit) (operatorImage f) (operatorImage e) + ValuedLattice.rel (L := M.Sub Unit) (operatorImage (1 - f)) (operatorImage (1 - e)) := by
  have hidem : IsIdempotentElem e := he
  have split : f - e = (1 - e) * f + -(e * (1 - f)) := by rw [sub_mul, one_mul, mul_sub, mul_one]; abel
  rw [split]
  refine (ValuedSpace.operatorRank_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← length_operatorImage, operatorImage_mul]
    exact length_mapEnd_le_rel_of_kills (by rw [← operatorImage_mul, hidem.one_sub_mul_self, operatorImage_eq_bot]) _
  · rw [ValuedSpace.operatorRank_neg, ← length_operatorImage, operatorImage_mul]
    exact length_mapEnd_le_rel_of_kills (by rw [← operatorImage_mul, hidem.mul_one_sub_self, operatorImage_eq_bot]) _

theorem operatorRank_triangle (f g h : SpectralOperator M) : ValuedSpace.operatorRank (f - h) ≤ ValuedSpace.operatorRank (f - g) + ValuedSpace.operatorRank (g - h) := by
  simpa only [sub_add_sub_cancel] using ValuedSpace.operatorRank_add_le (f - g) (g - h)

theorem operatorRank_sub_symm (f g : SpectralOperator M) : ValuedSpace.operatorRank (f - g) = ValuedSpace.operatorRank (g - f) := by rw [← neg_sub, ValuedSpace.operatorRank_neg]

theorem operatorRank_smul_le (c : K) (f : SpectralOperator M) : ValuedSpace.operatorRank (c • f) ≤ ValuedSpace.operatorRank f :=
  ValuedSpace.length_mono (SubmoduleModel.Sub.mapEnd_smul_le c f ⊤)
end RankBounds

variable (G : IntegerResolution M) {φ ψ : SpectralOperator M} {S T : M.Sub Unit}

/-- Keep only the components from a grade to itself. -/
def blockDiagonal (φ : SpectralOperator M) : SpectralOperator M := (G.assemble fun i => G.π i * φ).choose

theorem blockDiagonal_mul_proj (φ : SpectralOperator M) (i : ℤ) : blockDiagonal G φ * G.π i = G.π i * φ * G.π i :=
  (G.assemble fun i => G.π i * φ).choose_spec i

theorem blockDiagonal_one : blockDiagonal G 1 = 1 := G.ext_columns fun i => by rw [blockDiagonal_mul_proj, mul_one, G.idem, one_mul]

theorem blockDiagonal_zero : blockDiagonal G 0 = 0 := G.ext_columns fun i => by simp [blockDiagonal_mul_proj]

theorem blockDiagonal_add (φ ψ : SpectralOperator M) : blockDiagonal G (φ + ψ) = blockDiagonal G φ + blockDiagonal G ψ := G.ext_columns fun i => by
  simp only [blockDiagonal_mul_proj, add_mul, mul_add]

theorem blockDiagonal_sub (φ ψ : SpectralOperator M) : blockDiagonal G (φ - ψ) = blockDiagonal G φ - blockDiagonal G ψ := G.ext_columns fun i => by
  simp only [blockDiagonal_mul_proj, sub_mul, mul_sub]

theorem blockDiagonal_smul (c : K) (φ : SpectralOperator M) : blockDiagonal G (c • φ) = c • blockDiagonal G φ := G.ext_columns fun i => by
  simp only [blockDiagonal_mul_proj, smul_mul_assoc, mul_smul_comm]

theorem proj_mul_projectOnto_succ (i : ℤ) : G.π i * G.projectOnto (Set.Ici (i + 1)) = 0 := G.ext_columns fun j => by
  rw [mul_assoc, G.projectOnto_mul_proj, zero_mul]
  split_ifs with h
  exacts [G.orthogonal i j (by simp only [Set.mem_Ici] at h; omega), mul_zero _]

variable {G} in
theorem projectOnto_left_of_stable {i : ℤ} (h : Stabilizes φ (G.atLeast i)) :
    G.projectOnto (Set.Ici i) * (φ * G.projectOnto (Set.Ici i)) = φ * G.projectOnto (Set.Ici i) := by
  rw [← operatorImage_le_iff_mul (G.projectOnto_idempotent _), operatorImage_mul, ← G.atLeast_eq_image]
  exact h

variable {G} in
theorem proj_mul_projectOnto_of_stable (h : ∀ i, Stabilizes φ (G.atLeast i)) (i : ℤ) : G.π i * φ * G.projectOnto (Set.Ici i) = G.π i * φ * G.π i := by
  have zero : G.π i * φ * G.projectOnto (Set.Ici (i + 1)) = 0 := by
    rw [mul_assoc, ← projectOnto_left_of_stable (h (i + 1)), ← mul_assoc, proj_mul_projectOnto_succ, zero_mul]
  rw [← sub_zero (G.π i * φ * G.projectOnto (Set.Ici i)), ← zero, ← mul_sub, G.projectOnto_difference]

variable {G} in
theorem blockDiagonal_mul_of_stable (h : ∀ i, Stabilizes φ (G.atLeast i)) (h' : ∀ i, Stabilizes ψ (G.atLeast i)) :
    blockDiagonal G (φ * ψ) = blockDiagonal G φ * blockDiagonal G ψ := G.ext_columns fun i => by
  have up : G.projectOnto (Set.Ici i) * (ψ * G.π i) = ψ * G.π i := by
    rw [← operatorImage_le_iff_mul (G.projectOnto_idempotent _), operatorImage_mul, ← G.atLeast_eq_image]
    exact (SubmoduleModel.Sub.mapEnd_mono ψ (G.image_le_atLeast le_rfl)).trans (h' i)
  calc blockDiagonal G (φ * ψ) * G.π i = G.π i * φ * (ψ * G.π i) := by simp only [blockDiagonal_mul_proj, mul_assoc]
    _ = G.π i * φ * G.π i * (ψ * G.π i) := by rw [← proj_mul_projectOnto_of_stable h, mul_assoc _ (G.projectOnto _), up]
    _ = blockDiagonal G φ * blockDiagonal G ψ * G.π i := by rw [mul_assoc (blockDiagonal G φ), blockDiagonal_mul_proj, ← blockDiagonal_mul_proj]; simp only [mul_assoc]

/-- Project S restricted to grades ≥ i onto the i-th block. -/
def gradedPiece (S : M.Sub Unit) (i : ℤ) : M.Sub Unit := (S ⊓ G.atLeast i).mapEnd (G.π i)
def associatedGraded (S : M.Sub Unit) : M.Sub Unit := ⨆ i, gradedPiece G S i

theorem associatedGraded_mono (h : S ≤ T) : associatedGraded G S ≤ associatedGraded G T :=
  iSup_mono fun _ => SubmoduleModel.Sub.mapEnd_mono _ (inf_le_inf_right _ h)

theorem gradedPiece_le_image (S : M.Sub Unit) (i : ℤ) : gradedPiece G S i ≤ operatorImage (G.π i) := mapEnd_le_operatorImage _ _

theorem atLeast_inf_kernel (i : ℤ) : G.atLeast i ⊓ SubmoduleModel.Sub.comapEnd (G.π i) ⊥ = G.atLeast (i + 1) := by
  refine le_antisymm ?_ (le_inf (G.antitone_atLeast (by omega)) (le_kernel_iff_mapEnd_eq_bot.2 ?_))
  · set A := G.atLeast i ⊓ SubmoduleModel.Sub.comapEnd (G.π i) ⊥
    have fix : A.mapEnd (G.projectOnto (Set.Ici i)) = A := mapEnd_of_le_projector (G.projectOnto_idempotent _) (inf_le_left.trans (G.atLeast_eq_image i).le)
    rw [← fix, eq_add_of_sub_eq (G.projectOnto_difference i), G.atLeast_eq_image (i + 1)]
    refine (SubmoduleModel.Sub.mapEnd_add_le _ _ A).trans (sup_le ?_ (mapEnd_le_operatorImage _ _))
    exact (le_kernel_iff_mapEnd_eq_bot.1 inf_le_right).trans_le bot_le
  · rw [G.atLeast_eq_image, ← operatorImage_mul, proj_mul_projectOnto_succ, operatorImage_eq_bot]

theorem length_gradedPiece (S : M.Sub Unit) (i : ℤ) :
    ValuedSpace.subspaceLength (gradedPiece G S i) = ValuedSpace.subspaceLength (S ⊓ G.atLeast i) - ValuedSpace.subspaceLength (S ⊓ G.atLeast (i + 1)) := by
  rw [ValuedSpace.dim_eq_endo_add_ker (G.π i) (S ⊓ G.atLeast i), inf_assoc, atLeast_inf_kernel, add_sub_cancel_right, gradedPiece]

theorem length_gradedPiece_Ico (S : M.Sub Unit) {a b : ℤ} (h : a ≤ b) :
    ValuedSpace.subspaceLength (⨆ i ∈ Set.Ico a b, gradedPiece G S i) = ValuedSpace.subspaceLength (S ⊓ G.atLeast a) - ValuedSpace.subspaceLength (S ⊓ G.atLeast b) := by
  induction b, h using Int.leInduction with
  | base => simp [ValuedSpace.dim_bot]
  | succ b hb ih =>
    have ins : Set.Ico a (b + 1) = insert b (Set.Ico a b) := by
      ext i
      simp only [Set.mem_Ico, Set.mem_insert_iff]
      omega
    have disjoint : gradedPiece G S b ⊓ ⨆ i ∈ Set.Ico a b, gradedPiece G S i = ⊥ :=
      ((G.isCompl_atLeast_below b).disjoint.mono ((gradedPiece_le_image G S b).trans (G.image_le_atLeast le_rfl))
        (iSup₂_le fun i hi => (gradedPiece_le_image G S i).trans (G.image_le_below hi.2))).eq_bot
    have add := ValuedSpace.length_modular (gradedPiece G S b) (⨆ i ∈ Set.Ico a b, gradedPiece G S i)
    rw [disjoint, ValuedSpace.dim_bot, add_zero, ih, length_gradedPiece] at add
    rw [ins, iSup_insert, add]
    ring

/-- Telescope over [−n, n), then use continuity of length at both ends. -/
theorem length_associatedGraded (S : M.Sub Unit) : ValuedSpace.subspaceLength (associatedGraded G S) = ValuedSpace.subspaceLength S := by
  have mono : Monotone fun n : ℕ => ⨆ i ∈ Set.Ico (-n : ℤ) n, gradedPiece G S i := fun m n h =>
    biSup_mono fun i hi => ⟨by have := hi.1; omega, by have := hi.2; omega⟩
  have all : ⨆ n : ℕ, ⨆ i ∈ Set.Ico (-n : ℤ) n, gradedPiece G S i = associatedGraded G S :=
    le_antisymm (iSup_le fun _ => iSup₂_le fun i _ => le_iSup _ i) (iSup_le fun i =>
      le_iSup_of_le (i.natAbs + 1) (le_iSup₂_of_le i ⟨by omega, by omega⟩ le_rfl))
  have lim := CompleteValuedLattice.tendsto_val_iSup mono
  rw [all] at lim
  have anti : Antitone fun i => S ⊓ G.atLeast i := fun _ _ h => inf_le_inf_left S (G.antitone_atLeast h)
  have low : Tendsto (fun n : ℕ => val (S ⊓ G.atLeast (-n))) atTop (𝓝 (val S)) := by
    have mono' : Monotone fun n : ℕ => G.atLeast (-n) := fun _ _ h => G.antitone_atLeast (by omega)
    have top : ⨆ n : ℕ, G.atLeast (-n) = ⊤ := top_le_iff.1 (G.iSup_atLeast.ge.trans (iSup_le fun i =>
      le_iSup_of_le i.natAbs (G.antitone_atLeast (by omega))))
    have := CompleteValuedLattice.tendsto_val_iSup (a := fun n : ℕ => S ⊓ G.atLeast (-n)) fun _ _ h => anti (by omega)
    rwa [← CompleteValuedLattice.inf_iSup_directed mono'.directed_le, top, inf_top_eq] at this
  have high : Tendsto (fun n : ℕ => val (S ⊓ G.atLeast n)) atTop (𝓝 0) := by
    have := CompleteValuedLattice.tendsto_val_iInf anti
    rw [← inf_iInf, G.iInf_atLeast, inf_bot_eq, CompleteValuedLattice.val_bot] at this
    exact this.comp tendsto_natCast_atTop_atTop
  refine tendsto_nhds_unique lim ?_
  simpa only [sub_zero, ValuedSpace.val_eq_dim, ← length_gradedPiece_Ico G S (neg_le_self (Int.natCast_nonneg _))] using low.sub high

variable {G} in
theorem associatedGraded_of_stable (h : ∀ i, Stabilizes (G.π i) S) : associatedGraded G S = S :=
  ValuedSpace.eq_of_le_of_length_ge (iSup_le fun i => (SubmoduleModel.Sub.mapEnd_mono _ inf_le_left).trans (h i)) (length_associatedGraded G S).ge

theorem associatedGraded_top : associatedGraded G ⊤ = ⊤ := associatedGraded_of_stable fun _ => le_top

variable {G} in
theorem mapEnd_blockDiagonal_le (h : ∀ i, Stabilizes φ (G.atLeast i)) (S : M.Sub Unit) :
    (associatedGraded G S).mapEnd (blockDiagonal G φ) ≤ associatedGraded G (S.mapEnd φ) := by
  rw [associatedGraded, ValuedSpace.mapEnd_iSup]
  refine iSup_mono fun i => ?_
  have fix : (S ⊓ G.atLeast i).mapEnd (G.projectOnto (Set.Ici i)) = S ⊓ G.atLeast i :=
    mapEnd_of_le_projector (G.projectOnto_idempotent _) (inf_le_right.trans (G.atLeast_eq_image i).le)
  rw [gradedPiece, ← SubmoduleModel.Sub.mapEnd_mul, blockDiagonal_mul_proj, ← proj_mul_projectOnto_of_stable h, SubmoduleModel.Sub.mapEnd_mul, fix, SubmoduleModel.Sub.mapEnd_mul]
  exact SubmoduleModel.Sub.mapEnd_mono _ (le_inf (SubmoduleModel.Sub.mapEnd_mono φ inf_le_left)
    ((SubmoduleModel.Sub.mapEnd_mono φ inf_le_right).trans (h i)))

variable {G} in
theorem image_blockDiagonal_le (h : ∀ i, Stabilizes φ (G.atLeast i)) : operatorImage (blockDiagonal G φ) ≤ associatedGraded G (operatorImage φ) := by
  simpa only [associatedGraded_top, operatorImage] using mapEnd_blockDiagonal_le h ⊤

variable {G} in
theorem operatorRank_blockDiagonal_le (h : ∀ i, Stabilizes φ (G.atLeast i)) : ValuedSpace.operatorRank (blockDiagonal G φ) ≤ ValuedSpace.operatorRank φ :=
  (ValuedSpace.length_mono (image_blockDiagonal_le h)).trans_eq (length_associatedGraded G _)

variable {G} in
theorem mapEnd_blockDiagonal_unit {u : (SpectralOperator M)ˣ} (h : ∀ i, Stabilizes u.1 (G.atLeast i)) (h' : ∀ i, Stabilizes u⁻¹.1 (G.atLeast i))
    (S : M.Sub Unit) : (associatedGraded G S).mapEnd (blockDiagonal G u.1) = associatedGraded G (S.mapEnd u.1) := by
  let v : (SpectralOperator M)ˣ := ⟨blockDiagonal G u.1, blockDiagonal G u⁻¹.1, by rw [← blockDiagonal_mul_of_stable h h', Units.mul_inv, blockDiagonal_one],
    by rw [← blockDiagonal_mul_of_stable h' h, Units.inv_mul, blockDiagonal_one]⟩
  refine ValuedSpace.eq_of_le_of_length_ge (mapEnd_blockDiagonal_le h S) ?_
  rw [length_associatedGraded, length_mapEnd_unit u, ← length_associatedGraded G S]
  exact (length_mapEnd_unit v _).ge

end LinearSystems.Coordinates.GaussianGrid
end RationalAbcReading.LocalGeometry
end
