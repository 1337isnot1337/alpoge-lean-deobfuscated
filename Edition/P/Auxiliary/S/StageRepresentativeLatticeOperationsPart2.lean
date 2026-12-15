/- Reading edition
Constructs append and meet operations on stage representatives using block sums and
kernels, proves the lattice inequalities, shows bounded-below preservation, and relates
the induced subspaces and modular actions.
-/

module

public import P.Auxiliary.S.StageRepresentativeOrderComparisons

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace StageRepresentative
open ArithmeticModel
variable {A : ArithmeticModel} {σ : UltrafilterScale}

theorem eventually_sum_card_cube_le (l l' : StageRepresentative A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    (Fintype.card (Fin (l.m J) ⊕ Fin (l'.m J)) : ℝ) ^ 3 ≤ c * σ.u J := by
  obtain ⟨c, hc⟩ := l.rank
  obtain ⟨c', hc'⟩ := l'.rank
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ l.m J + l'.m J)
    (sq_nonneg ((l.m J : ℝ) - l'.m J))]
theorem eventually_fromCols_entries_bounded (l l' : StageRepresentative A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    entriesBoundedBy (Matrix.fromCols (l.t J) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l.norm
  obtain ⟨c', hc'⟩ := l'.norm
  refine ⟨max c c', ?_⟩
  filter_upwards [hc, hc', σ.eventually_pos_scale] with J h h' pos
  rintro k (i | i) <;> [refine (h k i).trans ?_; refine (h' k i).trans ?_] <;>
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by simp) pos.le)
theorem eventually_zero_left_entries_bounded (l l' : StageRepresentative A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    entriesBoundedBy (Matrix.fromCols (0 : Matrix Unit (Fin (l.m J)) ℚ) (l'.t J)) (Real.exp (c * σ.u J)) := by
  obtain ⟨c, hc⟩ := l'.norm
  refine ⟨c, hc.mono fun J h => ?_⟩
  rintro k (i | i)
  · simpa using (Real.exp_pos _).le
  · exact h k i
def append2 (l l' : StageRepresentative A σ) : StageRepresentative A σ :=
  of_dist_le2 (fun J => blockSum2 (l.S J) (l'.S J)) (fun J => Matrix.fromCols (l.t J) (l'.t J))
    (fun J => generated_direct_sum (l.word J) (l'.word J)) (eventually_sum_card_cube_le l l') (eventually_fromCols_entries_bounded l l')

def meetKernel (l l' : StageRepresentative A σ) (J : ℕ) : A.M.Sub (Fin (l.m J) ⊕ Fin (l'.m J)) :=
  blockSum2 (l.S J) (l'.S J) ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols (l.t J) (l'.t J)) ⊥

theorem mem_meetKernel_iff {l l' : StageRepresentative A σ} {J : ℕ} {x} : x ∈ (meetKernel l l' J).1 ↔
    (x ∘ .inl ∈ (l.S J).1 ∧ x ∘ .inr ∈ (l'.S J).1) ∧
      AuxiliaryTheory.act2 A.M.W (l.t J) (x ∘ .inl) + AuxiliaryTheory.act2 A.M.W (l'.t J) (x ∘ .inr) = 0 := by
  rw [meetKernel, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, arithmeticAction_fromCols]
  exact Iff.rfl
theorem generated_meetKernel (l l' : StageRepresentative A σ) (J : ℕ) : A.Generated (meetKernel l l' J) := by
  exact generated_inf (generated_direct_sum (l.word J) (l'.word J)) (generated_comap _ generated_bot)
def meet2 (l l' : StageRepresentative A σ) : StageRepresentative A σ :=
  of_dist_le2 (meetKernel l l') (fun J => Matrix.fromCols 0 (l'.t J)) (generated_meetKernel l l') (eventually_sum_card_cube_le l l')
    (eventually_zero_left_entries_bounded l l')

theorem le_join_left (l l' : StageRepresentative A σ) : l ≤ append2 l l' := by
  refine le_mk_iff.2 ⟨fun _ => Matrix.fromRows (selectionMatrix ℚ id) 0, (boundedStructure_ofFun _).fromRows2 boundedStructure_zero,
    .of_forall fun J x hx => ?_⟩
  rw [arithmeticAction_fromRows, arithmeticAction_selection_apply, arithmeticAction_zero_apply]
  exact ⟨SubmoduleModel.Sub.mem_prod2.2 ⟨hx, zero_mem _⟩, by simp [arithmeticAction_fromCols]; exact map_zero _⟩
theorem le_join_right2 (l l' : StageRepresentative A σ) : l' ≤ append2 l l' := by
  refine le_mk_iff.2 ⟨fun _ => Matrix.fromRows 0 (selectionMatrix ℚ id), boundedStructure_zero.fromRows2 (boundedStructure_ofFun _),
    .of_forall fun J x hx => ?_⟩
  rw [arithmeticAction_fromRows, arithmeticAction_selection_apply, arithmeticAction_zero_apply]
  exact ⟨SubmoduleModel.Sub.mem_prod2.2 ⟨zero_mem _, hx⟩, by simp [arithmeticAction_fromCols]; exact map_zero _⟩
theorem meet_le_left (l l' : StageRepresentative A σ) : meet2 l l' ≤ l := by
  refine mk_le_iff.2 ⟨fun _ => -selectionMatrix ℚ Sum.inl, (boundedStructure_ofFun _).neg2, .of_forall fun J x hx => ?_⟩
  obtain ⟨⟨h₁, -⟩, h₃⟩ := mem_meetKernel_iff.1 hx
  rw [arithmeticAction_neg_apply, arithmeticAction_selection_apply, arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add, map_neg]
  exact ⟨neg_mem h₁, eq_neg_of_add_eq_zero_right h₃⟩
theorem meet_le_right (l l' : StageRepresentative A σ) : meet2 l l' ≤ l' := by
  refine mk_le_iff.2 ⟨fun _ => selectionMatrix ℚ Sum.inr, boundedStructure_ofFun _, .of_forall fun J x hx => ?_⟩
  rw [arithmeticAction_selection_apply, arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add]
  exact ⟨(mem_meetKernel_iff.1 hx).1.2, rfl⟩

theorem BoundedBelowByShift.mono {l l' : StageRepresentative A σ} (h : l.BoundedBelowByShift) (le : l ≤ l') : l'.BoundedBelowByShift := by
  exact h.imp fun _ hφ => hφ.trans le
theorem unit_boundedBelowByShift : (o : StageRepresentative A σ).BoundedBelowByShift := by
  exact ⟨0, by simpa using shift_zero_le o⟩
theorem shift_mono2 (l : StageRepresentative A σ) {ϑ outerShift : ℝ} (h : ϑ ≤ outerShift) : shift2 ϑ l ≤ shift2 outerShift l := by
  simpa using (le_shift_of_nonneg _ (sub_nonneg.2 h) _).trans (shift_shift_equiv_shift_add ϑ (outerShift - ϑ) l).1
theorem BoundedBelowByShift.meet2 {l l' : StageRepresentative A σ} (h : l.BoundedBelowByShift) (h' : l'.BoundedBelowByShift) : (meet2 l l').BoundedBelowByShift := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨φ', hφ'⟩ := h'
  obtain ⟨g, hg, ev⟩ := const_le_iff.1 ((shift_mono2 o (neg_le_neg (le_max_left φ φ'))).trans hφ)
  obtain ⟨g', hg', hgSpec⟩ :=
    const_le_iff.1 ((shift_mono2 o (neg_le_neg (le_max_right φ φ'))).trans hφ')
  refine ⟨max φ φ', const_le_mk_iff.2
    ⟨fun J => Matrix.fromRows (-g J) (g' J), hg.neg2.fromRows2 hg', ?_⟩⟩
  filter_upwards [ev, hgSpec] with J e e' x hx
  obtain ⟨m, v⟩ := e x hx
  obtain ⟨m', v'⟩ := e' x hx
  rw [arithmeticAction_fromRows, arithmeticAction_neg_apply]
  refine ⟨mem_meetKernel_iff.2 ⟨⟨neg_mem m, m'⟩, ?_⟩, ?_⟩
  · simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [map_neg, ← v, ← v', neg_add_cancel]
  · rw [arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add]
    exact v'

theorem rationalVolume_meetKernel (d : DegreeTheory A) {ι ι' : Type} [Fintype ι] [Fintype ι'] {S : A.M.Sub ι}
    {S' : A.M.Sub ι'}
    (hS : A.Generated S) (hS' : A.Generated S') {t : Matrix Unit ι ℚ} (t' : Matrix Unit ι' ℚ)
    (ht : (S.map t : A.M.Sub Unit) = ⊤) :
    d.rationalVolume (blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t t') ⊥) (Matrix.fromCols 0 t') =
      d.rationalVolume S t + d.rationalVolume S' t' - d.rationalVolume (blockSum2 S S') (Matrix.fromCols t t') := by
  classical
  have p₁ := d.rationalVolume_fromCols_of_map_le hS hS' t t' (ht ▸ le_top)
  set K := blockSum2 S S' ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols t t') ⊥
  have p₂ := d.rationalVolume_mul_add_kernel (S := K) (generated_inf (generated_direct_sum hS hS') (generated_comap _ generated_bot)) t'
    (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1)
  have e₂ : (K.map (Matrix.fromCols (0 : Matrix ι' ι ℚ) 1) : A.M.Sub ι') = S' := by
    refine SubmoduleModel.Sub.ext2 fun y => ⟨?_, fun hy => ?_⟩
    · rintro ⟨x, ⟨⟨-, hx⟩, -⟩, rfl⟩
      rw [arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add, arithmeticAction_one_apply]
      exact hx
    · obtain ⟨z, hz, hz'⟩ := SubmoduleModel.Sub.mem_map2.1 (ht ▸ SubmoduleModel.Sub.mem_top2 (-AuxiliaryTheory.act2 A.M.W t' y))
      refine SubmoduleModel.Sub.mem_map2.2
        ⟨Sum.elim z y, ⟨⟨hz, hy⟩, SubmoduleModel.Sub.mem_comap2.2 (SubmoduleModel.Sub.mem_bot2.2 ?_)⟩, by simp [arithmeticAction_fromCols]⟩
      rw [arithmeticAction_fromCols]
      simp [hz']
  have e₃ : K ⊓ SubmoduleModel.Sub.comap2 (Matrix.fromCols 0 t') ⊥ =
      blockSum2 (S ⊓ SubmoduleModel.Sub.comap2 t ⊥) (S' ⊓ SubmoduleModel.Sub.comap2 t' ⊥) :=
    SubmoduleModel.Sub.ext2 fun x => by
      simp only [K, SubmoduleModel.Sub.mem_inf2, SubmoduleModel.Sub.mem_prod2, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2,
        arithmeticAction_fromCols, arithmeticAction_zero_apply, zero_add]
      aesop
  have hMapZeroLe : ∀ {μ : Type} [Fintype μ] (X : A.M.Sub μ),
      (X.map (0 : Matrix Unit μ ℚ) : A.M.Sub Unit) ≤ ⊥ :=
    fun _ => SubmoduleModel.Sub.map_le_iff_le_comap3.2 (by rw [SubmoduleModel.Sub.comap_zero2]; exact le_top)
  have k₁ := generated_inf hS (generated_comap t generated_bot)
  have k₂ := generated_inf hS' (generated_comap t' generated_bot)
  have p₃ := d.rationalVolume_fromCols_of_map_le k₁ k₂ (0 : Matrix Unit ι ℚ) 0 ((hMapZeroLe _).trans bot_le)
  rw [Matrix.fromCols_zero, d.rationalVolume_eq_zero_of_map_bot (generated_direct_sum k₁ k₂) (le_bot_iff.1 (hMapZeroLe _)),
    d.rationalVolume_eq_zero_of_map_bot k₁ (le_bot_iff.1 (hMapZeroLe _)), SubmoduleModel.Sub.comap_zero2, inf_top_eq] at p₃
  rw [Matrix.mul_fromCols, Matrix.mul_zero, Matrix.mul_one, e₂, e₃] at p₂
  linarith
private theorem eq_of_le_of_volume_eq {T : Closed2} {S S' : T.Sub Unit} (hS : S ∈ T.L Unit) (hS' : S' ∈ T.L Unit)
    (le : S ≤ S') (e : T.toMeasuredLattice.volume3 S = T.toMeasuredLattice.volume3 S') : S = S' := by
  by_contra ne
  exact (T.toMeasuredLattice.strictMono_volume Unit (a := ⟨S, hS⟩) (b := ⟨S', hS'⟩)
    (lt_of_le_of_ne le fun h => ne (congrArg Subtype.val h))).ne e

variable {d : DegreeTheory A} (R : (rankStructure d σ).Real)

theorem realize_join (l l' : StageRepresentative A σ) : R.U (append2 l l') = R.U l ⊔ R.U l' := by
  have hX := (R.C.C Unit).sup_mem (R.mem l) (R.mem l')
  have le := sup_le (R.mono (le_join_left l l')) (R.mono (le_join_right2 l l'))
  refine le_antisymm (Closed2.le_of_le_joinShiftedUnit (R.mem _) hX fun φ => le_sup_left.trans
    (eq_of_le_of_volume_eq (R.C.supShiftedOriginMem φ _ hX) (R.C.supShiftedOriginMem φ _ (R.mem _)) (sup_le_sup_right le _)
      (tendsto_nhds_unique (tendsto_height_sup R φ l l') (tendsto_height_mk R φ))).ge) le
theorem realize_meet {l l' : StageRepresentative A σ} (h : l.BoundedBelowByShift) (h' : l'.BoundedBelowByShift) :
    R.U (meet2 l l') = R.U l ⊓ R.U l' := by
  obtain ⟨L₁, -, v₁⟩ := h.U R
  obtain ⟨L₂, -, v₂⟩ := h'.U R
  obtain ⟨L₃, -, v₃⟩ := (h.meet2 h').U R
  obtain ⟨-, -, hU⟩ := (h.mono (le_join_left l l')).U R
  rw [realize_join R] at hU
  have hLimitEq := tendsto_nhds_unique (v₃.congr fun J => congrArg (· / σ.u J) (height_mk d J))
    (((v₁.add v₂).sub (hU.congr fun J => congrArg (· / σ.u J) (height_mk d J))).congr' (by
      filter_upwards [h.eventually_map_eq_top] with J hIndexJ
      rw [meetKernel, rationalVolume_meetKernel d (l.word J) (l'.word J) (l'.t J) hIndexJ]
      ring))
  have hI := (R.C.L Unit).inf_mem L₁ L₂
  have m := MeasuredLattice.volume_sup_add_inf (N := R.C.toMeasuredLattice) ⟨_, L₁⟩ ⟨_, L₂⟩
  rw [Sublattice.coe_sup, Sublattice.coe_inf] at m
  exact eq_of_le_of_volume_eq L₃ hI (le_inf (R.mono (meet_le_left l l')) (R.mono (meet_le_right l l')))
    (by linarith)

theorem modularAction_mono (g : ℕ → finiteRenamingGroup CoordSlot) {l l' : StageRepresentative A σ} (h : l ≤ l') : modularAction g l ≤ modularAction g l' := by
  obtain ⟨G, hG, ev⟩ := h
  refine (⟨G, hG, ev.mono fun J hIndexJ => ⟨?_, ?_⟩⟩ : Le (modularAction g l) (modularAction g l'))
  · exact ((A.act.hom (g J)).mapComm _ _).symm.le.trans ((A.act.hom (g J)).mono hIndexJ.1)
  · exact ((A.act.hom (g J)).mono hIndexJ.2).trans_eq
      (((A.act.hom (g J)).comapComm _ _).trans (congrArg _ (A.act.hom (g J)).app_bot))
theorem modularAction_one (g : ℕ → finiteRenamingGroup CoordSlot) {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Generated (S J)) :
    (modularAction g (sub2 S h) : StageRepresentative A σ) =
      sub2 (fun J => (A.act.hom (g J)).app Unit (S J)) fun J => generated_action _ (h J) := by
  simp only [modularAction, sub2, of_dist_le2]
  congr
  exact funext fun J => (A.act.hom (g J)).mapComm _ _
theorem modularAction_unit (g : ℕ → finiteRenamingGroup CoordSlot) : (modularAction g o : StageRepresentative A σ) = o := by
  exact (modularAction_one g _).trans (by simp only [SubmoduleModel.Hom.app_top]; rfl)
end StageRepresentative
end AuxiliaryTheory
