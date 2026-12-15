/- Reading edition
Proves limit properties of filtration steps, realizes steps of opposite filtrations as
superlevel sets of a measurable function, and builds a joint measure model for compatible
families of opposite pairs.
-/

module

public import P.Auxiliary.C.ComplementedCenterSublattice

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AuxiliaryTheory.Realization3
variable {L : Type*} [CompleteValuedLattice L]

theorem iInf_step_of_tendsto_below (x : Filtration2 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, u n < a)
    (lim : Tendsto u atTop (𝓝 a)) : ⨅ n, x.step (u n) = x.step a := by
  refine le_antisymm ?_ (le_iInf fun n => x.anti (lt n).le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (lt_mem_nhds hb)).exists
  exact (iInf_le _ n).trans (x.anti hn.le)

theorem iSup_step_of_tendsto_above (x : Filtration2 L) {u : ℕ → ℝ} {a : ℝ} (lt : ∀ n, a < u n)
    (lim : Tendsto u atTop (𝓝 a)) : ⨆ n, x.step (u n) = ⨆ b ∈ Ioi a, x.step b := by
  refine le_antisymm (iSup_le fun n => le_iSup₂_of_le (u n) (lt n) le_rfl) ?_
  refine iSup₂_le fun b hb => ?_
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hb)).exists
  exact (x.anti hn.le).trans (le_iSup (fun n => x.step (u n)) n)

theorem iInf_rat_step_below (x : Filtration2 L) (a : ℝ) :
    ⨅ q : {q : ℚ // (q : ℝ) < a}, x.step q.1 = x.step a := by
  refine le_antisymm ?_ (le_iInf fun q => x.anti q.2.le)
  rw [x.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨q, hbq, hqa⟩ := exists_rat_btwn (show b < a from hb)
  exact (iInf_le _ ⟨q, hqa⟩).trans (x.anti hbq.le)

theorem iInf_nat_step_eq_bot (x : Filtration2 L) : ⨅ n : ℕ, x.step n = ⊥ := by
  rw [eq_bot_iff, ← x.bot]
  exact le_iInf fun a => (iInf_le _ ⌈a⌉₊).trans (x.anti (Nat.le_ceil a))

theorem iSup_neg_nat_step_eq_top (x : Filtration2 L) : ⨆ n : ℕ, x.step (-n) = ⊤ := by
  rw [eq_top_iff, ← x.top]
  exact iSup_le fun a =>
    (x.anti (neg_le.1 (Nat.le_ceil (-a)))).trans (le_iSup (fun n : ℕ => x.step (-n)) _)

theorem step_mem_center_of_opposite {K : Sublattice L} (closed : ValuedLattice.valClosure (K : Set L) ⊆ K) {x x' : Filtration2 L}
    (h : Filtration2.IsOpposite x x') (hx : ∀ a, x.step a ∈ K) (hx' : ∀ a, x'.step a ∈ K)
    (eval_pairing_cancels : ∀ S ∈ K, Filtration2.IsCellSplit x x' S) (a : ℝ) : x.step a ∈ complementedSublattice K := by
  have hA : {t : ℝ | x.extendedGroupLaw {t} ≠ 0}.Countable :=
    (Measure.countable_meas_level_set_pos measurable_id).mono fun _ => pos_iff_ne_zero.2
  obtain ⟨u, mono, hu, lim⟩ := (hA.dense_compl ℝ).exists_seq_strictMono_tendsto a
  rw [← iInf_step_of_tendsto_below x (fun n => (hu n).1) lim]
  refine iInf_mem_center_of_antitone closed (fun n => ?_) fun m n hmn => x.anti (mono.monotone hmn)
  have hn : x.extendedGroupLaw {u n} = 0 := not_not.1 (hu n).2
  exact ⟨x'.step (-u n), hx _, hx' _, h.isCompl_step_of_no_atom hn,
    fun S hS => (h.isCellSplit_iff S).1 (eval_pairing_cancels S hS) _ hn⟩

section Cells
variable {Ω : Type*} [MeasurableSpace Ω] (C : MeasureLattice Ω L)

theorem cell_iInter2 {ι : Type*} [Countable ι] [Nonempty ι] {E : ι → Set Ω}
    (hE : ∀ i, MeasurableSet (E i)) : C.cell (⋂ i, E i) = ⨅ i, C.cell (E i) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ι
  rw [← hf.iInter_comp E, C.cell_iInter fun n => hE (f n)]
  exact hf.iInf_comp fun i => C.cell (E i)

theorem measure_eq_zero_of_cell_eq_bot {E : Set Ω} (hE : MeasurableSet E) (h : C.cell E = ⊥) : C.ν E = 0 := by
  have h0 : C.ν.real E = 0 := by rw [← C.valCell E hE, h, CompleteValuedLattice.val_bot]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0

theorem cell_eq_compl_of_isCompl {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F)
    (h : IsCompl (C.cell E) (C.cell F)) : C.cell F = C.cell Eᶜ := by
  have hc := C.cell_isCompl hE
  have le : C.cell F ≤ C.cell Eᶜ := C.cell_mono_ae hF hE.compl <| ae_le_set.2 <| by
    rw [sdiff_compl]
    exact measure_eq_zero_of_cell_eq_bot C (hF.inter hE) (by rw [C.cellInter _ _ hF hE, h.symm.inf_eq_bot])
  refine ValuedLattice.eq_of_le_of_val_le le ?_
  linarith [h.sup_eq_top ▸ h.inf_eq_bot ▸ ValuedLattice.val_sup_add_val_inf2 (C.cell E) (C.cell F),
    hc.sup_eq_top ▸ hc.inf_eq_bot ▸ ValuedLattice.val_sup_add_val_inf2 (C.cell E) (C.cell Eᶜ)]

theorem exists_ereal_level_set_model (x : Filtration2 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ g : Ω → EReal, Measurable g ∧ ∀ a : ℝ, C.cell {ω | a ≤ g ω} = x.step a := by
  classical
  choose E hE hEq30 using fun q : ℚ => hx q
  let F : ℚ → Set Ω := fun q => ⋂ r : {r : ℚ // r ≤ q}, E r
  have hFMeasurable : ∀ q, MeasurableSet (F q) := fun _ => .iInter fun r => hE r
  have hFc : ∀ q : ℚ, C.cell (F q) = x.step q := fun q => by
    have : Nonempty {r : ℚ // r ≤ q} := ⟨⟨q, le_rfl⟩⟩
    simp only [F, cell_iInter2 C fun r : {r : ℚ // r ≤ q} => hE r, hEq30]
    exact le_antisymm (iInf_le_of_le ⟨q, le_rfl⟩ le_rfl)
      (le_iInf fun r => x.anti (by exact_mod_cast r.2))
  let g : Ω → EReal := fun ω => ⨆ q : ℚ, if ω ∈ F q then ((q : ℝ) : EReal) else ⊥
  have hSuperlevelEqInter : ∀ a : ℝ, {ω | (a : EReal) ≤ g ω} = ⋂ p : {p : ℚ // (p : ℝ) < a}, F p := fun a => by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h p => ?_, fun h => not_lt.1 fun hlt => ?_⟩
    · obtain ⟨q, hq⟩ := lt_iSup_iff.1 ((EReal.coe_lt_coe_iff.2 p.2).trans_le h)
      split_ifs at hq with hω
      exacts [mem_iInter.2 fun r => mem_iInter.1 hω ⟨r, r.2.trans (by exact_mod_cast hq.le)⟩,
        absurd hq not_lt_bot]
    · obtain ⟨p, hp1, hp2⟩ := EReal.lt_iff_exists_rat_btwn.1 hlt
      exact lt_irrefl _ (hp1.trans_le (le_iSup_of_le p (by simp [h ⟨p, by exact_mod_cast hp2⟩])))
  refine ⟨g, .iSup fun q => .ite (hFMeasurable q) measurable_const measurable_const, fun a => ?_⟩
  have : Nonempty {p : ℚ // (p : ℝ) < a} := nonempty_subtype.2 (exists_rat_lt a)
  simp only [hSuperlevelEqInter a, cell_iInter2 C fun p : {p : ℚ // (p : ℝ) < a} => hFMeasurable p, hFc,
    iInf_rat_step_below]

theorem exists_model_at_tower_stage (x : Filtration2 L) (hx : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x.step a) :
    ∃ f : Ω → ℝ, Measurable f ∧ ∀ a, C.cell {ω | a ≤ f ω} = x.step a := by
  obtain ⟨g, hg, hGSpec⟩ := exists_ereal_level_set_model C x hx
  have hm : ∀ c : ℝ, MeasurableSet {ω | (c : EReal) ≤ g ω} := fun c =>
    measurableSet_le measurable_const hg
  have hT : MeasurableSet {ω | g ω = ⊤} := hg (measurableSet_singleton _)
  have hB : MeasurableSet {ω | g ω = ⊥} := hg (measurableSet_singleton _)
  have htop : C.cell {ω | g ω = ⊤} = ⊥ := by
    rw [eq_bot_iff, ← iInf_nat_step_eq_bot x]
    exact le_iInf fun n => (hGSpec n).le.trans' <|
      C.cell_mono_ae hT (hm n) (.of_forall fun ω (h : g ω = ⊤) => show _ ≤ g ω from h ▸ le_top)
  have hbot : C.cell {ω | g ω = ⊥} = ⊥ := by
    have hU := C.cell_iUnion fun n : ℕ => hm (-n)
    simp only [hGSpec, iSup_neg_nat_step_eq_top] at hU
    rw [← inf_top_eq (C.cell _), ← hU, ← C.cellInter _ _ hB (.iUnion fun n => hm _),
      ← C.cell_empty]
    congr 1
    simp +contextual [Set.ext_iff, EReal.natCast_ne_top]
  have ae : ∀ᵐ ω ∂C.ν, g ω ≠ ⊤ ∧ g ω ≠ ⊥ :=
    (measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_cell_eq_bot C hT htop)).and
      (measure_eq_zero_iff_ae_notMem.1 (measure_eq_zero_of_cell_eq_bot C hB hbot))
  refine ⟨fun ω => (g ω).toReal, hg.ereal_toReal, fun a => ?_⟩
  have e : {ω | a ≤ (g ω).toReal} =ᵐ[C.ν] {ω | (a : EReal) ≤ g ω} :=
    (ae.mono fun ω h => by simp [← EReal.coe_le_coe_iff, EReal.coe_toReal h.1 h.2]).set_eq
  have hm' : MeasurableSet {ω | a ≤ (g ω).toReal} :=
    measurableSet_le measurable_const hg.ereal_toReal
  exact hGSpec a ▸ (C.cell_mono_ae hm' (hm a) e.le).antisymm (C.cell_mono_ae (hm a) hm' e.symm.le)

theorem cell_neg_level_set_of_opposite {x x' : Filtration2 L} (h : Filtration2.IsOpposite x x')
    (hx' : ∀ a, ∃ E, MeasurableSet E ∧ C.cell E = x'.step a)
    {f : Ω → ℝ} (measurable_coe_real : Measurable f) (cell : ∀ a, C.cell {ω | a ≤ f ω} = x.step a) (a : ℝ) :
    C.cell {ω | a ≤ -f ω} = x'.step a := by
  obtain ⟨E, hE, hEq30⟩ := hx' a
  obtain ⟨v, -, hNegALtSeq, lim⟩ := exists_seq_strictAnti_tendsto (-a)
  have hv' : ∀ n, MeasurableSet {ω | v n ≤ f ω} := fun n => measurableSet_le measurable_const measurable_coe_real
  have hU : ⋃ n, {ω | v n ≤ f ω} = {ω | a ≤ -f ω}ᶜ := by
    ext ω
    simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, not_le]
    rw [neg_lt]
    exact ⟨fun ⟨n, hn⟩ => (hNegALtSeq n).trans_le hn,
      fun hω => (lim.eventually (gt_mem_nhds hω)).exists.imp fun _ => le_of_lt⟩
  have hc : IsCompl (C.cell (⋃ n, {ω | v n ≤ f ω})) (C.cell E) := by
    rw [C.cell_iUnion hv', hEq30]
    simpa [cell, iSup_step_of_tendsto_above x hNegALtSeq lim] using (h.symm.isCompl_step_iSup_gt a).symm
  rw [← hEq30, cell_eq_compl_of_isCompl C (.iUnion hv') hE hc, hU, compl_compl]
end Cells

private def compatibleSublattice {J : Type} {x x' : J → Filtration2 L} (h : Filtration2.CompatibleOppositePairs x x') : Sublattice L where
  carrier := {S | ∀ j, Filtration2.IsCellSplit (x j) (x' j) S}
  supClosed' _ hS _ hT j := (h.of_equiv2 j).compatible_elements_closed.2.2.1 (hS j) (hT j)
  infClosed' _ hS _ hT j := (h.of_equiv2 j).compatible_elements_closed.2.2.2.1 (hS j) (hT j)

theorem exists_cellDecomposition {J : Type} {x x' : J → Filtration2 L} (h : Filtration2.CompatibleOppositePairs x x') :
    ∃ C : MeasureLattice (J → ℝ) L, (∀ j a, C.cell {p | a ≤ p j} = (x j).step a ∧
      C.cell {p | a ≤ -p j} = (x' j).step a) ∧
      ∀ S, (∀ j, Filtration2.IsCellSplit (x j) (x' j) S) → C.IsCellSplit S := by
  let K := compatibleSublattice h
  have closed : ValuedLattice.valClosure (K : Set L) ⊆ K := fun S hS j =>
    (h.of_equiv2 j).compatible_elements_closed.2.2.2.2 fun ε hε => by
      obtain ⟨T, hT, hd⟩ := hS ε hε
      exact ⟨T, hT j, hd⟩
  obtain ⟨Ω, _, C, hcell, hCellProperty⟩ := exists_cells_of_closed (K := K)
    (fun j => (h.of_equiv2 j).compatible_elements_closed.1) (fun j => (h.of_equiv2 j).compatible_elements_closed.2.1) closed
  have hStepMem : ∀ j a, (x j).step a ∈ complementedSublattice K := fun j =>
    step_mem_center_of_opposite closed (h.of_equiv2 j) (fun b i => (h.eval_pairing_cancels i j).1 b) (fun b i => (h.eval_pairing_cancels i j).2 b)
      fun S hS => hS j
  have hStepPrimeMem : ∀ j a, (x' j).step a ∈ complementedSublattice K := fun j =>
    step_mem_center_of_opposite closed (h.of_equiv2 j).symm (fun b i => (h.eval_pairing_cancels i j).2 b)
      (fun b i => (h.eval_pairing_cancels i j).1 b) fun S hS => (hS j).symm
  choose f hf hfc using fun j => exists_model_at_tower_stage C (x j) fun a => hcell _ (hStepMem j a)
  have hπ : Measurable fun ω j => f j ω := measurable_pi_iff.2 hf
  refine ⟨C.comap2 _ hπ, fun j a => ⟨hfc j a, cell_neg_level_set_of_opposite C (h.of_equiv2 j)
    (fun b => hcell _ (hStepPrimeMem j b)) (hf j) (hfc j) a⟩, fun S hS E hE => hCellProperty S hS _ (hπ hE)⟩

end AuxiliaryTheory.Realization3
