/- Reading edition
Constructs a bounded decomposition into invariant atoms and uses their indicator pairings
to characterize the fixed polar and detect vanishing of globally fixed filtrations.
-/

module
public import P.AuxiliaryBounds.F.FixedProjectionAndPolarDecomposition
public import P.Filtrations.O.OppositeFiltrationCharacterization

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem exists_zero_mass_singleton_Ioo {Λ : Type*} [CompleteValuedLattice Λ] (x : Filtration2 Λ) (a b : ℝ) (hab : a < b) :
    ∃ c ∈ Set.Ioo a b, x.extendedGroupLaw {c} = 0 := by
  have hNonzero : MeasureTheory.volume (Set.Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨c, hc, hc'⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae hNonzero
    (MeasureTheory.ae_restrict_of_ae (Filtration2.FiltrationGeometry.ae_law_singleton_zero x))
  exact ⟨c, hc, hc'⟩

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

def IsFixedSubspace (S : h.W.M.Sub Unit) : Prop := ∀ g : finiteRenamingGroup CoordSlot, (h.W.act.hom g).app Unit S = S

structure FixedAtomicDecomposition (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop where
  fixed : ∀ j, h.IsFixedSubspace (A j)
  ne_bot : ∀ j, A j ≠ ⊥
  sum : ∀ T : h.W.M.Sub Unit, ∑ j, FiniteRankModel.size2 (T ⊓ A j) = FiniteRankModel.size2 T
  hDisjoint7 : ∀ i j, i ≠ j → A i ⊓ A j = ⊥
  atom : ∀ S, h.IsFixedSubspace S → ∀ j, A j ⊓ S = ⊥ ∨ A j ⊓ S = A j

theorem action_top_and_bot (g : finiteRenamingGroup CoordSlot) :
    (h.W.act.hom g).app Unit ⊤ = ⊤ ∧ (h.W.act.hom g).app Unit ⊥ = ⊥ := by
  have e : ∀ a, (h.W.act.hom g).app Unit ((0 : h.W.M.F).step a) = (0 : h.W.M.F).step a := fun a => by
    rw [← EquivariantModel.actOn_step, EquivariantModel.actOn_zero]
  have e0 := e 0
  have e1 := e 1
  rw [Filtration2.zero_step, if_pos le_rfl] at e0
  rw [Filtration2.zero_step, if_neg (by norm_num)] at e1
  exact ⟨e0, e1⟩

theorem smul_boolIndicator (g : finiteRenamingGroup CoordSlot) (S : h.W.M.Sub Unit) :
    g • (Filtration2.indicator2 S : h.W.M.F) = Filtration2.indicator2 ((h.W.act.hom g).app Unit S) := by
  obtain ⟨ht, hb⟩ := h.action_top_and_bot g
  apply Filtration2.ext
  funext a
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_step]
  by_cases h0 : a ≤ 0
  · rw [Filtration2.step_indicator_of_nonpos _ h0, Filtration2.step_indicator_of_nonpos _ h0, ht]
  · by_cases h1 : a ≤ 1
    · rw [Filtration2.step_indicator_of_pos_le_one _ (lt_of_not_ge h0) h1, Filtration2.step_indicator_of_pos_le_one _ (lt_of_not_ge h0) h1]
    · rw [Filtration2.step_indicator_of_one_lt _ (lt_of_not_ge h1), Filtration2.step_indicator_of_one_lt _ (lt_of_not_ge h1), hb]

theorem fixed_iff_indicator_globallyFixed (S : h.W.M.Sub Unit) : h.IsFixedSubspace S ↔ GloballyFixed (Filtration2.indicator2 S : h.W.M.F) := by
  constructor
  · intro hS g
    rw [h.smul_boolIndicator, hS g]
  · intro hS g
    have e := congrArg (fun y : h.W.M.F => y.step 1) ((h.smul_boolIndicator g S).symm.trans (hS g))
    simpa only [Filtration2.step_indicator_of_pos_le_one _ one_pos le_rfl] using e

theorem fixed_step_of_globallyFixed (p : h.W.M.F) (hp : GloballyFixed p) (a : ℝ) : h.IsFixedSubspace (p.step a) := fun g => by
  rw [← EquivariantModel.actOn_step, ← EquivariantModel.smul_eq_actOn, hp g]

theorem fixed_inf {S T : h.W.M.Sub Unit} (hS : h.IsFixedSubspace S) (hT : h.IsFixedSubspace T) :
    h.IsFixedSubspace (S ⊓ T) := fun g => by
  have k : FiniteRankModel.PreservesDim (h.W.act.hom g) := h.W.hActDim g
  have e := k.app_iInf (ι := Unit) (fun b : Bool => cond b S T)
  rw [iInf_bool_eq, iInf_bool_eq] at e
  simpa [hS g, hT g] using e

theorem dim_top_eq_one : FiniteRankModel.size2 (⊤ : h.W.M.Sub Unit) = 1 := by
  rw [FiniteRankModel.dim_top, h.W.mass, Fintype.card_unit]; norm_num

theorem dim_nonneg2 (S : h.W.M.Sub Unit) : 0 ≤ FiniteRankModel.size2 S := by
  have := FiniteRankModel.dim_strictMono.monotone (bot_le : (⊥ : h.W.M.Sub Unit) ≤ S)
  rwa [FiniteRankModel.dim_bot] at this

theorem dim_pos_of_ne_bot (S : h.W.M.Sub Unit) (h0 : S ≠ ⊥) : 0 < FiniteRankModel.size2 S := by
  have := FiniteRankModel.dim_strictMono (bot_lt_iff_ne_bot.2 h0)
  rwa [FiniteRankModel.dim_bot] at this

theorem gram_indicator_nonneg_of_step_top (S : h.W.M.Sub Unit) (y : h.W.M.F) (hy : ∀ a ≤ 0, y.step a = ⊤) :
    0 ≤ pairing2 (Filtration2.indicator2 S) y := by
  rw [Filtration2.inner_indicator_eq_integral]
  apply MeasureTheory.integral_nonneg
  intro a
  simp only [Pi.zero_apply]
  by_cases ha : a ≤ 0
  · simp only [hy a ha, inf_top_eq, if_pos ha, sub_self, le_refl]
  · rw [if_neg ha, sub_zero, FiniteRankModel.val_eq_dim]
    exact h.dim_nonneg2 _

theorem inv_card_le_dim_of_fixed_ne_bot (S : h.W.M.Sub Unit) (hS : h.IsFixedSubspace S) (h0 : S ≠ ⊥) :
    1 / (Fintype.card h.D : ℝ) ≤ FiniteRankModel.size2 S := by
  have hp : GloballyFixed (Filtration2.indicator2 S : h.W.M.F) := (h.fixed_iff_indicator_globallyFixed S).1 hS
  have e := h.sum_gram_conj_of_globally_fixed (Filtration2.indicator2 S) hp (Filtration2.indicator2 S)
  rw [finsum_eq_sum_of_fintype, Filtration2.degree_indicator, FiniteRankModel.val_eq_dim] at e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ pairing2 (Filtration2.indicator2 S) (h.galoisAction4 σ (Filtration2.indicator2 S)) :=
    fun σ _ => h.gram_indicator_nonneg_of_step_top S _ fun a ha => by
      rw [galoisAction4, Filtration2.step_map, Filtration2.step_indicator_of_nonpos _ ha]; exact h.galoisAction_top σ
  have h1 : pairing2 (Filtration2.indicator2 S) (h.galoisAction4 1 (Filtration2.indicator2 S)) = FiniteRankModel.size2 S := by
    rw [(h.galoisAct_mul_one 1 1 _).2, Filtration2.inner_indicator_indicator, inf_idem, FiniteRankModel.val_eq_dim]
  have hle := Finset.single_le_sum hnn (Finset.mem_univ (1 : L ≃ₐ[ℚ] L))
  rw [h1, e] at hle
  have hpos := h.dim_pos_of_ne_bot S h0
  have h2 : 1 ≤ (Fintype.card h.D : ℝ) * FiniteRankModel.size2 S := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hc : (0 : ℝ) < Fintype.card h.D := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact (div_le_iff₀' hc).2 h2

theorem exists_fixed_splitting_complement (S : h.W.M.Sub Unit) (hS : h.IsFixedSubspace S) :
    ∃ S', h.IsFixedSubspace S' ∧ S ⊓ S' = ⊥ ∧ ∀ T : h.W.M.Sub Unit, T = (T ⊓ S) ⊔ (T ⊓ S') := by
  have hp : GloballyFixed (Filtration2.indicator2 S : h.W.M.F) := (h.fixed_iff_indicator_globallyFixed S).1 hS
  obtain ⟨p', hp', hTopNegCompatible, hsum⟩ := h.exists_globally_fixed_opposite _ hp
  obtain ⟨a, ⟨ha0, hALtOne⟩, hla⟩ := exists_zero_mass_singleton_Ioo (Filtration2.indicator2 S : h.W.M.F) 0 1 one_pos
  have hIndicatorStepEq : (Filtration2.indicator2 S : h.W.M.F).step a = S := Filtration2.step_indicator_of_pos_le_one _ ha0 hALtOne.le
  refine ⟨p'.step (-a), h.fixed_step_of_globallyFixed p' hp' _, ?_, fun T => ?_⟩
  · have hc := hTopNegCompatible.isCompl_step_of_no_atom hla
    rw [hIndicatorStepEq] at hc
    exact hc.inf_eq_bot
  · have hk : Filtration2.IsCellSplit (Filtration2.indicator2 S) p' T := hsum (Filtration2.indicator2 T)
    have e := (hTopNegCompatible.isCellSplit_iff T).1 hk a hla
    rwa [hIndicatorStepEq] at e


def IsFixedDecomposition (k : ℕ) (A : Fin k → h.W.M.Sub Unit) : Prop :=
  (∀ j, h.IsFixedSubspace (A j)) ∧ (∀ j, A j ≠ ⊥) ∧ (∀ T : h.W.M.Sub Unit, ∑ j, FiniteRankModel.size2 (T ⊓ A j) = FiniteRankModel.size2 T) ∧
    ∀ i j, i ≠ j → A i ⊓ A j = ⊥

theorem fixed_decomposition_card_le {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedDecomposition k A) : k ≤ Fintype.card h.D := by
  obtain ⟨hf, hb, hs, -⟩ := hA
  have e := hs ⊤
  simp only [top_inf_eq] at e
  rw [h.dim_top_eq_one] at e
  have hle : ∑ _j : Fin k, (1 / (Fintype.card h.D : ℝ)) ≤ ∑ j, FiniteRankModel.size2 (A j) :=
    Finset.sum_le_sum fun j _ => h.inv_card_le_dim_of_fixed_ne_bot _ (hf j) (hb j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos_iff.2 h.b.index_nonempty
  rw [mul_one_div, div_le_one hd] at hle
  exact_mod_cast hle

theorem exists_fixed_decomposition_succ {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.IsFixedDecomposition k A) (j : Fin k)
    (S : h.W.M.Sub Unit) (hS : h.IsFixedSubspace S) (h1 : A j ⊓ S ≠ ⊥) (h2 : A j ⊓ S ≠ A j) :
    ∃ B : Fin (k + 1) → h.W.M.Sub Unit, h.IsFixedDecomposition (k + 1) B := by
  classical
  obtain ⟨hf, hb, hs, hd⟩ := hA
  obtain ⟨S', hS', hSplitAux, hsplit⟩ := h.exists_fixed_splitting_complement S hS
  have hle : ∀ i, Function.update A j (A j ⊓ S) i ≤ A i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [Function.update_self]; exact inf_le_left
    · rw [Function.update_of_ne hi]
  have hlg : ∀ T : h.W.M.Sub Unit,
      FiniteRankModel.size2 (T ⊓ A j) = FiniteRankModel.size2 (T ⊓ (A j ⊓ S)) + FiniteRankModel.size2 (T ⊓ (A j ⊓ S')) := by
    intro T
    have e := hsplit (T ⊓ A j)
    have hbot : (T ⊓ A j ⊓ S) ⊓ (T ⊓ A j ⊓ S') = ⊥ :=
      eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) hSplitAux.le)
    have m := FiniteRankModel.dim_sup_add_dim_inf (T ⊓ A j ⊓ S) (T ⊓ A j ⊓ S')
    rw [← e, hbot, FiniteRankModel.dim_bot, add_zero] at m
    rw [m, inf_assoc, inf_assoc]
  have key : ∀ i, (A j ⊓ S') ⊓ Function.update A j (A j ⊓ S) i = ⊥ := by
    intro i
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      refine eq_bot_iff.2 (le_trans (inf_le_inf inf_le_right inf_le_right) ?_)
      rw [inf_comm]; exact hSplitAux.le
    · exact eq_bot_iff.2 (le_trans (inf_le_inf inf_le_left (hle i)) (hd j i (Ne.symm hi)).le)
  refine ⟨Fin.cons (A j ⊓ S') (Function.update A j (A j ⊓ S)), ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.fixed_inf (hf j) hS'
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h.fixed_inf (hf i) hS
      · rw [Function.update_of_ne hi]; exact hf i
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]
      intro e
      have e' := hsplit (A j)
      rw [e, sup_bot_eq] at e'
      exact h2 e'.symm
    · simp only [Fin.cons_succ]
      by_cases hi : i = j
      · subst hi; rw [Function.update_self]; exact h1
      · rw [Function.update_of_ne hi]; exact hb i
  · intro T
    have e1 : ∑ i, FiniteRankModel.size2 (T ⊓ Function.update A j (A j ⊓ S) i) =
        FiniteRankModel.size2 (T ⊓ (A j ⊓ S)) + ∑ i ∈ Finset.univ.erase j, FiniteRankModel.size2 (T ⊓ A i) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have e2 := hs T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hlg T] at e2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [e1]
    linarith
  · intro i i' hii'
    induction i using Fin.cases with
    | zero =>
      induction i' using Fin.cases with
      | zero => exact absurd rfl hii'
      | succ i' => simpa only [Fin.cons_zero, Fin.cons_succ] using key i'
    | succ i =>
      induction i' using Fin.cases with
      | zero => simpa only [Fin.cons_zero, Fin.cons_succ, inf_comm] using key i
      | succ i' =>
        simp only [Fin.cons_succ]
        have hNonzero : i ≠ i' := fun e => hii' (by rw [e])
        exact eq_bot_iff.2 (le_trans (inf_le_inf (hle i) (hle i')) (hd i i' hNonzero).le)

theorem exists_fixed_atomic_decomposition : ∃ k ≤ Fintype.card h.D, ∃ A : Fin k → h.W.M.Sub Unit, h.FixedAtomicDecomposition k A := by
  classical
  have hd : 1 ≤ Fintype.card h.D := Fintype.card_pos_iff.2 h.b.index_nonempty
  have hP1 : ∃ A : Fin 1 → h.W.M.Sub Unit, h.IsFixedDecomposition 1 A := by
    refine ⟨fun _ => ⊤, fun _ g => (h.action_top_and_bot g).1, fun _ e => ?_, fun T => by simp, ?_⟩
    · have e0 : (⊤ : h.W.M.Sub Unit) = ⊥ := e
      have e' := h.dim_top_eq_one
      rw [e0, FiniteRankModel.dim_bot] at e'
      norm_num at e'
    · intro i j hij
      exact absurd (Subsingleton.elim i j) hij
  obtain ⟨A, hA⟩ := Nat.findGreatest_spec (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.IsFixedDecomposition k A) hd hP1
  refine ⟨_, Nat.findGreatest_le _, A, ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, fun S hS j => ?_⟩⟩
  by_contra hc
  push_neg at hc
  obtain ⟨B, hB⟩ := h.exists_fixed_decomposition_succ hA j S hS hc.1 hc.2
  have := Nat.le_findGreatest (P := fun k => ∃ A : Fin k → h.W.M.Sub Unit, h.IsFixedDecomposition k A)
    (h.fixed_decomposition_card_le hB) ⟨B, hB⟩
  omega

theorem step_eq_bot_of_atom_gram_zero {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedAtomicDecomposition k A) (q : h.W.M.F) (hq : GloballyFixed q)
    (h0 : ∀ j, pairing2 (Filtration2.indicator2 (A j)) q = 0) (a : ℝ) (ha : 0 < a) : q.step a = ⊥ := by
  have hStepInfEqBot : ∀ j, q.step a ⊓ A j = ⊥ := by
    intro j
    rw [inf_comm]
    rcases hA.atom _ (h.fixed_step_of_globallyFixed q hq a) j with e | e
    · exact e
    · exfalso
      have hALeStep : A j ≤ q.step a := by rw [← e]; exact inf_le_right
      have hpos := h.dim_pos_of_ne_bot _ (hA.ne_bot j)
      have hint := Filtration2.integrable_centered_val_inf_step (A j) q
      have hic : MeasureTheory.Integrable ((Set.Ioc 0 a).indicator fun _ => FiniteRankModel.size2 (A j)) :=
        (MeasureTheory.integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
          measurableSet_Ioc
      have hmono : ∫ b, (Set.Ioc 0 a).indicator (fun _ => FiniteRankModel.size2 (A j)) b ≤
          ∫ b, (val (A j ⊓ q.step b) - if b ≤ 0 then val (A j) else 0) := by
        refine MeasureTheory.integral_mono hic hint fun b => ?_
        simp only [Set.indicator_apply, Set.mem_Ioc]
        by_cases hb : b ≤ a
        · have hm : A j ⊓ q.step b = A j := inf_eq_left.2 (hALeStep.trans (q.anti hb))
          rw [hm]
          by_cases hNonneg6 : b ≤ 0
          · rw [if_pos hNonneg6, if_neg (fun hh => absurd hh.1 (not_lt.2 hNonneg6)), sub_self]
          · rw [if_neg hNonneg6, if_pos ⟨lt_of_not_ge hNonneg6, hb⟩, sub_zero, FiniteRankModel.val_eq_dim]
        · have hNonneg6 : ¬ b ≤ 0 := fun hh => hb (hh.trans ha.le)
          rw [if_neg (fun hh => hb hh.2), if_neg hNonneg6, sub_zero, FiniteRankModel.val_eq_dim]
          exact h.dim_nonneg2 _
      rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc, ← Filtration2.inner_indicator_eq_integral, h0 j,
        MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ha.le, smul_eq_mul] at hmono
      nlinarith
  have e := hA.sum (q.step a)
  simp only [hStepInfEqBot, FiniteRankModel.dim_bot, Finset.sum_const_zero] at e
  by_contra hNonzero
  exact (h.dim_pos_of_ne_bot _ hNonzero).ne e

theorem eq_zero_of_fixed_atom_gram_zero {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedAtomicDecomposition k A) (p : h.W.M.F) (hp : GloballyFixed p)
    (h0 : ∀ j, pairing2 p (Filtration2.indicator2 (A j)) = 0) : p = 0 := by
  obtain ⟨p', hp', hTopNegCompatible, hsum⟩ := h.exists_globally_fixed_opposite p hp
  have hIndicatorGramZero : ∀ j, pairing2 (Filtration2.indicator2 (A j)) p = 0 := fun j => by rw [inner_comm]; exact h0 j
  have h1 : ∀ j, pairing2 (Filtration2.indicator2 (A j)) p' = 0 := fun j => by linarith [hsum (Filtration2.indicator2 (A j)), hIndicatorGramZero j]
  have hpos := h.step_eq_bot_of_atom_gram_zero hA p hp hIndicatorGramZero
  have hPAux := h.step_eq_bot_of_atom_gram_zero hA p' hp' h1
  have hneg : ∀ a < 0, p.step a = ⊤ := by
    intro a ha
    obtain ⟨c, ⟨hac, hc0⟩, hlc⟩ := exists_zero_mass_singleton_Ioo p a 0 ha
    have hc := hTopNegCompatible.isCompl_step_of_no_atom hlc
    rw [hPAux (-c) (by linarith)] at hc
    have htop : p.step c = ⊤ := by simpa using hc.sup_eq_top
    exact top_le_iff.1 (by rw [← htop]; exact p.anti hac.le)
  apply Filtration2.ext
  funext a
  rw [Filtration2.zero_step]
  split_ifs with ha
  · rcases ha.lt_or_eq with ha | ha
    · exact hneg a ha
    · rw [ha, p.left 0]
      exact le_antisymm le_top (le_iInf₂ fun b hb => (hneg b hb).ge)
  · exact hpos a (lt_of_not_ge ha)

theorem fixed_atom_gram_identities {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedAtomicDecomposition k A) (x y : h.W.M.F) :
    (InFixedPolar x ↔ ∀ j, pairing2 x (Filtration2.indicator2 (A j)) = 0) ∧
      (∀ j, pairing2 (x ⊞₂ y) (Filtration2.indicator2 (A j)) = pairing2 x (Filtration2.indicator2 (A j)) + pairing2 y (Filtration2.indicator2 (A j))) ∧
      ∀ j, |pairing2 x (Filtration2.indicator2 (A j))| ≤ norm2 (fixedProj x) := by
  have hfix : ∀ j, GloballyFixed (Filtration2.indicator2 (A j) : h.W.M.F) := fun j => (h.fixed_iff_indicator_globallyFixed _).1 (hA.fixed j)
  have hpr : GloballyFixed (fixedProj x) := (h.fixed_proj_properties x x 0 1).1
  refine ⟨⟨fun hx j => (h.fixed_polar_iff_fixed_proj_eq_zero x).1 hx _ (hfix j), fun hx => (h.fixed_polar_iff_fixed_proj_eq_zero x).2 fun p hp => ?_⟩,
    fun j => (h.fixed_add_properties _ (hfix j) x y).1, fun j => ?_⟩
  · have hz : fixedProj x = 0 := h.eq_zero_of_fixed_atom_gram_zero hA (fixedProj x) hpr fun j => by
      rw [← h.gram_eq_gram_fixed_proj x _ (hfix j)]; exact hx j
    rw [h.gram_eq_gram_fixed_proj x p hp, hz, inner_comm, inner_zero_right2]
  · rw [h.gram_eq_gram_fixed_proj x _ (hfix j)]
    have hn : norm2 (Filtration2.indicator2 (A j) : h.W.M.F) ≤ 1 := by
      have e : norm2 (Filtration2.indicator2 (A j) : h.W.M.F) ^ 2 ≤ 1 := by
        rw [← inner_self, Filtration2.inner_indicator_indicator, inf_idem, FiniteRankModel.val_eq_dim, ← h.dim_top_eq_one]
        exact FiniteRankModel.dim_strictMono.monotone le_top
      nlinarith [normOf_nonneg (Filtration2.indicator2 (A j) : h.W.M.F)]
    calc |pairing2 (fixedProj x) (Filtration2.indicator2 (A j))| ≤ norm2 (fixedProj x) * norm2 (Filtration2.indicator2 (A j) : h.W.M.F) := abs_inner_le_norm_mul_norm _ _
      _ ≤ norm2 (fixedProj x) * 1 := mul_le_mul_of_nonneg_left hn (normOf_nonneg _)
      _ = norm2 (fixedProj x) := mul_one _

end Ext

end ZeroEstimates.Field
