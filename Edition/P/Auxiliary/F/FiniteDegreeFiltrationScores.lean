/- Reading edition
Defines filtrations with finitely many finite-degree steps, relating total degree to
integrated step degrees and proving score superadditivity, pushforward monotonicity and
lower semicontinuity under limits.
-/

module
public import P.Auxiliary.F.FamilyScoreSupermodularity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace ShiftDiscretize
open ProjectiveFiltration
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : ProjectiveFiltration Λ M}

structure HasFiniteDegreeSteps (ξ : ProjectiveFiltration Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).degree4 ≠ ∞

theorem HasFiniteDegreeSteps.extendedDegree_eq_ofReal_integral (h : HasFiniteDegreeSteps ξ) : ξ.extendedDegree = ENNReal.ofReal (∫ a, (ξ.step a).degree4.toReal) := by
  have hi : Integrable fun a => (ξ.step a).degree4.toReal :=
    Filtration2.integrable_step_of_finite_range h.fin (fun S : ApproximableFamily Λ M => S.degree4.toReal) (by simp [degree_bot]) (by simp [degree_top])
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun a => (ENNReal.ofReal_toReal (h.dg a)).symm

theorem HasFiniteDegreeSteps.hasFiniteDegree (h : HasFiniteDegreeSteps ξ) : ξ.HasFiniteDegree2 :=
  h.extendedDegree_eq_ofReal_integral.trans_ne ENNReal.ofReal_ne_top

theorem HasFiniteDegreeSteps.filtrationScore_eq_integratedDegree (h : HasFiniteDegreeSteps ξ) : filtrationScore N z ξ = Filtration2.integratedDegree (familyScore2 N z) ξ := by
  unfold familyScore2
  rw [Filtration2.integratedDegree_sub h.fin (by simp [local_pairing_bot]) (by simp [degree_bot]), Filtration2.integratedDegree_sum h.fin N fun v => local_pairing_bot v (z v),
    Filtration2.integratedDegree_eq_integral2 h.fin (by simp [degree_bot]) (by simp [degree_top]), filtrationScore, ProjectiveFiltration.degree4, h.extendedDegree_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem indicator_hasFiniteDegreeSteps {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) : HasFiniteDegreeSteps (Filtration2.indicator2 x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by
    rw [Filtration2.step_indicator]; split_ifs <;> simp)
  dg a := by rw [Filtration2.step_indicator]; split_ifs <;> simp [degree_top, degree_bot, hx]

theorem filtrationScore_indicator {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) : filtrationScore N z (Filtration2.indicator2 x) = familyScore2 N z x := by
  rw [(indicator_hasFiniteDegreeSteps hx).filtrationScore_eq_integratedDegree, Filtration2.integratedDegree_boolIndicator (familyScore_bot N z)]

theorem generated_filtration_has_finite_degree_steps (c : SaturatedFiltration M) (f : ℕ) : HasFiniteDegreeSteps (c.generatedFiltration Λ f) := by
  classical
  refine ⟨(c.fin.image fun b => if h : b.HasFiniteDegree then ApproximableFamily.gen Λ f b h else ⊥).subset ?_,
    fun a => degree_gen_ne_top f (c.step a) (c.deg a)⟩
  exact Set.range_subset_iff.2 fun a => ⟨c.step a, ⟨a, rfl⟩, by simp [c.deg a]; rfl⟩

def finiteDegreeSublattice (Λ : FrobeniusData K) (M : FiniteRankModel.{0} K) : Sublattice (ApproximableFamily Λ M) where
  carrier := {x | x.degree4 ≠ ∞}
  supClosed' _ hx _ hy := (degree_sup_inf_ne_top hx hy).1
  infClosed' _ hx _ hy := (degree_sup_inf_ne_top hx hy).2

theorem HasFiniteDegreeSteps.box (h : HasFiniteDegreeSteps ξ) (h' : HasFiniteDegreeSteps η) :
    HasFiniteDegreeSteps (ξ ⊞₂ η) ∧ filtrationScore N z ξ + filtrationScore N z η ≤ filtrationScore N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := Filtration2.integratedDegree_box_ge_sublattice (familyScore2 N z) (finiteDegreeSublattice Λ M) (familyScore_bot N z)
    (fun _ ha _ hb => familyScore_supermodular N z ha hb) h.fin h'.fin h.dg h'.dg
  have hb : HasFiniteDegreeSteps (ξ ⊞₂ η) := ⟨Filtration2.merge_finite_range h.fin h'.fin, mem⟩
  rw [h.filtrationScore_eq_integratedDegree, h'.filtrationScore_eq_integratedDegree, hb.filtrationScore_eq_integratedDegree]
  exact ⟨hb, le⟩

theorem HasFiniteDegreeSteps.pushforward2 {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h : HasFiniteDegreeSteps ξ) :
    HasFiniteDegreeSteps (ξ.pushforward2 d) ∧ filtrationScore N z ξ ≤ filtrationScore N (fun v => d.toFiltration3 (z v)) (ξ.pushforward2 d) := by
  have hb : HasFiniteDegreeSteps (ξ.pushforward2 d) := ⟨Filtration2.finite_range_map _ _ _ h.fin,
    fun a => ne_top_of_le_ne_top (h.dg a) (ApproximableFamily.degree_pushforward_le d _)⟩
  rw [h.filtrationScore_eq_integratedDegree, hb.filtrationScore_eq_integratedDegree, ProjectiveFiltration.pushforward2, Filtration2.integratedDegree_map]
  refine ⟨hb, Filtration2.integratedDegree_mono h.fin (familyScore_bot N z) ?_ ?_ fun a => familyScore_le_pushforward2 N z d (h.dg a)⟩
  · rw [Filtration2.map_bot_of_val_eq _ (ApproximableFamily.val_pushforward d), familyScore_bot]
  · simp only [ApproximableFamily.pushforward_top, familyScore_top, FiniteRankModel.DimensionPreservingMap.transfer_preserves_degree]

theorem continuous_sum_localPairing : Continuous fun ξ : ProjectiveFiltration Λ M => ∑ v ∈ N, localPairing v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (norm2 (z v)) fun ξ η => by
    linarith [local_pairing_sub_le_norm_mul_dist ξ η v (z v)]).continuous

theorem finiteDegree_and_score_le_of_tendsto {x : ℕ → ProjectiveFiltration Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).HasFiniteDegree2) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ filtrationScore N z (x n)) :
    ξ.HasFiniteDegree2 ∧ c ≤ filtrationScore N z ξ := by
  have hTendsto := (((continuous_sum_localPairing N z).tendsto ξ).comp hx).sub hc
  have hLowBound : ∀ n, (x n).degree4 ≤ ∑ v ∈ N, localPairing v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have h0 := ge_of_tendsto' hTendsto fun n => ENNReal.toReal_nonneg.trans (hLowBound n)
  have lim : ξ.extendedDegree ≤ ENNReal.ofReal (∑ v ∈ N, localPairing v (z v) ξ - c) := by
    refine (extendedDegree_le_liminf ξ x hx).trans ((liminf_le_liminf (Eventually.of_forall fun n => ?_)).trans_eq
      ((ENNReal.tendsto_ofReal hTendsto).liminf_eq))
    rw [← ENNReal.ofReal_toReal (fin n)]
    exact ENNReal.ofReal_le_ofReal (hLowBound n)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top lim, le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal h0 lim)⟩

def generatedScoreLowerBound (Λ : FrobeniusData K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : SaturatedFiltration M) : ℝ :=
  ∑ v ∈ N, localPairing v (z v) (c.generatedFiltration Λ f) - c.degree4 / Λ.Q f

theorem generatedScoreLowerBound_le_score (f : ℕ) (c : SaturatedFiltration M) : generatedScoreLowerBound Λ N z f c ≤ filtrationScore N z (c.generatedFiltration Λ f) :=
  sub_le_sub_left (SaturatedFiltration.generatedFiltration_finite_degree_le c f).2 _

theorem exists_generated_score_approx (h : ξ.HasFiniteDegree2) : ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).generatedFiltration Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (filtrationScore N z ξ)) ∧
      ∀ n, low n ≤ generatedScoreLowerBound Λ N z (f n) (c n) := by
  choose f _hf c hc using fun n : ℕ => exists_approx_with_degree_bound ξ h (Nat.one_div_pos_of_nat (n := n) (α := ℝ)) 0
  have hξ := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (hc n).1) tendsto_one_div_add_atTop_nhds_zero_nat)
  have hl := ((((continuous_sum_localPairing N z).tendsto ξ).comp hξ).sub_const ξ.degree4).sub
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at hl
  refine ⟨f, c, _, hξ, hl, fun n => ?_⟩
  dsimp [generatedScoreLowerBound]
  linarith [(hc n).2]

theorem finiteDegree_box_and_score_le (h : ξ.HasFiniteDegree2) (h' : η.HasFiniteDegree2) : HasFiniteDegree2 (ξ ⊞₂ η) ∧ filtrationScore N z ξ + filtrationScore N z η ≤ filtrationScore N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_generated_score_approx N z h
  obtain ⟨f', c', hfSpec, hc', hl', hle'⟩ := exists_generated_score_approx N z h'
  have key := fun n => (generated_filtration_has_finite_degree_steps (Λ := Λ) (c n) (f n)).box N z (generated_filtration_has_finite_degree_steps (c' n) (f' n))
  refine finiteDegree_and_score_le_of_tendsto N z (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => dist_box_eq_of_compatible _ _ _ _) (by simpa using ((tendsto_iff_dist_tendsto_zero.1 hc).add
      (tendsto_iff_dist_tendsto_zero.1 hc'))))) (fun n => (key n).1.hasFiniteDegree) (hl.add hl') fun n => ?_
  exact (add_le_add ((hle n).trans (generatedScoreLowerBound_le_score N z _ _)) ((hle' n).trans (generatedScoreLowerBound_le_score N z _ _))).trans (key n).2

theorem finiteDegree_pushforward_and_score_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h : ξ.HasFiniteDegree2) :
    (ξ.pushforward2 d).HasFiniteDegree2 ∧ filtrationScore N z ξ ≤ filtrationScore N (fun v => d.toFiltration3 (z v)) (ξ.pushforward2 d) := by
  obtain ⟨f, c, low, hc, hl, hle⟩ := exists_generated_score_approx N z h
  have key := fun n => (generated_filtration_has_finite_degree_steps (Λ := Λ) (c n) (f n)).pushforward2 N z d
  refine finiteDegree_and_score_le_of_tendsto N _
    (((Filtration2.lipschitz_map (ApproximableFamily.pushforward2 d) (ApproximableFamily.val_pushforward d) (ApproximableFamily.pushforward_top d)).continuous.tendsto ξ).comp hc)
    (fun n => (key n).1.hasFiniteDegree) hl fun n => (hle n).trans ((generatedScoreLowerBound_le_score N z _ _).trans (key n).2)

end ShiftDiscretize
end LocalModels
end AuxiliaryTheory
