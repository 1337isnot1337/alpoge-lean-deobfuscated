/- Reading edition
Uses finite-range approximations and passage to limits to prove score superadditivity
under box addition and monotonicity under dimension-preserving pushforward for
finite-degree projective filtrations.
-/

module

public import P.Auxiliary.A.ApproximableFamilyScore

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace FiltrationScoreEstimates
open ProjectiveFiltration
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {ξ η : ProjectiveFiltration Λ M}

structure HasFiniteDegreeSteps (ξ : ProjectiveFiltration Λ M) : Prop where
  fin : (Set.range ξ.step).Finite
  dg : ∀ a, (ξ.step a).degree4 ≠ ∞

theorem HasFiniteDegreeSteps.extendedDegree_eq_ofReal_integral (h : HasFiniteDegreeSteps ξ) : ξ.extendedDegree = ENNReal.ofReal (∫ a, (ξ.step a).degree4.toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    (Filtration2.integrable_step_of_finite_range h.fin (fun x => x.degree4.toReal) (by simp [degree_bot]) (by simp [degree_top]))
    (.of_forall fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (h.dg _), extendedDegree]

theorem HasFiniteDegreeSteps.hasFiniteDegree (h : HasFiniteDegreeSteps ξ) : ξ.HasFiniteDegree2 := h.extendedDegree_eq_ofReal_integral.trans_ne ENNReal.ofReal_ne_top

theorem HasFiniteDegreeSteps.filtrationScore_eq_integratedDegree (h : HasFiniteDegreeSteps ξ) : filtrationScore N z ξ = Filtration2.integratedDegree (familyScore2 N z) ξ := by
  have bot : (ApproximableFamily.degree4 (⊥ : ApproximableFamily Λ M)).toReal = 0 := by simp [degree_bot]
  have top : (ApproximableFamily.degree4 (⊤ : ApproximableFamily Λ M)).toReal = 0 := by simp [degree_top]
  unfold familyScore2
  rw [Filtration2.integratedDegree_sub h.fin (by simp [local_pairing_bot]) bot, Filtration2.integratedDegree_sum h.fin N fun v => local_pairing_bot v (z v),
    Filtration2.integratedDegree_eq_integral2 h.fin bot top, filtrationScore, ProjectiveFiltration.degree4, h.extendedDegree_eq_ofReal_integral,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  rfl

theorem indicator_hasFiniteDegreeSteps {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) : HasFiniteDegreeSteps (Filtration2.indicator2 x) where
  fin := (Set.toFinite {⊤, x, ⊥}).subset (Set.range_subset_iff.2 fun a => by rw [Filtration2.step_indicator]; split_ifs <;> simp)
  dg a := by
    rw [Filtration2.step_indicator]
    split_ifs <;> simp [degree_top, degree_bot, hx]

theorem filtrationScore_indicator {x : ApproximableFamily Λ M} (hx : x.degree4 ≠ ∞) : filtrationScore N z (Filtration2.indicator2 x) = familyScore2 N z x := by
  rw [(indicator_hasFiniteDegreeSteps hx).filtrationScore_eq_integratedDegree, Filtration2.integratedDegree_boolIndicator (familyScore_bot N z)]

theorem generated_hasFiniteDegreeSteps (c : SaturatedFiltration M) (f : ℕ) : HasFiniteDegreeSteps (c.generatedFiltration Λ f) where
  fin := Set.Finite.of_finite_image (f := Subtype.val) ((c.fin.image (·.at Λ f)).subset (by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩)) Subtype.val_injective.injOn
  dg a := degree_gen_ne_top f _ (c.deg a)

def finiteDegreeSublattice (Λ : FrobeniusData K) (M : FiniteRankModel.{0} K) : Sublattice (ApproximableFamily Λ M) where
  carrier := {x | x.degree4 ≠ ∞}
  supClosed' _ hx _ hy := (degree_sup_inf_ne_top hx hy).1
  infClosed' _ hx _ hy := (degree_sup_inf_ne_top hx hy).2

theorem HasFiniteDegreeSteps.box (h : HasFiniteDegreeSteps ξ) (h' : HasFiniteDegreeSteps η) :
    HasFiniteDegreeSteps (ξ ⊞₂ η) ∧ filtrationScore N z ξ + filtrationScore N z η ≤ filtrationScore N z (ξ ⊞₂ η) := by
  obtain ⟨le, mem⟩ := Filtration2.integratedDegree_box_ge_sublattice (familyScore2 N z) (finiteDegreeSublattice Λ M) (familyScore_bot N z)
    (fun _ hx _ hy => familyScore_supermodular N z hx hy) h.fin h'.fin h.dg h'.dg
  have simple : HasFiniteDegreeSteps (ξ ⊞₂ η) := ⟨Filtration2.merge_finite_range h.fin h'.fin, mem⟩
  exact ⟨simple, by rwa [h.filtrationScore_eq_integratedDegree, h'.filtrationScore_eq_integratedDegree, simple.filtrationScore_eq_integratedDegree]⟩

theorem HasFiniteDegreeSteps.pushforward2 {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h : HasFiniteDegreeSteps ξ) :
    HasFiniteDegreeSteps (ξ.pushforward2 d) ∧ filtrationScore N z ξ ≤ filtrationScore N (fun v => d.toFiltration3 (z v)) (ξ.pushforward2 d) := by
  have simple : HasFiniteDegreeSteps (ξ.pushforward2 d) :=
    ⟨Filtration2.finite_range_map _ _ _ h.fin, fun a => ne_top_of_le_ne_top (h.dg a) (ApproximableFamily.degree_pushforward_le d _)⟩
  refine ⟨simple, ?_⟩
  rw [h.filtrationScore_eq_integratedDegree, simple.filtrationScore_eq_integratedDegree, ProjectiveFiltration.pushforward2, Filtration2.integratedDegree_map]
  refine Filtration2.integratedDegree_mono h.fin (familyScore_bot N z) ?_ ?_ fun a => familyScore_le_pushforward2 N z d (h.dg a)
  · rw [Filtration2.map_bot_of_val_eq _ (ApproximableFamily.val_pushforward d), familyScore_bot]
  · simp only [ApproximableFamily.pushforward_top, familyScore_top, FiniteRankModel.DimensionPreservingMap.toFiltration3, Filtration2.degree_map2]

theorem continuous_sum_localPairing : Continuous fun ξ : ProjectiveFiltration Λ M => ∑ v ∈ N, localPairing v (z v) ξ :=
  continuous_finsetSum N fun v _ => (LipschitzWith.of_le_add_mul' (norm2 (z v))
    fun ξ η => sub_le_iff_le_add'.1 (local_pairing_sub_le_norm_mul_dist ξ η v (z v))).continuous

theorem finiteDegree_and_score_le_of_tendsto {x : ℕ → ProjectiveFiltration Λ M} {low : ℕ → ℝ} {c : ℝ} (hx : Tendsto x atTop (𝓝 ξ))
    (fin : ∀ n, (x n).HasFiniteDegree2) (hc : Tendsto low atTop (𝓝 c)) (le : ∀ n, low n ≤ filtrationScore N z (x n)) :
    ξ.HasFiniteDegree2 ∧ c ≤ filtrationScore N z ξ := by
  have lim := (((continuous_sum_localPairing N z).tendsto ξ).comp hx).sub hc
  have degree_le_of_approx : ∀ n, (x n).extendedDegree.toReal ≤ ∑ v ∈ N, localPairing v (z v) (x n) - low n := fun n => le_sub_comm.1 (le n)
  have nonneg : ∀ n, 0 ≤ ∑ v ∈ N, localPairing v (z v) (x n) - low n := fun n => ENNReal.toReal_nonneg.trans (degree_le_of_approx n)
  have bound : ξ.extendedDegree ≤ ENNReal.ofReal (∑ v ∈ N, localPairing v (z v) ξ - c) := by
    rw [← (ENNReal.tendsto_ofReal lim).liminf_eq]
    exact (ξ.extendedDegree_le_liminf x hx).trans (liminf_le_liminf (.of_forall fun n =>
      (ENNReal.le_ofReal_iff_toReal_le (fin n) (nonneg n)).2 (degree_le_of_approx n)))
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound,
    le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (ge_of_tendsto' lim nonneg) bound)⟩

def generatedScoreLowerBound (Λ : FrobeniusData K) (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (c : SaturatedFiltration M) : ℝ :=
  ∑ v ∈ N, localPairing v (z v) (c.generatedFiltration Λ f) - c.degree4 / Λ.Q f

theorem generatedScoreLowerBound_le_score (f : ℕ) (c : SaturatedFiltration M) : generatedScoreLowerBound Λ N z f c ≤ filtrationScore N z (c.generatedFiltration Λ f) :=
  sub_le_sub_left (c.generatedFiltration_finite_degree_le f).2 _

theorem exists_generated_score_approx (h : ξ.HasFiniteDegree2) : ∃ (f : ℕ → ℕ) (c : ℕ → SaturatedFiltration M) (low : ℕ → ℝ),
    Tendsto (fun n => (c n).generatedFiltration Λ (f n)) atTop (𝓝 ξ) ∧ Tendsto low atTop (𝓝 (filtrationScore N z ξ)) ∧
      ∀ n, low n ≤ generatedScoreLowerBound Λ N z (f n) (c n) := by
  choose f _ c controlled_approx_of_same_point third_joint_of_generation_and_bounds using fun n : ℕ => ξ.exists_approx_with_degree_bound h (Nat.one_div_pos_of_nat (n := n)) 0
  have lim : Tendsto (fun n => (c n).generatedFiltration Λ (f n)) atTop (𝓝 ξ) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => dist_comm ξ _ ▸ controlled_approx_of_same_point n) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨f, c, _, lim, ?_, fun n => sub_le_sub_left (third_joint_of_generation_and_bounds n) _⟩
  simpa only [add_zero, Function.comp_apply, filtrationScore] using (((continuous_sum_localPairing N z).tendsto ξ).comp lim).sub
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_add ξ.degree4)

theorem finiteDegree_box_and_score_le (h : ξ.HasFiniteDegree2) (h' : η.HasFiniteDegree2) : HasFiniteDegree2 (ξ ⊞₂ η) ∧ filtrationScore N z ξ + filtrationScore N z η ≤ filtrationScore N z (ξ ⊞₂ η) := by
  obtain ⟨f, c, low, lim, affine_height_le_projection_add_const, le⟩ := exists_generated_score_approx N z h
  obtain ⟨f', c', hLowMul, lim', hLow, le'⟩ := exists_generated_score_approx N z h'
  have box := fun n => (generated_hasFiniteDegreeSteps (Λ := Λ) (c n) (f n)).box N z (generated_hasFiniteDegreeSteps (c' n) (f' n))
  exact finiteDegree_and_score_le_of_tendsto N z ((continuous_box.tendsto (ξ, η)).comp (lim.prodMk_nhds lim'))
    (fun n => (box n).1.hasFiniteDegree) (affine_height_le_projection_add_const.add hLow) fun n =>
      (add_le_add ((le n).trans (generatedScoreLowerBound_le_score N z _ _)) ((le' n).trans (generatedScoreLowerBound_le_score N z _ _))).trans (box n).2

theorem finiteDegree_pushforward_and_score_le {M' : FiniteRankModel.{0} K} (d : FiniteRankModel.DimensionPreservingMap M M') (h : ξ.HasFiniteDegree2) :
    (ξ.pushforward2 d).HasFiniteDegree2 ∧ filtrationScore N z ξ ≤ filtrationScore N (fun v => d.toFiltration3 (z v)) (ξ.pushforward2 d) := by
  obtain ⟨f, c, low, lim, affine_height_le_projection_add_const, le⟩ := exists_generated_score_approx N z h
  have inducedMap := fun n => (generated_hasFiniteDegreeSteps (Λ := Λ) (c n) (f n)).pushforward2 N z d
  exact finiteDegree_and_score_le_of_tendsto N _ (((Filtration2.lipschitz_map _ _ _).continuous.tendsto ξ).comp lim)
    (fun n => (inducedMap n).1.hasFiniteDegree) affine_height_le_projection_add_const fun n => ((le n).trans (generatedScoreLowerBound_le_score N z _ _)).trans (inducedMap n).2

end FiltrationScoreEstimates
end LocalModels
end AuxiliaryTheory
