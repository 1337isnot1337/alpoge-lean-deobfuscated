/- Reading edition
Shows the score gap vanishes at level one for the zero filtration profile under the
adaptedness hypothesis at the origin.
-/

module

public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.B.BaseCaseKernelVanishing

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter.GapZeroProfile

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone ZetaTheory.GridApproximation.Scatter
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem gap_zero_profile_eq_zero {k : ℕ} (E : h.ExpansionData k) (h₀ : E.IsAdapted (0, 1)) : normalizedDegreeScoreDiff h E (fun _ => (0 : h.W.M.F)) 1 = 0 := by
  classical
  have hV : stepTensor2 h (fun _ => (0 : h.W.M.F)) 1 =
      LocalModels.productSub fun p : Fin k × Fin (2 * 1) => if (p.2 : ℕ) = 0 then ⊥ else ⊤ := by
    unfold stepTensor2
    congr 1
    funext p
    rw [Filtration2.zero_step]
    have := p.2.isLt
    rcases Nat.lt_or_ge (p.2 : ℕ) 1 with h1 | h1
    · have h2 : (p.2 : ℕ) = 0 := by omega
      rw [if_pos h2, if_neg]
      rw [h2]; norm_num
    · have h2 : (p.2 : ℕ) = 1 := by omega
      rw [if_neg (show ¬ ((p.2 : ℕ) = 0) by omega), if_pos]
      rw [h2]; norm_num
  have hG : expansionComap h E (fun _ => (0 : h.W.M.F)) 1 =
      LocalModels.productSub fun m : Fin (expansionSize k 1) => if (m : ℕ) < k then ⊤ else ⊥ := by
    apply SubmoduleModel.Sub.ext
    intro x
    rw [expansionComap, indicatorWeight, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_comap2, arithmeticAction_comp_apply, hV, LocalModels.mem_sigmaTensor_iff, LocalModels.mem_sigmaTensor_iff]
    constructor
    · intro hx m
      split_ifs with hm
      · exact SubmoduleModel.Sub.mem_top2 _
      · rw [SubmoduleModel.Sub.mem_bot2]
        funext u
        refine BaseCaseKernel.eq_zero_of_power_relations E h₀ x (fun v => ?_) m (not_lt.1 hm)
        have h0 := hx (v, ⟨0, by omega⟩)
        rw [if_pos rfl, SubmoduleModel.Sub.mem_bot2] at h0
        have hAtUnit := congrFun h0 ()
        rw [arithmeticAction_apply, Pi.zero_apply] at hAtUnit
        refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) hAtUnit
        split_ifs with h1
        · rw [BaseCaseKernel.baseEntry_low_eq_zero E v _ rfl m' h1]
        · rw [BaseCaseKernel.baseEntry_high_eq_pow E v _ rfl m' (not_lt.1 h1)]
    · intro hx p
      obtain ⟨v, i⟩ := p
      split_ifs with hp
      · rw [SubmoduleModel.Sub.mem_bot2]
        funext u
        rw [arithmeticAction_apply]
        refine Finset.sum_eq_zero fun m' _ => ?_
        by_cases h1 : (m' : ℕ) < k
        · rw [BaseCaseKernel.baseEntry_low_eq_zero E v i hp m' h1, _root_.zero_smul]
        · have hm' := hx m'
          rw [if_neg h1, SubmoduleModel.Sub.mem_bot2] at hm'
          rw [congrFun hm' (), Pi.zero_apply, _root_.smul_zero]
      · exact SubmoduleModel.Sub.mem_top2 _
  have hGeneratedTop : h.W.Generated (⊤ : h.W.M.Sub Unit) := SubmoduleModel.Generated.gen h.W.top_mem_basicSubs
  have hGeneratedBot : h.W.Generated (⊥ : h.W.M.Sub Unit) := SubmoduleModel.Generated.bot Unit
  unfold normalizedDegreeScoreDiff
  rw [hG, hV, h.score_sigmaTensor_eq_sum _ (fun m => by split_ifs; exacts [hGeneratedTop, hGeneratedBot]),
    h.score_sigmaTensor_eq_sum _ (fun p => by split_ifs; exacts [hGeneratedBot, hGeneratedTop])]
  simp only [apply_ite h.normalizedDegreeScore, h.score_top, h.score_bot, ite_self, Finset.sum_const_zero, sub_zero]

end ZetaTheory.GridApproximation.Scatter.GapZeroProfile
