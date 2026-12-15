/- Reading edition
Expresses limiting filtration steps as infima of shifted approximating steps to prove that
geometric limits preserve grading cancellation and the orbit condition.
-/

import P.NumberFields.W.WittOrbitLineExtensionConditionsPart2

open Filter Topology
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem cellSplit_iInf (n : GradingRep M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.IsCellSplit (S i)) :
    n.IsCellSplit (⨅ i, S i) := by
  obtain ⟨C, -, -, hC⟩ := n.exists_cellDecomposition
  refine (hC _).1 (cellSplit_of_stab fun E _ => ?_)
  refine le_iInf fun i => (SubmoduleModel.Sub.map_end_mono _ (iInf_le S i)).trans ?_
  exact stab_funCalc ((hC (S i)).2 (h i)) _

private theorem step_eq_iInf_of_tendsto {L : Type} [CompleteValuedLattice L] (z : ℕ → Filtration2 L) (w : Filtration2 L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (controlled_approx_of_same_point : ∀ D, ControlledApprox (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (controlled_approx_of_same_point D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((controlled_approx_of_same_point D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem cancelsOnSteps_of_limit {p : ℕ} (hp : 1 < p) (n : GradingRep M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.CancelsOnSteps (z D)) (lim : HasGeometricApproximation p z w) : n.CancelsOnSteps w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, hD0⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have controlled_approx_of_same_point : ∀ D, ControlledApprox (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (hD0 _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [step_eq_iInf_of_tendsto (fun D => z (D + D₀)) w _ he controlled_approx_of_same_point a]
  exact cellSplit_iInf n _ fun D => hz (D + D₀) _

theorem over_closed_under_limits : OverClosedUnderLimits := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact cancelsOnSteps_of_limit (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (approx_mapFilt_iff h).2 hD⟩

end ArithmeticCore.NumberFields.AuxiliaryEstimates.ProjectiveLineIndex
