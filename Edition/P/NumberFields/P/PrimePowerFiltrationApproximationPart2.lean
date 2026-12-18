/- Reading edition
Uses closed approximation sets and distance estimates to establish existence and
uniqueness of filtration limits under errors decaying as inverse prime powers.
-/

import P.NumberFields.W.WittOrbitAndFrameEstimateAssemblyPart2

open Filter Topology
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels

namespace FiltrationApproximationLaws
variable {L : Type} [CompleteValuedLattice L]

theorem dist_le_sqrt_of_rel_le {x y : Filtration2 L} {δ : ℝ} (hδ : 0 ≤ δ) (h : ControlledApprox x y δ) : dist x y ≤ δ * √(mass2 L) :=
  Filtration2.dist_le_of_le_translate hδ (fun a => h.1 a) fun a => h.2 a

theorem isClosed_controlled_approx (x : Filtration2 L) (δ : ℝ) : IsClosed {z : Filtration2 L | ControlledApprox x z δ} := by
  have eq : {z : Filtration2 L | ControlledApprox x z δ} = {z | x.translate2 (-δ) ≤ z} ∩ {z | z ≤ x.translate2 δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [Filtration2.step_translate, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [Filtration2.step_translate, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (Filtration2.isClosed_le2.preimage (continuous_const.prodMk continuous_id)).inter
    (Filtration2.isClosed_le2.preimage (continuous_id.prodMk continuous_const))

theorem tendsto_const_div_prime_pow (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem eq_of_eventual_prime_pow_approx (p : ℕ) [Fact p.Prime] {y y' : Filtration2 L} {c : ℝ}
    (h : ∀ᶠ D in atTop, ControlledApprox y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendsto_const_div_prime_pow p |c|).mul_const √(mass2 L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact dist_le_sqrt_of_rel_le (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end FiltrationApproximationLaws

open FiltrationApproximationLaws in
theorem filtration_approximation_laws : FiltrationApproximationLaws := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have hXCauchy : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendsto_const_div_prime_pow p |c|).mul_const √(mass2 (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (dist_le_sqrt_of_rel_le (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := Filtration2.filtration_completeSpace (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hXCauchy
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (isClosed_controlled_approx (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine eq_of_eventual_prime_pow_approx p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := dist_le_sqrt_of_rel_le hc h
    rwa [show mass2 (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end ArithmeticCore.NumberFields
