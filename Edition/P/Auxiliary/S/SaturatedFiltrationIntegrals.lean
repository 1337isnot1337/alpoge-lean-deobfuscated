/- Reading edition
Collects auxiliary results for saturated filtrations, including integrability of step
functions minus a cutoff, a Gram pairing integral formula, symmetry of the generic inner
product and a square-root bound.
-/

module
public import P.Auxiliary.S.SaturatedFiltrationLocalPairing
import P.Auxiliary.F.FiltrationIntegralLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
namespace DataLemmas
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem gram_indicator_add_eq_dim_sum {z : M.F} {R : ℕ} (h : IsIntegerStep z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    pairing2 (Filtration2.indicator2 S) z + (n - R) * FiniteRankModel.size2 S = ∑ i ∈ Finset.range n, FiniteRankModel.size2 (M := M) (S ⊓ z.step (R - i)) := by
  have top : ∀ i ∈ Finset.Ico (2 * R) n, FiniteRankModel.size2 (M := M) (S ⊓ z.step (R - i)) = FiniteRankModel.size2 S := fun i hi => by
    have hi : (2 * R : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.1 hi).1
    have le := z.anti (show (R : ℝ) - i ≤ -R by linarith)
    rw [h.2.1] at le
    rw [top_unique le, inf_top_eq]
  rw [← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_congr rfl top, Finset.sum_const, Nat.card_Ico,
    nsmul_eq_mul, ← h.inner_indicator_add_eq_step_sum S, Nat.cast_sub hn]
  push_cast; ring

theorem sum_prefix_eq_weighted_sum (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Finset.sum_range_succ, Nat.cast_succ, add_sub_right_comm, add_mul, one_mul,
      Finset.sum_add_distrib]
    ring

theorem le_const_top (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const ⊤ :=
  SaturatedFamily.le_iff_pointwise.2 fun _ => by simp [SaturatedFamily.const_top_apply]
theorem const_bot_le (𝔟 : SaturatedFamily M) : SaturatedFamily.const ⊥ ≤ 𝔟 :=
  SaturatedFamily.le_iff_pointwise.2 fun _ => by simp [SaturatedFamily.const_bot_apply]
private theorem ite_nonpos_ae_eq_ite_neg (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [show ∀ᵐ a : ℝ, a ≠ 0 by rw [ae_iff]; simp] with a ha
  simp only [le_iff_lt_or_eq, ha, or_false]

theorem integrable_step (c : SaturatedFiltration M) (χ : SaturatedFamily M → ℝ) (h₀ : χ (SaturatedFamily.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (SaturatedFamily.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨⟨lo, hlo⟩, ⟨hi, hhi⟩⟩ := And.intro c.low c.high
  have int := integrable_comp_of_eventually_const c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => le_antisymm (le_const_top _) (hlo ▸ c.anti ha))
    (fun a ha => le_antisymm (hhi ▸ c.anti ha) (const_bot_le _)) χ h₀
  exact h₁ ▸ int.congr (EventuallyEq.rfl.sub (ite_nonpos_ae_eq_ite_neg _))

theorem inner_eq_integral_centered_step {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) :
    Integrable (fun a => pairing2 (Filtration2.indicator2 (x.step a)) y - if a < 0 then y.mean2 else 0) ∧
      pairing2 x y = ∫ a, (pairing2 (Filtration2.indicator2 (x.step a)) y - if a < 0 then y.mean2 else 0) := by
  have e := EventuallyEq.rfl.sub (ite_nonpos_ae_eq_ite_neg y.mean2) (f := fun a => pairing2 (Filtration2.indicator2 (x.step a)) y)
  exact ⟨(Filtration2.integrable_centered_inner_step x y).congr e, (Filtration2.inner_eq_integral_centered_step x y).trans (integral_congr_ae e)⟩

theorem truncated_local_pairing_const {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStep z R)
    (S : M.Sub Unit) : (SaturatedFamily.const S).truncatedLocalPairing g z R = pairing2 (Filtration2.indicator2 S) z := by
  rw [SaturatedFamily.truncatedLocalPairing, SaturatedFamily.jet_const S hg, jetStepSpace, sigmaTensor_inf, rank_sigmaTensor, SaturatedFamily.growthRate_const,
    Fin.sum_univ_eq_sum_range (fun i => FiniteRankModel.size2 (M := M) (S ⊓ z.step (R - i)))]
  linarith [hz.inner_indicator_add_eq_step_sum S]

theorem generic_inner_comm (c c' : SaturatedFiltration M) : c.genericInner c' = c'.genericInner c := by
  simp only [SaturatedFiltration.genericInner, inner_comm]

theorem sqrt_le_of_mul_bound {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! hlt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 (hC.trans_lt hlt)).le]

end DataLemmas
end LocalModels
end AuxiliaryTheory
