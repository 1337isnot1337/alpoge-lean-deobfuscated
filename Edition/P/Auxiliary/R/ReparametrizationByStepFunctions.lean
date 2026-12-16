/- Reading edition
Approximates stepSum by rampSum to bound ⨅ t, dist (x ⊞₂ t • V) (y ⊞₂ t • V) via
stepSum reparametrization. Proves step comparability for admissible comp φ V and
for x ⊞₂ comp (stepSum s (2 * A)) V when SupportedIn x A and g ∈ s.
-/

module

public import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone
variable {L : Type*} [CompleteValuedLattice L]

theorem MonotoneWithLinearGrowth.of_abs_le {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (h : ∀ a, |φ a| ≤ C) : MonotoneWithLinearGrowth φ :=
  ⟨mono, C, fun a => (h a).trans (le_mul_of_one_le_right ((abs_nonneg _).trans (h a)) (by simp))⟩

theorem admissible_mul_const (t : ℝ≥0) : MonotoneWithLinearGrowth fun a => (t : ℝ) * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by simp) t.2⟩

theorem box_smul_add (x V : Filtration2 L) (s t : ℝ≥0) : x ⊞₂ s • V ⊞₂ t • V = x ⊞₂ (s + t) • V := by
  have e : ((fun a => (t : ℝ) * a) + fun a => (s : ℝ) * a) = fun a => ((s + t : ℝ≥0) : ℝ) * a := by
    funext a; simp only [Pi.add_apply, NNReal.coe_add]; ring
  rw [box_comm, box_comm x, box_comm x, smul_eq_comp t (admissible_mul_const t), smul_eq_comp s (admissible_mul_const s),
    box_comp_box_comp _ _ _ _ (e ▸ admissible_mul_const (s + t)), smul_eq_comp (s + t) (admissible_mul_const _)]
  simp only [e]

theorem dist_box_smul_le {φ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) {K : ℝ≥0} (h : Monotone fun a => K * a - φ a) (V x y : Filtration2 L) :
    dist (x ⊞₂ K • V) (y ⊞₂ K • V) ≤ dist (x ⊞₂ comp φ hφ V) (y ⊞₂ comp φ hφ V) := by
  have hρ : MonotoneWithLinearGrowth fun a => K * a - φ a := by
    obtain ⟨C, hC⟩ := hφ.linear_growth
    obtain ⟨C', hC'⟩ := (admissible_mul_const K).linear_growth
    exact ⟨h, C' + C, fun a => (abs_sub _ _).trans (by linarith [hC a, hC' a])⟩
  have e : (fun a => K * a - φ a) + φ = fun a => (K : ℝ) * a := by funext a; simp
  have split : ∀ z : Filtration2 L, z ⊞₂ K • V = comp _ hρ V ⊞₂ (z ⊞₂ comp φ hφ V) := fun z => by
    rw [box_comm z (comp φ hφ V), box_comp_box_comp _ _ _ _ (e ▸ admissible_mul_const K), box_comm z,
      smul_eq_comp K (admissible_mul_const K)]
    simp only [e]
  rw [split x, split y]
  simpa only [dist_self, zero_add] using dist_box_le_add_dist (comp _ hρ V) _ (comp _ hρ V) _

def stepSum (s : Finset ℝ) (ρ : ℝ≥0) (a : ℝ) : ℝ := ∑ g ∈ s, if g ≤ a then (ρ : ℝ) else 0
def rampSum (s : Finset ℝ) (ρ : ℝ≥0) (n : ℕ) (a : ℝ) : ℝ := ∑ g ∈ s, ρ * max 0 (min 1 (n * (a - g) + 1))

variable (s : Finset ℝ) (ρ : ℝ≥0)

theorem stepSum_monotone : Monotone (stepSum s ρ) := fun a b h => Finset.sum_le_sum fun g _ => by
  split_ifs with h₁ h₂ <;> first | rfl | exact absurd (h₁.trans h) h₂ | exact ρ.2

theorem abs_stepSum_le (a : ℝ) : |stepSum s ρ a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  split_ifs <;> simp

theorem admissible_stepSum : MonotoneWithLinearGrowth (stepSum s ρ) := .of_abs_le (stepSum_monotone s ρ) (abs_stepSum_le s ρ)

theorem stepSum_add_le {g a : ℝ} (hg : g ∈ s) (h : a < g) : stepSum s ρ a + ρ ≤ stepSum s ρ g := by
  classical
  rw [stepSum, stepSum, ← Finset.add_sum_erase s _ hg, ← Finset.add_sum_erase s _ hg, ite_eq_right h.not_ge,
    ite_eq_left le_rfl]
  have := stepSum_monotone (s.erase g) ρ h.le
  simp only [stepSum] at this
  linarith

theorem abs_rampSum_le (n : ℕ) (a : ℝ) : |rampSum s ρ n a| ≤ s.card * ρ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ) fun g _ => ?_).trans_eq (by simp))
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right ρ.2 (max_le zero_le_one (min_le_left _ _))

theorem admissible_rampSum (n : ℕ) : MonotoneWithLinearGrowth (rampSum s ρ n) :=
  .of_abs_le (fun a b h => Finset.sum_le_sum fun g _ => by gcongr) (abs_rampSum_le s ρ n)

theorem linear_sub_rampSum_monotone (n : ℕ) : Monotone fun a => ((s.card * (ρ * n) : ℝ≥0) : ℝ) * a - rampSum s ρ n a := by
  intro a b h
  have clampUnit : ∀ u v : ℝ, u ≤ v → max 0 (min 1 v) - max 0 (min 1 u) ≤ v - u := fun u v huv => by
    simp only [max_def, min_def]; split_ifs <;> linarith
  have : rampSum s ρ n b - rampSum s ρ n a ≤ ∑ _g ∈ s, (ρ : ℝ) * (n * (b - a)) := by
    rw [rampSum, rampSum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left ((clampUnit _ _ (by gcongr)).trans_eq (by ring)) ρ.2
  simp only [Finset.sum_const, nsmul_eq_mul] at this
  push_cast
  linarith

theorem tendsto_rampSum (a : ℝ) : Tendsto (fun n => rampSum s ρ n a) atTop (𝓝 (stepSum s ρ a)) := by
  refine tendsto_finsetSum s fun g _ => tendsto_const_nhds.congr' ?_
  split_ifs with h
  · refine .of_forall fun n => ?_
    have : (0 : ℝ) ≤ n * (a - g) := by have := sub_nonneg.2 h; positivity
    simp only
    rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
  · have neg : a - g < 0 := by linarith
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg neg).eventually_le_atBot (-1)] with n hn
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]

theorem tendsto_comp_rampSum (V : Filtration2 L) :
    Tendsto (fun n => comp _ (admissible_rampSum s ρ n) V) atTop (𝓝 (comp _ (admissible_stepSum s ρ) V)) := by
  have lim : Tendsto (fun n => ∫ a, (rampSum s ρ n a - stepSum s ρ a) ^ 2 ∂V.marginalMeasure) atTop (𝓝 (∫ _, (0 : ℝ) ∂V.marginalMeasure)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * (s.card * ρ)) ^ 2) (fun n => ?_)
      (integrable_const _) (fun n => .of_forall fun a => ?_) (.of_forall fun a => ?_)
    · exact (((admissible_rampSum s ρ n).mono.measurable.sub (stepSum_monotone s ρ).measurable).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (by linarith [abs_rampSum_le s ρ n a, abs_stepSum_le s ρ a])) 2
    · simpa using ((tendsto_rampSum s ρ a).sub_const (stepSum s ρ a)).pow 2
  refine tendsto_iff_dist_tendsto_zero.2 ?_
  simp only [← dist_comp_sq _ _ (admissible_rampSum s ρ _) (admissible_stepSum s ρ), integral_zero] at lim
  simpa only [Real.sqrt_sq dist_nonneg, Real.sqrt_zero] using lim.sqrt

private theorem _root_.Filter.Tendsto.tendsto_box_left {X : Type*} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {W : ℕ → X}
    {W₀ : X} (h : Tendsto W atTop (𝓝 W₀)) (z : X) : Tendsto (fun n => z ⊞₂ W n) atTop (𝓝 (z ⊞₂ W₀)) :=
  ((continuous_box.comp (Continuous.prodMk_right z)).tendsto W₀).comp h

theorem iInf_dist_le_dist_comp_stepSum (V x y : Filtration2 L) : ⨅ t : ℝ≥0, dist (x ⊞₂ t • V) (y ⊞₂ t • V) ≤
    dist (x ⊞₂ comp _ (admissible_stepSum s ρ) V) (y ⊞₂ comp _ (admissible_stepSum s ρ) V) := by
  refine ge_of_tendsto' (((tendsto_comp_rampSum s ρ V).tendsto_box_left x).dist ((tendsto_comp_rampSum s ρ V).tendsto_box_left y))
    fun n => ?_
  exact ciInf_le_of_le ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ _
    (dist_box_smul_le _ (linear_sub_rampSum_monotone s ρ n) V x y)

theorem step_le_comp_step {φ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (V : Filtration2 L) (g : ℝ) : V.step g ≤ (comp φ hφ V).step (φ g) :=
  le_iSup₂_of_le (f := fun b (_ : b ∈ {b | φ g ≤ φ b}) => V.step b) g (le_refl (φ g)) le_rfl

theorem comp_step_le_step {φ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (V : Filtration2 L) {g a : ℝ} (h : ∀ b < g, φ b < a) :
    (comp φ hφ V).step a ≤ V.step g :=
  iSup₂_le fun b hb => V.anti (not_lt.1 fun l => (h b l).not_ge hb)

theorem step_comparable {φ : ℝ → ℝ} (hφ : MonotoneWithLinearGrowth φ) (V : Filtration2 L) (g a : ℝ) :
    V.step g ≤ (comp φ hφ V).step a ∨ (comp φ hφ V).step a ≤ V.step g :=
  (le_or_gt a (φ g)).imp (fun h => (step_le_comp_step hφ V g).trans ((comp φ hφ V).anti h))
    fun h => comp_step_le_step hφ V fun _ hb => (hφ.mono hb.le).trans_lt h

theorem box_step_comparable {x Z : Filtration2 L} {A α β : ℝ} (hx : SupportedIn x A) {c : L} (hβ : c ≤ Z.step β)
    (hα : ∀ a > α, Z.step a ≤ c) (hGapLe : α + 2 * A ≤ β) (t : ℝ) : c ≤ (x ⊞₂ Z).step t ∨ (x ⊞₂ Z).step t ≤ c := by
  refine (le_or_gt t (-A + β)).imp (fun h => ?_) fun h => ?_
  · refine le_trans ?_ ((inf_step_le_box_step_add x Z (-A) β).trans ((x ⊞₂ Z).anti h))
    rwa [hx.low _ le_rfl, top_inf_eq]
  · obtain ⟨t', h₁, h₂⟩ := exists_between h
    rw [box_step_eq_iInf_iSup_inf]
    refine iInf₂_le_of_le t' h₂ (iSup_le fun a => ?_)
    rcases le_or_gt a A with ha | ha
    · exact inf_le_right.trans (hα _ (by linarith))
    · rw [hx.high a ha, bot_inf_eq]; exact bot_le

theorem step_comparable_box_stepSum {x : Filtration2 L} {A : ℝ≥0} (hx : SupportedIn x A) (V : Filtration2 L) {g : ℝ} (hg : g ∈ s) (t : ℝ) :
    V.step g ≤ (x ⊞₂ comp _ (admissible_stepSum s (2 * A)) V).step t ∨
      (x ⊞₂ comp _ (admissible_stepSum s (2 * A)) V).step t ≤ V.step g := by
  refine box_step_comparable hx (α := stepSum s (2 * A) g - 2 * A) (step_le_comp_step _ V g)
    (fun a ha => comp_step_le_step _ V fun b hb => ?_) (by simp) t
  have := stepSum_add_le s (2 * A) hg hb
  push_cast at this
  linarith
end Filtration2

end AuxiliaryTheory
