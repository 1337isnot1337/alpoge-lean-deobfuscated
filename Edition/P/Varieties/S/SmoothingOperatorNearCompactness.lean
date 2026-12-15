/- Reading edition
Builds Lipschitz chart-local operators with norm control and uses mollification of
compactly supported data to show the smoothing construction is nearly compact.
-/

import P.Varieties.A.AnalyticOperatorModelAxiomBundle
import P.Varieties.O.OperatorCompactnessEstimates

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.OperatorModel
open MeasureTheory

theorem OperatorCompactnessEstimates.exists_cutoff_section_bound (c₀ : ChartAnalysisLaws) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : FormFiberModel n V}
    {Z : KahlerManifold n} (K : SectionHilbertModel G Z) {c : ComplexChart n Z.M} {A : Set (E n)} {χ κ : E n → ℝ} {ε : ℝ} (hSmall35 : IsOrientedSmoothChart c) (sub : A ⊆ c.target)
    (t : IsTestFunction A χ) (hκ : isRadialMollifier κ) (ε0 : 0 < ε) : ∃ (T : E n → K.S →L[ℂ] V) (C D : ℝ), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ u y y', ‖T y u - T y' u‖ ≤ C * ‖u‖ * dist y y') ∧ ∀ u (B : ℝ), 0 ≤ B → (∀ y ∈ A, ‖T y u‖ ≤ B) →
        ∃ s, K.ι s = chartConjugate G c (fun y => χ y • 1) (mollify2 κ ε) (fun y => χ y • 1) (K.ι u) ∧ ‖s‖ ≤ D * B := by
  obtain ⟨-, -, r1, r2⟩ := c₀.D2 n V G Z
  obtain ⟨C₁, p₁, h₁⟩ := (c₀.PointwiseNormEstimates n V G Z K).2.2.1 c A hSmall35 t.1 sub
  obtain ⟨C₂, h₂⟩ := (c₀.E6 n V G κ hκ).2 ε ε0
  obtain ⟨_, h₃⟩ := c₀.integralEstimate.2 n V G κ hκ
  obtain ⟨M, hM⟩ := t.1.exists_bound_of_continuousOn t.2.1.continuous.continuousOn
  have d := fun u => fun y hy => ((r1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c hSmall35 y hy).1
  have hRepMem : ∀ u, IsTestFunction A fun y => χ y • G.rep (K.ι u) c y := fun u =>
    (c₀.SmoothBump.2 n V A c.target _ t.1 c.open_target sub fun y hy => (d u y hy).contDiffWithinAt).2 ℝ V
      (ContinuousLinearMap.lsmul ℝ ℝ) χ t
  have hRepBound : ∀ u, C₂ * l2Norm (fun y => χ y • G.rep (K.ι u) c y) ≤ |C₂| * Real.sqrt (M ^ 2 * C₁) * ‖u‖ := fun u => by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (OperatorCompactnessEstimates.sqrt_integral_norm_sq_le t.1 t.2.2 hM (fun y hy => (d u y (sub hy)).continuousAt.norm.continuousWithinAt)
      (fun _ _ => le_rfl) p₁ (norm_nonneg u) (h₁ u).1) (Real.sqrt_nonneg _) (abs_nonneg _)
  choose T hT using fun y => OperatorCompactnessEstimates.exists_clm_of_bounded (fun u => mollify2 κ ε (fun y => χ y • G.rep (K.ι u) c y) y) (fun a u u' => by
    refine Eq.trans (congrArg (mollify2 κ ε · y) (funext fun z => ?_))
      (congrFun ((h₃ ε ε0 A _ (hRepMem u)).2.2.2.2.2.2.2 A _ a (hRepMem u')).1 y)
    simp only [FormFiberModel.rep, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (χ z) a])
    fun u => ((h₂ A _ (hRepMem u)).2 y).1.trans (hRepBound u)
  refine ⟨T, _, C₁ * Real.sqrt (M ^ 2 * volume.real A), mul_nonneg (abs_nonneg C₂) (Real.sqrt_nonneg (M ^ 2 * C₁)),
    mul_nonneg p₁ (Real.sqrt_nonneg _), fun u y y' => ?_, fun u B hBNonneg12 hB => ?_⟩
  · rw [hT, hT]
    exact OperatorCompactnessEstimates.norm_sub_le_of_fderiv_bound (h₃ ε ε0 A _ (hRepMem u)).1.2.1 (fun z => ((h₂ A _ (hRepMem u)).2 z).2.trans (hRepBound u)) y y'
  · have tg : IsTestFunction A fun y => χ y • mollify2 κ ε (fun y => χ y • G.rep (K.ι u) c y) y :=
      ⟨t.1, t.2.1.smul (h₃ ε ε0 A _ (hRepMem u)).1.2.1, fun y hy => by simp only [t.2.2 y hy, zero_smul]⟩
    obtain ⟨s, hs⟩ := (K.range _).2 (r2 c A _ hSmall35 sub tg).1
    refine ⟨s, hs, ((h₁ s).2 _ tg hs).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (OperatorCompactnessEstimates.sqrt_integral_norm_sq_le t.1 t.2.2 hM continuousOn_const (fun y hy => (congrArg norm (hT y u)).ge.trans (hB y hy))
      measureReal_nonneg hBNonneg12 (OperatorCompactnessEstimates.setIntegral_const_sq_le A B)) p₁

theorem smoothing_nearly_compact_holds : ChartAnalysisLaws → smoothingNearlyCompact := by
  intro c₀ n V _ _ _ G Z K m c A χ κ J hp hκ hParam k δ δ0
  choose T C D C0 hDNonneg11 norm_sub_le_of_fderiv_bound h using fun l => OperatorCompactnessEstimates.exists_cutoff_section_bound c₀ K ((c₀.D1 n Z).1 _ (hp.holomorphic l)).1 (hp.sub l) (hp.test l) hκ
    (Nat.one_div_pos_of_nat (n := k))
  refine OperatorCompactnessEstimates.exists_finite_rank_approx (fun l => (hp.test l).1) T C0 norm_sub_le_of_fderiv_bound (p := fun u => ‖J k u‖) (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hDNonneg11 l)
    (fun u B hBNonneg12 hB => ?_) δ0
  choose s hs b using fun l => h l u B hBNonneg12 (hB l)
  have e : J k u = ∑ l, s l := K.inj (by rw [hParam, map_sum]; exact Finset.sum_congr rfl fun l _ => (hs l).symm)
  rw [e, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun l _ => b l

end ProjectiveVarieties2.OperatorModel
