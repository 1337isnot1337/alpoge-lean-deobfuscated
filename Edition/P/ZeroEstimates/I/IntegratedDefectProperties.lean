/- Reading edition
Proves integrability of step-valued functions vanishing at extreme constant families and
deduces integrability, nonnegativity, and monotonicity in the order parameter for
integrated jet defects along saturated filtrations.
-/

module
public import P.ZeroEstimates.R.ReductionJetDefectProperties

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem integrable_step_of_finite_range {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (c : SaturatedFiltration M) (f : SaturatedFamily M → ℝ) (htop : f (SaturatedFamily.const ⊤) = 0)
    (hbot : f (SaturatedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have hLeTop : ∀ 𝔟 : SaturatedFamily M, 𝔟 ≤ SaturatedFamily.const ⊤ := fun 𝔟 =>
    SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_top_apply]; exact le_top
  have hBotLe : ∀ 𝔟 : SaturatedFamily M, SaturatedFamily.const ⊥ ≤ 𝔟 := fun 𝔟 =>
    SaturatedFamily.le_iff_pointwise.2 fun e => by rw [SaturatedFamily.const_bot_apply]; exact bot_le
  have hStepZeroOutside : ∀ a, a ∉ Set.Icc lo hi → f (c.step a) = 0 := by
    intro a ha
    rcases not_and_or.1 ha with h | h
    · have : c.step a = SaturatedFamily.const ⊤ :=
        le_antisymm (hLeTop _) (hlo ▸ c.anti (le_of_lt (not_le.1 h)))
      rw [this, htop]
    · have : c.step a = SaturatedFamily.const ⊥ :=
        le_antisymm (hhi ▸ c.anti (le_of_lt (not_le.1 h))) (hBotLe _)
      rw [this, hbot]
  have hmeas : Measurable fun a => f (c.step a) := by
    intro s _
    have hpre : (fun a => f (c.step a)) ⁻¹' s =
        ⋃ 𝔟 ∈ Set.range c.step ∩ f ⁻¹' s, c.step ⁻¹' {𝔟} := by
      ext a
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff,
        exists_prop]
      exact ⟨fun h => ⟨c.step a, ⟨⟨a, rfl⟩, h⟩, rfl⟩, fun ⟨_, ⟨_, h⟩, rfl⟩ => h⟩
    rw [hpre]
    refine Set.Finite.measurableSet_biUnion (c.fin.subset Set.inter_subset_left) fun 𝔟 _ => ?_
    refine Set.OrdConnected.measurableSet ⟨fun x hx y hy z hz => ?_⟩
    exact le_antisymm (hx ▸ c.anti hz.1) (hy ▸ c.anti hz.2)
  obtain ⟨C, hC⟩ := ((c.fin.image fun 𝔟 => |f 𝔟|).bddAbove)
  have hbound : ∀ a, |f (c.step a)| ≤ C := fun a => hC ⟨c.step a, ⟨a, rfl⟩, rfl⟩
  have hg : MeasureTheory.Integrable ((Set.Icc lo hi).indicator fun _ => C) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine hg.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ Set.Icc lo hi
  · rw [Set.indicator_of_mem ha, Real.norm_eq_abs]
    exact hbound a
  · rw [Set.indicator_of_notMem ha, hStepZeroOutside a ha, norm_zero]

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem integrable_jetDefect (c : SaturatedFiltration M) (x : OnePoint (algClosureZMod P)) (q : ℕ) :
    MeasureTheory.Integrable fun a => Z.localDefect2 (c.step a) x q :=
  integrable_step_of_finite_range c (fun 𝔟 => Z.localDefect2 𝔟 x q) (Z.local_defect_const_top x q) (Z.local_defect_const_bot x q)

theorem integratedDefect_nonneg (c : SaturatedFiltration M) (x : OnePoint (algClosureZMod P)) (q : ℕ) : 0 ≤ Z.filtrationDefect c x q :=
  MeasureTheory.integral_nonneg fun a => Z.local_defect_nonneg (c.deg a) x q

theorem filtration_defect_monotone (c : SaturatedFiltration M) (x : OnePoint (algClosureZMod P)) : Monotone fun q => Z.filtrationDefect c x q := fun _ _ hqLe =>
  MeasureTheory.integral_mono (Z.integrable_jetDefect c x _) (Z.integrable_jetDefect c x _)
    fun a => Z.local_defect_monotone (c.deg a) x hqLe

end ReductionData6

end ZeroEstimates.Field
