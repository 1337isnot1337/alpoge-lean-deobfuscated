/- Reading edition
Proves pairwise chart-matrix independence for finite point sets and integrability along
saturated filtrations vanishing on constant families, then bounds reduced degrees plus
finite sums of jet defects by the original family and filtration degrees.
-/

module
public import P.ZeroEstimates.I.IntegratedDefectProperties

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem pairwise_chartMatrix_det_ne_zero {K : Type} [Field K] (V : Finset (OnePoint K)) : Pairwise fun v w : Fin V.card =>
    chartMatrix (V.equivFin.symm v).1 0 0 * chartMatrix (V.equivFin.symm w).1 0 1 ≠
      chartMatrix (V.equivFin.symm v).1 0 1 * chartMatrix (V.equivFin.symm w).1 0 0 := by
  intro v w hvw
  have hFstNe : (V.equivFin.symm v).1 ≠ (V.equivFin.symm w).1 := fun h =>
    hvw (V.equivFin.symm.injective (Subtype.ext h))
  generalize (V.equivFin.symm v).1 = s at hFstNe ⊢
  generalize (V.equivFin.symm w).1 = t at hFstNe ⊢
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp_all [chartMatrix, eq_comm]

theorem integrable_step_of_const_zero {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (c : SaturatedFiltration M) (f : SaturatedFamily M → ℝ)
    (htop : f (SaturatedFamily.const ⊤) = 0) (hbot : f (SaturatedFamily.const ⊥) = 0) : MeasureTheory.Integrable fun a => f (c.step a) := by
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

theorem degree_add_sum_local_defect_le {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (V : Finset (OnePoint (algClosureZMod P))) (q : ℕ) :
    (Z.reducedSaturatedFamily 𝔟).degree4 + ∑ x ∈ V, Z.localDefect2 𝔟 x q ≤ 𝔟.degree4 := by
  classical
  obtain ⟨hfd, hrk, -, hsub⟩ := Z.reduced_saturated_family_spec h
  have hDetNeZero : ∀ s : OnePoint (algClosureZMod P), (chartMatrix s).det ≠ 0 := fun s => by
    rw [det_chartMatrix]; exact one_ne_zero
  set Q : ℕ := ∑ _i : Fin V.card, q with hQ
  have hK := (Z.reducedSaturatedFamily 𝔟).tendsto_dim_distinct_jet_constraints (fun i : Fin V.card => chartMatrix (V.equivFin.symm i).1)
    (fun _ => hDetNeZero _) (pairwise_chartMatrix_det_ne_zero V) (fun _ => q)
    (fun i => Z.reducedJetSpace2 𝔟 (V.equivFin.symm i).1 q)
  have hL : ∑ i : Fin V.card, FiniteRankModel.size2 (M := R) ((Z.reducedSaturatedFamily 𝔟).jets (chartMatrix (V.equivFin.symm i).1) q ⊓
      Z.reducedJetSpace2 𝔟 (V.equivFin.symm i).1 q) = Q * 𝔟.growthRate - ∑ x ∈ V, Z.localDefect2 𝔟 x q := by
    have hs : ∑ i : Fin V.card, Z.localDefect2 𝔟 (V.equivFin.symm i).1 q = ∑ x ∈ V, Z.localDefect2 𝔟 x q := by
      rw [← Finset.sum_coe_sort V (fun x => Z.localDefect2 𝔟 x q)]
      exact Equiv.sum_comp V.equivFin.symm (fun x => Z.localDefect2 𝔟 x.1 q)
    rw [← hs, hQ, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inf_eq_right.2 (Z.reduced_jet_space_le_saturated_jet_space h _ q), localDefect2]
    ring
  rw [hL] at hK
  have hle : ∀ e : ℕ, FiniteRankModel.size2 (M := M) (𝔟.b (e + Q)) ≤ FiniteRankModel.size2 (M := R) ((Z.reducedSaturatedFamily 𝔟).b (e + Q) ⊓
      ⨅ i : Fin V.card, (Z.reducedJetSpace2 𝔟 (V.equivFin.symm i).1 q).comap2
        (truncInvSymPow (chartMatrix (V.equivFin.symm i).1) q (e + Q))) := by
    intro e
    refine (Z.dim_red _).symm.le.trans (FiniteRankModel.dim_strictMono.monotone (le_inf (hsub (e + Q)) (le_iInf fun i => ?_)))
    rw [← SubmoduleModel.Sub.map_le_iff_le_comap2]
    exact le_iSup (fun m => (Z.reducedGradedFamily 𝔟 m).map (truncInvSymPow (chartMatrix (V.equivFin.symm i).1) q m)) (e + Q)
  have hX := h.tendsto_pairing.comp (Filter.tendsto_add_atTop_nat Q)
  have hY : Filter.Tendsto (fun e : ℕ => e * 𝔟.growthRate - FiniteRankModel.size2 (M := R) ((Z.reducedSaturatedFamily 𝔟).b e)) Filter.atTop
      (nhds (Z.reducedSaturatedFamily 𝔟).degree4) := by
    have := hfd.tendsto_pairing
    rwa [hrk] at this
  have hlim := le_of_tendsto_of_tendsto' (hY.sub hX) (hK.sub_const ((Q : ℝ) * 𝔟.growthRate)) fun e => by
    have := hle e
    simp only [Function.comp]
    push_cast
    linarith
  linarith

theorem degree_add_sum_filtration_defect_le (c : SaturatedFiltration M) (V : Finset (OnePoint (algClosureZMod P))) (q : ℕ) :
    (Z.reduceSaturatedFiltration c).degree4 + ∑ x ∈ V, Z.filtrationDefect c x q ≤ c.degree4 := by
  have hIntegrable : MeasureTheory.Integrable fun a => (Z.reducedSaturatedFamily (c.step a)).degree4 :=
    integrable_step_of_const_zero (Z.reduceSaturatedFiltration c) SaturatedFamily.degree4 (SaturatedFamily.const_finiteDegree_and_degree_zero _).2 (SaturatedFamily.const_finiteDegree_and_degree_zero _).2
  have hc : MeasureTheory.Integrable fun a => (c.step a).degree4 :=
    integrable_step_of_const_zero c SaturatedFamily.degree4 (SaturatedFamily.const_finiteDegree_and_degree_zero _).2 (SaturatedFamily.const_finiteDegree_and_degree_zero _).2
  have hs : MeasureTheory.Integrable fun a => ∑ x ∈ V, Z.localDefect2 (c.step a) x q :=
    MeasureTheory.integrable_finsetSum V fun x _ => Z.integrable_jetDefect c x q
  unfold SaturatedFiltration.degree4 filtrationDefect
  change (∫ a, (Z.reducedSaturatedFamily (c.step a)).degree4) + _ ≤ _
  rw [← MeasureTheory.integral_finsetSum V fun x _ => Z.integrable_jetDefect c x q,
    ← MeasureTheory.integral_add hIntegrable hs]
  exact MeasureTheory.integral_mono (hIntegrable.add hs) hc fun a => Z.degree_add_sum_local_defect_le (c.deg a) V q

end ReductionData6

end ZeroEstimates.Field
