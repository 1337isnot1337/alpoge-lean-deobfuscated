/- Reading edition
Defines volume as an infimum of limsup growth rates of section dimensions and proves
homogeneity, monotonicity under effective weights, continuity in α, and effectivity
criteria, assembling the volume and effectivity step.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def perturbedVolumeLimsup (U : BranchedDomain X (n + 1)) (φ : X → ℝ) (ε : ℝ) : ℝ :=
  limsup (fun s : ℝ => ((n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1)) atTop

private lemma volume_eq_iInf_rate (U : BranchedDomain X (n + 1)) (φ : X → ℝ) : U.volume3 φ = ⨅ ε : Ioi (0 : ℝ), perturbedVolumeLimsup U φ ε := rfl

omit [TopologicalSpace X] in
private lemma alpha_nonneg {m : ℕ} (U : BranchedDomain X m) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))

private lemma sections_mono {m : ℕ} (U : BranchedDomain X m) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.bergmanSpaceWithPotential φ ⊆ U.bergmanSpaceWithPotential ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_) hm⟩
  dsimp only
  gcongr
  exact h _

private lemma nonvanishing_add_smul_alpha (l : BoxEstimates) {m : ℕ} (U : BranchedDomain X m) (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsAdmissibleFunction φ) (c : ℝ) : U.IsAdmissibleFunction (φ + c • U.α) :=
  Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span (l.hData27 m X U hU).2.2.2.2.2.2.1))

private lemma dim_sections_mono (l : BoxEstimates) {m : ℕ} (U : BranchedDomain X m) (hU : U.IsFiniteCover) {φ ψ : X → ℝ} (hψ : U.IsAdmissibleFunction ψ)
    (h : ∀ x, φ x ≤ ψ x) : dim (U.bergmanSpaceWithPotential φ) ≤ dim (U.bergmanSpaceWithPotential ψ) := by
  have := ((l.chartAux m X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (sections_mono U h))

private lemma perturbed_volume_limsup_nonneg (U : BranchedDomain X (n + 1)) (φ : X → ℝ) (ε : ℝ) : 0 ≤ perturbedVolumeLimsup U φ ε := by
  by_cases hb : IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1))
  · refine le_limsup_of_frequently_le ?_ hb
    exact ((eventually_gt_atTop 0).mono fun s hs => by positivity).frequently
  · exact (Real.limsup_of_not_isBoundedUnder hb).ge

private lemma rate_mono_eventually (l : BoxEstimates) (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) {φ ψ : X → ℝ} (hψ : U.IsAdmissibleFunction ψ)
    (ε ε' : ℝ) (h : ∀ᶠ s : ℝ in atTop, dim (U.bergmanSpaceWithPotential (s • (φ + ε • U.α))) ≤ dim (U.bergmanSpaceWithPotential (s • (ψ + ε' • U.α)))) :
    perturbedVolumeLimsup U φ ε ≤ perturbedVolumeLimsup U ψ ε' := by
  obtain ⟨C, hC⟩ := ((l.chartAux _ X U hU).2 _ (nonvanishing_add_smul_alpha l U hU hψ ε')).2.2.2.2
  refine limsup_le_limsup ?_ ?_ ⟨(n + 1).factorial * C, ?_⟩
  · filter_upwards [h, eventually_gt_atTop 0] with s hs hs0
    gcongr
  · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      ((eventually_gt_atTop 0).mono fun s hs => by positivity)
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (0 : ℝ) < s ^ (n + 1) := by positivity
    rw [div_le_iff₀ hs0, mul_assoc]
    gcongr
    exact hC s hs

private lemma rate_bddBelow (U : BranchedDomain X (n + 1)) (φ : X → ℝ) :
    BddBelow (range fun ε : Ioi (0 : ℝ) => perturbedVolumeLimsup U φ ε) :=
  ⟨0, by rintro _ ⟨ε, rfl⟩; exact perturbed_volume_limsup_nonneg U φ ε⟩

private lemma volume_le_rate (U : BranchedDomain X (n + 1)) (φ : X → ℝ) {ε : ℝ} (hε : 0 < ε) : U.volume3 φ ≤ perturbedVolumeLimsup U φ ε :=
  ciInf_le (rate_bddBelow U φ) ⟨ε, hε⟩

private lemma le_volume_of_le_rate (U : BranchedDomain X (n + 1)) (φ : X → ℝ) {a : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ perturbedVolumeLimsup U φ ε) :
    a ≤ U.volume3 φ :=
  le_ciInf fun ε => h ε ε.2

private lemma dim_ratio_eventually_bounded (l : BoxEstimates) (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) {ψ : X → ℝ}
    (hψ : U.IsAdmissibleFunction ψ) : ∃ B : ℝ, ∀ᶠ s : ℝ in atTop,
      0 ≤ ((n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • ψ)) : ℝ) / s ^ (n + 1) ∧
      ((n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • ψ)) : ℝ) / s ^ (n + 1) ≤ B := by
  obtain ⟨C, hC⟩ := ((l.chartAux _ X U hU).2 ψ hψ).2.2.2.2
  refine ⟨(n + 1).factorial * C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s ^ (n + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs0, mul_assoc]
  gcongr
  exact hC s hs

private lemma rate_smul (l : BoxEstimates) (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) {c : ℝ}
    (hc : 0 < c) (ε : ℝ) : perturbedVolumeLimsup U (c • φ) ε = c ^ (n + 1) * perturbedVolumeLimsup U φ (ε / c) := by
  set f : ℝ → ℝ := fun s => ((n + 1).factorial * dim (U.bergmanSpaceWithPotential (s • (φ + (ε / c) • U.α))) : ℝ) / s ^ (n + 1) with hf
  obtain ⟨B, hB⟩ := dim_ratio_eventually_bounded l U hU (nonvanishing_add_smul_alpha l U hU hφ (ε / c))
  have hB' : ∀ᶠ s : ℝ in atTop, 0 ≤ f (c * s) ∧ f (c * s) ≤ B :=
    (tendsto_id.const_mul_atTop hc).eventually hB
  have hcPowPos : (0 : ℝ) < c ^ (n + 1) := by positivity
  have hcomp : perturbedVolumeLimsup U φ (ε / c) = limsup (fun s => f (c * s)) atTop := by
    change limsup f atTop = limsup (f ∘ (OrderIso.mulLeft₀ c hc)) atTop
    rw [Filter.limsup_comp, OrderIso.map_atTop]
  have hg : c ^ (n + 1) * limsup (fun s => f (c * s)) atTop =
      OrderIso.mulLeft₀ (c ^ (n + 1)) hcPowPos (limsup (fun s => f (c * s)) atTop) := rfl
  rw [hcomp, hg, OrderIso.limsup_apply _ (isBoundedUnder_of_eventually_le (hB'.mono fun s hs => hs.2))
    (isCoboundedUnder_le_of_eventually_le atTop (hB'.mono fun s hs => hs.1))
    (isBoundedUnder_of_eventually_le (a := c ^ (n + 1) * B) (hB'.mono fun s hs => by
      change c ^ (n + 1) * f (c * s) ≤ _
      exact mul_le_mul_of_nonneg_left hs.2 hcPowPos.le))
    (isCoboundedUnder_le_of_eventually_le atTop (x := 0) (hB'.mono fun s hs => by
      change 0 ≤ c ^ (n + 1) * f (c * s)
      exact mul_nonneg hcPowPos.le hs.1))]
  unfold perturbedVolumeLimsup
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  change _ = c ^ (n + 1) * f (c * s)
  have hSmulEq : s • (c • φ + ε • U.α) = (c * s) • (φ + (ε / c) • U.α) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hf, hSmulEq]
  dsimp only
  rw [mul_pow]
  field_simp

private lemma volume_smul_of_pos (l : BoxEstimates) (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) {c : ℝ}
    (hc : 0 < c) : U.volume3 (c • φ) = c ^ (n + 1) * U.volume3 φ := by
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) :=
    { toFun := fun ε => ⟨ε / c, div_pos ε.2 hc⟩
      invFun := fun ε => ⟨ε * c, mul_pos ε.2 hc⟩
      left_inv := fun ε => Subtype.ext (by simp [hc.ne'])
      right_inv := fun ε => Subtype.ext (by simp [hc.ne']) }
  rw [volume_eq_iInf_rate, volume_eq_iInf_rate, Real.mul_iInf_of_nonneg (by positivity),
    ← e.iInf_comp (g := fun ε : Ioi (0 : ℝ) => c ^ (n + 1) * perturbedVolumeLimsup U φ ε)]
  refine iInf_congr fun ε => ?_
  rw [rate_smul l U hU hφ hc ε]
  rfl

private lemma volume_tendsto_add_alpha (U : BranchedDomain X (n + 1)) (φ : X → ℝ) :
    Tendsto (fun ε : ℝ => U.volume3 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.volume3 φ)) := by
  have hshift : ∀ ε δ : ℝ, perturbedVolumeLimsup U (φ + ε • U.α) δ = perturbedVolumeLimsup U φ (ε + δ) := fun ε δ => by
    simp only [perturbedVolumeLimsup, add_assoc, ← add_smul]
  have hle : ∀ ε > (0 : ℝ), U.volume3 φ ≤ U.volume3 (φ + ε • U.α) := fun ε hε =>
    le_volume_of_le_rate U _ fun δ hδ => (volume_le_rate U φ (add_pos hε hδ)).trans_eq (hshift ε δ).symm
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun ε hε => ha.trans_le (hle ε hε),
    fun b hb => ?_⟩
  rw [volume_eq_iInf_rate] at hb
  obtain ⟨⟨η, hη⟩, hEtaLt⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη)] with ε hε
  calc U.volume3 (φ + ε • U.α) ≤ perturbedVolumeLimsup U (φ + ε • U.α) (η - ε) := volume_le_rate U _ (sub_pos.2 hε.2)
    _ = perturbedVolumeLimsup U φ η := by rw [hshift, add_sub_cancel]
    _ < b := hEtaLt

private lemma is_affine_pair_cover_id2 {m : ℕ} (U : BranchedDomain X m) : U.IsCoveringOfDegree id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, mem_univ x, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩

private lemma dim_le_eventually_add_effective (l : BoxEstimates) (ratio_input : BoundedWeightPerturbation) (lawExists : EffectiveTwistDimensionMonotonicity) (U : BranchedDomain X (n + 1))
    (hU : U.IsConnectedFiniteCover) {φ β : X → ℝ} (hφ : U.IsAdmissibleFunction φ) (hβ : U.IsAdmissibleFunction β) (hEffective5 : U.Vojta β) {t : ℝ} (ht : 0 ≤ t)
    {ε ε' : ℝ} (hEpsLt : ε < ε') : ∀ᶠ s : ℝ in atTop,
      dim (U.bergmanSpaceWithPotential (s • (φ + ε • U.α))) ≤ dim (U.bergmanSpaceWithPotential (s • ((φ + t • β) + ε' • U.α))) := by
  obtain ⟨k, hk, h, hh, hhSpec⟩ := hEffective5
  have hS := hU.1
  have hkBeta : U.IsAdmissibleFunction ((k : ℝ) • β) := Submodule.smul_mem _ _ hβ
  obtain ⟨c₀, hc₀⟩ := ratio_input (n + 1) X U ((k : ℝ) • β) hS hkBeta
  have hkPos : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (c₀ / (ε' - ε)), eventually_ge_atTop 0] with s hs hs0
  have hc0Le : (c₀ : ℝ) ≤ s * (ε' - ε) := (div_le_iff₀ (sub_pos.2 hEpsLt)).1 hs
  set ψ : X → ℝ := s • (φ + ε • U.α)
  have hψ : U.IsAdmissibleFunction ψ := Submodule.smul_mem _ _ (nonvanishing_add_smul_alpha l U hS hφ ε)
  set j : ℕ := ⌊s * t / k⌋₊
  have hst : 0 ≤ s * t / k := div_nonneg (mul_nonneg hs0 ht) hkPos.le
  have hj1 : (j : ℝ) ≤ s * t / k := Nat.floor_le hst
  have hj2 : s * t / k < j + 1 := Nat.lt_floor_add_one _
  have h1 := (lawExists (n + 1) X X U id 1 ψ ((k : ℝ) • β) h j hU (is_affine_pair_cover_id2 U) hψ hkBeta hh hhSpec).1
  set b : X → ℝ := ψ + (s * t) • β
  have hb : U.IsAdmissibleFunction b := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hβ)
  have ht' : (j * k - s * t) / k ∈ Icc (-1 : ℝ) 1 := by
    rw [le_div_iff₀ hkPos] at hj1
    rw [div_lt_iff₀ hkPos] at hj2
    constructor
    · rw [le_div_iff₀ hkPos]; nlinarith
    · rw [div_le_iff₀ hkPos]; nlinarith
  have h2 := (hc₀ b hb _ ht').1
  have heq : b + ((j * k - s * t) / k) • ((k : ℝ) • β) = ψ + (j : ℝ) • ((k : ℝ) • β) := by
    ext x
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq] at h2
  have hShiftNonvan : U.IsAdmissibleFunction (s • ((φ + t • β) + ε' • U.α)) :=
    Submodule.smul_mem _ _ (nonvanishing_add_smul_alpha l U hS (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) ε')
  refine h1.trans (h2.trans (dim_sections_mono l U hS hShiftNonvan fun x => ?_))
  have hα := alpha_nonneg U x
  simp only [b, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma volume_mono_effective (l : BoxEstimates) (ratio_input : BoundedWeightPerturbation) (lawExists : EffectiveTwistDimensionMonotonicity) (U : BranchedDomain X (n + 1))
    (hU : U.IsConnectedFiniteCover) {φ β : X → ℝ} (hφ : U.IsAdmissibleFunction φ) (hβ : U.IsAdmissibleFunction β) (hEffective5 : U.Vojta β) {t : ℝ} (ht : 0 ≤ t) :
    U.volume3 φ ≤ U.volume3 (φ + t • β) := by
  refine le_volume_of_le_rate U _ fun η hη => (volume_le_rate U φ (half_pos hη)).trans ?_
  exact rate_mono_eventually l U hU.1 (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) _ _
    (dim_le_eventually_add_effective l ratio_input lawExists U hU hφ hβ hEffective5 ht (half_lt_self hη))

private lemma holomorphic_indicator {m : ℕ} (U : BranchedDomain X m) {f : X → ℂ} (hf : U.IsRegularAlong f) : U.IsRegularAlong (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private lemma effective_of_bounded {m : ℕ} (U : BranchedDomain X m) (hU : U.IsConnectedFiniteCover) {B : X → ℝ} (hB : U.IsLogSumOfSquares B) : U.Vojta B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨x, hx⟩ := hU.2.nonempty
  obtain ⟨i, hi⟩ : ∃ i, W i x ≠ 0 := by
    by_contra! h
    have := (hpos x hx).1
    simp [exists_lattice_matrix_factorization, normSq2, h] at this
  refine ⟨1, one_pos, U.Ω.indicator (W i), ⟨holomorphic_indicator U (hW i).1, fun y hy => Set.indicator_of_notMem hy _,
    1, fun y hy => ?_⟩, fun h0 => hi ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, one_mul, (hpos y hy).2, Real.exp_log (hpos y hy).1]
    exact Finset.single_le_sum (f := fun j => ‖W j y‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

private lemma effective_form_of_nonneg {m : ℕ} (U : BranchedDomain X m) (hU : U.IsConnectedFiniteCover) {φ : X → ℝ} (h : U.Le 0 φ) : U.Vojta φ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx⟩ := hU.2.nonempty
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨holomorphic_indicator U fun O σ _ => differentiableOn_const 1,
    fun y hy => Set.indicator_of_notMem hy _, Real.exp C, fun y hy => ?_⟩, fun h0 => ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, Pi.one_apply, norm_one, one_pow, ← Real.exp_add]
    exact Real.one_le_exp (by have := hC y hy; simp only [Pi.zero_apply] at this; linarith)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

omit [TopologicalSpace X] in
private lemma exists_ne_zero_of_dim_ne_zero {A : Set (X → ℂ)} (h : dim A ≠ 0) : ∃ f ∈ A, f ≠ 0 := by
  by_contra! h'
  exact h (by rw [dim, Submodule.span_eq_bot.2 h', finrank_bot])

private lemma effective_add_alpha_of_volume_pos (normBound3 : VolumeDimensionCriteria) (U : BranchedDomain X (n + 1)) (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsAdmissibleFunction φ) (hWitness : 0 < U.volume3 φ) {ε : ℝ} (hε : 0 < ε) : U.Vojta (φ + ε • U.α) := by
  obtain ⟨k, hk, hkEventually⟩ := (((normBound3 n X U φ (U.volume3 φ / 2) hU hφ).2 (half_lt_self hWitness) ε hε).and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨f, hf, hfNe25⟩ := exists_ne_zero_of_dim_ne_zero fun h0 => by
    rw [h0] at hk
    have : 0 < U.volume3 φ / 2 * (k : ℝ) ^ (n + 1) := mul_pos (half_pos hWitness) (pow_pos (by exact_mod_cast hkEventually) _)
    simp at hk
    linarith
  exact ⟨k, hkEventually, f, hf, hfNe25⟩

private lemma effective_smul_add_alpha (l : BoxEstimates) (ratio_input : BoundedWeightPerturbation) {m : ℕ} (U : BranchedDomain X m) (hU : U.IsFiniteCover) {φ : X → ℝ}
    (hφ : U.IsAdmissibleFunction φ) {c : ℝ} (hc : 0 < c) (he : U.Vojta φ) {ε : ℝ} (hε : 0 < ε) : U.Vojta (c • φ + ε • U.α) := by
  obtain ⟨k, hk, h, ⟨hSection11, hz, C, hC⟩, h0⟩ := he
  have hα : U.IsAdmissibleFunction U.α := Submodule.subset_span (l.hData27 m X U hU).2.2.2.2.2.2.1
  have hχ : U.IsAdmissibleFunction ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
  obtain ⟨c₀, hc₀⟩ := ratio_input m X U ((k : ℝ) • φ) hU hχ
  set k' : ℕ := ⌈(c₀ : ℝ) / ε⌉₊ + 1 with hk'
  set j : ℕ := ⌊(k' : ℝ) * c / k⌋₊
  have hkPos2 : (0 : ℝ) < k := by exact_mod_cast hk
  have hcLeMul : (c₀ : ℝ) ≤ k' * ε := by
    rw [← div_le_iff₀ hε, hk']
    push_cast
    linarith [Nat.le_ceil ((c₀ : ℝ) / ε)]
  have hj₁ : (j : ℝ) ≤ k' * c / k := Nat.floor_le (by positivity)
  have hj₂ : (k' : ℝ) * c / k < j + 1 := Nat.lt_floor_add_one _
  set t : ℝ := (j + 1) - k' * c / k
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set ψ : X → ℝ := (k' : ℝ) • (c • φ + ε • U.α) - (c₀ : ℝ) • U.α
  have hψ : U.IsAdmissibleFunction ψ := Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hα))) (Submodule.smul_mem _ _ hα)
  have hPsiNonvan : U.IsAdmissibleFunction (ψ + t • (k : ℝ) • φ) := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hχ)
  have hPsiApply : ∀ y, (ψ + t • (k : ℝ) • φ) y = ((j + 1) * k) * φ y + (k' * ε - c₀) * U.α y := fun y => by
    simp only [ψ, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hg : (fun y => h y ^ (j + 1)) ∈ U.boundedStepPoints (ψ + t • (k : ℝ) • φ) := by
    refine ⟨fun O σ hσ => (hSection11 O σ hσ).pow (j + 1), fun y hy => by simp [hz y hy], max C 0 ^ (j + 1),
      fun y hy => ?_⟩
    have h1 : ‖h y‖ ^ 2 ≤ max C 0 * Real.exp (k * φ y) :=
      (hC y hy).trans (by simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact le_max_left _ _)
    rw [hPsiApply, norm_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
    calc (‖h y‖ ^ 2) ^ (j + 1) ≤ (max C 0 * Real.exp (k * φ y)) ^ (j + 1) := by gcongr
      _ = max C 0 ^ (j + 1) * Real.exp ((j + 1) * k * φ y) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        gcongr
        have := alpha_nonneg U y
        nlinarith
  have hfin := ((l.chartAux m X U hU).2 _ hPsiNonvan).2.1
  have hpos : 0 < dim (U.boundedStepPoints (ψ + t • (k : ℝ) • φ)) := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, Submodule.subset_span hg⟩, fun h' => h0 (funext fun y => by
      have := congrFun (congrArg Subtype.val h') y
      simpa using this)⟩
  obtain ⟨f, hf, hfNe25⟩ := exists_ne_zero_of_dim_ne_zero
    (((hc₀ ψ hψ t ht).2.trans_lt' hpos).ne' : dim (U.boundedStepPoints (ψ + (c₀ : ℝ) • U.α)) ≠ 0)
  refine ⟨k', Nat.succ_pos _, f, ?_, hfNe25⟩
  simpa [ψ] using hf

private lemma exists_effective_alpha_sub (l : BoxEstimates) {m : ℕ} (U : BranchedDomain X m) (hU : U.IsConnectedFiniteCover) {φ : X → ℝ} (hφ : U.IsAdmissibleFunction φ) :
    ∃ c : ℕ, U.Vojta ((c : ℝ) • U.α - φ) := by
  have hlSpec := l.hData27 m X U hU.1
  obtain ⟨a, C, hC⟩ := (hlSpec.2.2.2.2.2.2.2.2 φ hφ).2
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hΔ : ∀ y ∈ U.Ω, 0 < ‖MvPolynomial.eval (U.p y) U.Δ‖ := fun y hy => norm_pos_iff.2 (hU.1.2.1 y hy)
  have hSection11 : U.IsRegularAlong fun y => MvPolynomial.eval (U.p y) U.Δ ^ a := fun O σ hσ => ((hlSpec.1 U.Δ).1 O σ hσ).pow a
  refine ⟨a * (U.Δ.totalDegree + 1), 2, two_pos, U.Ω.indicator fun y => MvPolynomial.eval (U.p y) U.Δ ^ a,
    ⟨holomorphic_indicator U hSection11, fun y hy => Set.indicator_of_notMem hy _, Real.exp (2 * C), fun y hy => ?_⟩, fun h0 => ?_⟩
  · have hle := hC y hy
    rw [Set.indicator_of_mem hy, norm_pow, ← pow_mul, ← Real.exp_add,
      ← Real.exp_log (pow_pos (hΔ y hy) (a * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hle ⊢
    push_cast at hle ⊢
    nlinarith
  · have := congrFun h0 x
    simp only [Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact hU.1.2.1 x hx (pow_eq_zero_iff'.1 this).1

theorem volume_and_effectivity_step : VolumeAndEffectivityStep := by
  intro l ratio_input lawExists normBound3 n X _ U φ hU hφ
  exact ⟨le_volume_of_le_rate U φ fun ε hε => perturbed_volume_limsup_nonneg U φ ε, fun c hc => volume_smul_of_pos l U hU.1 hφ hc,
    volume_tendsto_add_alpha U φ, fun β hβ hEffective5 t ht => volume_mono_effective l ratio_input lawExists U hU hφ hβ hEffective5 ht,
    fun B hB => effective_of_bounded U hU hB, effective_form_of_nonneg U hU, fun hWitness ε hε => effective_add_alpha_of_volume_pos normBound3 U hU.1 hφ hWitness hε,
    fun c hc he ε hε => effective_smul_add_alpha l ratio_input U hU.1 hφ hc he hε, exists_effective_alpha_sub l U hU hφ⟩

end ArithmeticCore.MilnorWood2.Normalization2
