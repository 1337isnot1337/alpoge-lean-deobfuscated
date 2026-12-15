/- Reading edition
Proves closure of principal weights under integer combinations and transfers
effectiveness, logarithmic growth and monodromy conditions between suitably comparable
weights.
-/

import P.GeometricBounds.M.MonomialChartsAndAnalyticSectionBounds
import P.GeometricBounds.V.ValuationInputsForSolutionCounting

noncomputable section

open Set Metric Filter Topology

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticModel
open Hyperbolic2 (ComplexVec)

variable {X : Type} {n : ℕ}

private lemma principal_witness_add_zsmul (T : LocalChart3 X n) {φ φ' : X → ℝ} {l l' : ComplexVec n → ℂ} (e : ℤ) (h : T.HasBoundedLogDifference φ l)
    (h' : T.HasBoundedLogDifference φ' l') : T.HasBoundedLogDifference (φ + (e : ℝ) • φ') fun ζ => l ζ * l' ζ ^ e := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + |(e : ℝ)| * C', fun ζ hζ => ?_⟩
  obtain ⟨hl, hb⟩ := hC ζ hζ
  obtain ⟨hl', hb'⟩ := hC' ζ hζ
  refine ⟨mul_ne_zero hl (zpow_ne_zero e hl'), ?_⟩
  have hn : ‖l ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl)
  have hn' : ‖l' ζ‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hl')
  have hNormPowComm : (‖l' ζ‖ ^ e) ^ 2 = (‖l' ζ‖ ^ 2) ^ e := by
    rw [← zpow_natCast, ← zpow_natCast (‖l' ζ‖) 2, ← zpow_mul, ← zpow_mul, mul_comm]
  have hLogMulPow : Real.log (‖l ζ * l' ζ ^ e‖ ^ 2) = Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2) := by
    rw [norm_mul, norm_zpow, mul_pow, hNormPowComm, Real.log_mul hn (zpow_ne_zero e hn'), Real.log_zpow]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hLogMulPow]
  calc |φ (T.ι ζ) + e * φ' (T.ι ζ) - (Real.log (‖l ζ‖ ^ 2) + e * Real.log (‖l' ζ‖ ^ 2))|
      = |(φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)) + e * (φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2))| := by ring_nf
    _ ≤ |φ (T.ι ζ) - Real.log (‖l ζ‖ ^ 2)| + |(e : ℝ)| * |φ' (T.ι ζ) - Real.log (‖l' ζ‖ ^ 2)| := by
      rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ C + |(e : ℝ)| * C' := by gcongr

private lemma is_principal_zero (T : LocalChart3 X n) : T.ExistsRegularLift 0 :=
  ⟨fun _ => 1, differentiableOn_const 1, 0, fun _ _ => ⟨one_ne_zero, by simp⟩⟩

private lemma is_principal_add_zsmul (T : LocalChart3 X n) {φ φ' : X → ℝ} (e : ℤ) (h : T.ExistsRegularLift φ)
    (h' : T.ExistsRegularLift φ') : T.ExistsRegularLift (φ + (e : ℝ) • φ') := by
  obtain ⟨l, hd, hl⟩ := h
  obtain ⟨l', hd', hl'⟩ := h'
  refine ⟨fun ζ => l ζ * l' ζ ^ e, hd.mul (hd'.zpow (Or.inl fun ζ hζ => ?_)), principal_witness_add_zsmul T e hl hl'⟩
  obtain ⟨C, hC⟩ := hl'
  exact (hC ζ hζ).1

private lemma is_covering_map_on_id [TopologicalSpace X] (s : Set X) : IsCoveringMapOn (id : X → X) s := fun x _ => by
  have : Unique ((id : X → X) ⁻¹' {x}) := ⟨⟨⟨x, rfl⟩⟩, fun y => Subtype.ext y.2⟩
  exact ⟨inferInstance, univ, mem_univ x, isOpen_univ, isOpen_univ,
    (Homeomorph.setCongr preimage_univ).trans (Homeomorph.prodUnique _ _).symm, fun _ => rfl⟩

private lemma weight_le_nsmul {U : BranchedDomain X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (k : ℕ) :
    U.Le ((k : ℝ) • φ) ((k : ℝ) • φ') := by
  obtain ⟨D, hD⟩ := h
  refine ⟨k * D, fun x hx => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  nlinarith [hD x hx, (k.cast_nonneg : (0 : ℝ) ≤ k)]

variable [TopologicalSpace X]

private lemma bounded_sections_mono {U : BranchedDomain X n} {φ φ' : X → ℝ} (h : U.Le φ φ') : U.boundedStepPoints φ ⊆ U.boundedStepPoints φ' := by
  obtain ⟨D, hD⟩ := h
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, C * Real.exp D, fun x hx => ?_⟩
  have hCNonneg : 0 ≤ C :=
    (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 ((by positivity : (0 : ℝ) ≤ ‖f x‖ ^ 2).trans (hC x hx))
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (φ x) := hC x hx
    _ ≤ C * Real.exp (φ' x + D) := by gcongr; exact hD x hx
    _ = C * Real.exp D * Real.exp (φ' x) := by rw [Real.exp_add]; ring

private lemma effective_weight_mono {U : BranchedDomain X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (hφ : U.Vojta φ) : U.Vojta φ' := by
  obtain ⟨k, hk, f, hf, hPhiSpec⟩ := hφ
  exact ⟨k, hk, f, bounded_sections_mono (weight_le_nsmul h k) hf, hPhiSpec⟩

private lemma log_growth_of_equiv_weights {U : BranchedDomain X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {σ : ℂ → X}
    {a : ℝ} (hσ : U.IsMeromorphicPuncturedDisk σ) (ho : HasLogGrowth σ φ' a) : HasLogGrowth σ φ a := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨D', hD'⟩ := h'
  obtain ⟨c, hc⟩ := ho
  refine ⟨c + |D| + |D'|, ?_⟩
  filter_upwards [hc, hσ.1] with s hs hs'
  have h1 := hD _ hs'.2
  have h2 := hD' _ hs'.2
  rw [abs_le] at hs ⊢
  obtain ⟨hs1, hsTwo⟩ := hs
  constructor <;> linarith [le_abs_self D, le_abs_self D', abs_nonneg D, abs_nonneg D']

private lemma monodromy_growth_of_equiv_weights {U : BranchedDomain X n} {φ φ' : X → ℝ} (h : U.Le φ φ') (h' : U.Le φ' φ) {A : TowerConstants2 X}
    (hA : A.MonodromyTranslatesByGrowth U φ) : A.MonodromyTranslatesByGrowth U φ' :=
  fun σ a hσ ho => hA σ a hσ (log_growth_of_equiv_weights h h' hσ ho)

private lemma weight_le_of_common_witnesses (common : CommonChartDomainFacts) {U : BranchedDomain X n} {φ φ' : X → ℝ} {N : ℕ} {T : Fin N → LocalChart3 X n}
    (hU : U.IsConnectedFiniteCover) (hT : IsAdaptedChartCover U T) (hφ : ContinuousOn φ U.Ω) (hφ' : ContinuousOn φ' U.Ω)
    (h : ∀ γ, ∃ l, (T γ).HasBoundedLogDifference φ l ∧ (T γ).HasBoundedLogDifference φ' l) : U.Le φ φ' := by
  choose l hl hl' using h
  choose C hC using hl
  choose C' hC' using hl'
  set D := ∑ γ, (|C γ| + |C' γ|) with hDDef
  have hPhiSubLe : ∀ x ∈ U.Ω, (∀ γ, x ∈ (T γ).V.Ω) → φ x - φ' x ≤ D := by
    intro x hx hxV
    obtain ⟨γ, hball, hι⟩ := hT.2 x hx hxV
    have hTGamma := hT.1 γ
    have hdom : (T γ).V.p x ∈ (T γ).regularLocus :=
      ⟨ball_subset_ball (by linarith [hTGamma.2.1]) hball, hTGamma.1.1.2.1 x (hxV γ)⟩
    have h1 := (hC γ _ hdom).2
    have h2 := (hC' γ _ hdom).2
    rw [hι] at h1 h2
    have hγ : |C γ| + |C' γ| ≤ D :=
      Finset.single_le_sum (f := fun γ => |C γ| + |C' γ|) (fun _ _ => by positivity) (Finset.mem_univ γ)
    rw [abs_le] at h1 h2
    linarith [le_abs_self (C γ), le_abs_self (C' γ)]
  have hcov : U.IsCoveringOfDegree (id : X → X) 1 := ⟨is_covering_map_on_id _, fun x _ => by simp⟩
  have hCommon := (common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hT.1 γ).1).2.2 X id 1 hcov
  refine ⟨D, fun x hx => ?_⟩
  have hx' : x ∈ closure {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} := hCommon hx
  have hcont : ContinuousWithinAt (fun y => φ y - φ' y) {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} x :=
    ((hφ.sub hφ') x hx).mono fun y hy => hy.1
  have hsub : (fun y => φ y - φ' y) '' {y ∈ U.Ω | ∀ γ, y ∈ (T γ).V.Ω} ⊆ Iic D := by
    rintro _ ⟨y, hy, rfl⟩
    exact hPhiSubLe y hy.1 hy.2
  have hle : φ x - φ' x ∈ Iic D := closure_minimal hsub isClosed_Iic (hcont.mem_closure_image hx')
  simp only [mem_Iic] at hle
  linarith

theorem principal_weight_comparison_facts : PrincipalFactsFromJacobianHypotheses := fun h _ _ _ _ _ _ =>
  ⟨fun T _ _ e hl hl' => principal_witness_add_zsmul T e hl hl',
    fun T e => ⟨is_principal_zero T, is_principal_add_zsmul T e⟩,
    fun _ _ hU hT hφ hφ' hl => weight_le_of_common_witnesses h.common hU hT hφ hφ' hl,
    fun hle => ⟨bounded_sections_mono hle, effective_weight_mono hle, fun hle' _ hA => monodromy_growth_of_equiv_weights hle hle' hA⟩⟩

end ArithmeticCore.MilnorWood2.Cone
