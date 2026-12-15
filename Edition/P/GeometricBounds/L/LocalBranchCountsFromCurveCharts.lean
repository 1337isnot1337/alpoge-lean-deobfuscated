/- Reading edition
Constructs a finite covering chart and uses cusp charts to count k branches over separable
fibers and parametrize the branches over inseparable fibers.
-/

import P.GeometricBounds.R.RegularCoverChartsAndLocalBranches
import P.GeometricBounds.P.PlaneCurveChartConstructionAndContinuity

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ} {φ f : B} {b : Fin k → B} {u : WeightedPlaneAndMonicCoefficients k d}
  {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → B →ₐ[ℂ] ℂ}


theorem exists_regular_cover_chart (hL : BoxEstimates) (hF : PlaneEquationFacts) (hG : RegularFunctionsOnCurve) {γ : ℕ} (hB : HasGapCount B γ) (hk : 0 < k)
    (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1) (he : residualTerm u.1 φ f = 0) (hN : IsIntegrallyClosed B)
    (hb : IsPolyBasis φ b) : ∃ (Δ : MvPolynomial (Fin 1) ℂ) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ), RegularPlaneModel φ f b u Δ x := by
  obtain ⟨Δ, x, hs, hDelta, hx, -, hreg⟩ := hG B γ k d φ f u hB hk hφ hf he hN
  have H := isChart_of_basis_and_points hF hB hk hφ hf he hb hx
  refine ⟨Δ, x, H, hs, fun ξ => ⟨fun h => ?_, fun h => ?_⟩, hreg⟩
  · have hn := (hL.hAddition3 1 _ _ hs).2.1 ξ h
    rw [cover_fiber_eq_curve_fiber, hDelta] at hn
    obtain ⟨z, hz⟩ := nonempty_of_ncard_ne_zero (hn.trans_gt hk).ne'
    exact hz.1 ▸ hz.2.1
  · obtain ⟨w, hw⟩ := nonempty_of_ncard_ne_zero ((H.fiber_ncard_of_separable h).trans_gt hk).ne'
    obtain ⟨z, hz, -⟩ := (H.bijOn_chart_fiber h).surjOn hw
    have hz' : z ∈ (planeCurvePropagation u Δ).stableLead ξ := cover_fiber_eq_curve_fiber u Δ ξ ▸ hz
    exact hz'.2 ▸ hs.2.1 z hz'.1

theorem RegularPlaneModel.indexWeight (H : RegularPlaneModel φ f b u Δ x) (hL : BoxEstimates) : (planeCurvePropagation u Δ).indexWeight = k := by
  obtain ⟨T, hT⟩ := H.cofinite.exists
  rw [← (hL.hAddition3 1 _ _ H.patchState).2.1 (fun _ => T) ((H.IsCover _).2 hT), cover_fiber_eq_curve_fiber, (H.bijOn_chart_fiber hT).ncard_eq,
    H.fiber_ncard_of_separable hT]

private theorem RegularPlaneModel.local_branch_count_of_cusp_charts (H : RegularPlaneModel φ f b u Δ x) (hE : BranchCountFromCuspCharts) {l : ℕ}
    {β' : Fin l → Option ℂ} {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (planeCurvePropagation u Δ).HasCuspCharts β' e σ r) (β : ℂ) :
    u.HasLocalBranchCount β (if MvPolynomial.eval (fun _ => β) Δ = 0 then Finset.card {i | β' i = some β} else k) := by
  refine hE k d u _ (planeCurvePropagation u Δ) Prod.snd l β' e σ r H.pos H.patchState h continuousOn_snd
    (H.cofinite.mono fun T hT => ?_) β
  rw [cover_fiber_eq_curve_fiber]
  exact ((H.bijOn T hT).comp (H.bijOn_chart_fiber hT)).congr fun z hz => (H.point z ⟨mem_univ _, hz.2⟩).2

private theorem cusp_label_eq_of_projection_mem_ball {X ι : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {β' : ι → Option ℂ} {e : ι → ℕ}
    {σ : ι → ℂ → X} {r : ℝ} (h : C.HasCuspCharts β' e σ r) {β : ℂ} (hβ : MvPolynomial.eval (fun _ => β) C.Δ = 0) {i : ι}
    {s : ℂ} (hs : s ∈ puncturedRootDisc (e i) r) (hz : C.p (σ i s) 0 ∈ ball β r) : β' i = some β := by
  obtain ⟨-, hb, -, hp⟩ := h.2.2.1 i
  rw [(hp s hs).2, mem_ball_iff_norm] at hz
  obtain ⟨h₁, h₂⟩ := h.2.1 β hβ
  cases hi : β' i with
  | none =>
    rw [hi] at hz
    have h₃ : r⁻¹ < ‖(s ^ e i)⁻¹‖ := by
      rw [norm_inv, norm_pow]
      exact inv_strictAnti₀ (pow_pos (norm_pos_iff.2 hs.1) _) hs.2
    simp only [puiseuxCoord, Option.elim] at hz
    linarith [norm_le_norm_add_norm_sub' (s ^ e i)⁻¹ β]
  | some c =>
    rw [hi] at hz
    by_contra hNonzero
    have h₃ := h₂ c (hb c hi) fun h => hNonzero (congrArg some h)
    have h₄ := norm_sub_le (c + s ^ e i - β) (s ^ e i)
    rw [add_sub_right_comm, add_sub_cancel_right, ← add_sub_right_comm, norm_pow] at h₄
    simp only [puiseuxCoord, Option.elim] at hz
    linarith [hs.2]

theorem RegularPlaneModel.local_branch_count_of_separable2 (H : RegularPlaneModel φ f b u Δ x) (hL : BoxEstimates) (hE : BranchCountFromCuspCharts) {β : ℂ}
    (hβ : (u.F β).Separable) : u.HasLocalBranchCount β k := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.top_and_neg_decomposition _ _ H.patchState
  simpa only [ite_eq_right ((H.IsCover fun _ => β).2 hβ)] using H.local_branch_count_of_cusp_charts hE h β

private theorem RegularPlaneModel.branch_charts_at_discriminant_zero (H : RegularPlaneModel φ f b u Δ x) (hL : BoxEstimates) {l : ℕ} {β' : Fin l → Option ℂ}
    {e : Fin l → ℕ} {σ : Fin l → ℂ → ℂ × ℂ} {r : ℝ} (h : (planeCurvePropagation u Δ).HasCuspCharts β' e σ r) {β : ℂ}
    (h0 : MvPolynomial.eval (fun _ => β) Δ = 0) :
    HasLocalBranchCharts u Δ β (fun i : {i // β' i = some β} => e i) (fun i => σ i) r where
  pos := h.1
  index_pos i := (h.2.2.1 i).1
  sum := by
    rw [← H.indexWeight hL, ← (hL.restrictAux _ _ l β' e σ r H.patchState h).2.2.2.2.2.1 (some β) fun c hc => Option.some.inj hc ▸ h0]
    exact (Finset.sum_subtype _ (by simp) e).symm
  mem i s hs := by
    have := (h.2.2.1 i).2.2.2 s hs
    rwa [i.2] at this
  unique z hz := by
    obtain ⟨⟨i, s⟩, ⟨hs, rfl⟩, hu⟩ := h.2.2.2 z ⟨mem_univ _, hz.2⟩ (Or.inr ⟨β, h0, mem_ball_iff_norm.1 hz.1⟩)
    refine ⟨(⟨i, cusp_label_eq_of_projection_mem_ball h h0 hs hz.1⟩, s), ⟨hs, rfl⟩, fun p hp => ?_⟩
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (hu (p.1.1, p.2) hp)
    exact Prod.ext (Subtype.ext h₁) h₂
  hDiff27 F hF i := (hL.restrictAux _ _ l β' e σ r H.patchState h).1 F i hF

theorem RegularPlaneModel.exists_branch_charts_of_inseparable (H : RegularPlaneModel φ f b u Δ x) (hL : BoxEstimates) (hE : BranchCountFromCuspCharts) {β : ℂ}
    (hβ : ¬ (u.F β).Separable) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → ℕ) (σ : ι → ℂ → ℂ × ℂ) (r : ℝ),
      HasLocalBranchCharts u Δ β e σ r ∧ u.HasLocalBranchCount β (Fintype.card ι) := by
  obtain ⟨l, β', e, σ, r, h⟩ := hL.top_and_neg_decomposition _ _ H.patchState
  have h0 : MvPolynomial.eval (fun _ => β) Δ = 0 := by_contra fun h0 => hβ ((H.IsCover fun _ => β).1 h0)
  refine ⟨_, _, _, _, r, H.branch_charts_at_discriminant_zero hL h h0, ?_⟩
  have := H.local_branch_count_of_cusp_charts hE h β
  rwa [ite_eq_left h0, ← Fintype.card_subtype] at this

end ArithmeticCore.MilnorWood2.LaurentBasics
