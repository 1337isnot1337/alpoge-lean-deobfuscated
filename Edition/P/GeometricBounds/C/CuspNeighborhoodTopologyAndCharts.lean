/- Reading edition
Defines the cusp neighborhood around infinity and the roots of a univariate polynomial,
proves it is open with compact complement avoiding all roots, and relates cusp charts to
punctured root discs and fibers.
-/

import P.GeometricBounds.P.PuncturedRootDiscAndPuiseuxBasics

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2.CurveData3
open Hyperbolic2 (ComplexVec normSq2)

variable {X ι : Type} [TopologicalSpace X] {C : BranchedDomain X 1} {β : ι → Option ℂ} {e : ι → ℕ} {σ : ι → ℂ → X}
  {r ρ : ℝ}

def boundaryNeighborhood (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : Set ℂ :=
  {z | ρ⁻¹ < ‖z‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) Δ = 0 ∧ ‖z - b‖ < ρ}

theorem is_open_cusp_neighborhood (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsOpen (boundaryNeighborhood Δ ρ) := by
  have h : boundaryNeighborhood Δ ρ = {z | ρ⁻¹ < ‖z‖} ∪ ⋃ b ∈ {b : ℂ | MvPolynomial.eval (fun _ => b) Δ = 0}, ball b ρ := by
    ext z
    simp [boundaryNeighborhood, dist_eq_norm]
  rw [h]
  exact (isOpen_lt continuous_const continuous_norm).union (isOpen_biUnion fun _ _ => isOpen_ball)

theorem is_compact_compl_cusp_neighborhood (Δ : MvPolynomial (Fin 1) ℂ) (ρ : ℝ) : IsCompact (boundaryNeighborhood Δ ρ)ᶜ :=
  (isCompact_closedBall (0 : ℂ) ρ⁻¹).of_isClosed_subset (is_open_cusp_neighborhood Δ ρ).isClosed_compl fun _ hz =>
    mem_closedBall_zero_iff.2 (not_lt.1 fun h => hz (Or.inl h))

theorem eval_ne_zero_outside_cusp_nbhd {Δ : MvPolynomial (Fin 1) ℂ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∉ boundaryNeighborhood Δ ρ) : MvPolynomial.eval (fun _ => z) Δ ≠ 0 := fun h =>
  hz (Or.inr ⟨z, h, by simpa using hρ⟩)

theorem proj_section_eq_branch_map (h : C.HasCuspCharts β e σ r) (i : ι) {s : ℂ} (hs : s ∈ puncturedRootDisc (e i) r) :
    C.p (σ i s) = fun _ => puiseuxCoord (β i) (e i) s := by
  rw [← const_apply_zero_eq (C.p (σ i s)), ((h.2.2.1 i).2.2.2 s hs).2]

theorem branch_map_mem_iff (h : C.HasCuspCharts β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) (i : ι) {s : ℂ}
    (hs : s ∈ puncturedRootDisc (e i) r) : puiseuxCoord (β i) (e i) s ∈ boundaryNeighborhood C.Δ ρ ↔ s ∈ puncturedRootDisc (e i) ρ := by
  have ha : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
  have hr : ‖s‖ ^ e i < r := hs.2
  rcases hβ : β i with _ | b
  · have hz : ‖puiseuxCoord none (e i) s‖ = (‖s‖ ^ e i)⁻¹ := by simp [puiseuxCoord]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inl ?_⟩
    · rcases hn with hn | ⟨b, hb, hn⟩
      · rwa [hz, inv_lt_inv₀ hρ ha] at hn
      · have h1 := (h.2.1 b hb).1
        have h2 := norm_sub_norm_le (puiseuxCoord none (e i) s) b
        have h3 := (inv_lt_inv₀ h.1 ha).2 hr
        linarith
    · rw [hz, inv_lt_inv₀ hρ ha]
      exact hn.2
  · have hb := (h.2.2.1 i).2.1 b hβ
    have hz : ‖puiseuxCoord (some b) (e i) s - b‖ = ‖s‖ ^ e i := by simp [puiseuxCoord]
    refine ⟨fun hn => ⟨hs.1, ?_⟩, fun hn => Or.inr ⟨b, hb, hz ▸ hn.2⟩⟩
    rcases hn with hn | ⟨b', hb', hn⟩
    · have h1 := (h.2.1 b hb).1
      have h2 := norm_sub_norm_le (puiseuxCoord (some b) (e i) s) b
      have h3 := inv_anti₀ hρ hρr
      linarith
    · by_cases hEq85 : b' = b
      · rwa [hEq85, hz] at hn
      · have h1 := (h.2.1 b hb).2 b' hb' hEq85
        have h2 := norm_sub_le_norm_sub_add_norm_sub b' (puiseuxCoord (some b) (e i) s) b
        rw [norm_sub_rev] at hn
        linarith

theorem bij_on_branch_fiber (h : C.HasCuspCharts β e σ r) (hρ : 0 < ρ) (hρr : ρ ≤ r) {z : ℂ} (hz : z ∈ boundaryNeighborhood C.Δ ρ) :
    BijOn (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ puncturedRootDisc (e w.1) ρ ∧ puiseuxCoord (β w.1) (e w.1) w.2 = z}
      (C.stableLead fun _ => z) := by
  have hu : ∀ x ∈ C.stableLead fun _ => z, ∃! w : ι × ℂ, w.2 ∈ puncturedRootDisc (e w.1) r ∧ σ w.1 w.2 = x := fun x hx => by
    refine h.2.2.2 x hx.1 ?_
    rw [show C.p x = fun _ => z from hx.2]
    exact hz.imp (inv_anti₀ hρ hρr).trans_lt fun ⟨b, hb, hn⟩ => ⟨b, hb, hn.trans_le hρr⟩
  have hm : MapsTo (fun w : ι × ℂ => σ w.1 w.2) {w | w.2 ∈ puncturedRootDisc (e w.1) ρ ∧ puiseuxCoord (β w.1) (e w.1) w.2 = z}
      (C.stableLead fun _ => z) := fun w hw =>
    ⟨((h.2.2.1 w.1).2.2.2 _ (punctured_power_disk_mono _ hρr hw.1)).1, by
      rw [mem_preimage, proj_section_eq_branch_map h _ (punctured_power_disk_mono _ hρr hw.1), hw.2, mem_singleton_iff]⟩
  refine ⟨hm, fun w hw w' hw' he => ?_, fun x hx => ?_⟩
  · exact (hu _ (hm hw')).unique ⟨punctured_power_disk_mono _ hρr hw.1, he⟩ ⟨punctured_power_disk_mono _ hρr hw'.1, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := (hu x hx).exists
    have he : puiseuxCoord (β w.1) (e w.1) w.2 = z := congrFun ((proj_section_eq_branch_map h _ hw).symm.trans hx.2) 0
    exact ⟨w, ⟨(branch_map_mem_iff h hρ hρr _ hw).1 (he ▸ hz), he⟩, rfl⟩

end ArithmeticCore.MilnorWood2.ChartCover2.CurveData3
