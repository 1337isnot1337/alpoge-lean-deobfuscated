/- Reading edition
Proves that under a degeneration of standard filtration families whose limit fails the
error condition, the plane presentations degenerate to a family without the growth
property, matching normality of the limit.
-/

import P.GeometricBounds.E.EquivariantShiftedPlanePresentations
import P.GeometricBounds.A.AnalyticFamiliesOfPlanePresentations
import P.GeometricBounds.C.ContinuousPlanePresentationDeformations

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

theorem assembled_statement_holds : RescaledLimitStep := by
  intro cl hGlConj pf sc nm sp hAddLawComp g k d N e C C' a y hg hd hM hb hy
  obtain ⟨hN, r, hr, hc, hC', Φ, hΦ, hiso⟩ := hM
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hEventuallyBall : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨s₀, hs₀⟩ := hEventuallyBall.exists
  have hμ : ∀ n : ℤ, ContinuousOn (fun s : ℂ => s ^ n) (ball 0 r \ {0}) := fun n =>
    continuousOn_id.zpow₀ n fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, μ = s ^ e ∧ (C (s ^ N)).EquivariantBasisChanges (C' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have hyp : ∀ s, IsShiftedPlanePresentation (C s) a 0 (y s) := fun s φ f hφ hf => (hy s).2.2 φ f hφ (hf.trans (shift_zero2 _ _))
  have hκ : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ^ (-e) ≠ 0 := fun s hs => zpow_ne_zero _ hs.2
  have line := exists_continuous_shift_homotopy pf hk hg' hd hO ⟨s₀, hs₀⟩ (C := C') (G := (C' 0).order_nonpos_and_gap_encard_eq)
    (fun s hs => (hC' s hs.1).symm) (fun j w => (hc j w).continuousOn.mono sdiff_subset)
    (continuousOn_scaled_shift_coeff (C := fun s => C (s ^ N)) hΦ (hμ e) a)
    (continuousOn_scaled_shift_coeff (C := fun s => C (s ^ N)) hΦ (hμ e) (0 : Fin (k + 1) → ℂ))
  have start : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∀ v : WeightedPlaneAndMonicCoefficients k d, IsShiftedPlanePresentation (C' s)
      (scaledNegCoeffs (Φ s) (s ^ e) k (shift (C (s ^ N)) k a))
      (scaledNegCoeffs (Φ s) (s ^ e) (k + 1) (shift (C (s ^ N)) (k + 1) 0)) v →
        v.scale_transfer_props (s ^ (-e)) = y (s ^ N) ∧ (monicPolyOfCoeffs v.2).Separable := fun s hs v hWitness => by
    obtain ⟨μ, hμ, hI⟩ := hI s hs
    have h := IsShiftedPlanePresentation.of_equivariant_basis_change cl sc (hy _).1 (hC' s hs.1).2 hI hk hg' (hμ ▸ hWitness)
    have h₁ : v.scale_transfer_props (s ^ (-e)) = y (s ^ N) := by
      rw [zpow_neg, ← hμ]
      exact IsShiftedPlanePresentation.unique2 cl pf (hy _).1 hk hg' hd h (hyp _)
    refine ⟨h₁, (sc k d _ v (hκ s hs) hk).1.1 ?_⟩
    rw [h₁]
    exact (hy _).2.1.2
  obtain ⟨v₀, hv₀⟩ := line a
  have h₀ := (hv₀ s₀ hs₀ 0).2
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  obtain ⟨b, u, hu, hcusp, hStep, hsep⟩ :=
    exists_nondegenerate_analytic_family cl hGlConj pf sp hAddLawComp hg hd hr hc hC' hb hs₀.1 h₀ (start s₀ hs₀ _ h₀).2
  obtain ⟨v, hWitness⟩ := line b
  refine ⟨u, ⟨hN, hu, fun p => (v p).scale_transfer_props (p.1 ^ (-e)), ?_⟩, hcusp,
    (hStep 0 (mem_ball_self hr)).matched_iff_integrally_closed cl hGlConj nm (hC' 0 (mem_ball_self hr)).2 hk hg'⟩
  filter_upwards [hEventuallyBall, hsep] with s hs hsep
  have hCSpec := (hC' s hs.1).2
  have hn : IsIntegrallyClosed (C' s).ring := (integrally_closed_iff_of_basis_change (hI s hs).choose_spec.2).1
    (((hyp _).matched_iff_integrally_closed cl hGlConj nm (hy _).1 hk hg').1 (hy _).2.1.1)
  have hnorm : ∀ l, ((v (s, l)).scale_transfer_props (s ^ (-e))).MatchedGenerated := fun l =>
    (sc k d _ _ (hκ s hs) hk).2.1.2 (((hWitness s hs l).2.matched_iff_integrally_closed cl hGlConj nm hCSpec hk hg').2 hn)
  have h₀ := (hWitness s hs 0).2
  have h₁ := (hWitness s hs 1).2
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h₀ h₁
  refine ⟨fun l => ⟨continuousAt_scaled_presentation ?_ (hWitness s hs l).1, hnorm l⟩, ?_, (start s hs _ h₀).1, ?_,
    ((hStep s hs.1).matched_iff_integrally_closed cl hGlConj nm hCSpec hk hg').2 hn, hsep⟩
  · exact ((hμ (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl
  · refine (finite_nonseparable_on_segment cl pf hCSpec hk hg' hd (fun l => (hWitness s hs l).2) (start s hs _ h₀).2).subset ?_
    exact fun l hl h => hl ⟨hnorm l, (sc k d _ _ (hκ s hs) hk).1.2 h⟩
  · rw [IsShiftedPlanePresentation.unique2 cl pf hCSpec hk hg' hd h₁ (hStep s hs.1)]

end ArithmeticCore.MilnorWood2.LaurentBasics
