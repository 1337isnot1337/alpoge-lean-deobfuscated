/- Reading edition
Constructs analytic families of bounded plane presentations for a holomorphically varying
curve, showing separability of the discriminant persists on a punctured neighbourhood, and
under extra hypotheses obtains a nondegenerate such family.
-/

import P.GeometricBounds.S.ShiftedPlanePresentationsAndSeparability

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {g k d : ℕ}

theorem exists_analytic_presentation_family (pf : FamilyPresentationRegular) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    {C : ℂ → SaturatedFiltration ℂ g} {r : ℝ} (hr : 0 < r) (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧ (C s).IsStandard) (a : Fin k → ℂ) :
    ∃ u : ℂ → WeightedPlaneAndMonicCoefficients k d, AnalyticAt ℂ u 0 ∧ (∀ s ∈ ball (0 : ℂ) r, IsShiftedPlanePresentation (C s) a 0 (u s)) ∧
      ∀ s₀ ∈ ball (0 : ℂ) r, (monicPolyOfCoeffs (u s₀).2).Separable → ∀ᶠ s in 𝓝[≠] (0 : ℂ), (monicPolyOfCoeffs (u s).2).Separable := by
  let S : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {F | DifferentiableOn ℂ F (ball 0 r)}
      mul_mem' := fun h h' => DifferentiableOn.mul h h'
      add_mem' := fun h h' => DifferentiableOn.add h h'
      algebraMap_mem' := fun c => differentiableOn_const c }
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf.exists_planeModel_family_mem (O := ball (0 : ℂ) r) ⟨0, mem_ball_self hr⟩ S
    (fun F hF F' h => DifferentiableOn.congr hF fun s hs => (h hs).symm) (G := (C 0).order_nonpos_and_gap_encard_eq) (C := C)
    (a := fun _ => a) (a' := fun _ => 0) hk hg hd (fun s hs => (hC s hs).symm) hc
    (fun j => differentiableOn_const (a j)) fun _ => differentiableOn_const 0
  have han : ∀ F ∈ S, AnalyticOnNhd ℂ F (ball 0 r) := fun F hF => DifferentiableOn.analyticOnNhd hF isOpen_ball
  refine ⟨u, ?_, h₄, fun s₀ hs₀ hsep => ?_⟩
  · exact AnalyticAt.prod (f := fun s => (u s).1) (g := fun s => (u s).2)
      (analyticAt_pi_iff.2 fun i => han _ (h₁ i) 0 (mem_ball_self hr))
      (analyticAt_pi_iff.2 fun i => han _ (h₂ i) 0 (mem_ball_self hr))
  · by_contra hno
    have hfr : ∃ᶠ s in 𝓝[≠] (0 : ℂ), (monicPolyOfCoeffs (u s).2).discr = 0 :=
      (not_eventually.1 hno).mono fun s hs => by simpa [monicPolynomial_separable_iff] using hs
    exact (monicPolynomial_separable_iff _).1 hsep ((han _ h₃).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball 0 r).isPreconnected (mem_ball_self hr) hfr hs₀)

theorem exists_nondegenerate_analytic_family (cl : StandardFiltrationSpan) (genusGap : GenusGapProperties) (pf : FamilyPresentationRegular) (sp : IsVanishingSet) (hTransfer63 : MonomialLiftOfResiduePowers)
    (hg : 2 * g + 2 ≤ k) (hd : d + 1 = 2 * g + k) {C : ℂ → SaturatedFiltration ℂ g} {r : ℝ} (hr : 0 < r)
    (hc : ∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r))
    (hC : ∀ s ∈ ball (0 : ℂ) r, (C s).order_nonpos_and_gap_encard_eq = (C 0).order_nonpos_and_gap_encard_eq ∧ (C s).IsStandard) (hb : ¬ (C 0).errorSubspace) {s₀ : ℂ}
    (hs₀ : s₀ ∈ ball (0 : ℂ) r) {α : Fin k → ℂ} {α' : Fin (k + 1) → ℂ} {v : WeightedPlaneAndMonicCoefficients k d} (hWitness : IsShiftedPlanePresentation (C s₀) α α' v)
    (hsep : (monicPolyOfCoeffs v.2).Separable) : ∃ (a : Fin k → ℂ) (u : ℂ → WeightedPlaneAndMonicCoefficients k d), AnalyticAt ℂ u 0 ∧ ¬ WeightedPlaneAndMonicCoefficients.HasSeparatedExceptionalFiber u ∧
      (∀ s ∈ ball (0 : ℂ) r, IsShiftedPlanePresentation (C s) a 0 (u s)) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), (monicPolyOfCoeffs (u s).2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have h₀ := (hC 0 (mem_ball_self hr)).2
  obtain ⟨B, -, hB, -⟩ := (genusGap.2 _ g (genusGap.1 g _ h₀)).2.2.2
  obtain ⟨Q₂, hQ₂, hinj⟩ := sp g k (C 0) B h₀ hB hg
  obtain ⟨Q₁, hQ₁⟩ := exists_separable_iff_eval_ne_zero cl pf (hC s₀ hs₀).2 hk hg' hd
  have hQOneNe : Q₁ ≠ 0 := by
    rintro rfl
    exact (hQ₁ α α' v hWitness).1 hsep (map_zero _)
  obtain ⟨a, ha⟩ : ∃ a, MvPolynomial.eval a (Q₁ * Q₂) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hQOneNe hQ₂ (MvPolynomial.funext fun a => by rw [h a, map_zero])
  rw [map_mul, mul_ne_zero_iff] at ha
  obtain ⟨u, hu, hUBound, hs⟩ := exists_analytic_presentation_family pf hk hg' hd hr hc hC a
  refine ⟨a, u, hu, fun hcusp => hb ?_, hUBound, hs s₀ hs₀ ((hQ₁ a 0 _ (hUBound s₀ hs₀)).2 ha.1)⟩
  refine hTransfer63 g k d C a u B hk hg' hd ⟨r, hr, hc, fun s hs => ⟨(hC s hs).1, (hC s hs).2, fun φ f hφ hf => ?_⟩⟩ hB
    (fun φ hφ => hinj a φ ha.2 hφ) hcusp
  exact hUBound s hs φ f hφ (hf.trans (shift_zero2 _ _).symm)

end ArithmeticCore.MilnorWood2.LaurentBasics
