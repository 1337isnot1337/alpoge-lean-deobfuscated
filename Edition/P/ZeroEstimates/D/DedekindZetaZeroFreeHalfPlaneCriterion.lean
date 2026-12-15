/- Reading edition
Deduces that the Dedekind zeta function of a number field admits a nonvanishing
holomorphic continuation of (s - 1) ζ_K(s) to Re(s) > 1/2 from a holomorphic
logarithmic-derivative representation on that half-plane.
-/

module

public import P.ZeroEstimates.Z.ZeroFreeRegionsForDedekindZeta
public import P.ZeroEstimates.H.HolomorphicPrimitiveOnRightHalfPlane
public import P.ZeroEstimates.H.HolomorphicHalfPlaneGluing
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

namespace ZeroEstimates

open Complex Filter Topology Set NumberField

theorem hasZeroFreeHalfPlane_half_of_exp_rep (K : Type*) [Field K] [NumberField K] {P h G : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h {w : ℂ | 1 / 2 < w.re})
    (hG : DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re})
    (hP : ∀ w : ℂ, 1 < w.re → HasDerivAt P (-(G w + 1 / (w - 1))) w)
    (hζ : ∀ w : ℂ, 1 < w.re → dedekindZeta K w = exp (P w + h w)) :
    hasZeroFreeHalfPlane K (1 / 2) := by
  have hHalfPlaneOpen := isOpen_right_half_plane (1 / 2)
  have hφ : DifferentiableOn ℂ (fun w => deriv h w - G w) {w : ℂ | 1 / 2 < w.re} :=
    (hh.deriv hHalfPlaneOpen).sub hG
  obtain ⟨U, hU⟩ := exists_primitive_on_halfPlane hφ
  set Ψ : ℂ → ℂ := fun w => log (w - 1) + P w + h w with hΨ
  have hPsiDeriv : ∀ w : ℂ, 1 < w.re → HasDerivAt Ψ (deriv h w - G w) w := by
    intro w hw
    have hw1 : w - 1 ∈ slitPlane := mem_slitPlane_iff.2 (Or.inl (by simp; linarith))
    have hLogSubOneDeriv : HasDerivAt (fun t => log (t - 1)) (1 / (w - 1)) w :=
      ((hasDerivAt_id w).sub_const 1).clog hw1
    have hHasDeriv : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (hHalfPlaneOpen.mem_nhds (by simp only [mem_ofPred_eq]; linarith))).hasDerivAt
    convert (hLogSubOneDeriv.add (hP w hw)).add hHasDeriv using 1
    ring
  have hOneHalfPlaneOpen := isOpen_right_half_plane 1
  have hsub : {w : ℂ | 1 < w.re} ⊆ {w : ℂ | 1 / 2 < w.re} := fun w hw => by
    simp only [mem_ofPred_eq] at hw ⊢
    linarith
  have hD : DifferentiableOn ℂ (fun w => U w - Ψ w) {w : ℂ | 1 < w.re} := fun w hw =>
    ((hU w (hsub hw)).differentiableAt.sub (hPsiDeriv w hw).differentiableAt).differentiableWithinAt
  have hD' : EqOn (deriv fun w => U w - Ψ w) 0 {w : ℂ | 1 < w.re} := fun w hw => by
    have hd := ((hU w (hsub hw)).sub (hPsiDeriv w hw)).deriv
    rw [sub_self] at hd
    rw [Pi.zero_apply]
    exact hd
  obtain ⟨a, ha⟩ := hOneHalfPlaneOpen.exists_is_const_of_deriv_eq_zero (convex_halfSpace_re_gt 1).isPreconnected
    hD hD'
  refine ⟨fun w => exp (U w - a), fun w hw => ?_, fun w hw => ?_, fun w _ => exp_ne_zero _⟩
  · exact ((hU w hw).differentiableAt.sub_const a).cexp.differentiableWithinAt
  · have h1 : U w - a = Ψ w := by linear_combination ha w hw
    have hw0 : w - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp only [sub_re, one_re, zero_re] at this
      linarith
    simp only [h1, hΨ, hζ w hw, add_assoc, exp_add, exp_log hw0]

end ZeroEstimates
