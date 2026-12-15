/- Reading edition
Proves that for analytic germs h, g vanishing at zero with h not identically zero, some
analytic ψ with ψ(0)=0 satisfies h∘ψ = g(sᵐ), using local k-th roots and inverse
functions.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P

open Filter Topology

noncomputable section

namespace GermReparam

def germOf (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : CoordPolynomial := ⟨((g : ℂ → ℂ) : hG7), g, hg, rfl⟩

theorem rep_germOf (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : toFun2 (germOf g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (germ_out_eq (germOf g hg))

theorem ev_germOf (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (germOf g hg) = g 0 := rfl

theorem ev_eq_rep_zero (f : CoordPolynomial) : ev f = toFun2 f 0 := by
  show Germ.valueRingHom (f : hG7) = toFun2 f 0
  rw [← germ_out_eq f]
  rfl

theorem exists_representative (f : CoordPolynomial) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ toFun2 f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := exists_analytic_rep f
  exact ⟨g, hg, h, by rw [ev_eq_rep_zero]; exact h.eq_of_nhds.symm⟩

theorem eq_zero_of_rep_eventually_zero (f : CoordPolynomial) (h : toFun2 f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← germ_out_eq f]
  exact Germ.coe_eq.mpr h

theorem not_eventually_zero_of_ne_zero (f : CoordPolynomial) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : toFun2 f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply eq_zero_of_rep_eventually_zero
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem rep_powSubst (e : ℕ+) (y : CoordPolynomial) : toFun2 (x_of_ground_relation_and_m e y) =ᶠ[𝓝 0] fun s => toFun2 y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [germ_out_eq]
  show germPowSubst e (y : hG7) = _
  rw [← germ_out_eq y]
  rfl

theorem tendsto_pow_nhds_zero_of_ne (N : ℕ) (hN : N ≠ 0) : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℂ => s ^ N) (𝓝 0) (𝓝 ((0 : ℂ) ^ N)) := (continuous_pow N).tendsto 0
  rwa [zero_pow hN] at h

theorem analyticAt_comp_pow (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (k : ℕ) (hk : k ≠ 0) :
    AnalyticAt ℂ (fun s => w (s ^ k)) 0 :=
  hw.comp_of_eq (analyticAt_id.pow k) (by simp [hk])

theorem exists_analytic_nth_root (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    ∃ w : ℂ → ℂ, AnalyticAt ℂ w 0 ∧ w 0 ≠ 0 ∧ ∀ s, w s ^ k = g s := by
  have key : ∀ s, (g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹)) ^ k = g s := by
    intro s
    rw [mul_pow, Complex.cpow_nat_inv_pow _ hk, Complex.cpow_nat_inv_pow _ hk]
    field_simp
  refine ⟨fun s => g 0 ^ ((k : ℂ)⁻¹) * (g s / g 0) ^ ((k : ℂ)⁻¹), ?_, ?_, key⟩
  · apply analyticAt_const.mul
    apply AnalyticAt.cpow (hg.div analyticAt_const h0) analyticAt_const
    show g 0 / g 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · intro hz
    apply h0
    rw [← key 0]
    simp only at hz
    rw [hz, zero_pow hk]

theorem exists_kth_root_comp_pow (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0) (k : ℕ)
    (hk : k ≠ 0) :
    ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧ ∀ᶠ s in 𝓝 0, y s ^ k = g (s ^ k) := by
  have hT := tendsto_pow_nhds_zero_of_ne k hk
  by_cases hz : ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0
  · refine ⟨fun _ => 0, analyticAt_const, rfl, ?_⟩
    filter_upwards [hT.eventually hz] with s hs
    rw [hs, zero_pow hk]
  · obtain ⟨j, w, hw, hw0, hEventuallyEq2⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    have hj : j ≠ 0 := by
      rintro rfl
      have h1 := hEventuallyEq2.self_of_nhds
      rw [h0, sub_zero, pow_zero, one_smul] at h1
      exact hw0 h1.symm
    obtain ⟨r, hr, -, hrk⟩ := exists_analytic_nth_root _ (analyticAt_comp_pow w hw k hk)
      (by simpa [zero_pow hk] using hw0) k hk
    refine ⟨fun s => s ^ j * r s, (analyticAt_id.pow j).mul hr, by simp [hj], ?_⟩
    filter_upwards [hT.eventually hEventuallyEq2] with s hs
    rw [hs, mul_pow, hrk s]
    simp only [sub_zero, smul_eq_mul]
    ring

theorem eq_pow_of_local_coordinate (h : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (h0 : h 0 = 0)
    (hNonzero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ H : ℂ → ℂ, AnalyticAt ℂ H 0 ∧ H 0 = 0 ∧ deriv H 0 ≠ 0 ∧
      ∀ᶠ s in 𝓝 0, h s = H s ^ n := by
  obtain ⟨n, u, hu, hu0, hEventuallyEq⟩ := hh.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hNonzero
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := hEventuallyEq.self_of_nhds
    rw [h0, sub_zero, pow_zero, one_smul] at h1
    exact hu0 h1.symm
  obtain ⟨v, hV, hVDeriv, hVSpec⟩ := exists_analytic_nth_root u hu hu0 n hn
  refine ⟨n, hn, fun s => s * v s, analyticAt_id.mul hV, by simp, ?_, ?_⟩
  · have hd : HasDerivAt (fun s => s * v s) (1 * v 0 + 0 * deriv v 0) 0 :=
      (hasDerivAt_id' (0 : ℂ)).mul hV.differentiableAt.hasDerivAt
    rw [hd.deriv]
    simpa using hVDeriv
  · filter_upwards [hEventuallyEq] with s hs
    rw [hs, mul_pow, hVSpec s]
    simp only [sub_zero, smul_eq_mul]

theorem exists_analytic_local_right_inverse (H : ℂ → ℂ) (hH : AnalyticAt ℂ H 0) (h0 : H 0 = 0) (hd : deriv H 0 ≠ 0) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G 0 ∧ G 0 = 0 ∧ ∀ᶠ s in 𝓝 0, H (G s) = s := by
  have hA := hH.analyticAt_localInverse hd
  have hI : hH.hasStrictDerivAt.localInverse H (deriv H 0) 0 hd (H 0) = 0 :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hR := hH.hasStrictDerivAt.eventually_right_inverse hd
  rw [h0] at hA hI hR
  exact ⟨_, hA, hI, hR⟩

theorem exists_reparam_comp_pow (h g : ℂ → ℂ) (hh : AnalyticAt ℂ h 0) (hg : AnalyticAt ℂ g 0) (h0 : h 0 = 0)
    (hStepAux5 : g 0 = 0) (hNonzero : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), h z = 0) :
    ∃ m : ℕ+, ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = 0 ∧
      ∀ᶠ s in 𝓝 0, h (ψ s) = g (s ^ (m : ℕ)) := by
  obtain ⟨n, hn, H, hH, hHNonneg, hHAux, hHSpec⟩ := eq_pow_of_local_coordinate h hh h0 hNonzero
  obtain ⟨G, hG, hGEq, hHG⟩ := exists_analytic_local_right_inverse H hH hHNonneg hHAux
  obtain ⟨y, hy, hy0, hYSpec⟩ := exists_kth_root_comp_pow g hg hStepAux5 n hn
  have hGYAnalytic : AnalyticAt ℂ (fun s => G (y s)) 0 := hG.comp_of_eq hy hy0
  have hGYZero : G (y 0) = 0 := by rw [hy0, hGEq]
  refine ⟨⟨n, Nat.pos_of_ne_zero hn⟩, fun s => G (y s), hGYAnalytic, hGYZero, ?_⟩
  have hyT : Tendsto y (𝓝 0) (𝓝 0) := by
    have h1 := hy.continuousAt.tendsto
    rwa [hy0] at h1
  have hGYTendsto : Tendsto (fun s => G (y s)) (𝓝 0) (𝓝 0) := by
    have h1 := hGYAnalytic.continuousAt.tendsto
    rwa [hGYZero] at h1
  filter_upwards [hGYTendsto.eventually hHSpec, hyT.eventually hHG, hYSpec] with s h1 h2 h3
  show h (G (y s)) = g (s ^ n)
  rw [h1, h2, h3]

end GermReparam

theorem analytic_reparametrization_holds : AnalyticReparametrization := by
  intro h y hNonzero hY hYEq5
  obtain ⟨h', hh', hfh, hHZero⟩ := GermReparam.exists_representative h
  obtain ⟨y', hy', hfy, hy0⟩ := GermReparam.exists_representative y
  obtain ⟨m, ψ, hψ, hPsiSpec, hcomp⟩ := GermReparam.exists_reparam_comp_pow h' y' hh' hy' (hHZero.trans hY)
    (hy0.trans hYEq5) (GermReparam.not_eventually_zero_of_ne_zero h hNonzero h' hfh)
  refine ⟨m, GermReparam.germOf ψ hψ, (GermReparam.ev_germOf ψ hψ).trans hPsiSpec, ?_⟩
  have hPsiResult := GermReparam.rep_germOf ψ hψ
  have hT : Tendsto (toFun2 (GermReparam.germOf ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' hPsiResult.symm hψ.continuousAt.tendsto
    rwa [hPsiSpec] at h1
  filter_upwards [hT.eventually hfh, hPsiResult, hcomp, GermReparam.rep_powSubst m y,
    (GermReparam.tendsto_pow_nhds_zero_of_ne (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end ModularUnlikelyIntersections.P
