/- Reading edition
P.M60410 · When can an analytic germ be written through another one?

Let h and g be analytic at 0 with h(0) = g(0) = 0, and let h not be zero near 0. Then there are m ≥
1 and an analytic ψ with ψ(0) = 0 and
  h(ψ(s)) = g(sᵐ)  for s near 0
(`exists_reparam_comp_pow`, source lines 128–146). Here m is the order of vanishing of h at 0.

· Roots of units (59–75). If w(0) ≠ 0, then w has an analytic k-th root near 0. One takes a k-th
  root of w(0) and the principal k-th root of w(s)/w(0), which is close to 1.
· h is a power of a coordinate (99–117). Write h(s) = sᵐ u(s) with u(0) ≠ 0 and take v with
  vᵐ = u. Then h = Hᵐ for H(s) = s v(s), and H′(0) = v(0) ≠ 0. The hypothesis h(0) = 0 gives m ≥ 1.
· H has an analytic local right inverse G with G(0) = 0 (119–126).
· g(sᵐ) is an m-th power (77–97). Write g(s) = sʲ w(s) with w(0) ≠ 0. Then g(sᵐ) = (sʲ r(s))ᵐ, where
  r is an m-th root of w(sᵐ). The hypothesis g(0) = 0 gives j ≥ 1, so y(s) = sʲ r(s) has y(0) = 0.
  If g is zero near 0, take y = 0.
· With ψ = G ∘ y one gets h(ψ(s)) = H(G(y(s)))ᵐ = y(s)ᵐ = g(sᵐ).

The power sᵐ is needed: for h(s) = s² and g(s) = s no analytic ψ has ψ(s)² = s, but ψ(s) = s solves
ψ(s)² = s² = g(s²).

Lines 15–49 pass between germs and representatives, and lines 150–163 state the result for germs.
P.M36421 applies it with h built from the modular function j.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.P

open Filter Topology

noncomputable section

namespace GermReparam

def germOf (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : analyticGerms := ⟨((g : ℂ → ℂ) : ComplexGerm), g, hg, rfl⟩

theorem rep_germOf (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : germRepresentative (germOf g hg) =ᶠ[𝓝 0] g :=
  Germ.coe_eq.mp (germ_out_eq (germOf g hg))

theorem ev_germOf (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 0) : ev (germOf g hg) = g 0 := rfl

theorem ev_eq_rep_zero (f : analyticGerms) : ev f = germRepresentative f 0 := by
  show Germ.valueRingHom (f : ComplexGerm) = germRepresentative f 0
  rw [← germ_out_eq f]
  rfl

theorem exists_representative (f : analyticGerms) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ germRepresentative f =ᶠ[𝓝 0] g ∧ g 0 = ev f := by
  obtain ⟨g, hg, h⟩ := exists_analytic_rep f
  exact ⟨g, hg, h, by rw [ev_eq_rep_zero]; exact h.eq_of_nhds.symm⟩

theorem eq_zero_of_rep_eventually_zero (f : analyticGerms) (h : germRepresentative f =ᶠ[𝓝 0] 0) : f = 0 := by
  apply Subtype.ext
  rw [← germ_out_eq f]
  exact Germ.coe_eq.mpr h

theorem not_eventually_zero_of_ne_zero (f : analyticGerms) (hf : f ≠ 0) (g : ℂ → ℂ) (hg : germRepresentative f =ᶠ[𝓝 0] g) :
    ¬ ∀ᶠ z in 𝓝 (0 : ℂ), g z = 0 := by
  intro hz
  apply hf
  apply eq_zero_of_rep_eventually_zero
  filter_upwards [hg, hz] with s a b
  rw [Pi.zero_apply, a, b]

theorem rep_powSubst (e : ℕ+) (y : analyticGerms) : germRepresentative (powSubst e y) =ᶠ[𝓝 0] fun s => germRepresentative y (s ^ (e : ℕ)) := by
  apply Germ.coe_eq.mp
  rw [germ_out_eq]
  show germPowSubst e (y : ComplexGerm) = _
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
  have hT : Tendsto (germRepresentative (GermReparam.germOf ψ hψ)) (𝓝 0) (𝓝 0) := by
    have h1 := Tendsto.congr' hPsiResult.symm hψ.continuousAt.tendsto
    rwa [hPsiSpec] at h1
  filter_upwards [hT.eventually hfh, hPsiResult, hcomp, GermReparam.rep_powSubst m y,
    (GermReparam.tendsto_pow_nhds_zero_of_ne (m : ℕ) (PNat.ne_zero m)).eventually hfy] with s a b c d e
  rw [a, b, c, d, e]

end

end ModularUnlikelyIntersections.P
