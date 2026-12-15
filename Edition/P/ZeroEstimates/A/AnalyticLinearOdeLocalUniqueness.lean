/- Reading edition
Proves that a complex function analytic at a point ρ with f(ρ) = 0 and satisfying f'(z) =
-V(z) f(z) near ρ for continuous V must vanish identically on a neighborhood of ρ.
-/

module

public import Mathlib

@[expose] public section

namespace ZeroEstimates

open Real MeasureTheory Filter Topology

theorem eventually_zero_of_analytic_ode {f V : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hV : ContinuousAt V ρ) (h0 : f ρ = 0)
    (hDerivEq13 : ∀ᶠ z in 𝓝 ρ, deriv f z = -(V z * f z)) :
    ∀ᶠ z in 𝓝 ρ, f z = 0 := by
  by_contra hNonzero
  obtain ⟨n, g, hg, hgNe, hfg⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hNonzero
  have hn : n ≠ 0 := by
    rintro rfl
    have h1 := hfg.self_of_nhds
    rw [pow_zero, one_smul] at h1
    exact hgNe (h1 ▸ h0)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hfg' : f =ᶠ[𝓝 ρ] fun z => (z - ρ) ^ (m + 1) * g z :=
    hfg.mono fun z hz => by rw [hz, smul_eq_mul]
  have hk : ∀ᶠ z in 𝓝[≠] ρ,
      ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z) = 0 := by
    have hEventually := hfg'.deriv.and (hDerivEq13.and (hfg'.and hg.eventually_analyticAt))
    filter_upwards [nhdsWithin_le_nhds hEventually, self_mem_nhdsWithin] with z hz hzρ
    obtain ⟨hzDist, hzAux8, hfz, hzSpec⟩ := hz
    have hzρ' : z - ρ ≠ 0 := sub_ne_zero.mpr hzρ
    have hD := ((((hasDerivAt_id' z).sub_const ρ).pow (m + 1)).mul
      hzSpec.differentiableAt.hasDerivAt).deriv
    have hzDistLe := hzDist.trans hD
    simp only [Nat.add_sub_cancel, mul_one, Pi.pow_apply] at hzDistLe
    push_cast at hzDistLe
    apply mul_left_cancel₀ (pow_ne_zero m hzρ')
    linear_combination -hzDistLe + hzAux8 - V z * hfz
  have hContAt : ContinuousAt
      (fun z => ((m : ℂ) + 1) * g z + (z - ρ) * (deriv g z + V z * g z)) ρ :=
    (continuousAt_const.mul hg.continuousAt).add ((continuousAt_id.sub continuousAt_const).mul
      (hg.deriv.continuousAt.add (hV.mul hg.continuousAt)))
  have hlim := tendsto_nhds_unique (hContAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hk.mono fun z hz => hz.symm))
  simp only [sub_self, zero_mul, add_zero] at hlim
  rcases mul_eq_zero.mp hlim with h1 | h1
  · exact Nat.cast_add_one_ne_zero m h1
  · exact hgNe h1

end ZeroEstimates
