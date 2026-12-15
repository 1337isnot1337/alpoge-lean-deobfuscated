/- Reading edition
Proves that an analytic function vanishing to order at least five at zero and satisfying
z²D″ − 12D = z²wD near zero is identically zero near zero.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem eventually_zero_of_ode_of_high_vanishing {D w : ℂ → ℂ} (hD : AnalyticAt ℂ D 0) (hw : AnalyticAt ℂ w 0)
    (h0 : ∀ k ≤ 4, iteratedDeriv k D 0 = 0)
    (hE : ∀ᶠ z in 𝓝 0, z ^ 2 * iteratedDeriv 2 D z - 12 * D z = z ^ 2 * w z * D z) :
    D =ᶠ[𝓝 0] 0 := by
  by_contra hNonzero
  have h5 : ((5 : ℕ) : ℕ∞) ≤ analyticOrderAt D 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hD).2 fun i hi => h0 i (by omega)
  obtain ⟨m, g, hg, hg0, hKey⟩ := hD.exists_eventuallyEq_pow_smul_nonzero_iff.2 hNonzero
  have hm : analyticOrderAt D 0 = m := hD.analyticOrderAt_eq_natCast.2 ⟨g, hg, hg0, hKey⟩
  have hStep : 5 ≤ m := by rw [hm] at h5; exact_mod_cast h5
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  simp only [sub_zero, smul_eq_mul] at hKey
  set G : ℂ → ℂ := fun z => z ^ (n + 2) * g z with hGEq2
  set H₁ : ℂ → ℂ := fun z => ((n : ℂ) + 2) * z ^ (n + 1) * g z + z ^ (n + 2) * deriv g z
    with succ_index
  set H₂ : ℂ → ℂ := fun z => ((n : ℂ) + 2) * ((n : ℂ) + 1) * z ^ n * g z
    + 2 * ((n : ℂ) + 2) * z ^ (n + 1) * deriv g z + z ^ (n + 2) * deriv (deriv g) z with mem_def2
  have hGEq3 : D =ᶠ[𝓝 0] G := hKey
  have hG₁ : deriv G =ᶠ[𝓝 0] H₁ := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have := (hasDerivAt_pow (n + 2) z).mul hz.differentiableAt.hasDerivAt
    rw [show deriv G z = _ from this.deriv]
    simp only [succ_index, show n + 2 - 1 = n + 1 by omega]
    push_cast
    ring
  have hH₁ : deriv H₁ =ᶠ[𝓝 0] H₂ := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    have := (((hasDerivAt_pow (n + 1) z).const_mul ((n : ℂ) + 2)).mul
      hz.differentiableAt.hasDerivAt).add
      ((hasDerivAt_pow (n + 2) z).mul hz.deriv.differentiableAt.hasDerivAt)
    rw [show deriv H₁ z = _ from this.deriv]
    simp only [mem_def2, show n + 2 - 1 = n + 1 by omega, show n + 1 - 1 = n by omega]
    push_cast
    ring
  have h2 : iteratedDeriv 2 D =ᶠ[𝓝 0] H₂ := by
    refine (hGEq3.iteratedDeriv 2).trans ?_
    have e : iteratedDeriv 2 G = deriv (deriv G) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [e]
    exact hG₁.deriv.trans hH₁
  set L : ℂ → ℂ := fun z => (((n : ℂ) + 2) * ((n : ℂ) + 1) - 12) * g z
    + 2 * ((n : ℂ) + 2) * z * deriv g z + z ^ 2 * deriv (deriv g) z - z ^ 2 * w z * g z
    with hLDef
  have hL : ∀ᶠ z in 𝓝[≠] (0 : ℂ), L z = 0 := by
    filter_upwards [nhdsWithin_le_nhds (hE.and (hGEq3.and h2)), self_mem_nhdsWithin]
      with z ⟨hz, hContainsBounded2, hz2⟩ hZero
    have hzAux5 : z ≠ 0 := hZero
    rw [hContainsBounded2, hz2] at hz
    have key : z ^ (n + 2) * L z = 0 := by
      simp only [hLDef, mem_def2, hGEq2] at hz ⊢
      linear_combination hz
    exact (mul_eq_zero.1 key).resolve_left (pow_ne_zero _ hzAux5)
  have hLc : ContinuousAt L 0 := by
    have c1 := hg.continuousAt
    have c2 := hg.deriv.continuousAt
    have finiteness_branch_of_auxiliary_results := hg.deriv.deriv.continuousAt
    have slotLabels := hw.continuousAt
    simp only [hLDef]
    fun_prop
  have := NormedField.nhdsNE_neBot (0 : ℂ)
  have hLBound : L 0 = 0 :=
    tendsto_nhds_unique (hLc.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hL.mono fun z hz => hz.symm))
  have hc : ((n : ℂ) + 2) * ((n : ℂ) + 1) - 12 ≠ 0 := by
    have hn : 3 ≤ n := by omega
    have : ((n + 2) * (n + 1) : ℕ) ≠ 12 := by nlinarith
    intro h
    apply this
    exact_mod_cast sub_eq_zero.1 h
  simp only [hLDef, zero_pow two_ne_zero, mul_zero, zero_mul, add_zero, sub_zero] at hLBound
  exact hg0 ((mul_eq_zero.1 hLBound).resolve_left hc)

end ArithmeticResults
