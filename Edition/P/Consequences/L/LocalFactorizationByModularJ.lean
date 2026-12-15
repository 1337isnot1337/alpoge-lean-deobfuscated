/- Reading edition
Factors an analytic function locally by a prescribed power of the modular j difference
away from j-values 0 and 1728.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.J.JInvariantRamificationOrders

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open UpperHalfPlane Filter

theorem exists_analytic_factor_modular_j_pow {f : ℂ → ℂ} {τ : ℍ} (hf : AnalyticAt ℂ f τ)
    (h0 : modularJ τ ≠ 0) (h1728 : modularJ τ ≠ 1728) (e : ℕ) (he : (e : ℕ∞) ≤ analyticOrderAt f τ) :
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H τ ∧
      (∀ᶠ z in nhds (τ : ℂ), f z = (modularJ (ofComplex z) - modularJ τ) ^ e * H z) ∧
      (analyticOrderAt f τ = e → H τ ≠ 0) := by
  set u : ℂ → ℂ := fun z => modularJ (ofComplex z) - modularJ τ with huDef
  have hu1 : analyticOrderAt u τ = 1 := by
    simpa [h0, h1728] using j_ramification_order τ
  have hua : AnalyticAt ℂ u τ := (analyticOrderAt_ne_zero.1 (by rw [hu1]; exact one_ne_zero)).1
  obtain ⟨v, hva, hvNe, hvu⟩ := (hua.analyticOrderAt_eq_natCast (n := 1)).1 (by exact_mod_cast hu1)
  by_cases htop : analyticOrderAt f τ = ⊤
  · refine ⟨0, analyticAt_const, ?_, fun h => absurd (htop.symm.trans h) (ENat.top_ne_natCast e)⟩
    filter_upwards [analyticOrderAt_eq_top.1 htop] with z hz
    simp [hz]
  · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 htop
    have heLe : e ≤ k := by exact_mod_cast (hk ▸ he)
    obtain ⟨g, hga, hg0, hfg⟩ := (hf.analyticOrderAt_eq_natCast (n := k)).1 hk.symm
    have hvc : ContinuousAt v τ := hva.continuousAt
    have hEventuallyNe : ∀ᶠ z in nhds (τ : ℂ), v z ≠ 0 := hvc.eventually_ne hvNe
    refine ⟨fun z => (z - τ) ^ (k - e) * g z / v z ^ e, ?_, ?_, ?_⟩
    · exact (((analyticAt_id.sub analyticAt_const).pow _).mul hga).div (hva.pow e)
        (pow_ne_zero e hvNe)
    · filter_upwards [hfg, hvu, hEventuallyNe] with z hfz hvz hzAux2
      have hjDiffFactor : modularJ (ofComplex z) - modularJ τ = (z - τ) * v z := by
        simpa [huDef] using hvz
      rw [hfz, hjDiffFactor, smul_eq_mul, mul_pow]
      have hk' : k = e + (k - e) := (Nat.add_sub_cancel' heLe).symm
      conv_lhs => rw [hk', pow_add]
      field_simp
    · intro hfe
      have hkEqE : k = e := by exact_mod_cast hk.trans hfe
      subst hkEqE
      simp [hg0, hvNe]

end ArithmeticResults.DegreeTheory
