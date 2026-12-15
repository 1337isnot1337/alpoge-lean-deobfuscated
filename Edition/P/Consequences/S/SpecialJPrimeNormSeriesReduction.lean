/- Reading edition
Combines the stated special j hypotheses using compatibility of polynomial evaluation with
the Hahn series embedding and the exclusion of p dividing l.
-/

module
public import P.Consequences.A.AdaptedLiftAnalyticReductions

@[expose] public section

namespace ArithmeticResults

open StatementData PowerSeries WeierstrassCurve Filter Topology

private lemma constantCoeff_taylorSeries3 (f : ℂ → ℂ) :
    constantCoeff (taylorSeries2 f) = f 0 := by
  simp [taylorSeries2]

private lemma of_power_series_aeval (x : ℂ⟦X⟧) (q : Polynomial ℂ) :
    HahnSeries.ofPowerSeries ℤ ℂ (Polynomial.aeval x q) =
      Polynomial.aeval (HahnSeries.ofPowerSeries ℤ ℂ x) q := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr => simp [hq, hr]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, algebraMap_eq, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_eq_algebraMap, map_pow, mul_eq_mul_right_iff, pow_eq_zero_iff', ne_eq]
    left
    ext n
    simp [HahnSeries.algebraMap_apply', HahnSeries.algebraMap_apply]

private lemma not_dvd_of_special_j_prime_norm_data {p : ℕ} {j₀ a b : ℤ} {l : ℕ} {θ : ℂ} (hp : p.Prime)
    (h : SpecialJPrimeNormData p j₀ a b l θ) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) := Int.natCast_dvd_natCast.mpr hl
  have h1 : (p : ℤ) ∣ 1 := by
    rcases h with ⟨⟨-, -, -, h⟩ | ⟨-, -, -, h⟩, -⟩
    · exact (Int.dvd_add_right (dvd_pow hl' two_ne_zero)).mp h
    · exact (Int.dvd_add_right (dvd_add (dvd_pow hl' two_ne_zero) hl')).mp h
  have : p ∣ 1 := by exact_mod_cast h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem special_j_prime_norm_series_reduction : AdaptedLiftFromAnalyticInputs := by
  intro hFricke hBaseSpec hMod hFixed hPhiLemma hExpansionLemma hDerivLemma p j₀ a b l θ T x₁ xL φ hp hFifth hAlong
    hT hx₁ hxMul hMeasure hφ
  classical
  have hj : j₀ = 0 ∨ j₀ = 1728 := by
    rcases hAlong with ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩
    · exact Or.inr h
    · exact Or.inl h
  choose! f hf using hFricke j₀ p T x₁ hj hp hFifth hT hx₁
  obtain ⟨F, S, hF, hControl, hAux, hGJ, hGNe, hS⟩ := hBaseSpec j₀ p T f hj hp hFifth hT hf
  obtain ⟨hNhdsFst, -, hNhdsThd⟩ := hS.self_of_nhds
  have hModPos : 0 < l % p := Nat.pos_of_ne_zero fun h ↦
    not_dvd_of_special_j_prime_norm_data hp hAlong (Nat.dvd_of_mod_eq_zero h)
  have hModLt : l % p < p := Nat.mod_lt _ hp.pos
  have hSmulMod : l • T = (l % p) • T := by rw [← hT, mod_addOrderOf_nsmul]
  have hSmulModS : l • S 0 = (l % p) • S 0 := by rw [← hNhdsFst, mod_addOrderOf_nsmul]
  have hX1Taylor : x₁ = taylorSeries2 (f 1) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hx₁, ← (hf 1 one_pos hp.one_lt).2, one_smul]
  have hXlTaylor : xL = taylorSeries2 (f (l % p)) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [← hxMul, ← (hf _ hModPos hModLt).2, hSmulMod]
  have hXRepEq : (l • S 0).xRep 0 = specialJAutomorphismX j₀ θ ((S 0).xRep 0) := by
    have h1 := hNhdsThd 1 one_pos hp.one_lt
    rw [one_smul] at h1
    rw [hSmulModS, hNhdsThd _ hModPos hModLt, h1, ← constantCoeff_taylorSeries3 (f (l % p)), ← hXlTaylor, hMeasure,
      hX1Taylor, constantCoeff_taylorSeries3]
  obtain ⟨τ, τ₀, A, B, C', D, hTau0Im, hTauMem, hTauCont, hTauZero, hDetEq, hJTau0, hfix, hTauSpec16⟩ :=
    hMod j₀ p S f a b l θ hj hp hFifth hAlong (fun k hk hk' ↦ (hf k hk hk').1)
      (hS.mono fun t ht ↦ ⟨ht.1, ht.2.2⟩) hXRepEq
  have hDetPos : 0 < A * D - B * C' := by rw [hDetEq]; exact_mod_cast hp.pos
  obtain ⟨ψ, hPsiSpec, hPsiNonneg, hPsiExp, hiso⟩ := hFixed j₀ τ₀ A B C' D hj hTau0Im hTauMem hJTau0 hDetPos hfix
  have hExpansion := hExpansionLemma (j₀ : ℂ) ψ τ₀ A B C' D hTau0Im hDetPos hJTau0 hPsiSpec hPsiExp hiso
  have hDeriv := hDerivLemma (j₀ : ℂ) (deriv ψ 0) ψ hPsiSpec hPsiNonneg rfl hExpansion
  have hJAtZero : jInv2 (specialJFamily j₀ (0 : ℂ)) = j₀ := by
    rw [← hTauSpec16.self_of_nhds.1, hTauZero, hJTau0]
  have hTauTendsto : Tendsto τ (𝓝 0) (𝓝 τ₀) := hTauZero ▸ hTauCont.tendsto
  have hFEventually : ∀ᶠ t in 𝓝 (0 : ℂ),
      F t = (j₀ : ℂ) + ψ ((fun t : ℂ ↦ jInv2 (specialJFamily j₀ t)) t - j₀) := by
    filter_upwards [hS, hTauSpec16, hTauTendsto.eventually hPsiExp] with t h1 h2 h3
    rw [h1.2.1, ← h2.2, h3, h2.1]
  have hSeriesApprox : ∀ μ : ℕ, ∃ g : ℂ⟦X⟧, taylorSeries2 F - C (j₀ : ℂ) -
      Polynomial.aeval (taylorSeries2 (fun t : ℂ ↦ jInv2 (specialJFamily j₀ t)) - C (j₀ : ℂ))
        (trunc μ φ) =
      (taylorSeries2 (fun t : ℂ ↦ jInv2 (specialJFamily j₀ t)) - C (j₀ : ℂ)) ^ μ * g := by
    intro μ
    obtain ⟨g, hg⟩ := hφ.2 μ
    refine ⟨g, HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_⟩
    have hc : HahnSeries.ofPowerSeries ℤ ℂ (C (j₀ : ℂ)) = (j₀ : LaurentSeries ℂ) := by
      rw [show C (j₀ : ℂ) = ((j₀ : ℤ) : ℂ⟦X⟧) from map_intCast C j₀, map_intCast]
    simp only [map_sub, map_mul, map_pow, of_power_series_aeval, hControl, hGJ, hc]
    exact hg
  have hPhi := hPhiLemma (j₀ : ℂ) F (fun t : ℂ ↦ jInv2 (specialJFamily j₀ t)) ψ φ hF hAux hPsiSpec hJAtZero
    hGNe hFEventually hSeriesApprox
  rw [hPhi, hDeriv.2.1]
  exact hDeriv

end ArithmeticResults
