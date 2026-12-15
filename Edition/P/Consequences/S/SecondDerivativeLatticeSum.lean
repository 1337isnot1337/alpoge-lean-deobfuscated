/- Reading edition
Proves ℘″ equals 6℘² − g2/2 off the lattice, first where ℘′ is nonzero and then everywhere
by isolated zeros, and expresses it as six times the sum of inverse fourth powers.
-/

module
public import P.Consequences.I.IsogenyEstimateStatements

@[expose] public section

namespace ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate

namespace SecondDerivSumFormula

open Filter Topology

theorem deriv_deriv_weierstrass_p_eq_sum_inv_pow (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.sumInvPow z 4 := by
  have h := Λ.deriv_derivWeierstrassPExcept_self z
  rwa [Λ.derivWeierstrassPExcept_of_notMem z hz] at h

theorem deriv_weierstrass_p_order_ne_top (Λ : PeriodPair) :
    meromorphicOrderAt Λ.derivWeierstrassP 0 ≠ ⊤ := by
  intro htop
  rw [meromorphicOrderAt_eq_top_iff] at htop
  set q : ℂ → ℂ := fun w => w ^ 3 * Λ.derivWeierstrassPExcept 0 w - 2 with hq
  have hcont : ContinuousAt q 0 :=
    (continuousAt_id.pow 3).mul (Λ.analyticAt_derivWeierstrassPExcept 0).continuousAt |>.sub
      continuousAt_const
  have hlim : Tendsto q (𝓝[≠] 0) (𝓝 (-2)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [hq] using this
  have hZeroTerm : Tendsto q (𝓝[≠] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [htop, self_mem_nhdsWithin] with w hw hw0
    have hw0 : w ≠ 0 := hw0
    have hExpansion := Λ.derivWeierstrassPExcept_def 0 w
    simp only [ZeroMemClass.coe_zero, sub_zero] at hExpansion
    rw [hq]
    simp only
    rw [hExpansion, hw]
    field_simp
    ring
  have := tendsto_nhds_unique hlim hZeroTerm
  norm_num at this

theorem deriv_weierstrass_p_eventually_ne_zero (Λ : PeriodPair) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, Λ.derivWeierstrassP w ≠ 0 := by
  have hMeromorphic2 : MeromorphicOn Λ.derivWeierstrassP Set.univ :=
    fun x _ => Λ.meromorphic_derivWeierstrassP x
  have hNonzero : meromorphicOrderAt Λ.derivWeierstrassP z ≠ ⊤ :=
    hMeromorphic2.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 0)
      (Set.mem_univ z) (deriv_weierstrass_p_order_ne_top Λ)
  exact (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (Λ.meromorphic_derivWeierstrassP z)).1
    hNonzero

theorem deriv_deriv_wp_of_ne_zero (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice)
    (h0 : Λ.derivWeierstrassP z ≠ 0) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  have hP : HasDerivAt Λ.weierstrassP (Λ.derivWeierstrassP z) z := by
    have hd := (Λ.differentiableOn_weierstrassP z hz).differentiableAt (hopen.mem_nhds hz)
    simpa using hd.hasDerivAt
  have hP' : HasDerivAt Λ.derivWeierstrassP (deriv Λ.derivWeierstrassP z) z :=
    ((Λ.differentiableOn_derivWeierstrassP z hz).differentiableAt (hopen.mem_nhds hz)).hasDerivAt
  have hF := hP'.pow 2
  have hG := (((hP.pow 3).const_mul 4).sub (hP.const_mul Λ.g₂)).sub_const Λ.g₃
  have heq : (fun w => Λ.derivWeierstrassP w ^ 2) =ᶠ[𝓝 z]
      fun w => 4 * Λ.weierstrassP w ^ 3 - Λ.g₂ * Λ.weierstrassP w - Λ.g₃ := by
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact Λ.derivWeierstrassP_sq w hw
  have huniq := (hF.congr_of_eventuallyEq heq.symm).unique hG
  simp only [Nat.cast_ofNat] at huniq
  have key : Λ.derivWeierstrassP z * (2 * (deriv Λ.derivWeierstrassP z -
      (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2))) = 0 := by
    linear_combination huniq
  rcases mul_eq_zero.1 key with h | h
  · exact absurd h h0
  · have h2 := (mul_eq_zero.1 h).resolve_left two_ne_zero
    exact sub_eq_zero.1 h2

theorem deriv_deriv_weierstrass_p2 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) :
    deriv Λ.derivWeierstrassP z = 6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2 := by
  have hopen : IsOpen (Λ.lattice : Set ℂ)ᶜ := Λ.isClosed_lattice.isOpen_compl
  set h : ℂ → ℂ := fun w => deriv Λ.derivWeierstrassP w - (6 * Λ.weierstrassP w ^ 2 - Λ.g₂ / 2)
    with hh
  have hcont : ContinuousAt h z :=
    ((Λ.analyticOnNhd_derivWeierstrassP z hz).deriv.continuousAt).sub
      (((Λ.analyticOnNhd_weierstrassP z hz).continuousAt.pow 2).const_mul 6 |>.sub
        continuousAt_const)
  have hZeroTerm : Tendsto h (𝓝[≠] z) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [deriv_weierstrass_p_eventually_ne_zero Λ z,
      eventually_nhdsWithin_of_eventually_nhds (hopen.mem_nhds hz)] with w hw hFieldL
    rw [hh]
    simp only
    rw [deriv_deriv_wp_of_ne_zero Λ hFieldL hw, sub_self]
  have := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hZeroTerm
  exact sub_eq_zero.1 this

end SecondDerivSumFormula

theorem second_deriv_sum_formula_holds : SecondDerivSumFormula := by
  intro Λ z hz
  have h := (Λ.hasSum_sumInvPow z (r := 4) (by norm_num)).mul_left 6
  rw [← SecondDerivSumFormula.deriv_deriv_weierstrass_p2 Λ hz,
    SecondDerivSumFormula.deriv_deriv_weierstrass_p_eq_sum_inv_pow Λ hz]
  convert h using 2 with ω
  ring

end ArithmeticResults.EllipticTorsionTheory.IsogenyEstimate
