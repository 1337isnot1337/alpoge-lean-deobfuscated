/- Reading edition
Differentiates the Weierstrass equation and uses connectedness off the lattice to
establish ℘″ = 6℘² − g2/2 even where ℘′ vanishes.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma isPreconnected_lattice_compl (L : PeriodPair) :
    IsPreconnected (L.lattice : Set ℂ)ᶜ := by
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  exact ((Set.to_countable _).isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).isPreconnected

private lemma wp_deriv_mul_second_deriv_error_zero (L : PeriodPair) {z : ℂ}
    (hz : z ∉ L.lattice) :
    L.derivWeierstrassP z *
      (deriv L.derivWeierstrassP z - (6 * L.weierstrassP z ^ 2 - L.g₂ / 2)) = 0 := by
  have hn := L.isClosed_lattice.isOpen_compl.mem_nhds hz
  have hP : HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
    simpa using (L.differentiableOn_weierstrassP.differentiableAt hn).hasDerivAt
  have hQ := (L.differentiableOn_derivWeierstrassP.differentiableAt hn).hasDerivAt
  have hsq : (fun w ↦ L.derivWeierstrassP w ^ 2) =ᶠ[𝓝 z]
      fun w ↦ 4 * L.weierstrassP w ^ 3 - L.g₂ * L.weierstrassP w - L.g₃ := by
    filter_upwards [hn] with w hw
    exact L.derivWeierstrassP_sq w hw
  have h := (hQ.pow 2).unique
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃ |>.congr_of_eventuallyEq hsq)
  simp only [Nat.cast_ofNat] at h
  linear_combination h / 2

private lemma exists_derivWeierstrassP_ne_zero (L : PeriodPair) :
    ∃ z ∉ L.lattice, L.derivWeierstrassP z ≠ 0 := by
  by_contra! h
  obtain ⟨c, hc⟩ := L.isClosed_lattice.isOpen_compl.exists_is_const_of_deriv_eq_zero
    (isPreconnected_lattice_compl L) L.differentiableOn_weierstrassP
    fun z hz ↦ by rw [PeriodPair.deriv_weierstrassP]; exact h z hz
  have hconst : L.weierstrassP =ᶠ[𝓝[≠] 0] fun _ ↦ c := by
    filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw (hw0 : w ≠ 0)
    exact hc w fun hl ↦ hw ⟨hl, hw0⟩
  have : meromorphicOrderAt L.weierstrassP 0 = ((-2 : ℤ) : WithTop ℤ) := by
    rw [L.order_weierstrassP 0 (zero_mem _)]
    norm_num
  classical
  rw [meromorphicOrderAt_congr hconst, meromorphicOrderAt_const] at this
  split_ifs at this
  · exact WithTop.top_ne_coe this
  · norm_num at this

private lemma deriv_derivWeierstrassP2 (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  obtain ⟨z₀, hz₀, hNonzero⟩ := exists_derivWeierstrassP_ne_zero L
  have han : AnalyticOnNhd ℂ
      (fun w ↦ deriv L.derivWeierstrassP w - (6 * L.weierstrassP w ^ 2 - L.g₂ / 2))
      (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_derivWeierstrassP.deriv.sub
      ((analyticOnNhd_const.mul (L.analyticOnNhd_weierstrassP.pow 2)).sub analyticOnNhd_const)
  have hZeroTerm := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_lattice_compl L) hz₀ (by
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz₀,
        (L.analyticOnNhd_derivWeierstrassP z₀ hz₀).continuousAt.eventually_ne hNonzero] with w hw hw'
      exact (mul_eq_zero.mp (wp_deriv_mul_second_deriv_error_zero L hw)).resolve_left hw') hz
  exact sub_eq_zero.mp hZeroTerm

theorem hasDerivAt_derivWeierstrassP (L : PeriodPair) {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) z :=
  deriv_derivWeierstrassP2 L hz ▸ (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

end ArithmeticResults
