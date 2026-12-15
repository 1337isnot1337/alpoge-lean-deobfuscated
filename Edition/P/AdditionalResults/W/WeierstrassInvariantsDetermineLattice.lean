/- Reading edition
Proves that two period lattices with equal invariants g2 and g3 coincide, by matching
translated Weierstrass ℘-functions via a second-order differential equation uniqueness
argument and comparing poles.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticGermRingAndPuiseuxSpecs
import P.AdditionalResults.W.WeierstrassUniformizationGroupLaw

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.J.WeierstrassLattices

open Filter Topology

noncomputable section

theorem eventuallyZero_of_second_order_ode {h H k : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) (hk : AnalyticAt ℂ k 0)
    (hd : deriv h =ᶠ[𝓝 0] H) (hDistLe5 : deriv H =ᶠ[𝓝 0] fun z => k z * h z)
    (h0 : h 0 = 0) (H0 : H 0 = 0) : h =ᶠ[𝓝 0] 0 := by
  have hH : AnalyticAt ℂ H 0 := hh.deriv.congr hd
  have hOrderHAddOneEq : analyticOrderAt H 0 + 1 = analyticOrderAt h 0 := by
    have := hh.analyticOrderAt_deriv_add_one
    simp only [h0, sub_zero] at this
    rwa [analyticOrderAt_congr hd] at this
  have hOrderProductAddOneEq : analyticOrderAt (fun z => k z * h z) 0 + 1 = analyticOrderAt H 0 := by
    have := hH.analyticOrderAt_deriv_add_one
    simp only [H0, sub_zero] at this
    rwa [analyticOrderAt_congr hDistLe5] at this
  have hOrderMul : analyticOrderAt (fun z => k z * h z) 0 = analyticOrderAt k 0 + analyticOrderAt h 0 :=
    analyticOrderAt_mul hk hh
  suffices ht : analyticOrderAt h 0 = ⊤ from
    (analyticOrderAt_eq_top.mp ht).mono fun z hz => by simpa using hz
  by_contra hNonzero
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hNonzero
  rw [← hn] at hOrderHAddOneEq hOrderMul
  rw [hOrderMul] at hOrderProductAddOneEq
  rw [← hOrderProductAddOneEq] at hOrderHAddOneEq
  have key : ∀ m : ℕ∞, m + (n : ℕ∞) + 1 + 1 ≠ (n : ℕ∞) := by
    intro m
    induction m using ENat.recTopCoe with
    | top => simp
    | coe j =>
      intro he
      have hSuccOrderEq : j + n + 1 + 1 = n := by exact_mod_cast he
      omega
  exact key _ hOrderHAddOneEq

theorem hasDerivAt_comp_add_const {f : ℂ → ℂ} {f' z a : ℂ} (hf : HasDerivAt f f' (z + a)) :
    HasDerivAt (fun w => f (w + a)) f' z := by
  have := hf.comp z ((hasDerivAt_id' z).add_const a)
  rw [mul_one] at this
  exact this

theorem eventually_add_not_mem_lattice (L : PeriodPair) {a : ℂ} (ha : a ∉ L.lattice) :
    ∀ᶠ z in 𝓝 (0 : ℂ), z + a ∉ L.lattice := by
  have ht : Tendsto (fun z : ℂ => z + a) (𝓝 0) (𝓝 a) := by
    have := (continuous_add_const a).tendsto (0 : ℂ)
    rwa [zero_add] at this
  exact ht.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds ha)

theorem weierstrass_translates_eventually_eq (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) =ᶠ[𝓝 0] 0 := by
  have hBothShifts := (eventually_add_not_mem_lattice L ha).and (eventually_add_not_mem_lattice L' ha')
  have hShiftedPAnalytic : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L (z + a)) 0 :=
    (L.analyticOnNhd_weierstrassP a ha).comp_of_eq (f := fun z : ℂ => z + a) (by fun_prop) (by simp)
  have hShiftedPPrimeAnalytic : AnalyticAt ℂ (fun z => PeriodPair.weierstrassP L' (z + a')) 0 :=
    (L'.analyticOnNhd_weierstrassP a' ha').comp_of_eq (f := fun z : ℂ => z + a') (by fun_prop)
      (by simp)
  refine eventuallyZero_of_second_order_ode (H := fun z => PeriodPair.derivWeierstrassP L (z + a) -
      PeriodPair.derivWeierstrassP L' (z + a'))
    (k := fun z => 6 * (PeriodPair.weierstrassP L (z + a) + PeriodPair.weierstrassP L' (z + a')))
    (hShiftedPAnalytic.sub hShiftedPPrimeAnalytic) (analyticAt_const.mul (hShiftedPAnalytic.add hShiftedPPrimeAnalytic)) ?_ ?_ ?_ ?_
  · exact hBothShifts.mono fun z hz => ((hasDerivAt_comp_add_const (CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.hasDerivAt_weierstrassP2 L hz.1)).sub
      (hasDerivAt_comp_add_const (CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.hasDerivAt_weierstrassP2 L' hz.2))).deriv
  · refine hBothShifts.mono fun z hz => ?_
    refine ((hasDerivAt_comp_add_const (CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.has_deriv_at_deriv_weierstrass_p2 L hz.1)).sub
      (hasDerivAt_comp_add_const (CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.has_deriv_at_deriv_weierstrass_p2 L' hz.2))).deriv.trans ?_
    beta_reduce
    rw [hg]
    ring
  · simp [hP]
  · simp [hD]

theorem weierstrass_p_translate_eq_of_initial_data (L L' : PeriodPair) (hg : L.g₂ = L'.g₂) {a a' : ℂ} (ha : a ∉ L.lattice)
    (ha' : a' ∉ L'.lattice) (hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a')
    (hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a') :
    ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a') := by
  set O : Set ℂ := {z | z + a ∉ L.lattice ∧ z + a' ∉ L'.lattice} with hODef
  have hComplCountable : Oᶜ.Countable := by
    have hsub : Oᶜ ⊆ (fun w => w - a) '' (L.lattice : Set ℂ) ∪
        (fun w => w - a') '' (L'.lattice : Set ℂ) := by
      intro z hz
      simp only [hODef, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hz
      rcases hz with hz | hz
      · exact Or.inl ⟨z + a, hz, by ring⟩
      · exact Or.inr ⟨z + a', hz, by ring⟩
    exact (((CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.period_lattice_countable2 L).image _).union
      ((CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.period_lattice_countable2 L').image _)).mono hsub
  have hO : IsPreconnected O := CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.preconnected_of_countable_compl hComplCountable
  have han : AnalyticOnNhd ℂ
      (fun z => PeriodPair.weierstrassP L (z + a) - PeriodPair.weierstrassP L' (z + a')) O := by
    intro z hz
    exact ((L.analyticOnNhd_weierstrassP _ hz.1).comp_of_eq (f := fun w : ℂ => w + a)
      (by fun_prop) rfl).sub
      ((L'.analyticOnNhd_weierstrassP _ hz.2).comp_of_eq (f := fun w : ℂ => w + a') (by fun_prop) rfl)
  have h0 : (0 : ℂ) ∈ O := ⟨by simpa using ha, by simpa using ha'⟩
  have heq := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hO h0
    (weierstrass_translates_eventually_eq L L' hg ha ha' hP hD)
  intro z hz hz'
  have := heq ⟨hz, hz'⟩
  simpa [sub_eq_zero] using this

theorem sub_add_mem_lattice_of_translate_eq (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a'))
    {l : ℂ} (hl : l ∈ L.lattice) : l - a + a' ∈ L'.lattice := by
  by_contra hc
  have hG : AnalyticAt ℂ (fun w => PeriodPair.weierstrassP L' (w + (l - a + a'))) 0 :=
    (L'.analyticOnNhd_weierstrassP _ hc).comp_of_eq (f := fun w : ℂ => w + (l - a + a'))
      (by fun_prop) (by simp)
  refine CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.weierstrass_p_no_analytic_extension L hG ?_
  have e2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), w + (l - a + a') ∉ L'.lattice :=
    nhdsWithin_le_nhds (eventually_add_not_mem_lattice L' hc)
  filter_upwards [CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.eventually_off_lattice_near_zero L, e2] with w hw1 hWeightAux4
  have hShiftNotMemLattice : (w + l - a) + a ∉ L.lattice := by
    rw [show w + l - a + a = w + l by ring, CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.add_period_mem_lattice_iff L hl]
    exact hw1
  have hz2 : (w + l - a) + a' ∉ L'.lattice := by
    rw [show w + l - a + a' = w + (l - a + a') by ring]
    exact hWeightAux4
  have := hF _ hShiftNotMemLattice hz2
  rw [show w + l - a + a = w + l by ring, CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.weierstrass_p_add_period L w hl,
    show w + l - a + a' = w + (l - a + a') by ring] at this
  exact this

theorem lattice_le_of_wp_eq (L L' : PeriodPair) (a a' : ℂ)
    (hF : ∀ z, z + a ∉ L.lattice → z + a' ∉ L'.lattice →
      PeriodPair.weierstrassP L (z + a) = PeriodPair.weierstrassP L' (z + a')) :
    L.lattice ≤ L'.lattice := by
  intro l hl
  have h1 := sub_add_mem_lattice_of_translate_eq L L' a a' hF hl
  have h2 := sub_add_mem_lattice_of_translate_eq L L' a a' hF (zero_mem L.lattice)
  have h3 := sub_mem h1 h2
  rwa [show l - a + a' - (0 - a + a') = l by ring] at h3

theorem lattice_eq_of_invariants_eq3 : ModularUnlikelyIntersections.P.InvariantsDetermineLattice := by
  intro L L' h2 h3
  obtain ⟨a, ha⟩ :=
    CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.exists_outside_countable (CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.period_lattice_countable2 L)
  have hE : CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L' 0 = CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L 0 := by
    simp only [CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve, h2, h3]
  have hns : (CyclicIsogenyBounds.PeriodMethod.U.shiftedWeierstrassCurve L' 0).toAffine.Nonsingular (CyclicIsogenyBounds.PeriodMethod.U.hxPowPos L 0 a)
      (CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2 L a) := by
    rw [hE]
    exact CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.uniformization_nonsingular L 0 ha
  obtain ⟨a', ha'⟩ := CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.uniformization_surjective L' 0 (.some _ _ hns)
  have hAPrimeNotMem : a' ∉ L'.lattice := by
    intro hm
    rw [CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.uniformization_zero_of_mem_lattice L' 0 hm] at ha'
    exact WeierstrassCurve.Affine.Point.some_ne_zero hns ha'.symm
  rw [CyclicIsogenyBounds.PeriodMethod.WeierstrassUniformization.uniformization_eq_affine_of_off_lattice L' 0 hAPrimeNotMem] at ha'
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at ha'
  obtain ⟨hx, hy⟩ := ha'
  simp only [CyclicIsogenyBounds.PeriodMethod.U.hxPowPos, CyclicIsogenyBounds.PeriodMethod.U.weierstrassY2] at hx hy
  have hP : PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L' a' := by
    linear_combination -hx
  have hD : PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L' a' := by
    linear_combination -2 * hy
  have hF := weierstrass_p_translate_eq_of_initial_data L L' h2 ha hAPrimeNotMem hP hD
  have hF' : ∀ z, z + a' ∉ L'.lattice → z + a ∉ L.lattice →
      PeriodPair.weierstrassP L' (z + a') = PeriodPair.weierstrassP L (z + a) :=
    fun z h1 h2 => (hF z h2 h1).symm
  exact le_antisymm (lattice_le_of_wp_eq L L' a a' hF) (lattice_le_of_wp_eq L' L a' a hF')

end

end ModularUnlikelyIntersections.J.WeierstrassLattices

namespace ModularUnlikelyIntersections.J

theorem invariants_determine_lattice : ModularUnlikelyIntersections.P.InvariantsDetermineLattice := WeierstrassLattices.lattice_eq_of_invariants_eq3

end ModularUnlikelyIntersections.J
