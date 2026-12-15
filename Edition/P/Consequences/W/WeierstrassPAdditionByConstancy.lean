/- Reading edition
Derives the Weierstrass ℘ addition formula by showing that an auxiliary expression has
zero derivative on a connected domain and evaluating its limit at zero.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

@[expose] public section

namespace ArithmeticResults

open Filter Topology
open scoped PeriodPair

variable {L : PeriodPair}

private noncomputable def fixedSumAdditionExpr (L : PeriodPair) (c u : ℂ) : ℂ :=
  weierstrassSecantSlope L u (c - u) ^ 2 / 4 - ℘[L] u - ℘[L] (c - u)

private lemma fixed_sum_expr_hasDerivAt_zero (hD : WeierstrassDerivativeFormulas) {c u : ℂ} (hu : u ∉ L.lattice)
    (hcu : c - u ∉ L.lattice) (hNonzero : ℘[L] u ≠ ℘[L] (c - u)) :
    HasDerivAt (fixedSumAdditionExpr L c) 0 u := by
  obtain ⟨hp₁, hq₁⟩ := hD L u hu
  obtain ⟨hp₂, hq₂⟩ := hD L (c - u) hcu
  have hsub : HasDerivAt (fun v ↦ c - v) (-1) u := by simpa using (hasDerivAt_id u).const_sub c
  have hx := sub_ne_zero.2 hNonzero
  have h := ((((hq₁.sub (hq₂.comp u hsub)).div (hp₁.sub (hp₂.comp u hsub)) hx).pow 2).div_const
    4).sub hp₁ |>.sub (hp₂.comp u hsub)
  convert h using 1
  · ext v
    simp [fixedSumAdditionExpr, weierstrassSecantSlope]
  have r₁ := L.derivWeierstrassP_sq u hu
  have r₂ := L.derivWeierstrassP_sq (c - u) hcu
  simp only [Pi.sub_apply, Pi.div_apply, Function.comp_apply, Nat.cast_ofNat, Nat.add_one_sub_one,
    pow_one]
  field_simp
  linear_combination 2 * (℘'[L] u - ℘'[L] (c - u)) * (r₁ - r₂)

private lemma period_lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable :=
  have : Countable L.lattice := L.latticeEquivProd.injective.countable
  Set.to_countable _

private lemma addition_domain_open_preconnected (hF : WeierstrassPFiberDescription) (hD : WeierstrassDerivativeFormulas)
    {c : ℂ} (hc : c ∉ L.lattice) :
    IsOpen {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)} ∧
      IsPreconnected {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)} := by
  set U := {u | u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)}
  have hopen : IsOpen (L.lattice : Set ℂ)ᶜ := L.isClosed_lattice.isOpen_compl
  constructor
  · refine isOpen_iff_mem_nhds.2 fun u ⟨hu, hcu, hNonzero⟩ ↦ ?_
    have hsub : ContinuousAt (fun v ↦ c - v) u := by fun_prop
    have hcont : ContinuousAt (fun v ↦ ℘[L] v - ℘[L] (c - v)) u :=
      (hD L u hu).1.continuousAt.sub ((hD L (c - u) hcu).1.continuousAt.comp hsub)
    filter_upwards [hopen.mem_nhds hu, hsub.preimage_mem_nhds (hopen.mem_nhds hcu),
      hcont.eventually_ne (sub_ne_zero.2 hNonzero)] with v hWitness hNeZeroNear hne'
    exact ⟨hWitness, hNeZeroNear, sub_ne_zero.1 hne'⟩
  · have hComplCountable : (Uᶜ).Countable := by
      refine (((period_lattice_countable L).union ((period_lattice_countable L).image (c - ·))).union
        ((period_lattice_countable L).image fun l ↦ (c + l) / 2)).mono fun u hu ↦ ?_
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_not, U] at hu
      by_cases hu₁ : u ∈ L.lattice
      · exact Or.inl (Or.inl hu₁)
      by_cases hu₂ : c - u ∈ L.lattice
      · exact Or.inl (Or.inr ⟨c - u, hu₂, by ring⟩)
      rcases (hF L).2 u hu₁ (c - u) hu₂ (hu hu₁ hu₂) with h | h
      · exact Or.inr ⟨u - (c - u), h, by ring⟩
      · exact absurd (by simpa using h) hc
    simpa using (hComplCountable.isPathConnected_compl_of_one_lt_rank
      (by simp [Complex.rank_real_complex])).isConnected.isPreconnected

private lemma fixed_sum_expr_tendsto_at_zero (hD : WeierstrassDerivativeFormulas) (hP : WeierstrassPoleLimits) {c : ℂ}
    (hc : c ∉ L.lattice) :
    (∀ᶠ u in 𝓝[≠] 0, u ∉ L.lattice ∧ c - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (c - u)) ∧
      Tendsto (fixedSumAdditionExpr L c) (𝓝[≠] 0) (𝓝 (℘[L] c)) := by
  obtain ⟨hA, hB⟩ := hP L
  have hu : Tendsto (fun u : ℂ ↦ u) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hcu : Tendsto (fun u ↦ c - u) (𝓝[≠] 0) (𝓝 c) := by
    simpa using tendsto_const_nhds.sub hu
  have hx₂ := (hD L c hc).1.continuousAt.tendsto.comp hcu
  have hy₂ := (hD L c hc).2.continuousAt.tendsto.comp hcu
  have hden : Tendsto (fun u ↦ u ^ 2 * ℘[L] u - u ^ 2 * ℘[L] (c - u)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hA.sub ((hu.pow 2).mul hx₂)
  have hnum : Tendsto (fun u ↦ (u ^ 2 * ℘[L] u) ^ 2 * ℘[L] (c - u)
      + u ^ 2 * (u ^ 2 * ℘[L] u) * ℘[L] (c - u) ^ 2
      - L.g₂ / 4 * (u ^ 2 * (u ^ 2 * ℘[L] u) + u ^ 4 * ℘[L] (c - u)) - L.g₃ * u ^ 4 / 2
      - u * (u ^ 3 * ℘'[L] u) * ℘'[L] (c - u) / 2) (𝓝[≠] 0) (𝓝 (℘[L] c)) := by
    simpa using (((((hA.pow 2).mul hx₂).add (((hu.pow 2).mul hA).mul (hx₂.pow 2))).sub
      ((tendsto_const_nhds (x := L.g₂ / 4)).mul (((hu.pow 2).mul hA).add ((hu.pow 4).mul hx₂)))).sub
      (((tendsto_const_nhds (x := L.g₃)).mul (hu.pow 4)).div_const 2)).sub
      (((hu.mul hB).mul hy₂).div_const 2)
  have hU : ∀ᶠ u in 𝓝[≠] 0, u ∉ L.lattice ∧ c - u ∉ L.lattice ∧
      u ^ 2 * ℘[L] u - u ^ 2 * ℘[L] (c - u) ≠ 0 := by
    have h₀ : ∀ᶠ u in 𝓝[≠] (0 : ℂ), u ∉ L.lattice := by
      filter_upwards [nhdsWithin_le_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
        self_mem_nhdsWithin] with u hu hLatticePoints
      exact fun h ↦ hLatticePoints (by simpa [h] using hu)
    filter_upwards [h₀, hcu (L.isClosed_lattice.isOpen_compl.mem_nhds hc),
      hden.eventually_ne one_ne_zero] with u h₁ h₂ h₃
    exact ⟨h₁, h₂, h₃⟩
  refine ⟨hU.mono fun u ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun h ↦ h₃ (by rw [h]; ring)⟩, ?_⟩
  refine (show Tendsto _ _ (𝓝 (℘[L] c)) by simpa using hnum.div (hden.pow 2) (by simp)).congr' ?_
  filter_upwards [hU, self_mem_nhdsWithin] with u ⟨h₁, h₂, h₃⟩ (hLatticePoints : u ≠ 0)
  have hx : ℘[L] u - ℘[L] (c - u) ≠ 0 := fun h ↦ h₃ (by rw [← mul_sub, h, mul_zero])
  have r₁ := L.derivWeierstrassP_sq u h₁
  have r₂ := L.derivWeierstrassP_sq (c - u) h₂
  simp only [fixedSumAdditionExpr, weierstrassSecantSlope, Pi.div_apply]
  field_simp
  linear_combination -2 * (r₁ + r₂)

theorem weierstrassP_add_of_fiber_deriv_pole : AnalyticDataToAdditionFormula := by
  intro hF hD hP L z w hz hw hNonzero
  have hc : z + w ∉ L.lattice := fun h ↦ hNonzero <| by
    rw [show w = -z + (z + w) by ring, show -z + (z + w) = -z + (⟨z + w, h⟩ : L.lattice) from rfl,
      PeriodPair.weierstrassP_add_coe, PeriodPair.weierstrassP_neg]
  obtain ⟨hopen, hconn⟩ := addition_domain_open_preconnected hF hD hc
  obtain ⟨approxSeq, hlim⟩ := fixed_sum_expr_tendsto_at_zero hD hP hc
  have hzMem : z ∈ {u | u ∉ L.lattice ∧ z + w - u ∉ L.lattice ∧ ℘[L] u ≠ ℘[L] (z + w - u)} := by
    simpa using ⟨hz, hw, hNonzero⟩
  have hderiv (v : ℂ) (hWitness : v ∈ {u | u ∉ L.lattice ∧ z + w - u ∉ L.lattice ∧
      ℘[L] u ≠ ℘[L] (z + w - u)}) : HasDerivAt (fixedSumAdditionExpr L (z + w)) 0 v :=
    fixed_sum_expr_hasDerivAt_zero hD hWitness.1 hWitness.2.1 hWitness.2.2
  have hconst : Tendsto (fixedSumAdditionExpr L (z + w)) (𝓝[≠] 0) (𝓝 (fixedSumAdditionExpr L (z + w) z)) :=
    tendsto_const_nhds.congr' <| approxSeq.mono fun u hu ↦ hopen.is_const_of_deriv_eq_zero hconn
      (fun v hWitness ↦ (hderiv v hWitness).differentiableAt.differentiableWithinAt)
      (fun v hWitness ↦ (hderiv v hWitness).deriv) hzMem hu
  simpa [fixedSumAdditionExpr] using tendsto_nhds_unique hlim hconst

end ArithmeticResults
