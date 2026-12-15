/- Reading edition
Proves that z²℘(z) tends to 1 and z³℘′(z) tends to −2 as z approaches zero through nonzero
complex values.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

public section

namespace ArithmeticResults

open Filter Topology

theorem weierstrass_pole_limits : WeierstrassPoleLimits := by
  intro L
  have h0 : (0 : ℂ) ∈ L.lattice := zero_mem _
  constructor
  · have hc : ContinuousAt (fun z ↦ z ^ 2 * L.weierstrassPExcept 0 z + 1) 0 := by
      have := (L.analyticAt_weierstrassPExcept 0).continuousAt
      fun_prop
    refine (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [L.weierstrassPExcept_def ⟨0, h0⟩ z]
    simp only [sub_zero]
    field_simp
    ring
  · have hc : ContinuousAt (fun z ↦ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by
      have := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
      fun_prop
    refine (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hc.tendsto)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 0)
    rw [L.derivWeierstrassPExcept_def ⟨0, h0⟩ z]
    simp only [sub_zero]
    field_simp
    ring

end ArithmeticResults
