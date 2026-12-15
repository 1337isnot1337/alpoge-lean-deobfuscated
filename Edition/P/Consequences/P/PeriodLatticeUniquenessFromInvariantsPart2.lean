/- Reading edition
Shows that equal g2 and g3 imply equality of period lattices by comparing the Weierstrass
℘ functions on punctured neighborhoods.
-/

module
public import P.Consequences.W.WeierstrassPDeterminedByInvariantsPart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private theorem wp_eventually_eq_of_invariants_eq {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) (x : ℂ) : L.weierstrassP =ᶠ[𝓝[≠] x] L'.weierstrassP := by
  have hm : Meromorphic (L.weierstrassP - L'.weierstrassP) :=
    L.meromorphic_weierstrassP.sub L'.meromorphic_weierstrassP
  have h0 : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) 0 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [weierstrassP_eventuallyEq_of_invariants h₂ h₃] with z hz
    simp [hz]
  have hx : meromorphicOrderAt (L.weierstrassP - L'.weierstrassP) x = ⊤ := by
    by_contra hNonzero
    exact (hm.exists_meromorphicOrderAt_ne_top_iff_forall.mp ⟨x, hNonzero⟩ 0) h0
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp hx] with z hz
  exact sub_eq_zero.mp hz

private theorem lattice_le_of_invariants_eq {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂)
    (h₃ : L.g₃ = L'.g₃) : L'.lattice ≤ L.lattice := by
  intro ω hω
  by_contra hL
  have hOrderEq : meromorphicOrderAt L.weierstrassP ω = meromorphicOrderAt L'.weierstrassP ω :=
    meromorphicOrderAt_congr (wp_eventually_eq_of_invariants_eq h₂ h₃ ω)
  have hnn := (L.analyticOnNhd_weierstrassP ω hL).meromorphicOrderAt_nonneg
  rw [hOrderEq, L'.order_weierstrassP ω hω] at hnn
  exact absurd hnn (by decide)

theorem lattice_eq_of_invariants_eq {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂) (h₃ : L.g₃ = L'.g₃) :
    L.lattice = L'.lattice :=
  le_antisymm (lattice_le_of_invariants_eq h₂.symm h₃.symm) (lattice_le_of_invariants_eq h₂ h₃)

end ArithmeticResults
