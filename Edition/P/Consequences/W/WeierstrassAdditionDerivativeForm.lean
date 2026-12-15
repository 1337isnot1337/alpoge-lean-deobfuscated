/- Reading edition
Shows points with distinct ℘-values have sum outside the lattice and derives a derivative
form of the addition law for the Weierstrass ℘-function.
-/

module

public import P.Consequences.W.WeierstrassPeriodsAndTorsionProducts

public section

namespace ArithmeticResults

open Filter Topology

private theorem add_not_mem_lattice_of_weierstrassP_ne {L : PeriodPair} {z w : ℂ}
    (h : L.weierstrassP z ≠ L.weierstrassP w) : z + w ∉ L.lattice := by
  intro hzw
  apply h
  have hw : w = -z + ((⟨z + w, hzw⟩ : L.lattice) : ℂ) := by simp
  rw [hw, L.weierstrassP_add_coe, L.weierstrassP_neg]

theorem addition_to_derivative_addition : AdditionToDerivativeAddition := by
  intro hderiv hMero L z w hz hw hzw
  obtain ⟨hP, hP'⟩ := hderiv L z hz
  have hsum : HasDerivAt (fun u ↦ L.weierstrassP (u + w)) (L.derivWeierstrassP (z + w)) z :=
    (hderiv L (z + w) (add_not_mem_lattice_of_weierstrassP_ne hzw)).1.comp_add_const z w
  have hQuotient := (hP'.sub_const (L.derivWeierstrassP w)).div (hP.sub_const (L.weierstrassP w))
    (sub_ne_zero.2 hzw)
  have hrhs := (((hQuotient.pow 2).div_const 4).sub hP).sub_const (L.weierstrassP w)
  have heq : (fun u ↦ weierstrassSecantSlope L u w ^ 2 / 4 - L.weierstrassP u - L.weierstrassP w) =ᶠ[𝓝 z]
      fun u ↦ L.weierstrassP (u + w) := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz,
      hP.continuousAt.eventually_ne hzw] with u hu hNonzero
    exact (hMero L u w hu hw hNonzero).symm
  rw [hsum.unique (hrhs.congr_of_eventuallyEq heq.symm), hMero L z w hz hw hzw]
  have h₁ := L.derivWeierstrassP_sq z hz
  have h₂ := L.derivWeierstrassP_sq w hw
  have hd := sub_ne_zero.2 hzw
  simp only [weierstrassSecantSlope, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  generalize L.weierstrassP z = x₁, L.weierstrassP w = x₂, L.derivWeierstrassP z = y₁,
    L.derivWeierstrassP w = y₂ at *
  field_simp
  linear_combination (y₁ - y₂) * (h₂ - h₁)

end ArithmeticResults
