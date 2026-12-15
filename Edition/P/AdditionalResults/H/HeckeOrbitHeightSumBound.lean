/- Reading edition
Bounds the sum of orbit heights of Hecke translates of a fundamental-domain point with
bounded imaginary part by a constant times σ1(m)·log(2m).
-/

module

public import P.AdditionalResults.O.OrbitHeightLatticeIdentity
public import P.AdditionalResults.L.LatticeSumArctanEstimates

@[expose] public section

open UpperHalfPlane

open scoped MatrixGroups

noncomputable section

namespace ModularInvariant

theorem sum_orbitHeight_heckeAct_le {m : ℕ} (hm : 0 < m) {τ : ℍ} (hτ : τ ∈ ModularGroup.fd)
    (hτ2 : τ.im ≤ 2) :
    ∑ x ∈ heckeReps m, orbitHeight (heckeAct x τ) ≤
      10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) := by
  classical
  have key : ∀ x ∈ heckeReps m, ∃ w : ℤ × ℤ, w ≠ 0 ∧
      orbitHeight (heckeAct x τ) * ‖(w.1 : ℂ) * (x.1 * τ + x.2.1) + w.2 * x.2.2‖ ^ 2 =
        m * τ.im := by
    intro x hx
    obtain ⟨c, e, hce, h⟩ := exists_orbitHeight_mul_norm_eq hx τ
    exact ⟨(c, e), hce, h⟩
  choose! w hw0 hw using key
  have hpos : (0 : ℝ) < m * τ.im := mul_pos (by exact_mod_cast hm) τ.im_pos
  calc ∑ x ∈ heckeReps m, orbitHeight (heckeAct x τ)
      = ∑ x ∈ heckeReps m,
          m * τ.im / ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hNonzero : ‖((w x).1 : ℂ) * (x.1 * τ + x.2.1) + (w x).2 * x.2.2‖ ^ 2 ≠ 0 := by
          intro h0
          have := hw x hx
          rw [h0, mul_zero] at this
          exact hpos.ne' this.symm
        rw [eq_div_iff hNonzero, hw x hx]
    _ ≤ 10 ^ 4 * ArithmeticFunction.sigma 1 m * Real.log (2 * m) :=
        sum_im_div_norm_sq_le hm hτ hτ2 w hw0

end ModularInvariant
