/- Reading edition
Proves that each point of a weakly special orbit is reached from the base point by an
admissible involutive transformation. Such a transformation also preserves the orbit.
-/

import P.PureShimura.A.ArithmeticAutomorphismsOfDomain
import P.PureShimura.E.ExponentialOrbitDescriptions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Z.Lattice5
open Matrix PureShimura2.L PureShimura2.LinearGroup.DomainOrbitGeometry
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open NormedSpace (exp)

theorem mid : ExistsCommutingIdempotentInverse := fun D U y₁ h y hy => by
  obtain ⟨Y, m, p, rfl⟩ := exists_exp_orbit_rep h.1 (realSpan_isSub h.2.1) (ad_mulVec_mem_of_generators h.2.2) hy.1 hy.2
  have h1 := mem_periods_of_mem_domain h.1
  have s2 := involution_mul_self h1.1
  have hConjExp : ∀ Z, weightAt D.L y₁ Z → twistMatrix D.L y₁ * exp (ad D.L ℝ Z) = exp (-ad D.L ℝ Z) * twistMatrix D.L y₁ := fun Z q =>
    calc _ = twistMatrix D.L y₁ * (exp (ad D.L ℝ Z) * twistMatrix D.L y₁) * twistMatrix D.L y₁ := by rw [mul_assoc, mul_assoc, s2, mul_one]
      _ = _ := by rw [(q.ex h1).2.1, ← mul_assoc, s2, one_mul]
  have hInvMat : hasFamilySizeWithAdvice D (twistMatrix D.L y₁) := ⟨⟨isUnit_det_of_right_inverse s2, isAut_involution h1.1⟩, fun x hx => by
    obtain ⟨Z, -, q, rfl⟩ := exists_exp_orbit_rep (V := ⊤) h.1 (fun _ _ _ _ => trivial) (fun _ _ => trivial) hx trivial
    rw [mulVec_mulVec, hConjExp Z q, ← mulVec_mulVec, involution_mulVec_self, ← ad_neg]
    exact exp_ad_mem_hermitianDomain _ h.1⟩
  have hNewData := familySize_mul (exp_ad_preserves_domain D Y) hInvMat
  refine ⟨_, hNewData, ?_, by rw [← mulVec_mulVec, involution_mulVec_self], fun x hx => ⟨hNewData.2 x hx.1, ?_⟩⟩
  · rw [mul_assoc, ← mul_assoc (twistMatrix D.L y₁), hConjExp Y p, mul_assoc, s2, mul_one, exp_mul_exp_neg]
  have a : twistMatrix D.L y₁ *ᵥ x - y₁ ∈ project2 U := by
    have e : twistMatrix D.L y₁ *ᵥ x - y₁ = twistMatrix D.L y₁ *ᵥ (x - y₁) := by rw [mulVec_sub, involution_mulVec_self]
    rw [e, twistMatrix, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem hx.2 (Submodule.smul_mem _ _ (ad_mulVec_mem_of_generators h.2.2 _ (ad_mulVec_mem_of_generators h.2.2 _ hx.2)))
  have b : ad D.L ℝ Y *ᵥ twistMatrix D.L y₁ *ᵥ x ∈ project2 U := by
    rw [← sub_add_cancel (twistMatrix D.L y₁ *ᵥ x) y₁, mulVec_add]
    exact add_mem (realSpan_isSub h.2.1 Y m _ a) (ad_mulVec_mem_realSpan h m)
  rw [← mulVec_mulVec, ← sub_add_sub_cancel _ (twistMatrix D.L y₁ *ᵥ x)]
  exact add_mem (exp_sub_mem (realSpan_isSub h.2.1 Y m) b) a

end PureShimura2.Z.Lattice5
