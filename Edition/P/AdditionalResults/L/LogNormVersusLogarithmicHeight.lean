/- Reading edition
Bounds the logarithm of the absolute value of any complex embedding by the logarithmic
Weil height, derives a degree-weighted version for subfields of ℂ, and proves log(6x) ≤
8x^(1/4) for x ≥ 1.
-/

import Mathlib
import P.AdditionalResults.H.HeightAndAdicTransferProperties
import P.AdditionalResults.S.SingularModuliAuxiliaryStatements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.G.HeightLemmas

open NumberField

noncomputable section

theorem log_norm_le_logHeight {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ) (x : K) :
    Real.log ‖φ x‖ ≤ Height.logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  set w := InfinitePlace.mk φ
  have hw : w x = ‖φ x‖ := InfinitePlace.apply φ x
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x) ≤
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x) ≤ (w.mult : ℝ) * Real.posLog (w x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 : Real.log (w x) ≤ Real.posLog (w x) := by
    rw [Real.posLog]; exact le_max_right _ _
  have h5 : Real.log (w x) = Real.log ‖φ x‖ := by rw [hw]
  linarith

end

end ModularUnlikelyIntersections.G.HeightLemmas

namespace ModularUnlikelyIntersections.G

open ModularUnlikelyIntersections.G.HeightLemmas

theorem log_norm_le_degree_height : ModularUnlikelyIntersections.G.Bounds20.logNormHeightBound := by
  intro F hF x
  have : NumberField F := {}
  rw [← CyclicIsogenyBounds.G.affine_height_normalization F x]
  exact log_norm_le_logHeight F.val.toRingHom x

theorem log_six_mul_le_quartic_root : ModularUnlikelyIntersections.G.Bounds20.logSixQuarticBound := by
  intro x hx
  have hx0 : 0 < x := by linarith
  set t := x ^ ((1 : ℝ) / 4) with ht
  have hOneLeT : 1 ≤ t := Real.one_le_rpow hx (by norm_num)
  have hlt : Real.log t = (1 / 4) * Real.log x := Real.log_rpow hx0 _
  have hle : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hLogSixLe : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_mul (by norm_num) hx0.ne']
  nlinarith

end ModularUnlikelyIntersections.G
