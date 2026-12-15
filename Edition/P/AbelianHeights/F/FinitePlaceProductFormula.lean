/- Reading edition
Proves that for nonzero c in a number field the weighted orders of c at finite primes sum
to log |N(c)|, deduced from the product formula for finite place norms.
-/

module
public import P.AbelianHeights.H.HeightAndThetaIdealStatements
import Mathlib.NumberTheory.NumberField.ProductFormula

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

private lemma unzero_to_add_eq_log {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  cases x with
  | zero => exact absurd rfl hx
  | coe a => rfl

private lemma log_norm_finite_place_eq_neg_order_mul_log {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) :
    Real.log ‖FinitePlace.embedding w c‖ =
      -((placeOrder2 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have hValNe : w.valuation L c ≠ 0 := (w.valuation L).ne_zero_iff.mpr hc
  rw [FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ hValNe, NNReal.coe_zpow,
    Real.log_zpow, unzero_to_add_eq_log hValNe, placeOrder2]
  push_cast
  ring

private lemma finitePlace_norm_pos {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) :
    0 < ‖FinitePlace.embedding w c‖ :=
  norm_pos_iff.mpr ((map_ne_zero _).mpr hc)

private lemma finite_mul_support_and_finprod_finite_norm2 {L : Type} [Field L] [NumberField L] {c : L} (hc : c ≠ 0) :
    (Function.mulSupport fun w : HeightOneSpectrum (𝓞 L) => ‖FinitePlace.embedding w c‖).Finite ∧
      ∏ᶠ w : HeightOneSpectrum (𝓞 L), ‖FinitePlace.embedding w c‖ =
        |(Algebra.norm ℚ c : ℝ)|⁻¹ := by
  have key : (fun w : HeightOneSpectrum (𝓞 L) => ‖FinitePlace.embedding w c‖) =
      (fun v : FinitePlace L => v c) ∘ FinitePlace.equivHeightOneSpectrum.symm := by
    funext w
    exact (FinitePlace.equivHeightOneSpectrum_symm_apply w c).symm
  refine ⟨?_, ?_⟩
  · rw [key, Function.mulSupport_comp_eq_preimage]
    exact (FinitePlace.hasFiniteMulSupport hc).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
  · have h := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => v c)
    rw [FinitePlace.prod_eq_inv_abs_norm hc] at h
    push_cast at h
    rw [← h]
    exact congrArg (fun f => ∏ᶠ w, f w) key

theorem finite_product_formula : finiteProductFormula := by
  intro L _ _ c hc
  obtain ⟨hfin, hFinite⟩ := finite_mul_support_and_finprod_finite_norm2 hc
  have hFunEq : (fun w : HeightOneSpectrum (𝓞 L) =>
      (placeOrder2 w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) =
      fun w => -Real.log ‖FinitePlace.embedding w c‖ := by
    funext w
    rw [log_norm_finite_place_eq_neg_order_mul_log w hc, neg_neg]
  rw [hFunEq]
  refine ⟨hfin.subset fun w hw => ?_, ?_⟩
  · intro h1
    apply hw
    simp [show ‖FinitePlace.embedding w c‖ = 1 from h1]
  · rw [finsum_neg_distrib, ← Real.log_finprod fun w => finitePlace_norm_pos w hc, hFinite,
      Real.log_inv, neg_neg]
