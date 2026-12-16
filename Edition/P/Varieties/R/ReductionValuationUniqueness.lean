/- Reading edition
Uses the discrete valuation Jacobian bound and the imported foundations to show that the
valuation ring attached to a smooth reduction of a projective variety is unique.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.V.ValuationComparisonViaDerivations
set_option autoImplicit false

namespace ProjectiveVarieties2.B
open MvPolynomial
theorem reduction_valuation_unique_of_bound : ImportedFoundations → DvrJacobianBound → ReductionValuationUnique := fun o go N n d K R _ _ _ _ O π I x coordWeight ir periodModel scaleChain thetaPowerProducts d' I' x' V V' md' modelAux hRecAux totalDegreeBound gt g g' => by
  obtain ⟨n', z, D, -, -, tb, du, -⟩ := gt.2
  obtain rfl : n' = n := by simpa [totalDegreeBound] using tb.cardinalMk_eq_trdeg
  have f : UniformBounds2.TranscendenceBasisWithDualDerivations (k := K) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨ρ, hRho, a, b⟩ := go N n' d K R O π I x coordWeight ir periodModel scaleChain thetaPowerProducts V z D g f
  obtain ⟨ρ', hRhoAux, a', b'⟩ := go N n' d' K R O π I' x' coordWeight ir md' modelAux hRecAux V' z D g' f
  have hAlgMem : ∀ J y W, IsReductionValuationRing (N := N) (R := R) π J y W → ∀ c ∈ O, algebraMap K R c ∈ W := fun J y W k c m => by
    obtain ⟨-, q, -, -, -, s, -⟩ := k.2.2.2 0 W.zero_mem
    obtain ⟨l, -⟩ := not_forall.1 (show ¬ IsSaturated2 _ q from s)
    simpa using (k.2.2.1 (C ⟨c, m⟩) 0 l (isHomogeneous_C _ _)).1
  have h : ∀ m q, UniformBounds2.TaggedIndex D m (fun _ => 1) q → (V.valuation q ≤ V.valuation ρ ^ m ↔ V'.valuation q ≤ V'.valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l V' (hAlgMem _ _ _ g')).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l V (hAlgMem _ _ _ g)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have hundred_le_lam := fun y : R => (o.hundred_le_lam K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (ValuationMatrixBounds.le hRhoAux g'.1 g'.2.1 hundred_le_lam h) (ValuationMatrixBounds.le hRho g.1 g.2.1 hundred_le_lam fun m q r => (h m q r).symm)
end ProjectiveVarieties2.B
