/- Reading edition
Uses the product formula over all places of a number field to show the normalized place
log sum is unchanged when every chosen value is multiplied by a fixed nonzero constant.
-/

module
public import P.Consequences.I.IntegralPointAndThueBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial ArithmeticCore.V StatementData ArithmeticResults.Curves2
private lemma log_finitePlace_hasFiniteSupport {F : Type} [Field F] [NumberField F] {x : F} (hx : x ≠ 0) :
    (fun w : FinitePlace F => Real.log (w x)).HasFiniteSupport := by
  refine (FinitePlace.hasFiniteMulSupport hx).subset fun w hw h => hw ?_
  simp [h]

private lemma product_formula_log2 {F : Type} [Field F] [NumberField F] {c : F} (hc : c ≠ 0) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v c) + ∑ᶠ w : FinitePlace F, Real.log (w c) = 0 := by
  have hinf : ∑ v : InfinitePlace F, v.mult * Real.log (v c) =
      Real.log (∏ v : InfinitePlace F, v c ^ v.mult) := by
    rw [Real.log_prod fun v _ => (pow_pos (InfinitePlace.pos_iff.mpr hc) _).ne']
    simp [Real.log_pow]
  have hfin : ∑ᶠ w : FinitePlace F, Real.log (w c) = Real.log (∏ᶠ w : FinitePlace F, w c) :=
    (Real.log_finprod fun w => FinitePlace.pos_iff.mpr hc).symm
  have h1 := prod_abs_eq_one hc
  have hpos₁ : 0 < ∏ v : InfinitePlace F, v c ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (InfinitePlace.pos_iff.mpr hc) _
  have hpos₂ : (∏ᶠ w : FinitePlace F, w c) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  rw [hinf, hfin, ← Real.log_mul hpos₁.ne' hpos₂, h1, Real.log_one]

theorem normalizedPlaceLogSum_mul_const {F : Type} [Field F] [NumberField F] {c : F} (hc : c ≠ 0)
    (a : InfinitePlace F → F) (b : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (hb : ∀ w, b w ≠ 0)
    (hfin : (Set.range b).Finite) :
    normalizedPlaceLogSum (fun v => c * a v) (fun w => c * b w) = normalizedPlaceLogSum a b := by
  have hLogBFin : (fun w : FinitePlace F => Real.log (w (b w))).HasFiniteSupport := by
    refine (hfin.biUnion fun x hx => log_finitePlace_hasFiniteSupport (x := x) ?_).subset ?_
    · obtain ⟨w, rfl⟩ := hx
      exact hb w
    · intro w hw
      exact Set.mem_biUnion (Set.mem_range_self w) hw
  have hinf : ∑ v : InfinitePlace F, v.mult * Real.log (v (c * a v)) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v c) + ∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_mul, Real.log_mul (InfinitePlace.pos_iff.mpr hc).ne' (InfinitePlace.pos_iff.mpr (ha v)).ne']
    ring
  have hFinSumLog : ∑ᶠ w : FinitePlace F, Real.log (w (c * b w)) =
      ∑ᶠ w : FinitePlace F, Real.log (w c) + ∑ᶠ w : FinitePlace F, Real.log (w (b w)) := by
    rw [← finsum_add_distrib (log_finitePlace_hasFiniteSupport hc) hLogBFin]
    refine finsum_congr fun w => ?_
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.mpr hc).ne' (FinitePlace.pos_iff.mpr (hb w)).ne']
  have hcAux := product_formula_log2 hc
  unfold normalizedPlaceLogSum
  rw [hinf, hFinSumLog]
  congr 1
  linarith
end ArithmeticResults.Integral
