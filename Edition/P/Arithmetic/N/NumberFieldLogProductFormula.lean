/- Reading edition
Establishes finite support of finite-place logarithms and the vanishing of the combined
weighted logarithmic sum for every nonzero number field element.
-/

module
public import P.Arithmetic.L.LocalHeightAndProductFormulaStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2
open NumberField

theorem log_product_formula3 : LogProductFormula2 := by
  intro F _ _ x hx
  have hfin : (Function.mulSupport fun w : FinitePlace F => w x).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace F => Real.log (w x)) ⊆
      Function.mulSupport fun w : FinitePlace F => w x := by
    intro w hw h
    exact hw (by simp only at h ⊢; rw [h, Real.log_one])
  refine ⟨hfin.subset hsub, ?_⟩
  have hStrictPos2 : ∀ w : FinitePlace F, 0 < w x := fun w => w.pos_iff.2 hx
  have hPos31 : ∀ v : InfinitePlace F, 0 < v x := fun v => v.pos_iff.2 hx
  have key := prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp)] at key
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simpa using hsub)]
  have hlog := congrArg Real.log key
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun v _ => (pow_pos (hPos31 v) _).ne')
    (Finset.prod_ne_zero_iff.2 fun w _ => (hStrictPos2 w).ne'), Real.log_prod (fun v _ => (pow_pos (hPos31 v) _).ne'),
    Real.log_prod (fun w _ => (hStrictPos2 w).ne')] at hlog
  simpa only [Real.log_pow] using hlog

end ArithmeticCore.ReciprocalDifferenceHeights.Frame.Local2
