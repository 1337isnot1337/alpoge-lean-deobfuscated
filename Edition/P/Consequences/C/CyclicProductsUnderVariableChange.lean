/- Reading edition
Uses the sixth-power transformation law for the Weierstrass cubic to transfer a cyclic
product assertion through a change of variables.
-/

module

public import P.Consequences.L.LocalTorsionProductReductionStatements

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

private lemma importedTwoCubic_variableChange {K : Type} [Field K] (W : WeierstrassCurve K)
    (C : VariableChange K) (x : K) :
    importedTwoCubic W ((C.u : K) ^ 2 * x + C.r) = (C.u : K) ^ 6 * importedTwoCubic (C • W) x := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [importedTwoCubic, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

theorem cyclic_product_of_variable_change : PointEquivImpliesProductInvariance := by
  classical
  intro hPeriod K _ W C
  obtain ⟨e, he⟩ := hPeriod K W C
  refine ⟨e, fun p T _ hT => ?_⟩
  have hProdBound : ∏ k ∈ Finset.Ico 1 p, importedTwoCubic W ((k • e T).xRep 0) =
      ((C.u : K) ^ 6) ^ (p - 1) * ∏ k ∈ Finset.Ico 1 p, importedTwoCubic (C • W) ((k • T).xRep 0) := by
    rw [← Nat.card_Ico 1 p, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hkLeT : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf (by omega) (hT ▸ hk.2)
    rw [← map_nsmul, he _ hkLeT, importedTwoCubic_variableChange]
  rw [normalizedTorsionProduct, normalizedTorsionProduct, hProdBound, variableChange_Δ, Units.val_inv_eq_inv_val]
  have hu : (C.u : K) ^ 12 ≠ 0 := pow_ne_zero _ C.u.ne_zero
  generalize ∏ k ∈ Finset.Ico 1 p, importedTwoCubic (C • W) ((k • T).xRep 0) = P
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, inv_pow, inv_pow, div_eq_mul_inv, div_eq_mul_inv,
    mul_inv, inv_inv]
  ring

end ArithmeticResults
