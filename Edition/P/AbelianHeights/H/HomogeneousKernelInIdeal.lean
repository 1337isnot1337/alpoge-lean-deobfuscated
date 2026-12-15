/- Reading edition
Shows the ordered product over a singleton is the single endomorphism, then proves
homogeneous polynomials of degree m vanishing at a unit point lie in the ideal under the
stated hypotheses.
-/

module
public import P.AbelianHeights.P.ProjectiveChartsAndCechStatements

public section

namespace ArithmeticCore.AbelianHeights2.SlotRelation

open MvPolynomial AlgebraicTools

private lemma op_product_singleton {B C M : Type*} [CommRing B] [LinearOrder C] [AddCommGroup M]
    [Module B M] (y : C → Module.End B M) (a : C) : opProduct y {a} = y a := by
  simp [opProduct]

theorem homogeneous_kernel_mem_ideal : homogeneousKernelInIdeal := by
  intro R K C _ _ _ _ _ 𝔞 x m hx hvSpec G hG hGNonneg
  obtain ⟨N', b, -, hb⟩ := hvSpec 0 (fun _ => Ideal.Quotient.mk 𝔞 G)
    (fun _ _ => ⟨⟨G, (mem_homogeneousSubmodule m G).2 hG⟩, rfl⟩) (by
      intro J hJCard
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hJCard
      obtain ⟨n, hn⟩ := hx.homogeneousSaturated m G hG hGNonneg a
      refine ⟨n, ?_⟩
      simp only [twistedCechDiff, op_product_singleton, Finset.sum_singleton, Finset.filter_singleton,
        lt_self_iff_false, ite_false, Finset.card_empty, pow_zero, one_smul,
        LinearMap.pow_mulLeft, LinearMap.mulLeft_apply]
      simpa [← map_pow, ← map_mul] using (Ideal.Quotient.eq_zero_iff_mem.2 hn))
  have h := hb ∅ rfl
  simp only [opProduct, twistedCechDiff, Finset.sum_empty] at h
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h

end ArithmeticCore.AbelianHeights2.SlotRelation
