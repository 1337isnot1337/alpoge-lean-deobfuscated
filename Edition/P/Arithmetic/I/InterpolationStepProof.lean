/- Reading edition
Proves the interpolation step from the standard filtration hypothesis. It first checks
that products of Riemann–Roch sections with the chosen weights are regular at every
interpolation place.
-/

import P.Arithmetic.G.GluingAndOrthonormalityStatements
import P.Arithmetic.G.GaussPointAndNodeFiberLemmas
import P.Arithmetic.R.ResidueReductionCalculus

namespace ArithmeticCore.ValuedFunctionFields.Statements3

open Module Conjugation
open scoped Classical NNReal

theorem regularity_of_twisted_sections : InterpolationStep := by
  intro cl k F _ _ _ _ E Z γ c hγ hd
  have reg : ∀ P ∈ Z, ∀ q : riemannRochSpace2 k E, P.OrderAtLeast3 0 (q.1 * γ P) := fun P h q => by
    simpa using P.bounded_mul67 cl.existence3 ((cl.spaceMono _ _ _ _).1 q.2 P) (Or.inr (hγ P h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : riemannRochSpace2 k E →ₗ[k] Z → k, ∀ q P, Φ q P = P.1.val (q * γ P) := ⟨
    { toFun := fun q P => P.1.val (q * γ P)
      map_add' := fun q q' => funext fun P => by
        simpa [add_mul] using P.1.val_add16 cl.existence3 cl.dualSpan cl.valZero cl.valMul (reg P P.2 q) (reg P P.2 q')
      map_smul' := fun a q => funext fun P => by simpa using P.1.val_smul2 cl a (reg P P.2 q) }, fun _ _ => rfl⟩
  have dg : Divisor2.indexWeight (E - ∑ x ∈ Z, Finsupp.single x 1) = E.indexWeight - Z.card := by
    rw [Divisor2.degree_sub, Divisor2.indexWeight.eq_1 (∑ x ∈ Z, _), Finsupp.sum_finsetSum_index (by simp) (by simp) |>.symm]
    simp
  have := cl.finiteDim k F E
  have := cl.finiteDim k F (E - ∑ x ∈ Z, Finsupp.single x 1)
  have e1 := Φ.finrank_range_add_finrank_ker
  have e2 := Submodule.finrank_mono (show (LinearMap.ker Φ).map (riemannRochSpace2 k E).subtype ≤
      riemannRochSpace2 k (E - ∑ x ∈ Z, Finsupp.single x 1) by
    rintro _ ⟨q, hq, rfl⟩
    refine (cl.spaceMono _ _ _ _).2 fun P => ?_
    rw [Finsupp.sub_apply, sum_single_apply2]
    split_ifs with h
    · refine (eq_or_ne q.1 0).imp_right fun q0 => ?_
      have := (P.val_eq_zero_iff cl (reg P h q)).1 ((hΦ q ⟨P, h⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
      rw [P.upperTail_iff_of_ne_zero (mul_ne_zero q0 (hγ P h).1), cl.existence3 k F P _ _ q0 (hγ P h).1, (hγ P h).2] at this
      change _ ≤ P.order3 q.1
      omega
    · simpa using (cl.spaceMono _ _ _ _).1 q.2 P)
  rw [Submodule.finrank_map_subtype_eq] at e2
  have hDimE := cl.weightData k F E (by omega)
  have hDimSub := cl.weightData k F (E - ∑ x ∈ Z, Finsupp.single x 1) (by omega)
  have hRangeFinrank := (LinearMap.range Φ).finrank_le
  obtain ⟨q, hq⟩ := LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq (S := LinearMap.range Φ) (by
    rw [finrank_pi, Fintype.card_coe] at hRangeFinrank ⊢
    omega)) fun P => c P
  exact ⟨q, q.2, fun P h => (hΦ q ⟨P, h⟩).symm.trans (congrFun hq _)⟩

end ArithmeticCore.ValuedFunctionFields.Statements3
