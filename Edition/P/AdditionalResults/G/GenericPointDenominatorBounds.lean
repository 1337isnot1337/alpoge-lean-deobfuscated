/- Reading edition
For a generic point of a homogeneous prime ideal, constructs a nonvanishing polynomial of
bounded degree clearing denominators of elements dominated by coordinates under every
valuation.
-/

import P.AdditionalResults.H.HeightDescentStepStatements
import P.AdditionalResults.S.SeparatingElementAndDerivativeBounds
import P.AdditionalResults.E.EffectiveAlgebraBoundsViaAckermann
set_option autoImplicit false

namespace ValuationHeights3.Assembly5
open MvPolynomial IntermediateField BoundContext ArithmeticBackground DerivationHeights SupplementaryConsequences
attribute [local irreducible] SupplementaryConsequences.slotDegree
noncomputable section
variable {M κ δ k G : ℕ} {D : depth4 M κ δ} {L : Type} [Field L] [Algebra Qbar L] {x : Fin (M + 1) → L}

theorem top (ok : D.withinBounds k G) (hx : defectIdeal Qbar x = D.I) : SupplementaryConditions.K.Top {P ∈ D.I | P.totalDegree ≤ k} x :=
  SupplementaryConditions.K.top_iff_adjoin_eq_top.2 ⟨⟨RingHom.ker_isPrime _, Ideal.span_le.2 fun _ a => hx.ge a.1⟩, fun Q q _ => hx.le.trans (le_trans (by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := Qbar)]
    exact fun P a y hy => ok.cut y (fun P a b => hy P (Ideal.subset_span ⟨a, b⟩)) a) (q.1.radical_le_iff.2 q.2))⟩
theorem exists_coord_ne_zero3 (ok : D.withinBounds k G) (hx : defectIdeal Qbar x = D.I) : ∃ l, x l ≠ 0 := by
  obtain ⟨p, ⟨p0, hp, -⟩, -⟩ := ok.dense 1 ⟨(Ideal.ne_top_iff_one _).1 D.prime.1, 0, G.zero_le, isHomogeneous_one _ _⟩
  exact (Function.ne_iff.1 p0).imp fun l hpl z => hpl ((aeval_X (R := Qbar) p l).symm.trans
    (hp (hx.le ((aeval_X (R := Qbar) x l).trans z))))
theorem exists_denominator_of_valuation_bound (ok : D.withinBounds k G) (hx : defectIdeal Qbar x = D.I) (htPos2 : MinpolyAux.Top Qbar x) : ∃ Δ : FinSuccPolynomial M Qbar, Δ.totalDegree ≤ T 20 k ∧ aeval x Δ ≠ 0 ∧
    ∀ a, (∀ O : ValuationSubring L, Over Qbar O → ∃ j, O.valuation a ≤ O.valuation (x j)) → ∃ A : FinSuccPolynomial M Qbar, aeval x Δ * a = aeval x A := by
  have l := ok.le
  have t2 := D.two
  obtain ⟨J, -, hIndep, hSpan⟩ := SupplementaryConditions.K.exists_pair_det_eq_vanishingProduct (k := Qbar) x (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, c1, it⟩ := SupplementaryConditions.K.FirstAuxIndex.integralDenominator_bound (Fin (M + 1)) J
  obtain ⟨c', c2, g2⟩ := SupplementaryConditions.K.FirstAuxIndex.algebraicDependence_bound (Fin (M + 1)) (Option J)
  obtain ⟨r, r1, r2, hr, -⟩ := it k _ L x Subtype.val 1 (by omega) (fun _ a => a.2) (top ok hx) hSpan
    (totalDegree_one.trans_le k.zero_le) (by simp)
  simp only [Fintype.card_fin] at c1 c2
  refine (exists_common_denom_deg_le_for_valuation_le htPos2 Subtype.val hIndep hSpan r2 (fun O o d j => (O.valuation_le_one_iff _).1 ((hr j O o).trans (pow_le_one' (max_le le_rfl
    (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).2 (d i))) _))) (d := k ^ c + k) (N := (k ^ c + k) ^ c') (by omega)
    fun q hq => g2 _ _ L x q (le_add_left (by omega)) (fun P a => a.2.trans (Nat.le_add_left _ _)) (top ok hx) hq).imp
      fun Δ h => ⟨h.1.trans ?_, h.2⟩
  have hk : ∀ j, Le j (T 0 k) k := fun j => Le.pairSub (self_le_T 0 k)
  have hc : ∀ a ≤ 8 * k, Le 1 (T 0 k) a := fun a u => (Le.mul Le.discriminant_estimates_le_bound (hk 0)).of_le2 u
  have hd : Le 4 (T 0 k) (k ^ c + k) := ((hk 1).pow (hc c (by omega))).add (hk 3)
  exact boostedConfig 8 0 (((hd.pow ((hc c' (by omega)).mono (k := 4))).mul (hd.mono (k := 6))).add (hd.mono (k := 7)))

theorem aeval_derivative_mul_mem_adjoin : HomogeneousConductorExists := fun M κ δ D k G ok => by
  obtain ⟨L₁, _, _, _, x₁, h₁⟩ := BoundContext.D.trivialAbelianVariety D.prime
  have hx := MinpolyAux.vanishingIdeal_up_eq.trans h₁
  have htPos2 := MinpolyAux.top_up (k := Qbar) (x := x₁)
  generalize MinpolyAux.up Qbar x₁ = x at hx htPos2
  obtain ⟨l, xl⟩ := exists_coord_ne_zero3 ok hx
  have x0 : x ≠ 0 := Function.ne_iff.2 ⟨l, xl⟩
  have hh : Hom (defectIdeal Qbar x) := hx.symm ▸ D.hom
  obtain ⟨Δ, d1, d0, h⟩ := exists_denominator_of_valuation_bound ok hx htPos2
  obtain ⟨e, e1, e0⟩ : ∃ e ∈ Finset.range (Δ.totalDegree + 1), aeval x (homogeneousComponent e Δ) ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rwa [← map_sum, sum_homogeneousComponent])
  refine ⟨e, (Finset.mem_range_succ_iff.1 e1).trans d1, homogeneousComponent e Δ, fun m => e0 (hx.ge m),
    homogeneousComponent_isHomogeneous _ _, fun L _ _ y a hy m v => ?_⟩
  obtain ⟨ψ, hψ⟩ := htPos2.exists_algHom_of_ideal_eq (hy.trans hx.symm)
  obtain rfl : (fun i => ψ (x i)) = y := funext hψ
  obtain ⟨b, rfl⟩ : ∃ b, ψ b = a := let ⟨P, Q, u⟩ := (mem_adjoin_range_iff Qbar _ a).1 m
    ⟨aeval x P / aeval x Q, by rw [map_div₀, comp_aeval_apply x ψ, comp_aeval_apply x ψ, u]⟩
  have hb := MinpolyAux.mem_bounded_of_algHom_map (j := 1) ψ x0 fun O o => (v O o).trans_eq (pow_one _).symm
  obtain ⟨A, s⟩ := h b fun O o => (MinpolyAux.exists_valuation_le_pow x0 hb O o).imp fun j t => t.trans_eq (congrArg _ (pow_one _))
  have := MinpolyAux.upperRay_eq_of_infinite_agreement (x := x) (G := A) (H := Δ * X l) (β := b / x l)
    ((Set.finite_singleton (0 : Qbar)).infinite_compl.image (algebraMap Qbar _).injective.injOn) (by
      rintro _ ⟨c, c0, rfl⟩
      obtain ⟨f, hf⟩ := htPos2.scale_transfer_props hh c0
      have := congrArg f s
      rw [map_mul, comp_aeval_apply x f, comp_aeval_apply x f, funext hf, htPos2.scaling_eq_pow_mul_of_mem_bounded hh xl f ((map_ne_zero _).2 c0) hf hb] at this
      rw [← this, map_mul, aeval_X, pow_one, mul_left_comm (b / x l), mul_left_comm (b / x l), div_mul_cancel₀ _ xl])
  have ce : homogeneousComponent (e + 1) (Δ * X l) = homogeneousComponent e Δ * X l := by
    rw [← coeff_component_series, ← coeff_component_series, map_mul, component_series_of_homogeneous (isHomogeneous_X _ l), ← mul_assoc, Polynomial.coeff_mul_X_pow,
      Polynomial.coeff_mul_C]
  refine ⟨homogeneousComponent (e + 1) A, homogeneousComponent_isHomogeneous _ _, ?_⟩
  rw [← comp_aeval_apply x ψ, ← comp_aeval_apply x ψ, ← map_mul, ← MinpolyAux.upperRay_coeff A, this, Polynomial.coeff_C_mul, MinpolyAux.upperRay_coeff, ce,
    map_mul (aeval x), aeval_X, mul_left_comm, div_mul_cancel₀ _ xl]

end
end ValuationHeights3.Assembly5
