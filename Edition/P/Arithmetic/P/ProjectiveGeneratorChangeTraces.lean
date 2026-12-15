/- Reading edition
For an affine generator change of a plane curve, computes field degrees, monomial value
products and their traces. It characterizes trace tables by monic degree conditions and
trace polynomial identities.
-/

module
public import P.Arithmetic.G.GeneratorChangeEquationTraceTables
import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {κ : Type} [Fintype κ] {N n m : ℕ} {k K : Type} [Field k] [Field K] [Algebra k K] {L : PlaneCoordinateData κ k}
  {t : EquationTraceTable κ N k} {x y : K}

omit [Fintype κ] in
private theorem PlaneCoordinateData.coord_eq_scaled_sub (L : PlaneCoordinateData κ k) (x : K) :
    L.coord2 x = algebraMap k K L.leadingCoeff2 * (aeval x L.π - algebraMap k K L.b) := by
  rw [PlaneCoordinateData.coord2, PlaneCoordinateData.coordPoly3, map_mul, map_sub, aeval_C, aeval_C]

omit [Fintype κ] in
private theorem PlaneCoordinateData.GeneratorChangeConditions.aeval_pi_eq_affine (hL : L.GeneratorChangeConditions n m) (x : K) :
    aeval x L.π = aeval (L.coord2 x) (C L.ρ * X + C L.b) := by
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, PlaneCoordinateData.coord_eq_scaled_sub, ← mul_assoc, ← map_mul, hL.unit,
    map_one, one_mul, sub_add_cancel]

omit [Fintype κ] in
theorem PlaneCoordinateData.GeneratorChangeConditions.adjoin_coord_eq_adjoin_aeval (hL : L.GeneratorChangeConditions n m) (x : K) : k⟮L.coord2 x⟯ = k⟮aeval x L.π⟯ := by
  refine le_antisymm ((adjoin_simple_le_iff).2 ?_) ((adjoin_simple_le_iff).2 ?_)
  · rw [PlaneCoordinateData.coord_eq_scaled_sub]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (sub_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ _))
  · rw [hL.aeval_pi_eq_affine, map_add, map_mul, aeval_C, aeval_C, aeval_X]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self k _)) (IntermediateField.algebraMap_mem _ _)

omit [Fintype κ] in
theorem PlaneCoordinateData.GeneratorChangeConditions.transcendental_coordinate_substitution (hL : L.GeneratorChangeConditions n m) (hm : 0 < m) (h : IsPlaneModel x y L.G) :
    Transcendental k (L.coord2 x) := by
  have H := h.transcendental_aeval_of_monic hm hL.hPiSpec5
  rw [hL.aeval_pi_eq_affine x] at H
  exact (transcendental_aeval_iff.1 H).1

omit [Fintype κ] in
theorem PlaneCoordinateData.GeneratorChangeConditions.finrank_eq_mul (hL : L.GeneratorChangeConditions n m) (hn : 0 < n) (hm : 0 < m)
    (h : IsPlaneModel x y L.G) : finrank k⟮L.coord2 x⟯ K = n * m := by
  rw [hL.adjoin_coord_eq_adjoin_aeval x]
  exact h.finrank_over_adjoin_aeval hL.hGSpec13 hn hm hL.hPiSpec5

private theorem trace_congr {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

omit [Fintype κ] in
private theorem PlaneCoordinateData.dvd_cleared_substitution_iff_eval_eq_zero (h : IsPlaneModel x y L.G) (hD : aeval (L.coord2 x) L.D ≠ 0) {e : ℕ}
    {χ : k[X][Y]} (hχ : MonicOfDegree e χ) (c : κ) :
    L.G ∣ ∑ j ∈ Finset.range (e + 1), C ((χ.coeff j).comp L.coordPoly3) * L.num c ^ j *
      C (L.D.comp L.coordPoly3) ^ (L.wt c * (e - j)) ↔ aevalAeval (L.coord2 x) (L.value2 x y c) χ = 0 := by
  have hCoord : aeval x L.coordPoly3 = L.coord2 x := rfl
  rw [← h.aeval_aeval_eq_zero_iff_dvd]
  conv_rhs => rw [as_sum_range_C_mul_X_pow' χ (Nat.lt_succ_of_le hχ.2)]
  simp only [map_sum, map_mul, map_pow, aevalAeval_C, aevalAeval_Y, aeval_comp, hCoord]
  suffices hs : (∑ j ∈ Finset.range (e + 1), aeval (L.coord2 x) (χ.coeff j) * aevalAeval x y (L.num c) ^ j *
      aeval (L.coord2 x) L.D ^ (L.wt c * (e - j))) = aeval (L.coord2 x) L.D ^ (L.wt c * e) *
      ∑ j ∈ Finset.range (e + 1), aeval (L.coord2 x) (χ.coeff j) * L.value2 x y c ^ j by
    rw [hs, mul_eq_zero, or_iff_right (pow_ne_zero _ hD)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjProp : j ≤ e := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hw : L.wt c * e = L.wt c * (e - j) + L.wt c * j := by rw [← mul_add, Nat.sub_add_cancel hjProp]
  have hDiffAux2 : aeval (L.coord2 x) L.D ^ (L.wt c * j) ≠ 0 := pow_ne_zero _ hD
  rw [PlaneCoordinateData.value2, div_pow, ← pow_mul, hw, pow_add]
  field_simp

private theorem PlaneCoordinateData.prod_value_pow_eq (x y : K) (γ : κ → Fin N) :
    ∏ c, L.value2 x y c ^ (γ c : ℕ) = aevalAeval x y (∏ c, L.num c ^ (γ c : ℕ)) /
      aeval (L.coord2 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
  simp only [PlaneCoordinateData.value2, div_pow, ← pow_mul, Finset.prod_div_distrib, map_prod, map_pow,
    Finset.prod_pow_eq_pow_sum]

private theorem PlaneCoordinateData.trace_prod_eq (hL : L.GeneratorChangeConditions n m) (hn : 0 < n) (hm : 0 < m)
    (h : IsPlaneModel x y L.G) (γ : κ → Fin N) :
    algebraMap k⟮L.coord2 x⟯ K (Algebra.trace k⟮L.coord2 x⟯ K (∏ c, L.value2 x y c ^ (γ c : ℕ))) =
      (aeval (L.coord2 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)))⁻¹ *
        aeval (L.coord2 x) ((iteratedPolynomialTrace n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)) := by
  have hd : algebraMap k⟮L.coord2 x⟯ K (aeval (AdjoinSimple.gen k (L.coord2 x)) L.D ^ (∑ c, L.wt c * (γ c : ℕ))) =
      aeval (L.coord2 x) L.D ^ (∑ c, L.wt c * (γ c : ℕ)) := by
    rw [map_pow, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  conv_lhs => rw [L.prod_value_pow_eq, div_eq_inv_mul, ← hd, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul,
    map_mul, map_inv₀, hd]
  rw [trace_congr (hL.adjoin_coord_eq_adjoin_aeval x), h.trace_eq_iterated_polynomial_trace hL.hGSpec13 hn hm hL.hPiSpec5, aeval_comp,
    ← hL.aeval_pi_eq_affine]

private theorem PlaneCoordinateData.trace_poly_iff (hL : L.GeneratorChangeConditions n m) (hn : 0 < n) (hm : 0 < m) (h : IsPlaneModel x y L.G)
    (hD : aeval (L.coord2 x) L.D ≠ 0) (hT : Transcendental k (L.coord2 x)) (τ : k[X]) (γ : κ → Fin N) :
    τ * L.D ^ (∑ c, L.wt c * (γ c : ℕ)) =
        (iteratedPolynomialTrace n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b) ↔
      Algebra.trace k⟮L.coord2 x⟯ K (∏ c, L.value2 x y c ^ (γ c : ℕ)) =
        aeval (AdjoinSimple.gen k (L.coord2 x)) τ := by
  rw [← (algebraMap k⟮L.coord2 x⟯ K).injective.eq_iff, L.trace_prod_eq hL hn hm h γ,
    ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hD),
    ← map_pow, ← map_mul, (transcendental_iff_injective.1 hT).eq_iff]
  exact ⟨fun e => by rw [← e, mul_comm], fun e => by rw [e, mul_comm]⟩

theorem EquationTraceTable.table_valid_iff (hL : L.GeneratorChangeConditions n m) (hn : 0 < n) (hm : 0 < m) (h : IsPlaneModel x y L.G)
    (hD : L.D ≠ 0) :
    t.TableCompatibility L n m ↔ (∀ c, MonicOfDegree (n * m) (t.χ c)) ∧ t.RealizesTraceTable (L.coord2 x) (L.value2 x y) := by
  have hT := hL.transcendental_coordinate_substitution hm h
  have hCoeff2 : aeval (L.coord2 x) L.D ≠ 0 := fun h0 => hD (transcendental_iff.1 hT _ h0)
  constructor
  · intro hc
    exact ⟨hc.monic, fun c => (L.dvd_cleared_substitution_iff_eval_eq_zero h hCoeff2 (hc.monic c) c).1 (hc.eqn c),
      fun γ => (L.trace_poly_iff hL hn hm h hCoeff2 hT (t.τ γ) γ).1 (hc.trace γ)⟩
  · rintro ⟨hMon, hh⟩
    exact ⟨hMon, fun c => (L.dvd_cleared_substitution_iff_eval_eq_zero h hCoeff2 (hMon c) c).2 (hh.eqn c),
      fun γ => (L.trace_poly_iff hL hn hm h hCoeff2 hT (t.τ γ) γ).2 (hh.trace γ)⟩

end ArithmeticCore.FrobeniusProjectiveFiltration
