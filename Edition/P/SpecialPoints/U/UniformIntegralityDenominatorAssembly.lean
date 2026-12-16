/- Reading edition
Pads a monic polynomial to a fixed degree N while preserving the root equation, then
combines finiteness, degree and ideal inputs to derive a uniform integrality denominator
statement.
-/

import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.SpecialPoints.D.DefinableMonicRelationsForRatios

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.ValuationRingEtaleCharts
open MvPolynomial PureShimuraBounds2.K AlgebraicHeight PureShimura2 PureShimura2.Z PureShimura2.H
open Siegel2.F (AlgNumbers definingIdealOver)
open scoped Classical

theorem shift {B : Type} [CommRing B] [Nontrivial B] {Q : Polynomial B} (m : Q.Monic) {N : ℕ} (l : Q.natDegree ≤ N) (f : B →+* ℂ) {z : ℂ}
    (h : Q.eval₂ f z = 0) : z ^ N + ∑ i : Fin N, f ((Q * Polynomial.X ^ (N - Q.natDegree)).coeff i) * z ^ i.1 = 0 := by
  have m' := m.mul (Polynomial.monic_X_pow (N - Q.natDegree))
  have d : (Q * Polynomial.X ^ (N - Q.natDegree)).natDegree = N := by
    rw [m.natDegree_mul (Polynomial.monic_X_pow _), Polynomial.natDegree_X_pow, Nat.add_sub_cancel' l]
  have : (Q * Polynomial.X ^ (N - Q.natDegree)).eval₂ f z = 0 := by rw [Polynomial.eval₂_mul, h, zero_mul]
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, m'.coeff_natDegree, d, map_one, one_mul, add_comm, Finset.sum_range] at this
  exact this
attribute [local irreducible] A
theorem etale_charts_of_grid_decay (f1 : Siegel2.F.hMulBound6) (transfer_of_complex_extension_inputs : MonicRelationDegreeBound2) (relation_ideal_bounded_generators : IdealGeneratedByBoundedPolys) : UniformIntegralityDenominator := fun s κ _ η I R o n pre τ _ a b g S hτ ha hb ne h => by
  have pr := (f1 κ AlgNumbers η).1 (IsAlgClosure.isAlgClosed ℚ (K := algebraicClosure ℚ ℂ))
  have v : coeffBound2 (A 12 R) fun y => y ∈ combinedVector η := is_type_invariant_mono (zero_locus_bound_of_bounded_generators (linear_log_le_sq o (le_ack_iterate2 11 R)) (n.trans (le_ack_iterate2 11 R)) (relation_ideal_bounded_generators s κ η I R o n pre)) (A_succ 11 R).ge
  have l := le_ack_iterate2 1 R
  have l' := le_ack_iterate2 21 R
  choose Q cartanForm_map_one complement_mul_add hDeltaLe4 using fun t => (h t).2.elim fun Q => transfer_of_complex_extension_inputs s κ η I (A 1 R) (linear_log_le_sq o l) (n.trans l) (pre.mono l) (a * g t) b (S t) Q
    ((totalDegree_mul _ _).trans ((add_le_add ha (h t).1.1).trans (ad_cube_zero_real_cast (by nlinarith [Nat.zero_le (R ^ 2), Nat.zero_le (R ^ 3)])))) (hb.trans l)
  obtain ⟨N, hN⟩ : ∃ N, A 21 R = N := ⟨_, rfl⟩
  have e : A 20 (A 1 R) = N := (A_apply_A 20 1 R).trans hN
  have k : A 4 N ≤ A 40 R := by rw [← hN, A_apply_A]; exact A_mono_left (by omega) R
  replace v := is_type_invariant_mono v (A_mono_left (show 12 ≤ 21 by omega) R)
  rw [e] at complement_mul_add hDeltaLe4
  rw [hN] at l' v
  have h1 : ∀ t (i : Fin N), ((Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i).totalDegree ≤ N := fun t i => by
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    exacts [hDeltaLe4 t _, totalDegree_zero.trans_le N.zero_le]
  have h2 : ∃ y, y ∈ combinedVector η ∧ ¬ eval y a * eval y b = 0 := by_contra fun k => ne (by
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := ℂ) (definingIdealOver AlgNumbers η), mem_vanishingIdeal_iff]
    intro y m
    rw [aeval_eq_eval, map_mul]
    exact by_contra fun z => k ⟨y, m, z⟩)
  have h3 : ∀ t, ratioSatisfiesMonicEquation (fun y => y ∈ combinedVector η) (g t) a b (S t) fun i : Fin N => (Q t * Polynomial.X ^ (N - (Q t).natDegree)).coeff i :=
    fun t y z m u e => by
      have := (cartanForm_map_one t).2 y m u
      rw [map_mul, ← e, mul_div_cancel_right₀ _ u] at this
      exact shift (cartanForm_map_one t).1 (complement_mul_add t) (eval fun j : S t => y j) this
  obtain ⟨a', b', p1, p2, ⟨y, hy, y2⟩, H⟩ := exists_bounded_monic_ratio_relations (linear_log_le_sq o l') (n.trans l') (hτ.trans l') v (fun t => polynomial_bound_mono2 (h t).1 l') S (ha.trans l')
    (hb.trans l') _ h1 h2 h3
  refine ⟨a', b', polynomial_bound_mono2 p1 k, polynomial_bound_mono2 p2 k, fun m => y2 (by have := hy _ m; rwa [aeval_eq_eval, map_mul] at this), fun t => ?_⟩
  obtain ⟨e, e1, e2⟩ := H t
  have d := Polynomial.degree_sum_fin_lt e
  have w : 1 ≤ A 40 R := (one_le_of_bounded (p1.2 0)).trans k
  refine ⟨Polynomial.X ^ N + ∑ i : Fin N, Polynomial.C (e i) * Polynomial.X ^ i.1, ⟨Polynomial.monic_X_pow_add d, fun y m u => ?_⟩,
    (Polynomial.natDegree_add_le_of_degree_le (Polynomial.natDegree_X_pow_le N) (Polynomial.natDegree_le_of_degree_le d.le)).trans
      ((le_ack_iterate2 4 N).trans k), fun i => ?_⟩
  · have := e2 y _ m u ((div_mul_cancel₀ _ u).trans (map_mul _ _ _))
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
    exact this
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow]
    rcases lt_or_ge i N with c | c
    · rw [if_neg c.ne, zero_add, Polynomial.finsetSum_coeff, Finset.sum_eq_single ⟨i, c⟩ (fun j _ x => by
        rw [Polynomial.coeff_C_mul_X_pow, if_neg fun y => x (Fin.ext y.symm)]) (by simp), Polynomial.coeff_C_mul_X_pow, if_pos rfl]
      exact polynomial_bound_mono2 (e1 _) k
    · rw [Polynomial.coeff_eq_zero_of_degree_lt (d.trans_le (Nat.cast_le.2 c)), add_zero]
      split_ifs
      · exact boundedPoly_C (Int.cast_one (R := ℂ) ▸ of_int_cast_abs_le (by exact_mod_cast w) w)
      · exact C_0 (σ := S t) (R := ℂ) ▸ boundedPoly_C (bounded_zero3 w)

end PureShimuraBounds2.Z.ValuationRingEtaleCharts
