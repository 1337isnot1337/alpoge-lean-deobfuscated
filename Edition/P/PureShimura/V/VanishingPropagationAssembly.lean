/- Reading edition
Combines torsion generation, dense period subspaces and good-point statements to prove a
vanishing-propagation statement. Functions in the bounded ring that vanish to order keep
doing so under unit scalings and subgroup translates.
-/

import P.PureShimura.V.VanishingIdealsAndCoefficientBounds
set_option autoImplicit false
noncomputable section
namespace PureShimura2.Lattice3.SpanProof
open MvPowerSeries PureShimura2.MatrixGroup PureShimura2.ModPFrobenius PureShimura2.AsympMonotone.T
open PureShimura2.MatrixGroup.AuxiliaryBounds hiding X ext

theorem targetNode (ge : PrimeToPTorsionGeneration) (exceptionRateNNReal : boundedCoordinateWitness) (hbStep : DensePeriodSubspaceIsTop) (hTorsion13 : GoodPointStatement) : lower_of_linear_coeff_vanishing := by
  intro T m V p G Δ x I τ K k H
  have key : ∀ F ∈ m.A V ⊤, VanishesAtPoint V Δ x F → ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → ∀ τ', IsGoodPoint4 m V (t • η • x) I τ' →
      ∀ b, V.valuation (coeff (.single b 1) (τ' F)) < 1 := fun F a h η u t v τ' k' b => by
    have v' : V.valuation t⁻¹.1 = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, v, inv_one]
    obtain ⟨σ, s1, s2⟩ := exists_rescaled_family k'.2.2.1
    rw [← torusCoaction_eval_one F, Polynomial.eval_eq_sum_range, map_sum, map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    have h' : VanishesAtPoint V Δ x ((T.indicatorWeight F).coeff j) := fun g o s r => by
      have := coeff_valuation_lt_one_of_eval_units (V := V) (P := (T.indicatorWeight F).map (T.ev (s • g • x) : T.R →+* ℂ)) (fun j => by
        rw [Polynomial.coeff_map]; exact m.ev_mem_of_coords_mem (relfinrank_bounds_of_orbit_card K k.1 o r).1 _ (m.coeff_torusCoaction_mem_A a j)) (fun s' r' => by
        rw [Polynomial.eval_map, torusCoaction_eval, ← mul_smul]; exact h g o _ (by rw [Units.val_mul, map_mul, r, r', one_mul])) j
      rwa [Polynomial.coeff_map] at this
    have := (modularAction hbStep G k (σ.comp (T.ρ η : T.R →ₐ[AlgNumbers] T.R)) (fun f => (s1 _).trans (T.ev_smul_action ..)) (fun b => (s2 1 _ (homogeneous_rho (m.hOneLeZ2 _))).symm ▸
      (mem_coeffSubring_iff3 (S := V.toSubring)).1 (mul_mem (mem_coeffSubring_iff3.2 ((K η u).2 _ _ _ k' _)) (C_mem_coeffSubring2 (pow_mem ((V.valuation_le_one_iff _).1 v'.le) _))))
      _).2 (H j _ (((K _ (inv_mem u)).1.1 _).2 (m.A_top_le_B bot_le (m.coeff_torusCoaction_mem_A a j))) (homogeneous_rho (coeff_torusCoaction_homogeneous F j)) (fun y I τ c =>
        coeffsIn_of_mem_boundedRing (τ.comp (T.ρ η⁻¹ : T.R →ₐ[AlgNumbers] T.R)) ((K _ (inv_mem u)).2 y I τ c) (m.coeff_torusCoaction_mem_A a j)) (vanishesToOrder_act h' (inv_mem u))) b
    change V.valuation (coeff _ (σ (T.ρ η _))) < 1 at this
    rwa [rho_rho_inv, s2 j _ (coeff_torusCoaction_homogeneous F j), coeff_mul_C, map_mul, map_pow, v', one_pow, mul_one, ← mul_one ((T.indicatorWeight F).coeff j),
      ← one_pow j (M := T.R)] at this
  obtain ⟨c, hc, u⟩ := k.2.1
  obtain ⟨Θ, hΘ⟩ := exceptionRateNNReal T m V p G c hc I fun e => by simp [e] at u
  let S := {s : Δ × ℂˣ // V.valuation s.2.1 = 1 ∧ V.valuation (T.ev (s.2 • s.1.1 • x) (logHeight2 m c I)) = 1}
  choose P p1 p2 hStep16 using fun s : S => lieCenter (relfinrank_bounds_of_orbit_card K k.1 s.1.1.2 s.2.1)
  obtain ⟨L, _, χ, c1, c2⟩ := exists_field_hom_coeffs_divisible G.1 (fun b => intCastMatrixHom m V (I b)) (I := ⨅ s, P s) (Ideal.mem_iInf.2 fun s => (hStep16 s _).2 (by
      obtain ⟨_, _, _, _, -, g⟩ := G
      simpa using g.exists_poly_derivation_extends.1))
    (ne_top_of_le_ne_top (p1 ⟨(1, 1), by simp, by simpa using u⟩).ne_top (iInf_le _ _))
    (fun a h => Ideal.mem_iInf.2 fun s => (p1 s).mem_of_pow_mem _ (Ideal.mem_iInf.1 h s)) fun i Q h => Ideal.mem_iInf.2 fun s => by
      obtain ⟨τ', t, -⟩ := hΘ.ev (s.1.2 • s.1.1.1 • x) fun e => by simpa [e] using s.2.2
      have k' : IsGoodPoint4 m V _ I τ' := ⟨relfinrank_bounds_of_orbit_card K k.1 s.1.1.2 s.2.1, ⟨c, hc, s.2.2⟩, t⟩
      have := key _ (mul_mem (leadingMonomial_mem_boundedRing G c I) (MvPolynomial.aeval (fun b => intCastMatrixHom m V (I b)) Q).2) (fun g o s r => by
        have a := m.ev_mem_of_coords_mem (relfinrank_bounds_of_orbit_card K k.1 o r).1 _ (leadingMonomial_mem_boundedRing G c I)
        rw [map_mul]
        by_cases e : V.valuation (T.ev (s • g • x) (logHeight2 m c I)) < 1
        · exact valuation_mul_lt_one_of_lt V e (m.ev_mem_of_coords_mem (relfinrank_bounds_of_orbit_card K k.1 o r).1 _ (Subtype.prop _))
        · exact valuation_mul_lt_one_of_mem_of_lt V a ((hStep16 ⟨(⟨g, o⟩, s), r, (valuation_eq_one_iff6 V a).2 e⟩ _).1 (Ideal.mem_iInf.1 h _))) _ s.1.1.2 _ s.2.1 τ' k' i
      rw [map_mul, coeff_single_one_mul4, t.1, t.1] at this
      have := V.valuation.map_sub_lt this (valuation_mul_lt_one_of_mem_of_lt V (((hTorsion13 T m V p G _).2 I τ' k' ⟨_, leadingMonomial_mem_boundedRing G c I⟩).1 (.single i 1))
        ((hStep16 s _).1 (Ideal.mem_iInf.1 h s)))
      rw [add_sub_cancel_right, map_mul, s.2.2, one_mul] at this
      refine (hStep16 s _).2 ((congrArg _ ?_).trans_lt this)
      rw [← t.1]
      exact (coeff_single_eq_pderiv ((τ' : T.R →+* productCoeff T ℂ).comp (m.A V ⊤).subtype) (y := fun b => intCastMatrixHom m V (I b)) t.2 i Q).symm
  exact fun a h => ge T m V p G L χ _ I (fun _ => rfl) (fun a h => c1 a (le_iInf p2 h)) c2 a
    (c1 a (Ideal.mem_iInf.2 fun s => (hStep16 s _).2 (h _ s.1.1.2 _ s.2.1)))

end PureShimura2.Lattice3.SpanProof
