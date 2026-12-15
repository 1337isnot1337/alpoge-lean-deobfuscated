/- Reading edition
Bounds an explicit exponential expression by a five-level power tower when the base
exceeds the dimension by at least 65536 and combines model estimates.
-/

import P.Heights.C.CanonicalHeightReductionStatements
set_option autoImplicit false

theorem CanonicalHeights2.P.ProjectiveHeightData.height_expression_le_power_tower {g x : ℕ} (h : g + 65536 ≤ x) : 16 ^ (8 * g) + (8 * g + 1) * ((8 * g + 1) * 4 ^ 2) ^ (8 * g) + 5 ≤ x ^ x ^ x ^ x ^ x := by
  have x0 : 0 < x := by omega
  have a : (8 * g + 1) * 4 ^ 2 ≤ x ^ 2 := by nlinarith
  have h1 : 16 ^ (8 * g) ≤ (x ^ 2) ^ (8 * g + 1) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (pow_pos x0 2) (Nat.le_succ _))
  have h2 : (8 * g + 1) * ((8 * g + 1) * 4 ^ 2) ^ (8 * g) ≤ (x ^ 2) ^ (8 * g + 1) := by
    rw [pow_succ' (x ^ 2)]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left a _)
  have h3 : 5 ≤ (x ^ 2) ^ (8 * g + 1) := le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  have h4 := Nat.mul_le_mul_right ((x ^ 2) ^ (8 * g + 1)) (show 3 ≤ x by omega)
  have h5 : x * (x ^ 2) ^ (8 * g + 1) ≤ x ^ x ^ x ^ x ^ x := by
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right x0 (le_trans (by omega) (Nat.pow_le_pow_right x0 ((show 2 ≤ x by omega).trans (Nat.le_self_pow (pow_pos x0 x).ne' x))))
  generalize (8 * g + 1) * ((8 * g + 1) * 4 ^ 2) ^ (8 * g) = b at h2 ⊢
  generalize (x ^ 2) ^ (8 * g + 1) = y at h1 h2 h3 h4 h5
  generalize 16 ^ (8 * g) = c at h1 ⊢
  exact le_trans (by omega) (h4.trans h5)

theorem CanonicalHeights2.P.model_bound_of_growth_and_coordinates (slot_degree_growth_bounds : CanonicalHeights2.TowerGrowthBounds) (projective_coordinates_of_three_term : CanonicalHeights2.ThetaCoordinateModelProperties) (exists_scaled_point_comparison : CanonicalHeights2.ThetaCoordinatesCutOutInWeight) (theta_arithmetic_compatible_forms : CanonicalHeights2.ThetaArithmeticCompatibleForms) (level_four_theta_of_hermitian_lifts : CanonicalHeights2.ThetaGaloisLawOnTorsion) : CanonicalHeights2.PeriodCoordinatesSatisfyDomain := by
  intro K _ A m c s T _ x τ ρ p n
  obtain ⟨a1, a2, a3, hPeriodBound⟩ := projective_coordinates_of_three_term _ _ _ _ _ _ s.hFinMod T x τ ρ p
  obtain ⟨t1, t2, hThetaTerm, o, l, t, hThetaLaw, l1, hThetaFinal⟩ := (level_four_theta_of_hermitian_lifts _ _ _ _ _ _ s.hFinMod s.k fun γ N h => (s.law γ N h).imp fun _ h => ⟨h.1, h.2.1, trivial⟩).1
  have b := ((ProjectiveHeightData.height_expression_le_power_tower (g := A.dim) le_rfl).trans (Nat.self_le_factorial _)).trans
    ((slot_degree_growth_bounds.2.2.1 0 _ _ (slot_degree_growth_bounds.2.1 0 _)).trans (slot_degree_growth_bounds.2.2.2.2.1 _ (by decide) _ (Nat.pos_of_ne_zero n)))
  have e : Fintype.card ((Fin (8 * A.dim) → Fin 4) × (Fin (8 * A.dim) → Fin 4)) = 16 ^ (8 * A.dim) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (mul_pow 4 4 _).symm
  exact ⟨s.fd.1, ⟨(congrArg (· + _ + 5) e).trans_le b, Nat.mul_pos (Nat.succ_pos _) (pow_pos (Nat.mul_pos (Nat.succ_pos _) (by decide)) _),
    ((show 2 ≤ 16 by decide).trans (Nat.le_self_pow (Nat.mul_ne_zero (by decide) n) 16)).trans_eq e.symm⟩, a1, a2, a3, hPeriodBound, exists_scaled_point_comparison _ _ _ _ _ _ s.hFinMod T x τ ρ p,
    theta_arithmetic_compatible_forms _ _ _ _ _ _ s.hFinMod T x τ ρ p, t1, t2, hThetaTerm, o, l, t, hThetaLaw, l1.trans (((Nat.le_add_right _ _).trans (Nat.le_add_right _ 5)).trans b), hThetaFinal⟩
