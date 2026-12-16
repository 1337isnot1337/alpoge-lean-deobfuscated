/- Reading edition
Establishes Galois and total complexity properties of auxiliary number fields containing
bounded order roots of unity and combines field estimates to derive a torsion condition.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.N.NumberFieldBadPlacesAndRoots

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.AuxiliaryGaloisFields
open PureShimura2 PureShimura2.PairingBoxLowerBound PureShimura2.PairingBoxLowerBound.AuxiliaryGaloisFields PureShimuraBounds2.K.AuxiliaryGaloisFields NumberField Polynomial Module IntermediateField
variable {b l : ℕ} {F : ℕ → ℕ}

instance instNumberFieldAuxField (b : ℕ) : NumberField (boundedAlgField b) := {}
theorem aux_field_normal (b : ℕ) : Normal ℚ (boundedAlgField b) := normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, by
  rw [IntermediateField.minpoly_eq]
  exact splits_of_mem_adjoin ℚ ℂ (fun z h => ⟨(is_algebraic_of_bounded h).isIntegral, splits_of_splits (IsAlgClosed.splits _) fun r m =>
    subset_adjoin _ _ (h.imp fun P k => ⟨k.1, k.2.1, k.2.2.1, (aeval_map_algebraMap ℚ r P).symm.trans (aeval_eq_zero_of_dvd_aeval_eq_zero
      (minpoly.dvd ℚ z ((aeval_map_algebraMap ℚ z P).trans k.2.2.2)) (aeval_eq_zero_of_mem_rootSet m))⟩)⟩) x.2⟩
instance instIsGaloisAuxField (b : ℕ) : @IsGalois ℚ _ (boundedAlgField b) _ DivisionRing.toRatAlgebra := @IsGalois.mk ℚ _ (boundedAlgField b) _ DivisionRing.toRatAlgebra _ (aux_field_normal b)
theorem exists_primitive_root_aux_field (relativeMass : l ≠ 0) (h : l ≤ b) : ∃ ζ : boundedAlgField b, IsPrimitiveRoot ζ l :=
  have r := Complex.isPrimitiveRoot_exp l relativeMass
  ⟨⟨_, mem_boundedField ⟨X ^ l - C 1, X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero relativeMass) 1, natDegree_X_pow_sub_C.le, fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C, abs_le]; split_ifs <;> omega, by simp [r.1]⟩ h⟩,
    .of_map_of_injective (f := (boundedAlgField b).val) r Subtype.val_injective⟩
theorem aux_field_totally_complex (h : 4 ≤ b) : IsTotallyComplex (boundedAlgField b) := (exists_primitive_root_aux_field four_ne_zero h).elim fun _ r =>
  nrRealPlaces_eq_zero_iff.1 (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (by omega) r)
theorem aux_field_degree_and_size_bounds (h : 4 ≤ b) : K.AuxiliaryGaloisFields.logT b 6 (finrank ℚ (boundedAlgField b)) ∧ K.AuxiliaryGaloisFields.logT b 151 (discrBound (boundedAlgField b)) := by
  have := (exists_bounded_integral_primitive_element K.everyAtom.algebraic_height_properties h (finite_bounded_algebraic b).toFinset fun z => (finite_bounded_algebraic b).mem_toFinset.1).2
  rw [Set.Finite.coe_toFinset] at this
  obtain ⟨d, _, -, M, -, m, -, -, -, -, -, -, D, -⟩ := this
  have t : K.AuxiliaryGaloisFields.logT b 0 2 := ⟨h, le_trans (by omega) h⟩
  exact ⟨d, (((t.pow d).mul m).mono (by omega)).of_dist_le2 (Nat.mul_le_mul_left _ (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le D)))⟩
theorem tower_bound_trans {i j c x : ℕ} (h : K.AuxiliaryGaloisFields.logT b j c) (k : K.AuxiliaryGaloisFields.logT c i x) : K.AuxiliaryGaloisFields.logT b (i + j) x := ⟨h.1, k.2.trans (by
  rw [Function.iterate_add_apply]
  exact Monotone.iterate (fun _ _ h => Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)) i h.2)⟩

theorem map_filter_compl (e : ℕ) : e ≠ 0 → ∀ b k, 4 ≤ b → e ≤ b → ∃ b', K.AuxiliaryGaloisFields.logT b (700 * e) b' ∧ ∃ i φ, polynomialGrowthLiftSubring (Corresponds (boundedAlgField b) b) (Corresponds (boundedAlgField b') b') k i e φ := by
  induction e using induction_on_primes with
  | zero => exact absurd rfl
  | one => exact fun _ b k h _ => ⟨b, .mono (k := 0) ⟨h, le_rfl⟩ (by omega), k, _, reduction_refl_of_subset subset_rfl⟩
  | prime_mul l e p ih =>
    intro z b k h le
    have e0 := Nat.pos_of_ne_zero (right_ne_zero_of_mul z)
    have lb := (Nat.le_mul_of_pos_right l e0).trans le
    have hELeBound := (Nat.le_mul_of_pos_left e p.pos).trans le
    obtain ⟨ζ, r⟩ := exists_primitive_root_aux_field p.ne_zero lb
    have := aux_field_totally_complex h
    obtain ⟨d, m⟩ := aux_field_degree_and_size_bounds h
    have o : K.AuxiliaryGaloisFields.logT b 0 b := ⟨h, le_rfl⟩
    have t := ((o.add m).add (d.mul (o.of_dist_le2 lb))).add ((((((m.mul (o.add m).branchSelector).add (o.of_dist_le2 (b := 1) (by omega))).pow (o.of_dist_le2 lb)).pow d)).mul (d.pow d))
    generalize hc : b + discrBound (boundedAlgField b) + _ + _ = c at t
    obtain ⟨i, φ, rho_inv_mul_rho⟩ := exists_class_extension_of_roots (K := boundedAlgField c) (n := b + discrBound (boundedAlgField b)) (k := k) (inclusion (boundedField_mono (by omega))).toRingHom p r (by omega) (by omega)
      fun γ w => by
        obtain ⟨ρ, q⟩ := IsAlgClosed.exists_pow_nat_eq ((γ : boundedAlgField b) : ℂ) p.pos
        obtain ⟨m1, rho_inv_mul_rho⟩ := squareZeroMap γ.isIntegral_coe (Nat.one_le_pow _ _ (Nat.succ_pos _)) w
        refine ⟨⟨ρ, mem_boundedField ⟨expand ℤ l (minpoly ℤ (γ : boundedAlgField b)), (expand_ne_zero p.pos).2 (minpoly.ne_zero γ.isIntegral_coe),
          (natDegree_expand _ _).trans_le ((Nat.mul_le_mul_right l m1).trans (hc ▸ (Nat.le_add_left _ _).trans (Nat.le_add_right _ _))), fun j => ?_, by
            rw [expand_aeval, q]
            exact (aeval_algHom_apply ((boundedAlgField b).val.restrictScalars ℤ) _ _).trans (by rw [minpoly.aeval, map_zero])⟩ le_rfl⟩, Subtype.ext q⟩
        rw [coeff_expand p.pos]
        split_ifs
        exacts [(rho_inv_mul_rho _).trans (Int.ofNat_le.2 (hc ▸ Nat.le_add_left _ _)), Int.natCast_nonneg c]
    obtain ⟨b', t', j, χ, hIndWitness⟩ := ih e0.ne' c i (by omega) (by omega)
    exact ⟨b', (tower_bound_trans t t').mono (by have := Nat.mul_le_mul_right e p.two_le; omega), j, _, by
      simpa only [mul_one, one_mul, mul_comm e] using (((reduction_refl_of_subset (badPlaces_mono (by omega))).comp rho_inv_mul_rho).comp (reduction_refl_of_subset (badPlaces_mono (by omega)))).comp hIndWitness⟩

theorem upperRay (g : MonotoneWithAckermannLowerBound F) : effectiveRealTailBounds F := by
  intro R L _ _ m hundred_le_lam le z hTwoLe16 p q lt V _ h s w hWitness hWitnessAux
  have hundred_le_lam : 65536 ≤ R := hundred_le_lam
  obtain ⟨e, e0, e1, k⟩ := exists_ray_class_bound L z
  obtain ⟨k, hk⟩ := k (R + e) (by omega)
  obtain ⟨i, φ, m1⟩ := ext1 (K := boundedAlgField (R + e)) (n := R + e) (k := k) (inclusion (le.trans (boundedField_mono (by omega)))).toRingHom
  obtain ⟨b, t, j, χ, rho_inv_mul_rho⟩ := map_filter_compl e e0 (R + e) i (by omega) (by omega)
  obtain ⟨d, n⟩ := aux_field_degree_and_size_bounds (b := R) (by omega)
  obtain ⟨d', n'⟩ := finrank_le_and_weight_le (inclusion le).toRingHom
  have o : K.AuxiliaryGaloisFields.logT R 0 R := ⟨by omega, le_rfl⟩
  have x := (((o.of_dist_le2 hTwoLe16).pow (d.of_dist_le2 d')).mul ((o.of_dist_le2 (b := 2) (by omega)).pow ((n.of_dist_le2 n').branchSelector.pow (d.of_dist_le2 d')))).of_dist_le2 e1
  have y := (o.add ((o.of_dist_le2 (b := 1401) (by omega)).mul x)).fin (by omega)
  have u : b ≤ F R := ((tower_bound_trans (b := ack 6 R) (j := 0) ⟨by omega, show R + e ≤ ack 6 R by omega⟩ t).fin (by omega)).trans (g.iter_le_of_le_nine (j := 2))
  exact hk _ b j _ p (mul_one e ▸ m1.comp rho_inv_mul_rho) q (u.trans_lt lt) (absNorm_eq_prime_of_frobenius (boundedAlgField b).val.toRingHom q ⟨V, h⟩ fun a => split_condition_antitone s u a a.2)
    ⟨w, hWitness.isPrime, fun o => q.ne_zero (Nat.cast_eq_zero.1 (Ideal.mem_bot.1 (o.le hWitnessAux)))⟩ hWitnessAux

theorem tor (g : MonotoneWithAckermannLowerBound F) (progression2 : BoundedWeightEigenbasis F) : ConditionalRationalTorsionBound (hxPolar F) := by
  intro D c 𝔱 m R hRCondition z hTwoLe16 p q lt V h _ s
  obtain ⟨e, al, he⟩ := progression2 D c 𝔱 R hRCondition
  have ch := g.selectCoordinateBlock hRCondition.1.1
  have n := hRCondition.1.2.1.1
  have := aux_field_totally_complex (b := F R) (by omega)
  let j := (boundedAlgField (F R)).val.toRingHom
  have ii : ∀ {a} {x : boundedAlgField (F R)}, flagWeightsSatisfy a x → IsIntegral ℤ (a.factorial * x) := fun k =>
    (isIntegral_algHom_iff j.toIntAlgHom j.injective).1 (K.everyAtom.algebraic_height_properties _ _ (K.P.height_bound_map j k)).2.2.2.2.1
  have hSubtypeLift : ∀ {x : boundedAlgField (F R)}, flagWeightsSatisfy (F R) x.1 → flagWeightsSatisfy (F R) x := fun k => k.imp fun P k =>
    ⟨k.1, k.2.1, k.2.2.1, j.injective ((aeval_algHom_apply j.toIntAlgHom _ P).symm.trans (k.2.2.2.trans (map_zero j).symm))⟩
  have hTripleIterate := g.branchSelector (F (F (F R))) le_rfl
  have y2 := g.mul _ hTripleIterate hTripleIterate
  have hMulSquare := g.mul _ (show m ≤ _ by omega) y2
  refine exists_diagonal_torsion hRCondition.2.1 z e he j (.of fun a i => ⟨e i a, mem_boundedField (al i a)⟩) (fun _ => rfl) (F (F (F R))).factorial (fun u a i b => ?_) q _
    (exists_uniformizer_congr2 j q h (fun v => upperRay g _ (boundedAlgField (F R)) _ (show 65536 ≤ _ by omega) (boundedField_mono (by omega)) (by positivity) hMulSquare p q (by omega) V h h
      (split_condition_antitone s (by omega)) _ v.isMaximal) (fun a => split_condition_antitone s (by omega) a a.2) fun σ o => ?_)
  · rw [zsmul_eq_mul, Int.cast_natCast]
    exact ii (g.bounded_mul4 ((hSubtypeLift (al i a)).up (by omega)) (g.bounded_inverse_entries (fun a i => hSubtypeLift (al i a)) (Matrix.nonsing_inv_mul _ u) (by simp; omega) (by omega) i b))
  · obtain ⟨x, a, k⟩ : ∃ x : boundedAlgField (F R), flagWeightsSatisfy (F R) x ∧ σ x ≠ x := by_contra fun k => o (AlgEquiv.coe_algHom_injective
      (adjoin_algHom_ext ℚ fun x a => by_contra fun w => k ⟨⟨x, subset_adjoin _ _ a⟩, hSubtypeLift a, w⟩))
    refine ⟨⟨_, ii a⟩, ?_⟩
    change V.valuation (j (σ (_ * x) - _ * x)) = 1
    rw [map_mul, map_natCast, ← mul_sub, map_mul, map_natCast, map_mul, large_primes_valuation_eq_one (b := F (F R)) (Int.cast_natCast (R := ℂ) _ ▸ AlgebraicHeight.of_int_cast_abs_le (by
      rw [Nat.abs_cast]; exact Int.ofNat_le.2 (g.branchSelector _ le_rfl)) (by omega)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) p q (by omega) V h, one_mul]
    exact large_primes_valuation_eq_one (K.P.height_bound_map j (g.bounded_sub3 (K.P.height_bound_map (σ : boundedAlgField (F R) →+* boundedAlgField (F R)) a) a)) ((map_ne_zero j).2 (sub_ne_zero.2 k)) p q (by omega) V h

end PureShimuraBounds2.M.AuxiliaryGaloisFields
