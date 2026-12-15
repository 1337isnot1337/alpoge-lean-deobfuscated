/- Reading edition
Derives log-Jacobian bounds at coordinate places by updating a transcendence basis with a
prime polynomial value, checking divisoriality there, and showing the coordinate times the
log-Jacobian stays integral.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace derive_log_jac_bounds_at_coord_places

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem log_jac_eq_det_mul_prod_inv (d : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    placeVolumeSum d u = base_scale_input d u * ∏ k, (u k)⁻¹ := by
  unfold placeVolumeSum base_scale_input
  rw [← Matrix.det_transpose (Matrix.of fun i j => d j (u i)), ← Matrix.det_diagonal,
    ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

theorem aeval_rat_mem_valuation_subring3 {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ContainsRationalsAndCoordinates O t)
    (p : MvPolynomial ι ℚ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_ratCast]; exact hO.1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO.2 j)

omit [CharZero K] in
theorem aeval_int_mem_of_mem {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ∀ j, t j ∈ O)
    (p : MvPolynomial ι ℤ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO j)

theorem derivation_aeval_eq_aeval_pderiv3 (D : Fin n → Derivation ℚ K K) (t : Fin n → K) (h : IsDualToCoordinates D t)
    (i : Fin n) (p : MvPolynomial (Fin n) ℚ) : D i (aeval t p) = aeval t (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, pderiv_C, map_zero]; exact (D i).map_algebraMap a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h i j, Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

theorem exists_pderiv_ne_zero_of_prime (q : MvPolynomial (Fin n) ℚ) (hq : Prime q) :
    ∃ i, pderiv i q ≠ 0 ∧ degreeOf i q ≠ 0 := by
  have hDegNe : q.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hq.not_isUnit
    have hc : q.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at h0; exact hq.ne_zero h0
    rw [h0]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ q.support, ∃ x, m x ≠ 0 := by
    by_contra hNonzero
    push Not at hNonzero
    exact hDegNe ((totalDegree_eq_zero_iff _ q).mpr hNonzero)
  refine ⟨i, ?_, ?_⟩
  · intro h0
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h0]; simp
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact (mem_support_iff.mp hm) h
    · exact absurd h (by positivity)
  · rw [← mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_mem_support]
    exact ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩

omit [CharZero K] in
theorem det_mem_valuation_subring7 (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K) (h : ∀ a b, M a b ∈ O) :
    M.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun k _ => h _ _)

theorem coord_mul_log_jac_mem (hDerivBound12 : DivisorialDerivationGrowth) (O : ValuationSubring K) (z : Fin n → K)
    (D : Fin n → Derivation ℚ K K) (i : Fin n) (hz : IsTranscendenceBasis ℚ z)
    (hD : IsDualToCoordinates D z) (ha : IsCoordinateValuation O z i) (u : Fin n → K) : z i * placeVolumeSum D u ∈ O := by
  have hb := fun x => hDerivBound12 K O n z D i hz hD ha x
  unfold placeVolumeSum
  set M := Matrix.of fun a k => D a (u k) / u k with hM
  have hDetUpdate : z i * M.det = (M.updateRow i (z i • M i)).det := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [hDetUpdate]
  apply det_mem_valuation_subring7
  intro a k
  by_cases hai : a = i
  · subst hai
    have h1 := (hb (u k)).1.1
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc] at h1
    simpa [hM] using (O.valuation_le_one_iff _).mp h1
  · rw [Matrix.updateRow_ne hai]
    exact (O.valuation_le_one_iff _).mp ((hb (u k)).2 a hai).1

theorem indep_and_dual_of_jacobian_ne_zero (hF : DerivationDetCriterion) (D : Fin n → Derivation ℚ K K) (z : Fin n → K)
    (hj : base_scale_input D z ≠ 0) : AlgebraicIndependent ℚ z ∧ ∃ D' : Fin n → Derivation ℚ K K,
      IsDualToCoordinates D' z ∧ ∀ u, placeVolumeSum D u = placeVolumeSum D' u * base_scale_input D z := by
  obtain ⟨h1, D', h2, h3⟩ := (hF K n D z).2 hj
  refine ⟨h1, D', h2, fun u => ?_⟩
  rw [log_jac_eq_det_mul_prod_inv, log_jac_eq_det_mul_prod_inv, h3]
  ring

theorem is_transcendence_basis_of_alg_indep (τ z : Fin n → K) (hB : IsTranscendenceBasis ℚ τ) (hz : AlgebraicIndependent ℚ z) :
    IsTranscendenceBasis ℚ z :=
  hz.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge

theorem coordinate_divisorial_of_update_prime (O : ValuationSubring K) (τ : Fin n → K) (q : MvPolynomial (Fin n) ℚ)
    (i : Fin n) (hDegNeZero : degreeOf i q ≠ 0) (hC : ContainsRationalsAndCoordinates O τ)
    (hlt : O.valuation (aeval τ q) < 1)
    (hu : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval τ c) = 1) :
    IsCoordinateValuation O (Function.update τ i (aeval τ q)) i := by
  set z := Function.update τ i (aeval τ q) with hzDef
  have hzMem34 : ∀ j, z j ∈ O := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [z] using aeval_rat_mem_valuation_subring3 O τ hC q
    · simpa [z, hj] using hC.2 j
  have hzi : z i = aeval τ q := by simp [z]
  intro h
  refine ⟨⟨hC.1, hzMem34⟩, by rw [hzi]; exact hlt, fun c _ hc => ?_⟩
  set b := c.modMonomial (Finsupp.single i 1) with hbDef
  set a := c.divMonomial (Finsupp.single i 1) with hA6
  have hcab : c = X i * a + b := (divMonomial_add_modMonomial_single c i).symm
  have hbNe : b ≠ 0 := fun h0 => hc (X_dvd_iff_modMonomial_eq_zero.mpr h0)
  have hSuppZero : ∀ m ∈ b.support, m i = 0 := by
    intro m hm
    by_contra hmi
    apply mem_support_iff.mp hm
    exact coeff_modMonomial_of_le c (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmi))
  have hbz : aeval z b = aeval τ (map (algebraMap ℤ ℚ) b) := by
    rw [aeval_map_algebraMap, aeval_def, aeval_def]
    apply eval₂_congr
    intro j m hj hm
    have hji : j ≠ i := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) (hSuppZero m (mem_support_iff.mpr hm))
    simp [z, hji]
  have hNotDvd : ¬ q ∣ map (algebraMap ℤ ℚ) b := by
    rintro ⟨r, hr⟩
    have hbq : map (algebraMap ℤ ℚ) b ≠ 0 := by
      intro h0
      apply hbNe
      exact map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm)
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hbq hr
    have hqNe : q ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact hbq hr
    have h1 := degreeOf_mul_eq (n := i) hqNe hr0
    rw [← hr] at h1
    have h2 : degreeOf i (map (algebraMap ℤ ℚ) b) = 0 := by
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      exact (hSuppZero m (support_map_subset _ _ hm)).le
    omega
  have hvb : O.valuation (aeval z b) = 1 := by rw [hbz]; exact hu _ hNotDvd
  have hva : O.valuation (aeval z (X i * a)) < 1 := by
    rw [map_mul, aeval_X, map_mul]
    have hValLe := (O.valuation_le_one_iff _).mpr (aeval_int_mem_of_mem O z hzMem34 a)
    calc _ ≤ O.valuation (z i) * 1 := mul_le_mul' le_rfl hValLe
      _ < 1 := by rw [mul_one, hzi]; exact hlt
  rw [hcab, map_add, Valuation.map_add_eq_of_lt_right _ (by rw [hvb]; exact hva)]
  exact hvb

end derive_log_jac_bounds_at_coord_places

theorem derive_log_jac_bounds_at_coord_places : DeriveLogJacBoundsAtCoordPlaces := by
  intro hAD hDerivBound12 hF d X O
  have hτ : AlgebraicIndependent ℚ X.τ := X.basis.1
  have hDual : IsDualToCoordinates (⇑X.D) X.τ := X.dual
  constructor
  · intro q hq hC hlt hu
    obtain ⟨i, hpi, hdi⟩ := derive_log_jac_bounds_at_coord_places.exists_pderiv_ne_zero_of_prime q hq
    set z := Function.update X.τ i (aeval X.τ q) with hzDef
    have hDerivEq36 : base_scale_input (⇑X.D) z = aeval X.τ (pderiv i q) := by
      rw [(hF X.K X.n X.D X.τ).1 hDual i _, derive_log_jac_bounds_at_coord_places.derivation_aeval_eq_aeval_pderiv3 _ _ hDual]
    have hInputNeZero : base_scale_input (⇑X.D) z ≠ 0 := by
      rw [hDerivEq36]; intro h0; exact hpi (hτ (h0.trans (map_zero _).symm))
    obtain ⟨hzi, D', hD', hrel⟩ := derive_log_jac_bounds_at_coord_places.indep_and_dual_of_jacobian_ne_zero hF _ z hInputNeZero
    have hBasisSpec12 := derive_log_jac_bounds_at_coord_places.is_transcendence_basis_of_alg_indep X.τ z X.basis hzi
    have hApp := derive_log_jac_bounds_at_coord_places.coordinate_divisorial_of_update_prime O X.τ q i hdi hC hlt hu
    have hZiEq : z i = aeval X.τ q := by simp [z]
    have hzNeZero7 : z i ≠ 0 := by
      rw [hZiEq]; intro h0; exact hq.ne_zero (hτ (h0.trans (map_zero _).symm))
    refine ⟨hAD X.K O X.n z i hzNeZero7 hApp, fun u => ?_⟩
    have hmem := derive_log_jac_bounds_at_coord_places.coord_mul_log_jac_mem hDerivBound12 O z D' i hBasisSpec12 hD' hApp u
    rw [hrel u, hDerivEq36, ← hZiEq, ← mul_assoc]
    exact mul_mem hmem (derive_log_jac_bounds_at_coord_places.aeval_rat_mem_valuation_subring3 O X.τ hC _)
  · intro l hl
    set z := Function.update X.τ l (X.τ l)⁻¹ with hzDef
    have hTauNeZero : X.τ l ≠ 0 := hτ.ne_zero l
    have hZlInv : z l = (X.τ l)⁻¹ := by simp [z]
    have hDerivEq36 : base_scale_input (⇑X.D) z = -(z l) ^ 2 := by
      rw [(hF X.K X.n X.D X.τ).1 hDual l _, Derivation.leibniz_inv, hDual l l, hZlInv]
      simp
    have hzNeZero7 : z l ≠ 0 := by rw [hZlInv]; exact inv_ne_zero hTauNeZero
    have hInputNeZero : base_scale_input (⇑X.D) z ≠ 0 := by rw [hDerivEq36]; simp [hzNeZero7]
    obtain ⟨hzi, D', hD', hrel⟩ := derive_log_jac_bounds_at_coord_places.indep_and_dual_of_jacobian_ne_zero hF _ z hInputNeZero
    have hBasisSpec12 := derive_log_jac_bounds_at_coord_places.is_transcendence_basis_of_alg_indep X.τ z X.basis hzi
    refine ⟨hAD X.K O X.n z l hzNeZero7 hl, fun u => ?_⟩
    have hmem := derive_log_jac_bounds_at_coord_places.coord_mul_log_jac_mem hDerivBound12 O z D' l hBasisSpec12 hD' hl u
    have hzMem34 : z l ∈ O := (hl 0).1.2 l
    rw [hrel u, hDerivEq36]
    have he : placeVolumeSum (fun a => D' a) u * -z l ^ 2 = (z l * placeVolumeSum D' u) * (-(z l)) := by
      ring
    rw [he]
    exact mul_mem hmem (O.neg_mem _ hzMem34)

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
