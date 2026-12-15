/- Reading edition
Proves that integral elements of the generated field, multiplied by an integer and the
discriminant, are polynomial expressions in a root, each satisfying a monic bounded
integral relation.
-/

module

public import P.AbelianHeights.D.DiscriminantBasisToolkit

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists

open MvPolynomial ArithmeticCore.V.Vojta Fintype ArithmeticCore.Specialization12 ModelDiscriminant DiscriminantIntegralBasis

public theorem discriminant_integral_basis : DiscriminantIntegralBasis := by
  intro G hG hT E s F Y κ _ x hτ hκ hFAux hF3 hF hx
  classical
  obtain ⟨⟨⟨-, hResult, -, -, hQuot, hSpan, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, hPIn⟩ := hT
  have hbv : (modelOfMinimalPolynomial s F Y hτ hFAux hF3 hF).baseValues2 = finCoords E := model_coords_eq hτ hFAux hF3 hF
  have hYEq : (modelOfMinimalPolynomial s F Y hτ hFAux hF3 hF).primValue = Y := model_prim_value_eq hτ hFAux hF3 hF
  have hdisc := model_discriminant_eq hτ hFAux hF3 hF
  set Res := F.resultant F.derivative F.natDegree (F.natDegree - 1)
  have hms : (F.map (toFinRename E)).natDegree ≤ s := Polynomial.natDegree_map_le.trans hF3.1
  have hindep : AlgebraicIndependent ℚ (finCoords E) := E.indep.comp _ (equivFin E.τ).symm.injective
  have hResNe : Res ≠ 0 := fun h => (modelOfMinimalPolynomial s F Y hτ hFAux hF3 hF).minimal_resultant_ne_zero (by rw [hdisc, h]; exact map_zero _)
  have hEval : aeval (finCoords E) (map (algebraMap ℤ ℚ) (toFinRename E Res)) = aeval E.y Res := by
    rw [aeval_map_algebraMap, aeval_to_fin_rename]
  have hRK : aeval E.y Res ≠ 0 := by
    rw [← hEval]
    intro h
    apply hResNe
    have h0 : map (algebraMap ℤ ℚ) (toFinRename E Res) = 0 := hindep (by rw [h, map_zero])
    have h1 : toFinRename E Res = 0 :=
      MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
    rw [← from_fin_to_fin_rename Res, h1, map_zero]
  have hg : (s + 1) ≤ G s := hG.lowerTail s
  have fin : ∀ {k y : ℕ}, k ≤ 39 → y ≤ G^[k] (s + 1) → y ≤ G^[40] s := fun hk hy =>
    hy.trans ((hG.iterate_growth_le_tower hk hg).trans (le_of_eq (Function.iterate_succ_apply G 39 s).symm))
  have hOneLe : 1 ≤ G^[1] (s + 1) := (show 1 ≤ (s + 1) by omega).trans (hG.le_growth_iterate 1 (s + 1))
  have h2g : 2 * (s + 1) + 1 ≤ G^[2] (s + 1) := by
    have a1 : (s + 1) + (s + 1) ≤ G^[1] (s + 1) := hG.val_add_le (i := 0) le_rfl le_rfl
    have a2 : (s + 1) + (s + 1) + 1 ≤ G^[2] (s + 1) := hG.val_add_le (i := 1) a1 hOneLe
    omega
  have hg1 : G (2 * (s + 1) + 1) ≤ G^[3] (s + 1) := hG.growth_le_step h2g
  have hg2 : G (G (G (2 * (s + 1) + 1))) ≤ G^[5] (s + 1) := hG.growth_le_step (hG.growth_le_step hg1)
  have hSuccLeG : (s + 1) ≤ G (2 * (s + 1) + 1) := (show (s + 1) ≤ 2 * (s + 1) + 1 by omega).trans (hG.lowerTail _).le
  have hSqLe : 8 * (s + 1) ^ 2 ≤ G^[3] (s + 1) := by
    have hsq : (s + 1) ^ 2 ≤ G^[2] (s + 1) := by rw [sq]; exact hG.up (hG.val_prod_le_add (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.val_prod_le_add (le_trans (by norm_num) (hG.thousand_le_iterate (s + 1)) : 8 ≤ G^[2] (s + 1)) hsq
  have hGraded6 : E.StructuralData (s + 1) (finCoords E) :=
    ⟨hτ.trans (Nat.le_succ s), by rw [Fintype.card_fin]; exact hτ.trans (Nat.le_succ s),
      fun k => alg_of_size_mono (show 1 ≤ s + 1 by omega) (alg_of_size_one_parameter E.y _)⟩
  have hxi : ∀ l, IsIntegral (rationalAdjoin (finCoords E)) (x l) := fun l => by
    have h := (modelOfMinimalPolynomial s F Y hτ hFAux hF3 hF).isIntegral_base_of_coords (hx l).2.1
    rwa [hbv] at h
  obtain ⟨heightBounds, hSingleton, hN1, hNBound15, hAux⟩ := exists_monic_integral_relations hG hInt hQuot E (s + 1) (card E.τ) (finCoords E) hGraded6 x
    (hκ.trans (Nat.le_succ s)) (fun l => alg_of_size_mono (Nat.le_succ s) (hx l).2.2)
    (fun l => is_integral_adjoin_range_of_rat _ (hxi l))
  have hExistsC : ∀ l, ∃ c : Fin (F.map (toFinRename E)).natDegree → MvPolynomial (Fin (card E.τ)) ℚ,
      aeval E.y Res * x l = ∑ j, aeval (finCoords E) (c j) * Y ^ (j : ℕ) := fun l => by
    obtain ⟨c, hc⟩ := exists_discriminant_mul_expansion (modelOfMinimalPolynomial s F Y hτ hFAux hF3 hF) ⟨x l, (hx l).1⟩
      ((modelOfMinimalPolynomial s F Y hτ hFAux hF3 hF).isIntegral_base_of_coords (hx l).2.1)
    rw [hbv, hYEq, hdisc] at hc
    exact ⟨c, by rw [← hEval]; exact hc⟩
  choose c hc using hExistsC
  have hY : AlgOfSize2 (2 * s + 1) E.y Y := alg_of_size_of_monic_root E.y F hFAux hF3 ((hF F).mpr dvd_rfl)
  have hPowAlg : ∀ j : Fin (F.map (toFinRename E)).natDegree, AlgOfSize2 (G (2 * s + 1)) E.y (Y ^ (j : ℕ)) := fun j => by
    have hq : QuotOfSize2 (2 * s + 1) (fun _ : Unit => Y) (Y ^ (j : ℕ)) := by
      refine ⟨X () ^ (j : ℕ), 1, bounded_mono (by have := j.2; omega) (bounded_pow (bounded_X ()) _), ?_,
        by simp, by simp⟩
      rw [← C_1]; exact bounded_const4 1 Nat.one_le_two_pow
    exact (hResult E (2 * s + 1) Unit).1 (fun _ => Y) _ (fun _ => hY) hq
  have hSuccLe : s + 1 ≤ G (2 * s + 1) := (show s + 1 ≤ 2 * s + 1 by omega).trans (hG.lowerTail _).le
  have hg1 : G (2 * s + 1) ≤ G^[3] (s + 1) := hG.growth_le_step (by omega)
  have hθ : E.StructuralData (G (2 * s + 1)) (fun j : Fin (F.map (toFinRename E)).natDegree => Y ^ (j : ℕ)) :=
    ⟨by omega, by rw [Fintype.card_fin]; omega, hPowAlg⟩
  have hy : E.StructuralData (G (2 * s + 1)) E.y :=
    ⟨by omega, by omega, fun i => alg_of_size_mono (by omega) (alg_of_size_one_parameter E.y i)⟩
  have hgen : gen (finCoords E) = gen E.y := by
    show IntermediateField.adjoin ℚ (Set.range (E.y ∘ (equivFin E.τ).symm)) = _
    rw [(equivFin E.τ).symm.surjective.range_comp]
  have hmem : ∀ l, x l ∈ Submodule.span (gen E.y) (Set.range fun j : Fin (F.map (toFinRename E)).natDegree => Y ^ (j : ℕ)) := fun l => by
    have hx' : x l = ∑ j, (aeval E.y Res)⁻¹ * aeval (finCoords E) (c l j) * Y ^ (j : ℕ) := by
      have h0 : x l = (aeval E.y Res)⁻¹ * (aeval E.y Res * x l) := by
        rw [← mul_assoc, inv_mul_cancel₀ hRK, one_mul]
      rw [h0, hc l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hMemGen : (aeval E.y Res)⁻¹ * aeval (finCoords E) (c l j) ∈ gen E.y := by
      rw [← hgen, ← hEval]
      exact mul_mem (inv_mem (aeval_mem_gen2 _ _)) (aeval_mem_gen2 _ _)
    exact Submodule.smul_mem _ (⟨_, hMemGen⟩ : gen E.y) (Submodule.subset_span ⟨j, rfl⟩)
  have hRel := fun l => exists_coordinate_realization hG hSpan hQuot E (G (2 * s + 1)) _ Y (x l) hθ hy
    (alg_of_size_mono (by omega) (hx l).2.2) (hmem l)
  choose a p q hxa hpq using hRel
  have hden : ∀ l j, ∃ hNormHeight2 : ℕ, hNormHeight2 ≠ 0 ∧ ∃ intPoly : MvPolynomial (Fin (card E.τ)) ℤ,
      map (algebraMap ℤ ℚ) intPoly = (hNormHeight2 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => exists_int_multiple_mvPolynomial _
  choose hNormHeight2 hnc intPoly hcz using hden
  have hEvalCentralizer : ∀ l j, aeval (finCoords E) (intPoly l j) = hNormHeight2 l j * aeval (finCoords E) (c l j) := fun l j => by
    rw [← aeval_map_algebraMap ℚ, hcz, map_mul, map_natCast]
  have huniq : ∀ l j, aeval E.y Res * a l j = aeval (finCoords E) (c l j) := by
    intro l
    have h := coeffs_eq_zero_of_power_combination_zero (finCoords E) (F.map (toFinRename E)) (hFAux.map _) Y (minimal_poly_criterion_fin hF)
      (fun j => aeval E.y Res * a l j - aeval (finCoords E) (c l j))
      (fun j => C ((hNormHeight2 l j : ℕ) : ℤ) * (toFinRename E Res * toFinRename E (p l j)) - toFinRename E (q l j) * intPoly l j)
      (fun j => C ((hNormHeight2 l j : ℕ) : ℤ) * toFinRename E (q l j))
      (fun j => by
        rw [map_mul, aeval_C, aeval_to_fin_rename]
        exact mul_ne_zero (by simpa using hnc l j) (hpq l j).2.2.2.1)
      (fun j => by
        have e1 : aeval (finCoords E) (C ((hNormHeight2 l j : ℕ) : ℤ) * toFinRename E (q l j)) = (hNormHeight2 l j : E.K) * aeval E.y (q l j) := by
          rw [map_mul, aeval_C, aeval_to_fin_rename]; simp
        have e2 : aeval (finCoords E) (C ((hNormHeight2 l j : ℕ) : ℤ) * (toFinRename E Res * toFinRename E (p l j)) - toFinRename E (q l j) * intPoly l j) =
            (hNormHeight2 l j : E.K) * (aeval E.y Res * aeval E.y (p l j)) -
              aeval E.y (q l j) * ((hNormHeight2 l j : E.K) * aeval (finCoords E) (c l j)) := by
          rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_to_fin_rename, aeval_to_fin_rename, aeval_to_fin_rename, hEvalCentralizer]
          simp
        rw [e1, e2, ← (hpq l j).2.2.2.2]
        ring)
      (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hc l, show ∑ j, aeval E.y Res * a l j * Y ^ (j : ℕ) = aeval E.y Res * ∑ j, a l j * Y ^ (j : ℕ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, ← hxa l, sub_self])
    exact fun j => sub_eq_zero.mp (h j)
  have hrel : ∀ l j, map (algebraMap ℤ ℚ) (toFinRename E (q l j)) * c l j =
      map (algebraMap ℤ ℚ) (toFinRename E Res * toFinRename E (p l j)) := fun l j => hindep (by
    simp only [map_mul, aeval_map_algebraMap, aeval_to_fin_rename, ← huniq l j, ← (hpq l j).2.2.2.2]
    ring)
  have hExistsM : ∀ l j, ∃ clearDenom : ℕ, 0 < clearDenom ∧ clearDenom ≤ 2 ^ G (G (G (2 * s + 1))) ∧
      ∃ d : MvPolynomial (Fin (card E.τ)) ℤ, map (algebraMap ℤ ℚ) d = (clearDenom : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => by
      have hRenameNe : toFinRename E (q l j) ≠ 0 := fun h => (hpq l j).2.2.2.1 (by rw [← aeval_to_fin_rename, h, map_zero])
      obtain ⟨m0, hm0⟩ := exists_coeff_ne_zero hRenameNe
      obtain ⟨clearDenom, hMPos, hRelBound3, d, hd⟩ := exists_nat_mul_integral _ _ (c l j) (hrel l j) hm0
      refine ⟨clearDenom, hMPos, hRelBound3.trans ?_, d, hd⟩
      exact (Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_support_iff.mpr hm0)).trans
        (bounded_rename48 _ (hpq l j).2.2.1).2
  choose denom11 hDenomPos4 hEncodedLe d hd using hExistsM
  set N2 : ℕ := ∏ t : κ × Fin (F.map (toFinRename E)).natDegree, denom11 t.1 t.2 with hN2
  have hN2Pos : 0 < N2 := Finset.prod_pos fun t _ => hDenomPos4 t.1 t.2
  set slotProd : κ → Fin (F.map (toFinRename E)).natDegree → ℕ := fun l j => ∏ t ∈ Finset.univ.erase (l, j), denom11 t.1 t.2
  have hN2Factor : ∀ l j, N2 = denom11 l j * slotProd l j := fun l j =>
    (Finset.mul_prod_erase _ (fun t : κ × Fin (F.map (toFinRename E)).natDegree => denom11 t.1 t.2) (Finset.mem_univ (l, j))).symm
  set D : κ → Fin (F.map (toFinRename E)).natDegree → MvPolynomial (Fin (card E.τ)) ℤ := fun l j => C ((heightBounds * slotProd l j : ℕ) : ℤ) * d l j with hD
  have hEvalD : ∀ l j, aeval (finCoords E) (d l j) = denom11 l j * aeval (finCoords E) (c l j) := fun l j =>
    aeval_eq_nat_mul_of_map_eq _ (hd l j)
  have hEvalDEq : ∀ l j, aeval E.y (fromFinRename E (D l j)) = ((heightBounds * N2 : ℕ) : E.K) * aeval (finCoords E) (c l j) := fun l j => by
    have e1 : aeval (finCoords E) (D l j) = ((heightBounds * slotProd l j : ℕ) : E.K) * aeval (finCoords E) (d l j) := by
      simp only [hD]
      rw [map_mul, aeval_C]
      simp
    rw [aeval_from_fin_rename, e1, hEvalD, hN2Factor l j]
    push_cast
    ring
  have hHeightLe : heightBounds ≤ G^[9] (s + 1) := hNBound15
  have hSlotLe2 : ∀ l j, denom11 l j ≤ G^[6] (s + 1) := fun l j =>
    (hEncodedLe l j).trans (hG.two_pow_le_growth (hG.growth_le_step (hG.growth_le_step hg1)))
  have hCardLe : card (κ × Fin (F.map (toFinRename E)).natDegree) ≤ G^[6] (s + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.val_prod_le_add (i := 0) (show card κ ≤ s + 1 by omega) (show (F.map (toFinRename E)).natDegree ≤ s + 1 by omega))
      (by norm_num)
  have hIterPos2 : 0 < G^[6] (s + 1) := lt_of_lt_of_le (Nat.succ_pos s) (hG.le_growth_iterate 6 _)
  have hN2Le2 : N2 ≤ G^[7] (s + 1) := by
    have h1 : N2 ≤ G^[6] (s + 1) ^ card (κ × Fin (F.map (toFinRename E)).natDegree) := by
      rw [hN2]
      have := Finset.prod_le_pow_card Finset.univ (fun t : κ × Fin (F.map (toFinRename E)).natDegree => denom11 t.1 t.2) (G^[6] (s + 1))
        fun t _ => hSlotLe2 t.1 t.2
      simpa using this
    exact h1.trans ((Nat.pow_le_pow_right hIterPos2 hCardLe).trans (hG.twice_pow_le le_rfl le_rfl))
  have hN : heightBounds * N2 ≤ G^[10] (s + 1) := hG.val_prod_le_add hHeightLe (hG.up hN2Le2 (by norm_num))
  have hProdLe : heightBounds * N2 ≤ 2 ^ G^[10] (s + 1) := hN.trans Nat.lt_two_pow_self.le
  have hResBounded : Bounded2 (8 * (s + 1) ^ 2) Res := by
    have h := (modelOfMinimalPolynomial s F Y hτ hFAux hF3 hF).bounded_discriminant
    rw [hdisc] at h
    have h2 := bounded_rename48 (equivFin E.τ).symm h
    rwa [show rename (equivFin E.τ).symm (toFinRename E Res) = Res from from_fin_to_fin_rename Res] at h2
  have hBoundedD : ∀ l j, Bounded2 (G^[14] (s + 1)) (fromFinRename E (D l j)) := fun l j => by
    have hBoundedP : Bounded2 (G^[5] (s + 1)) (p l j) := bounded_mono (hG.growth_le_step (hG.growth_le_step hg1)) (hpq l j).2.1
    have hBoundedQ : Bounded2 (G^[5] (s + 1)) (q l j) := bounded_mono (hG.growth_le_step (hG.growth_le_step hg1)) (hpq l j).2.2.1
    have hBoundedRes : Bounded2 (G^[12] (s + 1)) (C ((heightBounds * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      have h1 : Bounded2 (G^[10] (s + 1)) (C ((heightBounds * N2 : ℕ) : ℤ) : MvPolynomial E.τ ℤ) :=
        bounded_const4 _ (by rw [Int.natAbs_natCast]; exact hProdLe)
      have h2 := bounded_mul46 h1 (bounded_mul46 hResBounded hBoundedP)
      refine bounded_mono ?_ h2
      have e1 : 8 * (s + 1) ^ 2 + G^[5] (s + 1) ≤ G^[11] (s + 1) :=
        hG.val_add_le (hG.up hSqLe (by norm_num)) (hG.up le_rfl (by norm_num))
      exact hG.val_add_le (hG.up le_rfl (by norm_num)) e1
    have hEvalMul : aeval E.y (q l j) * aeval E.y (fromFinRename E (D l j)) =
        aeval E.y (C ((heightBounds * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      rw [hEvalDEq, map_mul, map_mul, aeval_C, ← huniq l j, ← (hpq l j).2.2.2.2]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      ring
    have hquot : QuotOfSize2 (G^[12] (s + 1)) E.y (aeval E.y (fromFinRename E (D l j))) :=
      ⟨_, _, hBoundedRes, bounded_mono (hG.up le_rfl (by norm_num)) hBoundedQ, (hpq l j).2.2.2.1, hEvalMul⟩
    have hQuotBound := (hResult E (G^[12] (s + 1)) E.τ).1 E.y _
      (fun i => alg_of_size_mono ((show 1 ≤ s + 1 by omega).trans (hG.le_growth_iterate 12 _)) (alg_of_size_one_parameter E.y i)) hquot
    have hb := hPIn E (G (G^[12] (s + 1))) (fromFinRename E (D l j))
      (hτ.trans ((Nat.le_succ s).trans ((hG.le_growth_iterate 12 _).trans (hG.lowerTail _).le))) hQuotBound
    rwa [← Function.iterate_succ_apply' G 12, ← Function.iterate_succ_apply' G 13] at hb
  refine ⟨heightBounds * N2, fun l => ∑ j, Polynomial.C (fromFinRename E (D l j)) * Polynomial.X ^ (j : ℕ),
    fun l => ((hSingleton l).scaleRoots (C (N2 : ℤ))).map (fromFinRename E), Nat.mul_pos hN1 hN2Pos, fin (k := 10) (by norm_num) hN,
    hResNe, fun l => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact univariate_bound_mono (fin (k := 14) (by norm_num) le_rfl) (univariate_bound_sum_C_mul_X_pow _ (hBoundedD l)
      (hms.trans ((Nat.le_succ s).trans (hG.le_growth_iterate 14 _))))
  · have hn : ∀ k ≤ (hSingleton l).natDegree, N2 ^ k ≤ 2 ^ G^[10] (s + 1) := fun k hk =>
      ((Nat.pow_le_pow_right hN2Pos (hk.trans (hAux l).2.1.1)).trans
        ((Nat.pow_le_pow_left (hN2Le2.trans (hG.up le_rfl (by norm_num))) _).trans
          (hG.twice_pow_le le_rfl le_rfl))).trans Nat.lt_two_pow_self.le
    have hNBound := univariate_bound_scale_roots (hSingleton l) N2 (hAux l).2.1 hn
    have hle : G^[9] (s + 1) + G^[10] (s + 1) ≤ G^[40] s :=
      fin (k := 11) (by norm_num) (hG.val_add_le (hG.up le_rfl (by norm_num)) le_rfl)
    exact univariate_bound_mono hle (univariateCoefficientBound_map_rename _ hNBound)
  · exact ((Polynomial.monic_scaleRoots_iff _).mpr (hAux l).1).map _
  · simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hEvalDEq]
    rw [mul_assoc, hc l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [eval_map_from_fin_rename]
    have h := Polynomial.scaleRoots_eval₂_eq_zero (aeval (finCoords E)).toRingHom (s := C (N2 : ℤ)) (hAux l).2.2
    have e : ((heightBounds * N2 : ℕ) : E.K) * x l = (aeval (finCoords E)).toRingHom (C (N2 : ℤ)) * ((heightBounds : E.K) * x l) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show (algebraMap ℤ E.K) (N2 : ℤ) = (N2 : E.K) by simp]
      push_cast
      ring
    rw [e]
    exact h

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists
