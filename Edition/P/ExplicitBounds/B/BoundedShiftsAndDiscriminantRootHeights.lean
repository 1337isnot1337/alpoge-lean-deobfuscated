/- Reading edition
Finds a bounded integer shift avoiding polynomial roots and small absolute values at
infinite places, and bounds heights of bounded affine discriminant roots.
-/

import P.ExplicitBounds.E.ExplicitAdjoinRootNormHouseBound
import P.ExplicitBounds.H.HeightBoundsForShiftedBinaryForms

noncomputable section

namespace ArithBounds.Curves2

open NumberField Polynomial Module AuxiliaryTheory ArithmeticCore ArithmeticCore.D

section
variable {F : Type} [Field F] [NumberField F]

private theorem card_infinitePlace_le_finrank : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

private theorem card_filter_close_le_one (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : |(j₁ : ℝ) - j₂| < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have hjLtSucc : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < j₂ + 1)
  have hjLtSuccRev : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < j₁ + 1)
  omega

theorem exists_shift_weighted_dist_le (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1)
  set B₁ := Finset.univ.biUnion fun w : InfinitePlace F => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => card_filter_close_le_one w u S).trans <| by
      simpa using card_infinitePlace_le_finrank (F := F)
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) fun _ _ _ _ h => ?_
    · simpa [B₂, mem_roots hq] using (Finset.mem_filter.1 hj).2
    · simpa using h
  obtain ⟨j, hjMem, hjNotMem⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) <| by
    rw [Finset.card_range]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  rw [Finset.mem_union, not_or] at hjNotMem
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 hjMem),
    fun h0 => hjNotMem.2 (Finset.mem_filter.2 ⟨hjMem, h0⟩), fun w => not_lt.1 fun hlt => ?_⟩
  exact hjNotMem.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨hjMem, hlt⟩⟩)

theorem ht_root_le {a N d : ℕ} (hd : finrank ℚ F = d)
    {poly4 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : WeightedMonicFormOverRing a N poly4) {L : ℝ} (hL : 0 ≤ L)
    (hCoeffLogHouseLe : ∀ i e, Real.log (max 1 (house (((poly4.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative poly4).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hPairZeroOne : MvPolynomial.eval ![0, 1] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4))) =
      0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : StatementData.ht t ≤ heightConstant3 a N d * (1 + L) +
      Real.log 2 := by
  have hMapEq : MvPolynomial.map (algebraMap (𝓞 F) F) (adjoinRootNorm poly4 (derivative poly4)) =
      normInAdjoinRoot (mapToField poly4) (derivative (mapToField poly4)) := by
    rw [derivative_map]
    exact ArithBounds.map_norm_adjoin_root (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative poly4)
  have hHom := discriminant_isHomogeneous (of_integral3 hG)
  have hh : (adjoinRootNorm poly4 (derivative poly4)).IsHomogeneous (N * (a * (N - 1))) :=
    is_homogeneous_of_map_injective RingOfIntegers.coe_injective (by rw [hMapEq]; exact hHom)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (adjoinRootNorm poly4 (derivative poly4))
  have hRoot : Polynomial.aeval t P = 0 := by rw [aeval_aeval_one_X, hMapEq]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply hPairZeroOne
    rw [eval_zero_one_eq_coeff_dehomogenize hHom, ← hMapEq, ← map_dehomogenize, coeff_map]
    exact (congrArg (algebraMap (𝓞 F) F) h0).trans (map_zero _)
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => htop (by rw [h, coeff_zero])
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t hRoot)
  rw [Algebra.smul_def] at hy
  have hlc : HeightElimination.logHouse P.leadingCoeff ≤ heightConstant3 a N d * (1 + L) := by
    obtain h | ⟨e, he⟩ := coeff_aeval_one_X_eq_zero_or_coeff hh P.natDegree
    · exact absurd h hc0
    · unfold HeightElimination.logHouse
      rw [leadingCoeff, show P.coeff P.natDegree = _ from he]
      exact adjoin_root_norm_coeff_log_house_le a N d F hd poly4 (derivative poly4) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega))
        (fun i => (derivative_coeff_isHomogeneous hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) hCoeffLogHouseLe hDL e
  linarith [height_le_logHouse_add_log_two hc0 hy hw]

end

end ArithBounds.Curves2
