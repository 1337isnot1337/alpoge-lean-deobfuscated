/- Reading edition
Shows β has positive imaginary part, relates exponent extensions and monomial evaluation,
and combines counting and rank bounds with a dimension comparison to construct nontrivial
polynomial relations.
-/

import Mathlib
import P.AdditionalResults.M.MonomialSpanDimensionEstimates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.SpanDimension

open Finset

noncomputable section

theorem beta_im_pos {n : ℕ} (P : UpperHalfPlaneParametrization n) (u : ℂ) (hu : u ∈ upperHalf) (k : Fin n) :
    0 < (P.β u k).im := by
  have hu' : 0 < u.im := hu
  have hq : expTwoPiI u ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_expTwoPiI2, ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (by nlinarith [Real.pi_pos])
  have h1 := P.hBoundSpec k (expTwoPiI u) hq
  have h2 := P.hBoundPos
  have h3 : 0 ≤ (P.e k : ℝ) * u.im := mul_nonneg (Nat.cast_nonneg _) hu'.le
  have h4 : (P.β u k).im = (P.e k : ℝ) * u.im + (P.φ k (expTwoPiI u)).im := by
    simp [UpperHalfPlaneParametrization.β, Complex.add_im, Complex.mul_im]
  rw [h4]
  linarith

theorem monomial_count_lt_dimension (E X z s : ℕ) (hz2 : 2 ≤ z) (hzLe2 : z ≤ 8) (hs : s ≤ 2)
    (hK : 319277809664 * X < E + 1) :
    4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1))) <
      (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := by
  have hF0 : 0 < E + 1 := by omega
  have h1 : (2 * (2 * E) + 1) ^ s ≤ 16 * (E + 1) ^ s := by
    calc (2 * (2 * E) + 1) ^ s ≤ (4 * (E + 1)) ^ s := Nat.pow_le_pow_left (by omega) s
      _ = 4 ^ s * (E + 1) ^ s := mul_pow _ _ _
      _ ≤ 16 * (E + 1) ^ s := Nat.mul_le_mul_right _ (by
          calc 4 ^ s ≤ 4 ^ 2 := Nat.pow_le_pow_right (by norm_num) hs
            _ = 16 := by norm_num)
  have h2 : (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ 11 ^ 7 * (E + 1) ^ (z - 1) := by
    calc (8 * E + E + 2 * E + 1) ^ (z - 1) ≤ (11 * (E + 1)) ^ (z - 1) :=
          Nat.pow_le_pow_left (by omega) _
      _ = 11 ^ (z - 1) * (E + 1) ^ (z - 1) := mul_pow _ _ _
      _ ≤ 11 ^ 7 * (E + 1) ^ (z - 1) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < (E + 1) ^ s * (E + 1) ^ (z - 1) := Nat.mul_pos (pow_pos hF0 _) (pow_pos hF0 _)
  have hPowProductEq : (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) = (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by
    rw [← pow_add, ← pow_add, ← pow_succ']
    congr 1
    omega
  calc 4 * ((2 * (2 * E) + 1) ^ s * (2 ^ 8 * X * (8 * E + E + 2 * E + 1) ^ (z - 1)))
      ≤ 4 * (16 * (E + 1) ^ s * (2 ^ 8 * X * (11 ^ 7 * (E + 1) ^ (z - 1)))) := by gcongr
    _ = (319277809664 * X) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := by ring
    _ < (E + 1) * ((E + 1) ^ s * (E + 1) ^ (z - 1)) := Nat.mul_lt_mul_of_pos_right hK hpos
    _ = (E + 1) ^ (z - 2) * (E + 1) ^ (s + 2) := hPowProductEq.symm

def extendExponentByZero {n : ℕ} (T : Finset (Fin n)) (m : T → ℕ) (k : Fin n) : ℕ :=
  if h : k ∈ T then m ⟨k, h⟩ else 0

theorem prod_pow_extend {n : ℕ} (T : Finset (Fin n)) (t : Fin n → ℂ) (m : T → ℕ) :
    ∏ k, t k ^ extendExponentByZero T m k = ∏ s : T, t s ^ m s := by
  rw [← Finset.prod_subset (Finset.subset_univ T) (fun k _ hk => by simp [extendExponentByZero, hk])]
  rw [← Finset.prod_coe_sort T]
  apply Finset.prod_congr rfl
  intro s _
  simp [extendExponentByZero, s.2]

def toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) : T →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun s => (m s : ℕ))

theorem toF_apply {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (s : T) :
    toF m s = (m s : ℕ) := by
  simp [toF]

theorem toF_injective {n : ℕ} {T : Finset (Fin n)} {E : ℕ} {m m' : T → Fin (E + 1)}
    (h : toF m = toF m') : m = m' := by
  funext s
  apply Fin.ext
  rw [← toF_apply m s, ← toF_apply m' s, h]

theorem eval_monomial_toF {n : ℕ} {T : Finset (Fin n)} {E : ℕ} (m : T → Fin (E + 1)) (t : T → ℂ) :
    MvPolynomial.eval t (MvPolynomial.monomial (toF m) (1 : ℂ)) = ∏ s : T, t s ^ (m s : ℕ) := by
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [toF_apply]

end

end ModularUnlikelyIntersections.H.SpanDimension

namespace ModularUnlikelyIntersections.H

open ModularUnlikelyIntersections.H.SpanDimension Finset

theorem kernel_test_of_counts (hAuxBound27 : lowRankCountBound) (h1b : supportedCountLower) (h2 : HeightBoundStatement6) : HeightBoundStatement4 := by
  classical
  intro n P S i k i' k' v1 v2 cell x z δ hconst hVOneMemS hv1 hiNe hkNe hVTwoMemS hVTwoSpec hSAux hrel hSumZero
    hKey22 hIndexRel hz2 hzLe2 hδ hCoeffCondition2 J' hJ'
  set E := 2 ^ 39 * δ ^ 8 with hE
  set T := LogarithmicSupports S i k i' k' with hT
  have hMemTransfer : ∀ (w : Fin n) (U : Finset (Fin n)), (w ∈ S → w ∈ U) →
      (w ∈ U ∨ ∃ c : ℂ, ∀ u ∈ cell, P.β u w = c) := by
    intro w U hU
    by_cases hw : w ∈ S
    · exact Or.inl (hU hw)
    · obtain ⟨c, hc⟩ := hconst w hw
      exact Or.inr ⟨c, fun u hu => hc u (hSAux (Finset.mem_coe.2 hu))⟩
  have hMemT : ∀ w, w ∈ S → (w = i ∨ w = k ∨ w = i' ∨ w = k') → w ∈ T := by
    intro w hw hw'
    refine Finset.mem_inter.2 ⟨hw, ?_⟩
    rcases hw' with h | h | h | h <;> simp [h]
  have hBetaImPos : ∀ (a : Fin n), ∀ u ∈ cell, 0 < (P.β u a).im :=
    fun a u hu => beta_im_pos P u (hSAux (Finset.mem_coe.2 hu)) a
  have hVOneT : v1 ∈ T := hMemT v1 hVOneMemS (by rcases hv1 with h | h <;> simp [h])
  have hvTwoMemT : v2 ∈ T := hMemT v2 hVTwoMemS (by rcases hVTwoSpec with h | h <;> simp [h])
  have h21 : v2 ≠ v1 := by
    rintro rfl
    rcases hVTwoSpec with h | h
    · exact hiNe h
    · exact hkNe h
  have hvTwoMemErase : v2 ∈ T.erase v1 := Finset.mem_erase.2 ⟨h21, hvTwoMemT⟩
  set remaining := (T.erase v1).erase v2 with hTwoLeT2
  have hRemainingCard : remaining.card + 2 = T.card := by
    rw [hTwoLeT2, Finset.card_erase_of_mem hvTwoMemErase, Finset.card_erase_of_mem hVOneT]
    have : 0 < T.card := Finset.card_pos.2 ⟨v1, hVOneT⟩
    have : 1 < T.card := by
      have := Finset.card_erase_of_mem hVOneT
      have : 0 < (T.erase v1).card := Finset.card_pos.2 ⟨v2, hvTwoMemErase⟩
      omega
    omega
  have hCardTLeFour : T.card ≤ 4 := by
    have hsub : T ⊆ ({i, k, i', k'} : Finset (Fin n)) := Finset.inter_subset_right
    have a0 := Finset.card_le_card hsub
    have a1 := Finset.card_insert_le i ({k, i', k'} : Finset (Fin n))
    have a2 := Finset.card_insert_le k ({i', k'} : Finset (Fin n))
    have a3 := Finset.card_insert_le i' ({k'} : Finset (Fin n))
    have hCardSingleton := Finset.card_singleton k'
    omega
  have hVOneErase : quadraticRelation3 P.β cell x (T.erase v1) v1 := by
    refine quadratic_relation_holds n P.β cell x 0 i k v1 (T.erase v1) hv1 (fun u hu => ⟨hBetaImPos i u hu, hBetaImPos k u hu⟩)
      hrel hKey22 (fun hik hIndexEq17 => hMemTransfer i _ (fun hiS => Finset.mem_erase.2 ⟨?_, hMemT i hiS (by simp)⟩))
      (fun hik hIndexEq18 => hMemTransfer k _ (fun hMemS5 => Finset.mem_erase.2 ⟨?_, hMemT k hMemS5 (by simp)⟩))
    · rw [hIndexEq17]; exact hik
    · rw [hIndexEq18]; exact fun h => hik h.symm
  have hVTwoErase : quadraticRelation3 P.β cell x remaining v2 := by
    refine quadratic_relation_holds n P.β cell x 1 i' k' v2 remaining hVTwoSpec (fun u hu => ⟨hBetaImPos i' u hu, hBetaImPos k' u hu⟩)
      hSumZero hIndexRel (fun hik hIndexEq17 => hMemTransfer i' _ (fun hiS => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => hiNe h.symm, hMemT i' hiS (by simp)⟩⟩))
      (fun hik hIndexEq18 => hMemTransfer k' _ (fun hMemS5 => Finset.mem_erase.2 ⟨?_,
        Finset.mem_erase.2 ⟨fun h => hkNe h.symm, hMemT k' hMemS5 (by simp)⟩⟩))
    · rw [hIndexEq17]; exact hik
    · rw [hIndexEq18]; exact fun h => hik h.symm
  have r1 := quadratic_dim_holds n P.β cell x (T.erase v1) v1 (8 * E) E hVOneErase
  rw [Finset.insert_erase hVOneT] at r1
  have r2 := quadratic_dim_holds n P.β cell x remaining v2 (8 * E + E) (2 * E) hVTwoErase
  rw [hTwoLeT2, Finset.insert_erase hvTwoMemErase] at r2
  have hRemainingBound := finrank_le_pow_mul P.β cell x (8 * E + E + 2 * E) (2 * (2 * E)) remaining
  have hDeltaEstimate := h2 n P.β cell x z δ (8 * E + E + 2 * E) hδ hCoeffCondition2
  have hZEstimate := hAuxBound27 z δ (8 * E + E + 2 * E) (by omega) hzLe2 hδ
  have hrank : Module.finrank ℂ (monomialSpan4 P.β cell x (8 * E) E T) ≤
      4 * ((2 * (2 * E) + 1) ^ remaining.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
    rw [← hTwoLeT2] at r2
    calc Module.finrank ℂ (monomialSpan4 P.β cell x (8 * E) E T)
        ≤ 2 * (2 * Module.finrank ℂ (monomialSpan4 P.β cell x (8 * E + E + 2 * E) (2 * (2 * E)) remaining)) := by
          omega
      _ ≤ 2 * (2 * ((2 * (2 * E) + 1) ^ remaining.card *
            Module.finrank ℂ (monomialSpan4 P.β cell x (8 * E + E + 2 * E) 0 ∅))) := by gcongr
      _ ≤ 4 * ((2 * (2 * E) + 1) ^ remaining.card * (2 ^ 8 * δ ^ 8 * (8 * E + E + 2 * E + 1) ^ (z - 1))) := by
          have := hDeltaEstimate.trans hZEstimate
          have hPowMulLe := Nat.mul_le_mul_left ((2 * (2 * E) + 1) ^ remaining.card) this
          omega
  have hCardLower2 : (E + 1) ^ (z - 2) ≤ (supportedTuples J' (8 * E)).card := by
    have hJNonempty : J'.Nonempty := Finset.card_pos.1 (by omega)
    have := h1b J' E hJNonempty
    have e : J'.card - 1 = z - 2 := by omega
    rwa [e] at this
  have hK : 319277809664 * δ ^ 8 < E + 1 := by
    have hTwoPowThirtyNine : (2 : ℕ) ^ 39 = 549755813888 := by norm_num
    have hd : 1 ≤ δ ^ 8 := Nat.one_le_pow _ _ hδ
    rw [hE, hTwoPowThirtyNine]
    omega
  have hlt := monomial_count_lt_dimension E (δ ^ 8) z remaining.card hz2 hzLe2 (by omega) hK
  let W := monomialSpan4 P.β cell x (8 * E) E T
  let ι := SupportedIndex J' (8 * E) × (T → Fin (E + 1))
  have hIndexCard : Fintype.card ι = (supportedTuples J' (8 * E)).card * (E + 1) ^ T.card := by
    simp [ι, Fintype.card_prod, Fintype.card_coe]
  let monomialFamily : ι → W := fun q => ⟨fun u : cell => mono P.β x q.1.1 (extendExponentByZero T (fun s => (q.2 s : ℕ))) u,
    mono_mem_monomial_span P.β cell x q.1.1 (Finset.mem_filter.1 q.1.2).1 _
      (fun k hk => by simp [extendExponentByZero, hk])
      (fun k => by
        unfold extendExponentByZero
        split_ifs with hk
        · exact Nat.lt_succ_iff.1 (q.2 ⟨k, hk⟩).2
        · exact Nat.zero_le _)⟩
  have hMonomialFamilyApply : ∀ (q : ι) (u : cell), ((monomialFamily q : W) : cell → ℂ) u =
      mono P.β x q.1.1 (extendExponentByZero T (fun s => (q.2 s : ℕ))) u := fun q u => rfl
  have hlt' : Module.finrank ℂ W < Fintype.card ι := by
    rw [hIndexCard]
    calc Module.finrank ℂ W < (E + 1) ^ (z - 2) * (E + 1) ^ (remaining.card + 2) := lt_of_le_of_lt hrank hlt
      _ ≤ (supportedTuples J' (8 * E)).card * (E + 1) ^ T.card := by
          rw [hRemainingCard]
          exact Nat.mul_le_mul_right _ hCardLower2
  have hNotLinearIndependent : ¬ LinearIndependent ℂ monomialFamily := fun hli =>
    absurd hli.fintype_card_le_finrank (not_le.2 hlt')
  obtain ⟨g, hg, q0, hCoeffNeZero⟩ := Fintype.not_linearIndependent_iff.1 hNotLinearIndependent
  have hg' : ∀ u : cell, ∑ q : ι, g q * mono P.β x q.1.1 (extendExponentByZero T (fun s => (q.2 s : ℕ))) u = 0 := by
    intro u
    have := congrArg (fun w : W => (w : cell → ℂ) u) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Submodule.coe_zero, Pi.zero_apply, hMonomialFamilyApply] at this
    exact this
  let Q : (Fin 8 → ℕ) → MvPolynomial T ℂ := fun α =>
    if h : α ∈ supportedTuples J' (8 * E) then
      ∑ m : T → Fin (E + 1), g (⟨α, h⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
    else 0
  have hQ : ∀ a : SupportedIndex J' (8 * E),
      Q a.1 = ∑ m : T → Fin (E + 1), g (a, m) • MvPolynomial.monomial (toF m) (1 : ℂ) := by
    intro a
    simp only [Q, dif_pos a.2]
  refine ⟨Q, ⟨q0.1.1, q0.1.2, ?_⟩, ?_, ?_⟩
  ·
    intro h0
    have hc : (Q q0.1).coeff (toF q0.2) = (∑ m : T → Fin (E + 1),
        g (q0.1, m) • MvPolynomial.monomial (toF m) (1 : ℂ)).coeff (toF q0.2) := by
      rw [hQ q0.1]
    rw [h0, MvPolynomial.coeff_zero, MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single q0.2] at hc
    · rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, if_pos rfl, smul_eq_mul,
        mul_one] at hc
      exact hCoeffNeZero hc.symm
    · intro m _ hm
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial,
        if_neg (fun h => hm (toF_injective h)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  ·
    intro α s
    by_cases hα : α ∈ supportedTuples J' (8 * E)
    · rw [show Q α = ∑ m : T → Fin (E + 1), g (⟨α, hα⟩, m) • MvPolynomial.monomial (toF m) (1 : ℂ)
        from dif_pos hα]
      rw [MvPolynomial.degreeOf_le_iff]
      intro d hd
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd
      obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hMulLe
      · rw [← hMulLe, toF_apply]
        exact Nat.lt_succ_iff.1 (m s).2
      · simp at hm
    · rw [show Q α = 0 from dif_neg hα, MvPolynomial.degreeOf_zero]
      exact Nat.zero_le _
  ·
    intro u hu
    have key := hg' ⟨u, hu⟩
    rw [Fintype.sum_prod_type] at key
    rw [← Finset.sum_coe_sort (supportedTuples J' (8 * E))]
    rw [← key]
    apply Finset.sum_congr rfl
    intro a _
    rw [hQ a, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro m _
    rw [MvPolynomial.smul_eval, eval_monomial_toF]
    simp only [mono, prod_pow_extend]
    ring

end ModularUnlikelyIntersections.H
