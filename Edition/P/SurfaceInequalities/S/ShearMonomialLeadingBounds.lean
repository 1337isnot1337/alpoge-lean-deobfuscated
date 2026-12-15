/- Reading edition
Defines the two-variable sheared monomial exponents and bounds their weights under an
ordering, then assembles mass gap and bounded factor statements from their stated inputs.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def binaryMonomialExponents (m j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (m - j) + Finsupp.single 1 j

theorem shear_image_weight_bound {o : MonomialOrd (Fin 2)} (ho : varPrecedes o 0 1) {m k : ℕ} (hk : k ≤ m) :
    VolumeUpperBound o m ((Finset.range (k + 1)).image (binaryMonomialExponents m)) := fun α hα => by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
  have hj := Finset.mem_range.mp hj
  refine ⟨by simp [binaryMonomialExponents]; omega, fun β hβ h => Finset.mem_image.mpr ⟨β 1, Finset.mem_range.mpr ?_, ?_⟩⟩
  · rw [Fin.sum_univ_two] at hβ
    by_contra hn
    have e1 : binaryMonomialExponents m j = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp [binaryMonomialExponents]; omega
    have e2 : β = Finsupp.single 0 (β 0) + Finsupp.single 1 j + (β 1 - j) • Finsupp.single 1 1 := by
      ext i; fin_cases i <;> simp; omega
    refine h.not_ge ?_
    rw [e1]
    conv_rhs => rw [e2]
    rw [map_add, map_add o.toSyn (_ + _), map_nsmul, map_nsmul]
    exact add_le_add le_rfl (nsmul_le_nsmul_right (le_of_lt ho) _)
  · rw [Fin.sum_univ_two] at hβ
    ext i; fin_cases i <;> simp [binaryMonomialExponents]; omega

theorem mass_gap_assembly : RankTwoPolynomialReduction := by
  intro hFirst hSecond L Ω K _ _ _ _ _ t x ht hx B hB W _ _ o G e M ho hc X h1 h2 h3
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (1 / 2 : ℚ) • (M 1 - M 0) := ⟨_, rfl⟩
  have hSumMEq : M 1 - M 0 = Y + Y := by rw [hY]; module
  rw [hSumMEq] at h2 h3
  simp only [map_add, LinearMap.add_apply] at h2 h3
  choose C hC using hSecond L Ω K t x ht hx B hB W _ o G e M hc ⟨0⟩
  obtain ⟨m, k, m0, hk, s, hs, hBound101, hSpec79⟩ := hFirst (B X X) (B X Y) (B Y Y) (B (eval2 K t) X) (B (eval2 K t) Y)
    (max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1)))) (by linarith) h1 (by linarith)
  obtain ⟨X', x1, hChoice, hSSq⟩ : ∃ X', (X' = X ∨ X' = -X) ∧ (∀ Z, B Z X' = s * B Z X) ∧ s * s = 1 := by
    rcases hs with rfl | rfl
    · exact ⟨X, .inl rfl, by simp, by simp⟩
    · exact ⟨-X, .inr rfl, by simp, by simp⟩
  have hMaxLe : C (X' - (1 / 2 : ℚ) • (M 0 + M 1)) ≤
      max (C (X - (1 / 2 : ℚ) • (M 0 + M 1))) (C (-X - (1 / 2 : ℚ) • (M 0 + M 1))) := by
    rcases x1 with rfl | rfl
    exacts [le_max_left _ _, le_max_right _ _]
  have hMonoEq : ∀ j ≤ k, mono (fun i => M i + (X' - (1 / 2 : ℚ) • (M 0 + M 1))) (binaryMonomialExponents m j) =
      (m : ℚ) • X' + (2 * j - m : ℚ) • Y := fun j hj => by
    have a0 : binaryMonomialExponents m j 0 = m - j := by simp [binaryMonomialExponents]
    have a1 : binaryMonomialExponents m j 1 = j := by simp [binaryMonomialExponents]
    rw [mono, Fin.sum_univ_two, a0, a1, Nat.cast_sub (hj.trans hk), hY]
    module
  have inj : Function.Injective (binaryMonomialExponents m) := fun a b h => by simpa [binaryMonomialExponents] using DFunLike.congr_fun h 1
  refine ⟨m, m0, X', x1, hC _ m _ (shear_image_weight_bound ho hk) (fun α hα => ?_) ?_⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hα
    have hj := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hMonoEq j hj, map_add, map_smul, map_smul, hChoice, Rat.smul_def, Rat.smul_def]
    push_cast
    linarith [hBound101 j hj]
  · rw [Finset.card_image_of_injective _ inj, Finset.card_range, Finset.sum_image fun a _ b _ h => inj h]
    refine lt_of_le_of_lt (by push_cast; gcongr) (hSpec79.trans_eq (Finset.sum_congr rfl fun j hj => ?_))
    have hBSelf : B X' X' = B X X := by rw [hChoice, hB.symm X', hChoice, ← mul_assoc, hSSq, one_mul]
    rw [hMonoEq j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Rat.smul_def, hBSelf, hB.symm X' Y, hChoice Y,
      hB.symm Y X]
    push_cast
    ring

theorem bounded_factor_assembly : RankTwoLineReduction := by
  intro hOrderBound hEnergy hGradedFlag hSumAux hInvariant hFactorAux auxHeightParameter L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hBasis25 X h2 h1 h3
  have := hx.closed
  obtain ⟨⟨o, ho⟩, -⟩ := hOrderBound 2
  obtain ⟨e, he⟩ := hGradedFlag K W (fun A w => w ∉ A ∧ B (eval2 K t) (c ⊤ - c A) ≤
    rankDifference A ⊤ * (B (eval2 K t) (c (A ⊔ K ∙ w) - c A) + B (eval2 K t) X / 2)) (fun A hA =>
      ((hInvariant L Ω K t x ht hx B hB W G D c ch hBasis25).2 A hA _ (half_pos h1)).imp fun w h => ⟨h.1, h⟩) 2 h2
  choose M hM using fun i => (hEnergy L Ω K t x ht hx W G _ (e i)).1 hBasis25.span (he i).1
  have hc : IsLeadingDivisorBasis L Ω o G e M := fun i => by simpa only [ho] using hM i
  obtain ⟨s1, s2⟩ := hSumAux L Ω K t x ht hx B hB W G D c ch hBasis25 2 o e M ho hc
  rw [Fin.sum_univ_two] at s1 s2
  have a0 := (he 0).2
  rw [(hBasis25.step _ _ _ (hM 0)).1.right hB] at a0
  have e0 : Submodule.span K (e '' {j | j < 0}) = ⊥ := by simp
  rw [e0, hBasis25.bot.1, sub_zero, s1.right hB, rankDifference, finrank_top, finrank_bot, h2] at a0
  rw [s1.both hB s1, s2] at h3
  obtain ⟨m, m0, X', x1, φ, h0, hφ⟩ := auxHeightParameter L Ω K t x ht hx B hB W o G e M ((ho 0 1).mpr (by simp)) hc X h1 (by
    simp only [map_add, map_sub] at a0 ⊢
    push_cast at a0
    linarith) (by
    rw [show M 1 - M 0 = M 1 - D - (M 0 - D) by abel]
    generalize M 0 - D = P, M 1 - D = Q at h3 ⊢
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h3 ⊢
    linarith)
  obtain ⟨w, N, hBound101, hSpec79⟩ := hFactorAux L Ω K t x ht hx W o G e M hc m _ φ h0 hφ
  have hSumBound : LinearlyEquivalent L Ω (∑ i, c (K ∙ w i)) (∑ i, (N i - D)) := LinearlyEquivalent.sum2 _ fun i _ => by
    simpa [hBasis25.bot.1] using (hBasis25.step _ _ _ (hBound101 i)).1
  have hDegree : Vojta L Ω (∑ i, c (K ∙ w i) - (m : ℚ) • ((1 / 2 : ℚ) • c ⊤ - X')) := by
    convert effective_add (effective_add hSumBound.effective_form_sub hSpec79) (effective_qsmul_of_nonneg (q := m / 2) (by positivity) s1.symm.effective_form_sub) using 1
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  refine ⟨m, m0, fun i => K ∙ w i, fun i => finrank_span_singleton (by simpa using (hBound101 i).1), ?_⟩
  rcases x1 with rfl | rfl
  · exact .inl hDegree
  · exact .inr (by simpa only [sub_neg_eq_add] using hDegree)

theorem intersection_bound_of_saturated_family : GrowthRateReduction := by
  intro ⟨_, hA⟩ hG hCriterion L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hBasis25
  have g := hCriterion L Ω K t x ht hx B hB W G D c ch hBasis25
  beta_reduce at g
  have a := (hG Ω K x hx W G).1
  rw [hBasis25.span] at a
  generalize (fun p : NormalizedPlace Ω x => spanGauge p.1 (G : Set W)) = ν at g a
  refine ⟨?_, fun A hAMem ε hε => ?_⟩
  · obtain ⟨r, hr⟩ := (hA.degree Ω K x hx W W W).bounded ν ⊤ a
    refine ⟨avgLogCovolume ν ⊤ + (|r| + |B (eval2 K t) D|) * finrank K W, fun A => ?_⟩
    have h1 := hr A le_top
    have h2 : (finrank K A : ℝ) ≤ finrank K W := by exact_mod_cast A.finrank_le
    have h3 : (0 : ℝ) ≤ finrank K A := by positivity
    rw [finrank_top] at h1
    nlinarith [g A, mul_le_mul_of_nonneg_right (le_abs_self r) (sub_nonneg.mpr h2), mul_nonneg (abs_nonneg r) h3,
      mul_le_mul_of_nonneg_left (neg_abs_le (B (eval2 K t) D)) h3,
      mul_le_mul_of_nonneg_left h2 (abs_nonneg (B (eval2 K t) D))]
  have hD := hA.degree Ω K x hx W (W ⧸ A) W
  have hQ := hA.degree Ω K x hx (W ⧸ A) W W
  obtain ⟨hRange, hQuotient⟩ := hD.shift_div_gen_eq ν A.mkQ ⊤ a
  rw [Submodule.map_top, A.range_mkQ] at hRange hQuotient
  rw [A.ker_mkQ, top_inf_eq] at hQuotient
  have := Submodule.Quotient.nontrivial_iff.mpr hAMem
  obtain ⟨v, -, v0, hSmall⟩ := hQ.small _ ⊤ ε hRange top_ne_bot hε
  obtain ⟨w, rfl⟩ := A.mkQ_surjective v
  have hWNotMem : w ∉ A := fun h => v0 ((Submodule.Quotient.mk_eq_zero A).mpr h)
  obtain ⟨-, hDerivBound⟩ := hD.shift_div_gen_eq ν A.mkQ (A ⊔ K ∙ w) (admissible_mono7 hA hx a le_top)
  have e1 : (A ⊔ K ∙ w).map A.mkQ = K ∙ A.mkQ w := by simp [Submodule.map_sup, Submodule.map_span]
  rw [A.ker_mkQ, inf_eq_right.mpr le_sup_left, e1, degree_congr (ν' := fun b => quotientNorm2 (ν b) A.mkQ ⊤) fun b z hz => by
    unfold quotientNorm2
    congr 1
    ext s
    refine exists_congr fun u => ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    have : u ∈ ((A ⊔ K ∙ w).map A.mkQ).comap A.mkQ := by rw [e1, Submodule.mem_comap, h.2.1]; exact hz
    rwa [Submodule.comap_map_mkQ, ← sup_assoc, sup_idem] at this, (hQ.line _ ⊤ _ hRange trivial v0).2] at hDerivBound
  have r1 : (finrank K (⊤ : Submodule K (W ⧸ A)) : ℝ) = rankDifference A ⊤ := by
    rw [rankDifference, finrank_top, finrank_top, ← A.finrank_quotient_add_finrank]; push_cast; ring
  have hFinrankPos : 0 < rankDifference A ⊤ := by rw [← r1, finrank_top]; exact_mod_cast finrank_pos
  have r2 : finrank K ↥(A ⊔ K ∙ w) = finrank K A + 1 := by
    have := Submodule.finrank_sup_add_finrank_inf_eq A (K ∙ w)
    rwa [(Submodule.disjoint_span_singleton_of_notMem hWNotMem).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton (fun h => hWNotMem (by simp [h]))] at this
  refine ⟨w, hWNotMem, ?_⟩
  rw [r1, hQuotient, hDerivBound, sub_le_iff_le_add, div_le_iff₀ hFinrankPos, ← g, ← g, ← g, r2] at hSmall
  rw [map_sub, map_sub]
  unfold rankDifference at hSmall ⊢
  push_cast at hSmall
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
