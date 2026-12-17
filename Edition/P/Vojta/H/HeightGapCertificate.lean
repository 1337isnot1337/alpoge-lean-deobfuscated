/- Reading edition
Assumes function field inputs, norm mean degree axioms, and integrality bound axioms. When the mean
log supremum for even coordinates is below that for odd coordinates, the proof builds an odd
integrality certificate. It compares divisor weights from maximum pole orders and chooses a Riemann-
Roch section.
The name `logSupFirstMoment` is a mean of log suprema, not a first moment. The name `hOddNeZero`
also binds the opposite equality in case splits.
-/

import P.Vojta.H.HeightGapIntegralityCertificates
import P.Vojta.F.FiniteScalarWitnessesForIntegrality
import P.Vojta.M.MaximumPoleOrdersAndValuationSuprema

noncomputable section
namespace ArithmeticCore.Vojta
open ValuedFunctionFields ValuationHeights2
open scoped NNReal Classical IntermediateField

theorem height_gap_certificate_holds : heightGapCertificateStatement := by
  intro hFunctionFieldInputs hMeanInput hIntegralityAxioms L Ω _ _ _ τ hB r x hNonzeroCoords hlt
  have hMean := hMeanInput.mean L Ω τ hB
  haveI := hB.char
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap L Ω).injective).1 hB.char
  obtain ⟨N, -, hImageSubset, -⟩ := hMean.level bottomStage ((Finset.range (2 * r)).image x)
  have hmem : ∀ i, i < 2 * r → x i ∈ N.1 := fun i hi =>
    hImageSubset _ (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
  have hTauMem : τ ∈ N.1 := N.1.algebraMap_mem ⟨τ, IntermediateField.mem_adjoin_simple_self L τ⟩
  obtain ⟨reduction, π, -, -, hValEq, hIntegralZero, -⟩ := hMean.slot_optional_label_card_le N
  haveI := reduction
  obtain ⟨evenCoords, hsN⟩ : ∃ evenCoords : Fin r → N.1, ∀ i, (evenCoords i : Ω) = x (2 * (i : ℕ)) :=
    ⟨fun i => ⟨x (2 * (i : ℕ)), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨oddCoords, hOddCoords⟩ : ∃ oddCoords : Fin r → N.1, ∀ i, (oddCoords i : Ω) = x (2 * (i : ℕ) + 1) :=
    ⟨fun i => ⟨x (2 * (i : ℕ) + 1), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨tauN, hTauCoe⟩ : ∃ tauN : N.1, (tauN : Ω) = τ := ⟨⟨τ, hTauMem⟩, rfl⟩
  have hTauNeZero : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have hTauNNe : tauN ≠ 0 := fun h => hTauNeZero (by rw [← hTauCoe, h]; rfl)
  have hs : ∃ i, evenCoords i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := hNonzeroCoords.1
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hsN ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  have ht : ∃ i, oddCoords i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := hNonzeroCoords.2
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hOddCoords ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  obtain ⟨evenDivisor, hDs⟩ : ∃ D : Divisor2 L N.1, ∀ P, D P = maxPoleOrder evenCoords hs P :=
    ⟨Finsupp.ofSupportFinite _ (finite_support_max_pole_order (k := L) hFunctionFieldInputs evenCoords hs), fun P => rfl⟩
  obtain ⟨oddDivisor, hOddDivisor⟩ : ∃ D : Divisor2 L N.1, ∀ P, D P = maxPoleOrder oddCoords ht P :=
    ⟨Finsupp.ofSupportFinite _ (finite_support_max_pole_order (k := L) hFunctionFieldInputs oddCoords ht), fun P => rfl⟩
  have hpτ : (Function.support fun P : Place5 L N.1 => max 0 (-P.order3 tauN)).Finite :=
    (hFunctionFieldInputs.finiteSupport2 L N.1 tauN hTauNNe).subset fun P hP h0 => hP (by simp [h0])
  obtain ⟨auxDivisor, hTauDivisor⟩ : ∃ D : Divisor2 L N.1, ∀ P, D P = max 0 (-P.order3 tauN) :=
    ⟨Finsupp.ofSupportFinite _ hpτ, fun P => rfl⟩
  have hfr : (0 : ℝ) < Module.finrank L⟮τ⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hlm : ∀ (a : Fin r → N.1) (h : ∃ i, a i ≠ 0) (D : Divisor2 L N.1), (∀ P, D P = maxPoleOrder a h P) →
      logSupFirstMoment L τ (fun i => (a i : Ω)) = (D.indexWeight : ℝ) / Module.finrank L⟮τ⟯ N.1 := by
    intro a h D hD
    obtain ⟨ψ, hψ, hψs⟩ := exists_real_finsupp_preserving_sum D
    have e : (fun b : NormalizedPlace L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = fun b => ψ (π b) * b.positiveOrderInf N :=
      funext fun b => by rw [hψ, hD]; exact log_sup_eq_max_pole_order_mul hMean N π hValEq a h b
    show mean2 (fun b : NormalizedPlace L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = _
    rw [e, (hIntegralZero ψ).2, hψs]
    rfl
  have hEvenCoordsEq : (fun i : Fin r => x (2 * (i : ℕ))) = fun i => (evenCoords i : Ω) := funext fun i => (hsN i).symm
  have hOddCoordsEq : (fun i : Fin r => x (2 * (i : ℕ) + 1)) = fun i => (oddCoords i : Ω) := funext fun i => (hOddCoords i).symm
  rw [hEvenCoordsEq, hOddCoordsEq, hlm evenCoords hs evenDivisor hDs, hlm oddCoords ht oddDivisor hOddDivisor] at hlt
  have hEvenWeightLtOdd : evenDivisor.indexWeight < oddDivisor.indexWeight := by
    have := (div_lt_div_iff_of_pos_right hfr).1 hlt
    exact_mod_cast this
  obtain ⟨n, hn1, hn'⟩ : ∃ n : ℕ, 1 ≤ n ∧ auxDivisor.indexWeight + 2 * (genus2 L N.1 : ℤ) + 3 ≤ (n : ℤ) :=
    ⟨(auxDivisor.indexWeight + 2 * (genus2 L N.1 : ℤ) + 2).toNat + 1, by omega, by
      have := Int.self_le_toNat (auxDivisor.indexWeight + 2 * (genus2 L N.1 : ℤ) + 2); push_cast; linarith⟩
  obtain ⟨E, hE⟩ : ∃ E : Divisor2 L N.1, ∀ P, E P = n * oddDivisor P - n * evenDivisor P - auxDivisor P :=
    ⟨n • oddDivisor - n • evenDivisor - auxDivisor, fun P => by simp⟩
  have hWeightE : E.indexWeight = n * oddDivisor.indexWeight - n * evenDivisor.indexWeight - auxDivisor.indexWeight := by
    unfold Divisor2.indexWeight
    have hsub : ∀ D ∈ [E, oddDivisor, evenDivisor, auxDivisor], D.support ⊆ evenDivisor.support ∪ oddDivisor.support ∪ auxDivisor.support ∪ E.support := by
      intro D hD P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [hP]
    rw [finsupp_sum_eq_sum_of_support_subset E (hsub E (by simp)), finsupp_sum_eq_sum_of_support_subset oddDivisor (hsub oddDivisor (by simp)), finsupp_sum_eq_sum_of_support_subset evenDivisor (hsub evenDivisor (by simp)),
      finsupp_sum_eq_sum_of_support_subset auxDivisor (hsub auxDivisor (by simp))]
    simp only [hE, Finset.sum_sub_distrib, Finset.mul_sum]
  have hGenusBound : 2 * (genus2 L N.1 : ℤ) + 3 ≤ E.indexWeight := by
    rw [hWeightE]
    have h1 : evenDivisor.indexWeight + 1 ≤ oddDivisor.indexWeight := hEvenWeightLtOdd
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.2 h1)]
  have hSectionBound := hFunctionFieldInputs.weightData L N.1 E (by linarith)
  have hSectionNeBot : riemannRochSpace2 L E ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at hSectionBound
    push_cast at hSectionBound
    linarith
  obtain ⟨f, hFMem, hFNeZero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hSectionNeBot
  have hfo := (hFunctionFieldInputs.spaceMono L N.1 E f).1 hFMem
  have hint : ∀ (l i : Fin r) (e : ℕ), e ≤ 1 → x (2 * (l : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (l : ℕ) + 1)))
        ((f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n) := by
    intro l i e he hOddNeZero
    have htl' : oddCoords l ≠ 0 := fun h0 => hOddNeZero (by rw [← hOddCoords l, h0]; rfl)
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset,
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hy : algebraMap N.1 Ω (f * evenCoords i ^ n * tauN ^ e / oddCoords l ^ n) =
        (f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow]
      show (f : Ω) * (evenCoords i : Ω) ^ n * (tauN : Ω) ^ e / (oddCoords l : Ω) ^ n = _
      rw [hsN i, hOddCoords l, hTauCoe]
    rw [← hy]
    show algebraMap N.1 Ω (f * evenCoords i ^ n * tauN ^ e / oddCoords l ^ n) ∈ V
    rw [← ValuationSubring.mem_comap]
    by_cases hW : V.comap (algebraMap N.1 Ω) = ⊤
    · rw [hW]
      exact ValuationSubring.mem_top _
    have hk : ∀ c : L, algebraMap L N.1 c ∈ V.comap (algebraMap N.1 Ω) := fun c => by
      rw [ValuationSubring.mem_comap]
      have e : algebraMap N.1 Ω (algebraMap L N.1 c) = algebraMap L Ω c := rfl
      rw [e]
      exact hV (Or.inl ⟨c, rfl⟩)
    let P : Place5 L N.1 := ⟨V.comap (algebraMap N.1 Ω), hk, hW⟩
    show f * evenCoords i ^ n * tauN ^ e / oddCoords l ^ n ∈ P.R
    rw [hFunctionFieldInputs.hMemIff L N.1 P]
    unfold Place5.OrderAtLeast3
    by_cases hsi : evenCoords i = 0
    · left
      rw [hsi, zero_pow (by omega), mul_zero, zero_mul, zero_div]
    right
    have hValMin : ∀ j, oddCoords j ≠ 0 → P.order3 (oddCoords l) ≤ P.order3 (oddCoords j) := by
      intro j hj
      have hRatioMem : oddCoords j / oddCoords l ∈ P.R := by
        show oddCoords j / oddCoords l ∈ V.comap (algebraMap N.1 Ω)
        rw [ValuationSubring.mem_comap, map_div₀]
        have := hV (Or.inr ⟨j, rfl⟩)
        beta_reduce at this
        show (oddCoords j : Ω) / (oddCoords l : Ω) ∈ V
        rw [hOddCoords j, hOddCoords l]
        exact this
      have hValBound := (hFunctionFieldInputs.hMemIff L N.1 P _).1 hRatioMem
      unfold Place5.OrderAtLeast3 at hValBound
      rcases hValBound with h0 | h0
      · exact absurd h0 (div_ne_zero hj htl')
      · rw [ord_div3 hFunctionFieldInputs P hj htl'] at h0
        linarith
    have hMulPowNeZero : f * evenCoords i ^ n ≠ 0 := mul_ne_zero hFNeZero (pow_ne_zero _ hsi)
    have hnum : f * evenCoords i ^ n * tauN ^ e ≠ 0 := mul_ne_zero hMulPowNeZero (pow_ne_zero _ hTauNNe)
    rw [ord_div3 hFunctionFieldInputs P hnum (pow_ne_zero _ htl'), ord_mul6 hFunctionFieldInputs P hMulPowNeZero (pow_ne_zero _ hTauNNe),
      ord_mul6 hFunctionFieldInputs P hFNeZero (pow_ne_zero _ hsi), ord_pow4 hFunctionFieldInputs P hsi, ord_pow4 hFunctionFieldInputs P hTauNNe, ord_pow4 hFunctionFieldInputs P htl']
    have h1 := hfo P
    unfold Place5.OrderAtLeast3 at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hFNeZero
    rw [hE, hDs, hOddDivisor, hTauDivisor] at h1
    have h2 := neg_order_le_max_pole_order evenCoords hs P hsi
    have h3 : maxPoleOrder oddCoords ht P ≤ -P.order3 (oddCoords l) := max_pole_order_le oddCoords ht P fun j hj => by
      have := hValMin j hj
      linarith
    have h4 : 0 ≤ max 0 (-P.order3 tauN) + (e : ℤ) * P.order3 tauN := by
      have hm1 := le_max_left (0 : ℤ) (-P.order3 tauN)
      have hNegValLeMax := le_max_right (0 : ℤ) (-P.order3 tauN)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
    have h5 : (0 : ℤ) ≤ n * (maxPoleOrder evenCoords hs P + P.order3 (evenCoords i)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hScaledDiffNonneg : (0 : ℤ) ≤ n * (-P.order3 (oddCoords l) - maxPoleOrder oddCoords ht P) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hG : ∀ T : Fin r × Fin r × Fin 2, ∃ G : List L, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (T.1 : ℕ) + 1)))
        ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n) := by
    intro T
    by_cases hOddNeZero : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨[], fun h => absurd hOddNeZero h⟩
    · obtain ⟨G, hG⟩ := exists_scalar_list_of_integral _ (hint T.1 T.2.1 T.2.2 (by have := T.2.2.2; omega) hOddNeZero)
      exact ⟨G, fun _ => hG⟩
  choose G hGSpec using hG
  obtain ⟨generators, hGeneratorsContain⟩ : ∃ generators : List L, ∀ T, ∀ a ∈ G T, a ∈ generators :=
    ⟨(Finset.univ : Finset (Fin r × Fin r × Fin 2)).toList.flatMap G, fun T a ha =>
      List.mem_flatMap.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ _), ha⟩⟩
  have hClosure : ∀ l : ℕ, Subring.closure ((algebraMap L Ω) '' {a | a ∈ generators} ∪
      Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * l + 1)) ≤
      (Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (generators.getD i 0)) (u / 2)
        else truncateCoordinates r x u / x (2 * l + 1))).toSubring := by
    intro l
    rw [Subring.closure_le]
    rintro w (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      refine Algebra.subset_adjoin ⟨2 * k, ?_⟩
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp [h1, h2, List.getElem?_eq_getElem hk, hka]
    · refine Algebra.subset_adjoin ⟨2 * (j : ℕ) + 1, ?_⟩
      have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * r := by have := j.2; omega
      simp [h1, truncateCoordinates, h2]
  have hExistsBound : ∀ T : Fin r × Fin r × Fin 2, ∃ M : ℕ, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      ApproximationCondition M ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n)
        (fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (generators.getD i 0)) (u / 2)
          else truncateCoordinates r x u / x (2 * (T.1 : ℕ) + 1)) := by
    intro T
    by_cases hOddNeZero : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨0, fun h => absurd hOddNeZero h⟩
    have h2 := is_integral_of_base_image_inclusion (R₂ := Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then
        (fun i => algebraMap L Ω (generators.getD i 0)) (u / 2) else truncateCoordinates r x u / x (2 * (T.1 : ℕ) + 1)))
      Subtype.val_injective (fun a => ⟨⟨a.1, hClosure _ (closure_scalar_list_mono _ (hGeneratorsContain T) a.2)⟩, rfl⟩) (hGSpec T hOddNeZero)
    obtain ⟨M, hM⟩ := (hIntegralityAxioms.ex _ _).1 h2
    exact ⟨M, fun _ => hM⟩
  choose M hM using hExistsBound
  refine ⟨n, Finset.univ.sup M, fun i => generators.getD i 0, ?_⟩
  unfold oddIntegralityCertificate
  refine ⟨(f : Ω), fun h0 => hFNeZero (Subtype.ext h0), fun l hl i hi e he => ?_⟩
  by_cases hOddNeZero : x (2 * l + 1) = 0
  · exact Or.inl hOddNeZero
  · exact Or.inr (hIntegralityAxioms.mono (Finset.le_sup (Finset.mem_univ ((⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) :
      Fin r × Fin r × Fin 2))) (hM (⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) hOddNeZero))

end ArithmeticCore.Vojta
