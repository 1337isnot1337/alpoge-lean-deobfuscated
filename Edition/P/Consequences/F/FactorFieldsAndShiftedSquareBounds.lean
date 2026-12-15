/- Reading edition
Combines irreducible factor counts, generating roots, valuation estimates, and height and
discriminant bounds to obtain a parametric estimate for shifted polynomial values.
-/

module
public import P.Consequences.E.EffectivePolynomialSieveStatements

@[expose] public section

noncomputable section

namespace ArithmeticResults.PolynomialSieveBounds

open Polynomial Finset Real NumberField IsDedekindDomain Module StatementData UniqueFactorizationMonoid

private lemma card_irreducibles_le_prod_natDegree (s : Multiset ℚ[X]) (h : ∀ q ∈ s, Irreducible q) :
    Multiset.card s ≤ s.prod.natDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self a s)
    have hs : ∀ q ∈ s, Irreducible q := fun q hq => h q (Multiset.mem_cons_of_mem hq)
    have hProdNe : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 => (hs 0 h0).ne_zero rfl)
    rw [Multiset.card_cons, Multiset.prod_cons, natDegree_mul ha.ne_zero hProdNe]
    have h1 := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible ha)
    have h2 := ih hs
    omega

private lemma card_normalizedFactors_le_natDegree (f : ℚ[X]) (hf : f ≠ 0) :
    #(normalizedFactors f).toFinset ≤ f.natDegree := by
  have h1 := Multiset.toFinset_card_le (normalizedFactors f)
  have h2 := card_irreducibles_le_prod_natDegree (normalizedFactors f)
    (fun q hq => irreducible_of_normalized_factor q hq)
  have h3 : (normalizedFactors f).prod.natDegree = f.natDegree :=
    natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hf))
  omega

private lemma monic_irreducible_mem_factors {f g : ℚ[X]} (hf : f ≠ 0) (hg : g.Monic)
    (hirr : Irreducible g) (hdvd : g ∣ f) : g ∈ (normalizedFactors f).toFinset := by
  classical
  obtain ⟨q, hq, hqDvd⟩ := exists_mem_normalizedFactors_of_dvd hf hirr hdvd
  have hqm : q.Monic := by
    rw [← normalize_normalized_factor q hq]
    exact monic_normalize (irreducible_of_normalized_factor q hq).ne_zero
  rw [eq_of_monic_of_associated hg hqm hqDvd]
  exact Multiset.mem_toFinset.mpr hq

private lemma ht_sub_le5 {K : Type} [Field K] [NumberField K] (x y : K) :
    ht (x - y) ≤ log 2 + ht x + ht y := by
  unfold ht
  have h := Height.logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank K] at h
  have hs : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne']
  linarith


private lemma ht_int_cast_le_mul_log (hR : EffectiveRootHeightBound2) (K : Type) [Field K] [NumberField K]
    (m : ℤ) (Y : ℝ) (hY : 2 ≤ Y) (hm : |(m : ℝ)| ≤ 2 * Y) :
    ht (m : K) ≤ (rootHeightConstant 1 2 : ℝ) * log Y := by
  refine hR 1 2 K (m : K) (X - C m) Y hY (X_sub_C_ne_zero m) (natDegree_X_sub_C m).le
    (fun i => ?_) (by simp)
  have hTwoMulYLeSq : 2 * Y ≤ Y ^ 2 := by nlinarith
  rcases Nat.lt_trichotomy i 1 with hi | rfl | hi
  · obtain rfl : i = 0 := by omega
    simpa using hm.trans hTwoMulYLeSq
  · rw [coeff_sub, coeff_X_one, coeff_C_of_ne_zero one_ne_zero]
    simp only [sub_zero, Int.cast_one, abs_one]
    nlinarith
  · rw [coeff_sub, coeff_C_of_ne_zero (by omega), coeff_X_of_ne_one (by omega)]
    simp only [sub_zero, Int.cast_zero, abs_zero]
    positivity

private lemma exists_generating_root_numberField (g : ℚ[X]) (hg : Irreducible g) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (α : K),
      aeval α g = 0 ∧ IntermediateField.adjoin ℚ {α} = ⊤ := by
  have : Fact (Irreducible g) := ⟨hg⟩
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, AdjoinRoot.root g, ?_,
    IntermediateField.adjoin_root_eq_top g⟩
  exact (AdjoinRoot.aeval_eq (f := g) g).trans AdjoinRoot.mk_self


private lemma shift_threshold_bounds (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) (Y : ℝ)
    (hY : (largeSquareShiftThreshold C r a J : ℝ) ≤ Y) :
    2 ≤ Y ∧
      3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (shiftIndexConstant C s J : ℝ) + 1 ≤ log Y ∧
      (J : ℝ) < Y ^ (1 / ((a : ℝ) + 1) / 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 + 2 * J * J + ∑ s ∈ range (r + 1), shiftIndexConstant C s J :=
    ⟨_, rfl⟩
  have hT : (largeSquareShiftThreshold C r a J : ℝ) = (3 : ℝ) ^ N + ((J : ℝ) + 1) ^ (2 * (a + 1)) := by
    rw [hN, largeSquareShiftThreshold]; push_cast; ring
  rw [hT] at hY
  have hThreeLe : (3 : ℝ) ≤ 3 ^ N := le_self_pow₀ (by norm_num) (by omega)
  have hPowNonneg : 0 ≤ ((J : ℝ) + 1) ^ (2 * (a + 1)) := by positivity
  have hPowLeY : (3 : ℝ) ^ N ≤ Y := by linarith
  refine ⟨by linarith, ?_, ?_⟩
  · have hYPos2 : 0 < Y := by linarith
    rw [Real.le_log_iff_exp_le  hYPos2]
    have hy : 3 * log 2 + J *   log (2 * J) + ∑ s ∈ range (r + 1), (shiftIndexConstant C s J : ℝ) + 1 ≤
        (N : ℝ) := by
      have hLogTwoLt : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hJLogLe : (J : ℝ) * log (2 * J) ≤ 2 * J * J := by
        rcases Nat.eq_zero_or_pos J with h | h
        · simp [h]
        · have hJ1 : (1 : ℝ) ≤ J := by exact_mod_cast h
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * J)
          nlinarith
      rw [hN]; push_cast; linarith
    calc exp (3 * log 2 + J * log (2 * J) + ∑ s ∈ range (r + 1), (shiftIndexConstant C s J : ℝ) + 1)
        ≤ exp N := exp_le_exp.mpr hy
      _ = exp 1 ^ N := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ N := pow_le_pow_left₀ (exp_pos 1).le (by have := Real.exp_one_lt_d9; linarith) N
      _ ≤ Y := hPowLeY
  · have hJY : ((J : ℝ) + 1) ^ (2 * (a + 1)) ≤ Y := by
      have : (0 : ℝ) ≤ 3 ^ N := by positivity
      linarith
    have h1 : (((J : ℝ) + 1) ^ (2 * (a + 1))) ^ (1 / ((a : ℝ) + 1) / 2) ≤
        Y ^ (1 / ((a : ℝ) + 1) / 2) :=
      Real.rpow_le_rpow (by positivity) hJY (by positivity)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
    have he : ((2 * (a + 1) : ℕ) : ℝ) * (1 / ((a : ℝ) + 1) / 2) = 1 := by
      push_cast; field_simp
    rw [he, Real.rpow_one] at h1
    linarith

theorem shift_bound_of_root_field_estimates : ShiftBoundFromValuationsAndHeights := by
  intro C hFieldBound hAuxBound2 hUniformBound hRoot hDiscr r A a J Y hY f u v D m hfNe hfr hCoeffBound hBezout hm hSign
  obtain ⟨hTwoMulYLeSq, hL, hPJ⟩ := shift_threshold_bounds C r a J Y hY
  obtain ⟨η, hEtaDef⟩ : ∃ η : ℝ, η = 1 / ((a : ℝ) + 1) := ⟨_, rfl⟩
  rw [← hEtaDef] at hPJ ⊢
  have hη : 0 < η := by rw [hEtaDef]; positivity
  obtain ⟨c, hcDef⟩ : ∃ c : ℝ, c = rootHeightConstant r A := ⟨_, rfl⟩
  obtain ⟨c₁, hCOneDef2⟩ : ∃ c : ℝ, c = rootHeightConstant 1 2 := ⟨_, rfl⟩
  obtain ⟨c', hcPrimeEq⟩ : ∃ c : ℝ, c = fieldDiscriminantConstant r A := ⟨_, rfl⟩
  have hc := hRoot r A
  have hc₁ := ht_int_cast_le_mul_log hRoot
  have hc' := hDiscr r A
  rw [← hcDef] at hc
  rw [← hCOneDef2] at hc₁
  rw [← hcPrimeEq] at hc'
  have hc0 : 0 ≤ c := by rw [hcDef]; positivity
  have hcOneNonneg : 0 ≤ c₁ := by rw [hCOneDef2]; positivity
  have hcPrimeNonneg : 0 ≤ c' := by rw [hcPrimeEq]; positivity
  obtain ⟨j₁, hJOneDef⟩ : ∃ j : ℕ, j = 2 * r * (a + 1) *
      (3 * (rootHeightConstant r A + rootHeightConstant 1 2) + fieldDiscriminantConstant r A + 1) := ⟨_, rfl⟩
  have hConstEq : largeSquareShiftCountBound r A a = r * j₁ := by rw [hJOneDef]; rfl
  have hj : (r : ℝ) * (3 * (c + c₁) + c' + 1) ≤ j₁ * (η / 2) := by
    apply le_of_eq
    rw [hJOneDef, hEtaDef, hcDef, hCOneDef2, hcPrimeEq]
    push_cast
    field_simp
  rw [hConstEq]
  suffices key : ∀ S : Finset ℕ, (∀ i ∈ S, i ∈ range J ∧ ∃ p : ℕ, p.Prime ∧ Y ^ (η / 2) < p ∧
      ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ))) → #S ≤ r * j₁ by
    have aux : ∀ S : Finset ℤ, (∀ i ∈ S, (∃ n < J, (n : ℤ) = i) ∧ ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + i)) →
        #S ≤ r * j₁ := by
      intro S hS
      classical
      have hinj : Set.InjOn Int.toNat S := by
        intro a ha b hb hab
        obtain ⟨⟨k, -, rfl⟩, -⟩ := hS a ha
        obtain ⟨⟨l, -, rfl⟩, -⟩ := hS b hb
        simp only [Int.toNat_natCast] at hab
        rw [hab]
      rw [← card_image_of_injOn hinj]
      apply key
      intro n hn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
      obtain ⟨⟨k, hk, rfl⟩, hq⟩ := hS i hi
      simp only [Int.toNat_natCast]
      exact ⟨mem_range.mpr hk, hq⟩
    exact aux _ (fun i hi => by
      simp only [Finset.mem_filter] at hi
      obtain ⟨h1, h2⟩ := hi
      exact ⟨by simpa using h1, h2⟩)
  intro S hS
  by_contra! hlt
  have hYPos2 : 0 < Y := by linarith
  have hLogYPos : 0 < log Y := log_pos (by linarith)
  have hLogPowY : log (Y ^ (η / 2)) = η / 2 * log Y := Real.log_rpow hYPos2 _
  have hfMapNe : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Int.castRingHom ℚ).injective_int).mpr hfNe
  have hfMapDegLe : (f.map (Int.castRingHom ℚ)).natDegree ≤ r := by
    rw [natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int]; exact hfr
  have hG := (card_normalizedFactors_le_natDegree _ hfMapNe).trans hfMapDegLe
  have hFactorPrimeExists : ∀ i ∈ S,
      ∃ g ∈ (normalizedFactors (f.map (Int.castRingHom ℚ))).toFinset, ∃ p : ℕ, p.Prime ∧
        Y ^ (η / 2) < p ∧ ¬ (p : ℤ) ∣ D * f.leadingCoeff ∧ (p : ℤ) ^ 2 ∣ f.eval (m + (i : ℤ)) ∧
        g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
        ∀ (K : Type) [Field K] [NumberField K] (α : K), aeval α g = 0 →
          ∃ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal ∧
            w.valuation K (α - ((m + (i : ℤ) : ℤ) : K)) < 1 := by
    intro i hi
    obtain ⟨factor, p, hp, hpP, hpNotDvdProduct, hp2⟩ := hS i hi
    have hpNotDvdLead : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => hpNotDvdProduct (dvd_mul_of_dvd_right h D)
    have hp1 : (p : ℤ) ∣ f.eval (m + i) := dvd_trans (dvd_pow_self _ two_ne_zero) hp2
    obtain ⟨g, hgm, hgi, hgd, hgSpec⟩ :=
      hAuxBound2 f (m + i) p hp hpNotDvdLead hp1 (hSign i (mem_range.mp factor))
    exact ⟨g, monic_irreducible_mem_factors hfMapNe hgm hgi hgd, p, hp, hpP, hpNotDvdProduct, hp2, hgm,
      hgi, hgd, hgSpec⟩
  choose! polyOfIndex hgLe hIndexSpec9 using hFactorPrimeExists
  obtain ⟨g, I, hIS, hRestrictEq, hCardGt⟩ : ∃ g : ℚ[X], ∃ I ⊆ S, (∀ i ∈ I, polyOfIndex i = g) ∧ j₁ < #I := by
    classical
    obtain ⟨g, -, h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hgLe
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hG) hlt)
    exact ⟨g, _, filter_subset _ _, fun i hi => (mem_filter.mp hi).2, h⟩
  obtain ⟨i₀, hi₀⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hCardGt)
  obtain ⟨-, -, -, -, -, -, hgIrred, hFactorDvd, -⟩ := hIndexSpec9 i₀ (hIS hi₀)
  rw [hRestrictEq i₀ hi₀] at hgIrred hFactorDvd
  obtain ⟨K, _, _, α, hAlphaRoot, htop⟩ := exists_generating_root_numberField g hgIrred
  have hfRoot : aeval α f = 0 := by
    obtain ⟨q, hq⟩ := hFactorDvd
    have h : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hq, map_mul, hAlphaRoot, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h
  have hsr : finrank ℚ K ≤ r := by
    have hint : IsIntegral ℚ α := Algebra.IsIntegral.isIntegral α
    have h1 : finrank ℚ K = (minpoly ℚ α).natDegree := by
      rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
    rw [h1]
    exact (natDegree_le_of_dvd (minpoly.dvd ℚ α hAlphaRoot) hgIrred.ne_zero).trans
      ((natDegree_le_of_dvd hFactorDvd hfMapNe).trans hfMapDegLe)
  have hs1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have hxi : ∀ i < J, α - (m : K) ≠ (i : K) := by
    intro i hi hx
    apply hSign i hi
    have hAlphaEq : α = ((m + i : ℤ) : K) := by push_cast; rw [← hx]; ring
    have h0 := hfRoot
    rw [hAlphaEq, aeval_def, eval₂_eq_eval_map, eval_intCast_map] at h0
    exact (algebraMap ℤ K).injective_int (h0.trans (map_zero _).symm)
  have hPlaceExists : ∀ i ∈ I,
      ∃ (p : ℕ) (w : HeightOneSpectrum (𝓞 K)), p.Prime ∧ Y ^ (η / 2) ≤ p ∧
        (p : 𝓞 K) ∈ w.asIdeal ∧
        w.valuation K (α - (m : K) - i) ≤ WithZero.exp (-2) := by
    intro i hi
    obtain ⟨p, hp, hpP, hpNotDvdProduct, hp2, -, -, -, hw⟩ := hIndexSpec9 i (hIS hi)
    rw [hRestrictEq i hi] at hw
    obtain ⟨w, hwLiesOver, hwv⟩ := hw K α hAlphaRoot
    refine ⟨p, w, hp, hpP.le, hwLiesOver, ?_⟩
    have hx : α - (m : K) - (i : K) = α - ((m + i : ℤ) : K) := by
      push_cast; ring
    rw [hx]
    exact hFieldBound K α f u v D (m + i) p hp hfRoot hBezout hpNotDvdProduct hp2 w hwLiesOver hwv
  have hShiftBound := hUniformBound (finrank ℚ K) J K rfl (α - (m : K)) I
    (Y ^ (η / 2)) hPJ (fun i hi => (hS i (hIS hi)).1) hxi hPlaceExists
  have hcBound := hc K α f Y hTwoMulYLeSq hfNe hfr hCoeffBound hfRoot
  have hmBound := hc₁ K m Y hTwoMulYLeSq hm
  have hdisc := hc' K α f Y hTwoMulYLeSq hfNe hfr hCoeffBound hfRoot htop
  have hSubBound := ht_sub_le5 α (m : K)
  have hCs : (shiftIndexConstant C (finrank ℚ K) J : ℝ) ≤
      ∑ s ∈ range (r + 1), (shiftIndexConstant C s J : ℝ) :=
    single_le_sum (f := fun s => (shiftIndexConstant C s J : ℝ)) (fun s _ => Nat.cast_nonneg _)
      (mem_range.mpr (by omega))
  rw [hLogPowY] at hShiftBound
  set N : ℝ := ((#I : ℕ) : ℝ) with hN
  have hNGe : (j₁ : ℝ) + 1 ≤ N := by rw [hN]; exact_mod_cast hCardGt
  set s : ℝ := ((finrank ℚ K : ℕ) : ℝ) with hsDef
  have hs0 : 1 ≤ s := by rw [hsDef]; exact_mod_cast hs1
  have hsLeR : s ≤ r := by rw [hsDef]; exact_mod_cast hsr
  have hR1 : (1 : ℝ) ≤ r := hs0.trans hsLeR
  set L := log Y with hLDef
  have hJLogNonneg : 0 ≤ (J : ℝ) * log (2 * J) := by
    rcases Nat.eq_zero_or_pos J with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ J := by exact_mod_cast h
      exact mul_nonneg (by positivity) (log_nonneg (by linarith))
  have hSumNonneg : 0 ≤ ∑ s ∈ range (r + 1), (shiftIndexConstant C s J : ℝ) :=
    sum_nonneg (fun s _ => Nat.cast_nonneg _)
  have hLogTwoPos : 0 < log 2 := log_pos (by norm_num)
  set ht' := ht (α - (m : K))
  set D' := log |(discr K : ℝ)|
  set CK : ℝ := (shiftIndexConstant C (finrank ℚ K) J : ℝ) with hCK
  set M : ℝ := 3 * log 2 + 3 * (c + c₁) * L + J * log (2 * J) +
    ∑ s ∈ range (r + 1), (shiftIndexConstant C s J : ℝ) with hM
  have h1 : N * (η / 2 * L) ≤ s * (3 * ht' + J * log (2 * J) + CK) + D' := by
    have h := hShiftBound
    rw [div_le_iff₀ (by linarith)] at h
    have e : (3 * ht' + J * log (2 * J) + D' / s + CK) * s =
        s * (3 * ht' + J * log (2 * J) + CK) + D' := by
      field_simp
      ring
    linarith
  have h2 : 3 * ht' + J * log (2 * J) + CK ≤ M := by
    rw [hM]; nlinarith
  have hMNonneg : 0 ≤ M := by
    rw [hM]
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ 3 * (c + c₁)) hLogYPos.le
    linarith
  have h3 : s * (3 * ht' + J * log (2 * J) + CK) ≤ r * M :=
    (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (mul_le_mul_of_nonneg_right hsLeR hMNonneg)
  have h4 : D' ≤ r * (c' * L) := by
    have : c' * L ≤ r * (c' * L) :=
      le_mul_of_one_le_left (mul_nonneg hcPrimeNonneg hLogYPos.le) hR1
    linarith
  have h5 : (j₁ + 1) * (η / 2 * L) ≤ N * (η / 2 * L) :=
    mul_le_mul_of_nonneg_right hNGe (by positivity)
  have hrLeJ : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L ≤ j₁ * (η / 2) * L :=
    mul_le_mul_of_nonneg_right hj hLogYPos.le
  have h7 : (r : ℝ) * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (shiftIndexConstant C s J : ℝ) + 1) ≤ r * L :=
    mul_le_mul_of_nonneg_left hL (by linarith)
  have hHalfEtaLNonneg : 0 ≤ η / 2 * L := by positivity
  have hrM : (r : ℝ) * M = r * (3 * log 2 + J * log (2 * J) +
      ∑ s ∈ range (r + 1), (shiftIndexConstant C s J : ℝ)) + r * (3 * (c + c₁)) * L := by
    rw [hM]; ring
  have hNLe : N * (η / 2 * L) ≤ r * (3 * (c + c₁) + c' + 1) * L - r := by
    have hExpand : (r : ℝ) * (3 * (c + c₁) + c' + 1) * L =
        r * (3 * (c + c₁)) * L + r * (c' * L) + r * L := by ring
    linarith
  have hSplit : (j₁ + 1) * (η / 2 * L) = j₁ * (η / 2) * L + η / 2 * L := by ring
  linarith

end ArithmeticResults.PolynomialSieveBounds
