/- Reading edition
Combines bounded specialisation lifting, generic frames, local height estimates and a
uniform coset or height bound to obtain a height bound for polynomial families.
-/

module
public import P.Consequences.B.BoundedSpecialisationAndSizeTransfer
public import P.Consequences.B.BoundedChartHomogenisation
public import P.Consequences.G.GrowthIteratesForHeightAssembly
public import P.Consequences.H.HeightOfBoundedAlgebraicParameters
public import P.Consequences.C.ChartRatioAlgebraicSizeBounds
public import P.Consequences.C.CodimensionTwoHeightTransfer

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
open NumberField Height Module MvPolynomial GeneratedCotangent2 ArithmeticCore.V.Vojta

theorem height_bound_of_split_estimates {g r e n g₂ Gg stepCoeff A B d : ℕ} (hr : r + 1 ≤ g) (h1 : (g + 1) * (g + 1) ≤ g₂ + 1)
    (h2 : (g + 2) * n ≤ A) (h3 : (g + 1) * (n * Gg * d + stepCoeff) ≤ B) {hz hs quarterMin L exceptionRateNNReal lowerMin3 hLogDiffLe totalSum : ℝ}
    (hZNonneg3 : 0 ≤ hz) (hbc : 0 ≤ quarterMin) (hL : 1 ≤ L) (hExceptionLe2 : exceptionRateNNReal ≤ d * Gg) (hRateNonneg3 : 0 ≤ exceptionRateNNReal) (hMinLe9 : lowerMin3 ≤ quarterMin)
    (hMainBound12 : hLogDiffLe ≤ n * lowerMin3 + (1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L))
    (hS : totalSum ≤ (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L))
    (hsplit : e * hz - hs ≤ hLogDiffLe + totalSum) :
    (e - 1 / (g + 1) : ℝ) * hz ≤ hs + A * quarterMin + B * L := by
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hg2 : (0 : ℝ) < g₂ + 1 := by positivity
  have hR : (r : ℝ) + 2 ≤ g + 1 := by exact_mod_cast (by omega : r + 2 ≤ g + 1)
  have hSqLe : ((g : ℝ) + 1) * (g + 1) ≤ g₂ + 1 := by exact_mod_cast h1
  have h2' : ((g : ℝ) + 2) * n ≤ A := by exact_mod_cast h2
  have hProdLeB : ((g : ℝ) + 1) * (n * Gg * d + stepCoeff) ≤ B := by exact_mod_cast h3
  have hLNonneg : (0 : ℝ) ≤ L := by linarith
  have hNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hHeightAux19 : 0 ≤ 1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) hZNonneg3) (mul_nonneg hNNonneg (add_nonneg hbc hRateNonneg3)))
      (mul_nonneg (Nat.cast_nonneg _) hLNonneg)
  have f2 : (n : ℝ) * lowerMin3 ≤ n * quarterMin := mul_le_mul_of_nonneg_left hMinLe9 hNNonneg
  have hBoundLe : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L) ≤
      (g + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L) := mul_le_mul_of_nonneg_right hR hHeightAux19
  have hRatioLe : ((g : ℝ) + 1) / (g₂ + 1) * hz ≤ 1 / (g + 1) * hz := by
    refine mul_le_mul_of_nonneg_right ?_ hZNonneg3
    rw [div_le_div_iff₀ hg2 hg1]
    linarith
  have hQuarterLe : ((g : ℝ) + 2) * n * quarterMin ≤ A * quarterMin := mul_le_mul_of_nonneg_right h2' hbc
  have hScaledBound17 : exceptionRateNNReal ≤ d * Gg * L := hExceptionLe2.trans (le_mul_of_one_le_right (by positivity) hL)
  have hRateLe2 : ((g : ℝ) + 1) * n * exceptionRateNNReal ≤ (g + 1) * n * (d * Gg * L) :=
    mul_le_mul_of_nonneg_left hScaledBound17 (mul_nonneg hg1.le hNNonneg)
  have hMulLLe2 : ((g : ℝ) + 1) * (n * Gg * d + stepCoeff) * L ≤ B * L := mul_le_mul_of_nonneg_right hProdLeB hLNonneg
  have e1 : (e - 1 / (g + 1) : ℝ) * hz = e * hz - 1 / (g + 1) * hz := by ring
  have e2 : (g + 1 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L) =
      (g + 1) / (g₂ + 1) * hz + (g + 1) * n * quarterMin + (g + 1) * n * exceptionRateNNReal + (g + 1) * stepCoeff * L := by ring
  have hBoundEq : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L) =
      (1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L) + (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (quarterMin + exceptionRateNNReal) + stepCoeff * L) := by
    ring
  have hRingEq5 : ((g : ℝ) + 2) * n * quarterMin = n * quarterMin + (g + 1) * n * quarterMin := by ring
  have hIterEq2 : ((g : ℝ) + 1) * n * (d * Gg * L) + (g + 1) * stepCoeff * L = (g + 1) * (n * Gg * d + stepCoeff) * L := by ring
  rw [e1]
  linarith

theorem polynomial_family_height_bound {G G' : ℕ → ℕ} (hIndexJ : IteratedLift 1 G G') (hT : QuantitativeInputs G) (hLifting2 : BoundedSpecialisationLifting G)
    (hFrame35 : BoundedFrameExistence G) (hMainEstimate4 : HomogeneousLocalHeightBound G) (hIntegrable7 : ChartLocalHeightBound G)
    (hCos : UniformCosetOrHeightBound G (growthValue G)) : PolynomialFamilyHeightBound G' (growthValue G') := by
  intro g k _ _ θ r ι _ ρ hρ ω hGround hHomogSpan hScheme hData K _ _ o ξ hg hExpandEq ι' _ σ e hσ hcard hSigmaAux hKey hno
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hGrowth : Good G := hIndexJ.1
  have hlt : ∀ b, b < G b := (growth_closure_properties_hold G hGrowth).1
  obtain ⟨hb1, hb2, hBBound, -, hSuccLeIter, hLeMul, hSeventh, hbEightVal, hScaleBound, hConstantCoeffZero, -, -⟩ := bounds2 hIndexJ g 0
  have hRLe : r + 1 ≤ g := hData.2.2.2.1
  have hCardLe : Fintype.card ι ≤ g := hData.2.2.1
  have hXiBase : ξ o = 1 := hg.1.2.1
  have hRingEq5 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  have hIterEq2 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have hIterSeven : G (G^[6] g) = G^[7] g := (Function.iterate_succ_apply' G 6 g).symm
  have hSuccLeIterFour : g + 1 ≤ G^[4] g := hSuccLeIter
  have hLeIterThree : g ≤ G^[3] g := hb1.trans hb2
  have hIterSixLe : G^[6] g ≤ G' g := by
    have := hlt (G^[6] g)
    rw [hIterSeven] at this
    exact this.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hConstantCoeffZero)
  obtain ⟨Φ, T, hΦ₁⟩ := hFrame35 g k θ r ι ρ hρ ω hGround hHomogSpan hScheme hData K o ξ hg
  have hΦ : Φ.DataAndLawsOfSize (G^[3] g) (fun _ : Unit => θ) ∅ T := data_and_laws_of_size_mono3 hΦ₁ hb2
  set y := combinedParameters (fun _ : Unit => θ) ∅ ξ T with hy
  choose σ' hSigmaPrime3 hσ' using hSigmaAux
  have hSigmaGood : ∀ i, PolynomialOfSize (G^[3] g) (fun _ : Unit => θ) (σ i) := fun i => by
    obtain ⟨p, hp, he⟩ := polynomial_of_size_of_sized ⟨σ' i, hSigmaPrime3 i, hσ' i⟩
    exact ⟨p, bounded_mono24 hLeIterThree hp, he⟩
  obtain ⟨i₀, hi₀⟩ := CodimensionTwoHeightTransfer.exists_aeval_ne_zero_of_witness ω hno hXiBase
  have he : e ≤ g := by
    have hSigmaNe : σ i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, map_zero])
    rw [← (hσ i₀).totalDegree hSigmaNe, ← hσ' i₀]
    exact (total_degree_specialise_le2 θ _).trans (hSigmaPrime3 i₀).1
  have hCardLeT : Fintype.card (↥(∅ : Finset Unit) ⊕ ↥T) ≤ G^[4] g := by
    have : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
    simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Finset.card_empty, zero_add]
    omega
  obtain ⟨h, hh, hBound, hEigenPreimage⟩ := exists_point_of_bounded hLifting2 hData.1 hg.2.1 y hΦ.2.2.2.2.1 (G^[4] g) hCardLeT (by omega)
    (alg_of_size_mono2 (by omega) (alg_of_size_of_bounded_relation hData.2.1 y))
    (fun l => alg_of_size_mono2 hBBound (hΦ.2.2.2.2.2.2 l).1)
  obtain ⟨H, m, hErrorBound, hmBound, hSpec⟩ := exists_bounded_homogenization o h hh
  rw [hIterEq2] at hErrorBound
  set q' : MvPolynomial (Option (Fin (r + 1))) ℤ := X (some o) * H with hq'
  have hQGood : Bounded2 (G^[6] g) q' :=
    bounded_mono24 hSeventh (bounded_mul11 (bounded_X (some o)) hErrorBound)
  set q : MvPolynomial (Fin (r + 1)) k := specialise2 θ q' with hqDef2
  have hQEq : q = X o * specialise2 θ H := by
    simp only [hqDef2, hq', specialise2, map_mul, aeval_X, Option.elim]
  have hqhom : q.IsHomogeneous (1 + m) := by
    rw [hQEq]
    exact (isHomogeneous_X k o).mul (hmBound k θ)
  have hEvalNe : aeval ξ q ≠ 0 := by
    rw [hQEq, map_mul, aeval_X, hXiBase, one_mul, aeval_specialise6, hSpec K _ ξ hXiBase]
    exact hBound
  have hcos := hCos (G^[6] g) k θ r ι Unit ρ hρ ω hGround hHomogSpan hScheme (data_of_size_mono hData (by omega)) (fun _ => q)
    (fun _ => ⟨_, hqhom⟩) (by simp only [Fintype.card_unit]; omega) (fun _ => ⟨q', hQGood, rfl⟩)
  refine ⟨q, 1 + m, ⟨q', bounded_mono24 hIterSixLe hQGood, rfl⟩, hqhom, hEvalNe, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hBoundsPenult, hBoundsLast⟩ := bounds2 hIndexJ g (finrank ℚ F)
  have hbc := ω.boundaryCount_nonneg z
  have hL := importedLogForms.one_le_one_add_log_abs_discr2 F
  have hHeightZNonneg := logHeight_nonneg z
  have hHeightSigmaNonneg := logHeight_nonneg fun i => aeval z (σ i)
  by_cases hqz : aeval z q = 0
  · have hon : P.On2 fun _ : Unit => q := (importedLogForms.RationalPoint2.Has2.isOn_iff_of_chart_coordinates (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hcos F E z P hP hon with h' | h'
    · exact Or.inl h'
    · right
      unfold growthValue at h' ⊢
      rw [hIterSeven] at h'
      have hEHeightLe : (e : ℝ) * logHeight z ≤ (g : ℝ) * (G^[7] g * ω.boundaryCount2 z +
          G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul (by exact_mod_cast he) h' hHeightZNonneg (Nat.cast_nonneg _)
      have c1 : ((g * G^[7] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hConstantCoeffZero
      have c2 : ((g * G (G^[6] g + finrank ℚ F) : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast hBoundsLast
      push_cast at c1 c2
      have hGBoundLe : (g : ℝ) * (G^[7] g * ω.boundaryCount2 z + G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
          ≤ G' g * ω.boundaryCount2 z + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right c1 hbc) (mul_le_mul_of_nonneg_right c2 (by linarith))
      have hScaledBound17 : 0 ≤ 1 / (g + 1 : ℝ) * logHeight z := mul_nonneg (by positivity) hHeightZNonneg
      nlinarith
  · right
    have hZoNe : z o ≠ 0 := fun h0 => hqz (by rw [hQEq]; simp only [map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (importedLogForms.RationalPoint2.Has2.satisfies_equations hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self hZoNe
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact CodimensionTwoHeightTransfer.aeval_normalized_eq_zero_of_generic ω hρ hg z hzρ hZoNe
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, CodimensionTwoHeightTransfer.aeval_smul_of_isHomogeneous7 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hZoNe)) hqz
    have hxh : aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 := by
      rw [← hSpec F _ x hxo, ← aeval_specialise6]
      intro h0
      exact hxq (by rw [hQEq, map_mul, h0, mul_zero])
    obtain ⟨valuationData, hD, hValEmbed, hValSpec⟩ := hEigenPreimage F x hspec hxh
    have hD' : HasFiniteFieldModel (G (G^[3] g)) y valuationData := by rw [hRingEq5]; exact hD
    have hmem : ∀ a, AlgOfSize2 (G^[4] g) y a → a ∈ valuationData.A := fun a ha => (hD a ha).1
    have hThetaMem : algebraMap k K θ ∈ valuationData.A := hmem _ (alg_of_size_mono2 (by omega) (alg_of_size_of_bounded_relation hData.2.1 y))
    have hXiMem : ∀ l, ξ l ∈ valuationData.A := fun l => hmem _ (alg_of_size_mono2 hBBound (hΦ.2.2.2.2.2.2 l).1)
    have hValSigma : ∀ i, valuationData.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => by
      rw [← hσ' i, (mem_and_val_aeval_specialise valuationData hThetaMem hValEmbed ξ hXiMem (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise2 θ (σ' i))) (funext hValSpec)
    have hsize : ∀ b, ξ b ≠ 0 → ∀ p, PolynomialOfSize g (fun _ : Unit => θ) p →
        AlgOfSize2 (G^[3] g) y (aeval (fun l => ξ l / ξ b) p) := fun b hb p hp =>
      orthogonalCore.alg_of_size_aeval_coord_ratios hT hGrowth hΦ₁ hb (polynomial_of_size_mono hb1 hp)
    have hEvalXNe : aeval x (σ i₀) ≠ 0 := by
      have hs := hsize o (by rw [hXiBase]; exact one_ne_zero) _ (polynomial_of_size_of_sized ⟨σ' i₀, hSigmaPrime3 i₀, hσ' i₀⟩)
      have hNormXi : (fun l => ξ l / ξ o) = ξ := funext fun l => by rw [hXiBase, div_one]
      rw [hNormXi] at hs
      rw [← hValSigma]
      exact (hD _ (alg_of_size_mono2 hBBound hs)).2 hi₀
    have hDivMem : ∀ b, x b ≠ 0 → ξ b ≠ 0 ∧ ∀ l, ξ l / ξ b ∈ valuationData.A ∧ valuationData.val (ξ l / ξ b) = x l / x b := by
      intro b hxb
      have hXiNe5 : ξ b ≠ 0 := fun h0 => hxb (by simpa using hspec (X b) (by simpa using h0))
      refine ⟨hXiNe5, fun l => ?_⟩
      have hA : ξ l / ξ b ∈ valuationData.A := hmem _ (by rw [← hRingEq5]; exact orthogonalCore.alg_of_size_coord_ratio2 hT hΦ hXiNe5 l)
      refine ⟨hA, ?_⟩
      have hm := CodimensionTwoHeightTransfer.mem_and_val_mul valuationData hA (hXiMem b)
      rw [div_mul_cancel₀ _ hXiNe5, hValSpec, hValSpec] at hm
      rw [eq_div_iff hxb]
      exact hm.symm
    have hValDivSigma : ∀ b, x b ≠ 0 → ∀ i, valuationData.val (aeval (fun l => ξ l / ξ b) (σ i)) =
        aeval (fun l => x l / x b) (σ i) := fun b hxb i => by
      obtain ⟨-, hc⟩ := hDivMem b hxb
      rw [← hσ' i, (mem_and_val_aeval_specialise valuationData hThetaMem hValEmbed _ (fun l => (hc l).1) (σ' i)).2]
      exact congrArg (fun f => aeval f (specialise2 θ (σ' i))) (funext fun l => (hc l).2)
    obtain ⟨T₀, S, hPartition, hT₀, hS, hsplit⟩ := CodimensionTwoHeightTransfer.logHeight_eq_sum_local_terms ω σ hσ x hxo i₀ hEvalXNe
    have hMainBound12 := hMainEstimate4 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ hExpandEq ι' σ e hσ (hcard.trans hLeIterThree) hSigmaGood
      hno F valuationData hD' T₀
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero hZoNe)
    have hLogHeightEq : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, CodimensionTwoHeightTransfer.aeval_smul_of_isHomogeneous7 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero hZoNe))
    have hCountEq : ω.boundaryCount2 x = ω.boundaryCount2 z := by
      rw [hxs]
      exact CodimensionTwoHeightTransfer.boundaryCount_smul ω z (inv_ne_zero hZoNe)
    have hT0LogLe : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.boundaryCount2 z := by
      have h := LocalHeightEstimates.sum_log_norm_le_boundary_count ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      rw [← hCountEq]
      exact e1.symm.le.trans (by convert h)
    simp only [placeLogHeightRatioSum, importedLogForms.localHeightAllowance, hValSpec, hValSigma, hValEmbed, hRingEq5, Fintype.sum_unique] at hMainBound12
    rw [hhx, hCountEq] at hMainBound12
    rw [hhx, hLogHeightEq] at hsplit
    set freeIndices : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ x b ≠ 0 with hBs
    have hImageMem : ∀ w ∈ S, hPartition w ∈ freeIndices := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    set localBound : ℝ := ω.localHeightAllowance G (G^[3] g) (fun _ : Unit => valuationData.val (algebraMap k K θ)) fun l => valuationData.val (ξ l) with hMulTZeroEqHalf
    have hint : ∀ b ∈ freeIndices, ∑ w ∈ S.filter (fun w => hPartition w = b),
        -Real.log (⨆ i, w (aeval (fun l => x l / x (hPartition w)) (σ i))) ≤ localBound := by
      intro b hb
      obtain ⟨hΛ, hxb⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨hXiNe5, hc⟩ := hDivMem b hxb
      have hI := hIntegrable7 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ b hΛ hXiNe5 ι' σ (hcard.trans hLeIterThree)
        (fun i => hsize b hXiNe5 _ (polynomial_of_size_of_sized ⟨σ' i, hSigmaPrime3 i, hσ' i⟩))
        (CodimensionTwoHeightTransfer.trdeg_add_two_le_frame_size ω hρ hg.1 Φ hKey hΛ hXiNe5) F valuationData hD' (S.filter fun w => hPartition w = b)
        (fun w hw l => by
          obtain ⟨hMemUniv, hFilterEq⟩ := Finset.mem_filter.1 hw
          rw [(hc l).2, ← hFilterEq]
          exact (hS w hMemUniv).2.2.1 l)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw => ?_) hI
      rw [(Finset.mem_filter.1 hw).2]
      simp only [hValDivSigma b hxb]
    have hSumLe : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (hPartition w)) (σ i))) ≤ (r + 1) * localBound := by
      rw [← Finset.sum_fiberwise_of_maps_to hImageMem]
      refine (Finset.sum_le_sum hint).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hHeightAux19 : 0 ≤ localBound := by
        have a1 := logHeight_nonneg (fun l => valuationData.val (ξ l))
        have a2 := ω.boundaryCount_nonneg (fun l => valuationData.val (ξ l))
        have a3 : 0 ≤ ∑ _j : Unit, logHeight₁ (valuationData.val (algebraMap k K θ)) :=
          Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
        have hL' := importedLogForms.one_le_one_add_log_abs_discr2 F
        simp only [hMulTZeroEqHalf, importedLogForms.localHeightAllowance]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a1) (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg a2 a3))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have hCardLe2 : (freeIndices.card : ℝ) ≤ r + 1 := by
        have : freeIndices.card ≤ r + 1 := (Finset.card_le_univ freeIndices).trans (by simp)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hCardLe2 hHeightAux19
    have hBoundDef : localBound = 1 / ((G^[3] g : ℕ) + 1 : ℝ) * logHeight z +
        (G^[4] g : ℕ) * (ω.boundaryCount2 z + logHeight₁ (algebraMap k F θ)) +
        (G (G^[3] g + finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
      simp only [hMulTZeroEqHalf, importedLogForms.localHeightAllowance, hValSpec, hValEmbed, hRingEq5, Fintype.sum_unique]
      rw [hhx, hCountEq]
    rw [hBoundDef] at hSumLe
    exact height_bound_of_split_estimates (n := G^[4] g) (g₂ := G^[3] g) (Gg := G g) (stepCoeff := G (G^[3] g + finrank ℚ F)) (A := G' g)
      (B := growthValue G' g (finrank ℚ F)) (d := finrank ℚ F) hRLe hLeMul hScaleBound (by unfold growthValue; exact hBoundsPenult) hHeightZNonneg hbc hL
      (log_height_algebra_map_le_of_bounded_root hT hData.2.1 F) (zero_le_logHeight₁ _) hT0LogLe hMainBound12 hSumLe hsplit

end ArithmeticResults.LogCotangent2.AssembleEffectiveHeightBounds
