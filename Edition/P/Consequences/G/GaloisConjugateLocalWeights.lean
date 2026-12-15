/- Reading edition
Rewrites finite sums over places as finite sums, relates pole and zero sums to
degree-normalized counts, defines a nonnegative local weight for a point and its Galois
conjugate, and bounds heights.
-/

module

public import P.Consequences.R.RationalDistanceHeightReductions
public import P.Consequences.L.LocalCountingForConjugateRelations
public import P.Consequences.P.PrimeLogBoundsByHeight
public import P.Consequences.N.NumeratorPrimeSupportHeightBound
public import P.Consequences.F.FinitePoleSupportHeightBound
public import P.Consequences.N.NumberFieldHeightAutomorphismInvariance

public section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Module Polynomial StatementData ArithmeticCore.V.Vojta AuxiliaryLemmas

variable {F : Type} [Field F] [NumberField F]

private theorem finite_one_lt_valuation2 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem finite_valuation_lt_one {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (finite_one_lt_valuation2 y⁻¹).subset fun v hWitness => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at hWitness ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 hWitness

private theorem finsum_eq_sum_ite_of_cover {α : Type*} {P : α → Prop}
    [DecidablePred P] {T : Finset α} (hT : ∀ v, P v → v ∈ T) (g : α → ℝ) :
    ∑ᶠ (v) (_ : P v), g v = ∑ v ∈ T, if P v then g v else 0 := by
  rw [← Finset.sum_filter]
  exact finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by simpa using hT v

private theorem pole_sum_eq_finrank_mul {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (if 1 < v.valuation F y then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * logDenominatorSupport y := by
  rw [logDenominatorSupport, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    finsum_eq_sum_ite_of_cover hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem zero_sum_eq_finrank_mul {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (if v.valuation F y < 1 then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * logNumeratorSupport y := by
  rw [logNumeratorSupport, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    finsum_eq_sum_ite_of_cover hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem valuation_lt_one_of_order_ne_zero {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : numeratorMultiplicity v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [numeratorMultiplicity, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold numeratorMultiplicity at h
  omega

private theorem order_weighted_sum_eq {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (numeratorMultiplicity v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * countingHeight y := by
  rw [countingHeight, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v hWitness => hT v ?_).symm
  exact valuation_lt_one_of_order_ne_zero (Nat.cast_ne_zero.1 (left_ne_zero_of_mul hWitness))

open scoped Classical in
private noncomputable def galoisLocalWeight (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F)
    (A B : F[X]) (v : HeightOneSpectrum (𝓞 F)) (z : F) : ℝ :=
  (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
    ((∑ i, (numeratorMultiplicity v (z - p i) : ℝ)) + numeratorMultiplicity v (linearFirstEval A B z (τ z))) / 2 +
      ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

private theorem galoisLocalWeight_nonneg (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F) (A B : F[X])
    (v : HeightOneSpectrum (𝓞 F)) (z : F) : 0 ≤ galoisLocalWeight τ p A B v z := by
  unfold galoisLocalWeight
  positivity

private theorem cubic_bound_le_lift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) ≤ G' g := by
  have h₁ : g + 1000 ≤ G^[2 + 1] g := hG.1.val_add_le (hG.1.le_growth_iterate 2 g) (hG.1.thousand_le_iterate g)
  have h₂ : 4 ≤ G^[2 + 1] g := hG.1.up ((by norm_num : 4 ≤ 1000).trans (hG.1.thousand_le_iterate g))
    (by norm_num)
  refine hG.le (le_trans ?_ (hG.1.twice_pow_le h₁ h₂)) (by norm_num)
  ring_nf
  nlinarith [Nat.zero_le g, Nat.zero_le (g ^ 2), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 4)]

open scoped Classical in
theorem galois_twisted_height_bound : ConjugatePointHeightReduction := by
  intro G G' hG hCountable g F _ _ τ M p A B hM hp hA hB hpL z hsq hz hLinearAux2
  have hPointwiseBound3 : ∀ ρ ∈ pointsAndConjugates τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact hp i
    · exact (height_automorphism_invariant F τ (p i)).le.trans (hp i)
  have hCardUpper : (pointsAndConjugates τ p).card ≤ 2 * g := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := p)
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  set Y : Finset F := pointsAndConjugates τ p ∪
    (pointsAndConjugates τ p ×ˢ pointsAndConjugates τ p).image (fun x => x.1 - x.2) ∪
      (Finset.range (g + 1)).image A.coeff ∪ (Finset.range (g + 1)).image B.coeff with hY
  have hYCard : Y.card ≤ 4 * g ^ 2 + 4 * g + 2 := by
    have hD : ((pointsAndConjugates τ p ×ˢ pointsAndConjugates τ p).image fun x : F × F => x.1 - x.2).card ≤
        2 * g * (2 * g) :=
      Finset.card_image_le.trans (Finset.card_product _ _ ▸ Nat.mul_le_mul hCardUpper hCardUpper)
    have hC (P : F[X]) : ((Finset.range (g + 1)).image P.coeff).card ≤ g + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    calc Y.card ≤ 2 * g + 2 * g * (2 * g) + (g + 1) + (g + 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hCardUpper hD))
              (hC A))) (hC B))
      _ = 4 * g ^ 2 + 4 * g + 2 := by ring
  have hYHeight3 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    have hLogTwoLtOne : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · linarith [hPointwiseBound3 y hy]
        · obtain ⟨⟨ρ, ρ'⟩, hRhoLePrime, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨hρ, hRhoBound2⟩ := Finset.mem_product.1 hRhoLePrime
          linarith [ht_sub_le ρ ρ', hPointwiseBound3 ρ hρ, hPointwiseBound3 ρ' hRhoBound2]
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        linarith [hA.2 k]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hB.2 k]
  obtain ⟨S, hUpperEstimate3, hSSpec7⟩ := hCountable F Y (2 * g + 1) hYHeight3
  have hGood (v : HeightOneSpectrum (𝓞 F)) (hWitness : v ∉ S) :
      (∀ ρ ∈ pointsAndConjugates τ p, v.valuation F ρ ≤ 1) ∧
      (∀ ρ ∈ pointsAndConjugates τ p, ∀ ρ' ∈ pointsAndConjugates τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) ∧
      (∀ k, v.valuation F (A.coeff k) ≤ 1) ∧ ∀ k, v.valuation F (B.coeff k) ≤ 1 := by
    have hunit (y : F) (hy : y ∈ Y) : v.valuation F y ≤ 1 := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (hSSpec7 v hWitness y hy h0).le
    have hcoeff (P : F[X]) (hP : PolynomialHeightBound g P)
        (hmem : ∀ k ≤ g, P.coeff k ∈ Y) (k : ℕ) : v.valuation F (P.coeff k) ≤ 1 := by
      by_cases hk : k ≤ g
      · exact hunit _ (hmem k hk)
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega)]
        simp
    refine ⟨fun ρ hρ => hunit ρ (by rw [hY]; simp [hρ]), fun ρ hρ ρ' hRhoBound2 hNonzero => ?_,
      hcoeff A hA fun k hk => ?_, hcoeff B hB fun k hk => ?_⟩
    · refine hSSpec7 v hWitness _ ?_ (sub_ne_zero.2 hNonzero)
      rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun x : F × F => x.1 - x.2) (Finset.mk_mem_product hρ hRhoBound2))))
    · rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    · rw [hY]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hzρ (ρ : F) (hρ : ρ ∈ pointsAndConjugates τ p) : z - ρ ≠ 0 :=
    fun h => hz (sub_eq_zero.1 h ▸ hρ)
  have hFAux6 (i : Fin M) : z - p i ≠ 0 :=
    hzρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have hdPos : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hT : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
      (∃ ρ ∈ pointsAndConjugates τ p, v.valuation F (z - ρ) < 1) ∨
        v.valuation F (linearFirstEval A B z (τ z)) < 1}.Finite := by
    simp only [Set.ofPred_or]
    exact (finite_one_lt_valuation2 z).union ((finite_one_lt_valuation2 _).union
      ((((pointsAndConjugates τ p).finite_toSet.biUnion fun ρ hρ =>
        finite_valuation_lt_one (hzρ ρ hρ)).subset fun v hWitness => by
          obtain ⟨ρ, hρ, h⟩ := hWitness
          exact Set.mem_biUnion hρ h).union (finite_valuation_lt_one hLinearAux2)))
  set T := hT.toFinset
  have hKT : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F z ∨ ∃ ρ ∈ pointsAndConjugates τ p, v.valuation F (z - ρ) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
        (∃ ρ ∈ pointsAndConjugates τ p, v.valuation F (z - ρ) < 1) ∨
          v.valuation F (linearFirstEval A B z (τ z)) < 1} := by
    rintro v (h | h)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  have hK := hT.subset hKT
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S → Real.log (Ideal.absNorm v.asIdeal) ≤
      galoisLocalWeight τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    intro v hVControl hMem
    obtain ⟨h1, h2, h3, h4⟩ := hGood v hMem
    exact le_mul_of_one_le_left (hL v) (conjugate_relation_local_count_bound F τ M p A B v z h1 h2 h3 h4
      hpL hsq hz hLinearAux2 (hK.mem_toFinset.1 hVControl))
  have hCount : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, galoisLocalWeight τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v hWitness => (Finset.mem_filter.1 hWitness).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v hWitness => hlocal v (Finset.mem_filter.1 hWitness).1
      (Finset.mem_filter.1 hWitness).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => mul_nonneg (galoisLocalWeight_nonneg ..) (hL v))
    intro v hWitness
    exact hT.mem_toFinset.2 (hKT (hK.mem_toFinset.1 (Finset.mem_filter.1 hWitness).1))
  have hsplit : ∑ v ∈ T, galoisLocalWeight τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (logDenominatorSupport z + logDenominatorSupport (τ z) +
        (∑ i, countingHeight (z - p i) + countingHeight (linearFirstEval A B z (τ z))) / 2 +
          ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, logNumeratorSupport (z - ρ)) := by
    simp only [galoisLocalWeight, add_mul, div_mul_eq_mul_div, Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T),
      pole_sum_eq_finrank_mul fun v h => hT.mem_toFinset.2 (Or.inl h),
      pole_sum_eq_finrank_mul fun v h => hT.mem_toFinset.2 (Or.inr (Or.inl h)),
      order_weighted_sum_eq fun v h => hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inr h))),
      Finset.sum_congr rfl fun i _ => order_weighted_sum_eq fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨p i, ?_, h⟩))),
      Finset.sum_congr rfl fun ρ hρ => zero_sum_eq_finrank_mul fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨ρ, (Finset.mem_sdiff.1 hρ).1, h⟩)))]
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have hHeightBound4 : logDenominatorSupport z + logDenominatorSupport (τ z) +
      (∑ i, countingHeight (z - p i) + countingHeight (linearFirstEval A B z (τ z))) / 2 +
        ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, logNumeratorSupport (z - ρ) ≤
      ht z + ht (τ z) + ((∑ i, ht (z - p i)) + ht (linearFirstEval A B z (τ z))) / 2 +
        ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, ht (z - ρ) := by
    gcongr with i _ ρ hρ
    exacts [finite_pole_support_le_height F z, finite_pole_support_le_height F (τ z),
      (prime_log_height_bounds F _).2 (hFAux6 i), (prime_log_height_bounds F _).2 hLinearAux2,
      log_numerator_support_le_height F _ (hzρ ρ (Finset.mem_sdiff.1 hρ).1)]
  have hSLeG : normalizedLogNormSum S ≤ G' g := by
    have hN : ((2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) : ℕ) : ℝ) ≤ G' g :=
      by exact_mod_cast cubic_bound_le_lift hG g
    have hYProperty : (Y.card : ℝ) ≤ 4 * g ^ 2 + 4 * g + 2 := by exact_mod_cast hYCard
    push_cast at hN
    nlinarith [hUpperEstimate3, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc rootSetPrimeSum (pointsAndConjugates τ p) z
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
          finrank ℚ F * (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (linearFirstEval A B z (τ z))) / 2 +
              ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, ht (z - ρ))) / finrank ℚ F := by
        gcongr
        exact hCount.trans (by rw [hsplit]; gcongr)
    _ = normalizedLogNormSum S + (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (linearFirstEval A B z (τ z))) / 2 +
              ∑ ρ ∈ pointsAndConjugates τ p \ Finset.univ.image p, ht (z - ρ)) := by
        rw [add_div, mul_div_cancel_left₀ _ hdPos.ne', normalizedLogNormSum]
    _ ≤ _ := by linarith

end ArithmeticResults.HomogeneousMap
