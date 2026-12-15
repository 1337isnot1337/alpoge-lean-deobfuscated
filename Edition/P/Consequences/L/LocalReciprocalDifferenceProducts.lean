/- Reading edition
Establishes local bounds for cyclic pairs of reciprocal differences and compares their
product at finite places with the maximum reciprocal norm and selected prime norm factors.
-/

module
public import P.Consequences.R.RationalDistanceStructureReductions

@[expose] public section

noncomputable section

namespace ArithmeticResults.ConjugateSquareBounds.ReciprocalDifferenceEstimates

open NumberField Height IsDedekindDomain Real ArithmeticResults.QuadraticModelGenusFormula

variable {K : Type} [Field K] [NumberField K]

lemma cyclic_triple_distinct {M : ℕ} [NeZero M] (hM : 3 ≤ M) (k : Fin M) :
    k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k + 2 := by
  have h1 : ((1 : Fin M) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (show 1 < M by omega)]
  have h2 : ((2 : Fin M) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (show 2 < M by omega)]
  have hk := k.isLt
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · have := congrArg Fin.val h
    simp only [Fin.val_add_eq_ite, h1, h2] at this
    split_ifs at this <;> omega

private lemma one_lt_abs_norm_real (Q : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) < Ideal.absNorm Q.asIdeal := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm Q

private lemma finite_place_eq_norm_pow_log (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0) :
    FinitePlace.mk Q y = (Ideal.absNorm Q.asIdeal : ℝ) ^ WithZero.log (Q.valuation K y) := by
  have h0 : Q.valuation K y ≠ 0 := by simpa using hy
  have hn : Q.valuation K y = WithZero.exp (WithZero.log (Q.valuation K y)) :=
    (WithZero.exp_log h0).symm
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hn,
    WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero, WithZero.log_exp]
  simp [WithZero.exp]

private lemma finite_place_eq_one_of_valuation (Q : HeightOneSpectrum (𝓞 K)) {y : K}
    (hy : Q.valuation K y = 1) : FinitePlace.mk Q y = 1 := by
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', hy, map_one, NNReal.coe_one]

private lemma finite_place_ne_one_of_valuation (Q : HeightOneSpectrum (𝓞 K)) {y : K} (hy : y ≠ 0)
    (h : Q.valuation K y ≠ 1) : FinitePlace.mk Q y ≠ 1 := by
  rw [finite_place_eq_norm_pow_log Q hy]
  intro h1
  rw [zpow_eq_one_iff_right₀ (by positivity) (one_lt_abs_norm_real Q).ne'] at h1
  apply h
  rw [← WithZero.exp_log (by simpa using hy : Q.valuation K y ≠ 0), h1, WithZero.exp_zero]

omit [NumberField K] in
lemma inv_sub_inv_factorization {x a b : K} (ha : x ≠ a) (hb : x ≠ b) :
    (x - a)⁻¹ - (x - b)⁻¹ = (a - b) * (x - a)⁻¹ * (x - b)⁻¹ := by
  have ha' : x - a ≠ 0 := sub_ne_zero.mpr ha
  have hb' : x - b ≠ 0 := sub_ne_zero.mpr hb
  field_simp
  ring

lemma finite_mul_support_sup_finite_place {ι : Type} [Finite ι] {y : ι → K}
    (hy : y ≠ 0) : (fun v : FinitePlace K ↦ ⨆ i, v (y i)).HasFiniteMulSupport := by
  obtain ⟨i, hi⟩ : ∃ j, y j ≠ 0 := Function.ne_iff.mp hy
  have : Nonempty {j // y j ≠ 0} := ⟨⟨i, hi⟩⟩
  have : Nonempty ι := ⟨i⟩
  have H : (fun v : FinitePlace K ↦ ⨆ j : {j // y j ≠ 0}, v (y j)).HasFiniteMulSupport :=
    Function.HasFiniteMulSupport.iSup fun j ↦ FinitePlace.hasFiniteMulSupport j.2
  convert H using 2 with v
  refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun j ↦ Finite.le_ciSup_of_le j.1 le_rfl)
  rcases eq_or_ne (y j) 0 with h | h
  · rw [h, map_zero]
    exact le_trans (apply_nonneg v (y i))
      (Finite.le_ciSup_of_le (⟨i, hi⟩ : {j // y j ≠ 0}) le_rfl)
  · exact Finite.le_ciSup_of_le (⟨j, h⟩ : {j // y j ≠ 0}) le_rfl

def cyclicDifferencePair {M : ℕ} [NeZero M] (e : Fin M → K) (x : K) (k : Fin M) : Fin 2 → K :=
  ![invDiffVector e x k - invDiffVector e x (k + 2), invDiffVector e x k - invDiffVector e x (k + 1)]

def IsPoleOrCollisionPrime {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  IsGoodPlace e Q ∧ IsGoodPlace e' Q ∧ (1 < Q.valuation K x ∨ ∃ a, Q.valuation K (x - e a) < 1)

def IsSimpleCollisionPrime {M : ℕ} (e e' : Fin M → K) (x : K) (Q : HeightOneSpectrum (𝓞 K)) :
    Prop :=
  IsGoodPlace e Q ∧ IsGoodPlace e' Q ∧ ∃ a, Q.valuation K (x - e a) = WithZero.exp (-1 : ℤ)

def primeNormFactor (p : HeightOneSpectrum (𝓞 K) → Prop) (Q : HeightOneSpectrum (𝓞 K)) : ℝ :=
  {Q | p Q}.mulIndicator (fun Q ↦ (Ideal.absNorm Q.asIdeal : ℝ)) Q

private lemma prime_norm_factor_of_true {p : HeightOneSpectrum (𝓞 K) → Prop} {Q : HeightOneSpectrum (𝓞 K)}
    (h : p Q) : primeNormFactor p Q = Ideal.absNorm Q.asIdeal :=
  Set.mulIndicator_of_mem (s := {Q | p Q}) h _

private lemma prime_norm_factor_of_false {p : HeightOneSpectrum (𝓞 K) → Prop}
    {Q : HeightOneSpectrum (𝓞 K)} (h : ¬ p Q) : primeNormFactor p Q = 1 :=
  Set.mulIndicator_of_notMem (s := {Q | p Q}) h _

lemma one_le_prime_norm_factor (p : HeightOneSpectrum (𝓞 K) → Prop)
    (Q : HeightOneSpectrum (𝓞 K)) : 1 ≤ primeNormFactor p Q := by
  by_cases h : p Q
  · rw [prime_norm_factor_of_true h]
    exact (one_lt_abs_norm_real Q).le
  · rw [prime_norm_factor_of_false h]

lemma sum_log_norm_eq_log_prod (p : HeightOneSpectrum (𝓞 K) → Prop) :
    (∑ᶠ (Q : HeightOneSpectrum (𝓞 K)) (_ : p Q), log (Ideal.absNorm Q.asIdeal)) =
      log (∏ᶠ v : FinitePlace K, primeNormFactor p (FinitePlace.maximalIdeal v)) := by
  classical
  rw [log_finprod fun v ↦ zero_lt_one.trans_le (one_le_prime_norm_factor p _),
    ← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  refine finsum_congr fun Q ↦ ?_
  rw [finsum_eq_if]
  have hQ : FinitePlace.maximalIdeal (FinitePlace.equivHeightOneSpectrum.symm Q) = Q :=
    FinitePlace.maximalIdeal_mk Q
  rw [hQ]
  by_cases h : p Q
  · simp only [h, ↓reduceIte, prime_norm_factor_of_true h]
  · simp only [h, ↓reduceIte, prime_norm_factor_of_false h, log_one]

lemma finite_mul_support_prime_norm_factor {M : ℕ} {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (p : HeightOneSpectrum (𝓞 K) → Prop)
    (hp : ∀ Q, p Q → ∃ a, Q.valuation K (x - e a) ≠ 1) :
    (fun v : FinitePlace K ↦ primeNormFactor p (FinitePlace.maximalIdeal v)).HasFiniteMulSupport := by
  refine (Set.finite_iUnion fun a ↦
    FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (hx a))).subset fun v hWitness ↦ ?_
  have h : p (FinitePlace.maximalIdeal v) := by
    by_contra h
    exact hWitness (prime_norm_factor_of_false h)
  obtain ⟨a, ha⟩ := hp _ h
  have hNonzero := finite_place_ne_one_of_valuation _ (sub_ne_zero.mpr (hx a)) ha
  rw [FinitePlace.mk_maximalIdeal] at hNonzero
  exact Set.mem_iUnion.mpr ⟨a, hNonzero⟩

omit [NumberField K] in
lemma infinite_pair_sup_le_twice_sup {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : InfinitePlace K) (k : Fin M) :
    ⨆ j, v (cyclicDifferencePair e x k j) ≤ 2 * ⨆ a, v (invDiffVector e x a) := by
  have hsub : ∀ a b, v (invDiffVector e x a - invDiffVector e x b) ≤
      2 * ⨆ a, v (invDiffVector e x a) := by
    intro a b
    have h1 : v (invDiffVector e x a) ≤ ⨆ a, v (invDiffVector e x a) :=
      Finite.le_ciSup_of_le a le_rfl
    have h2 : v (invDiffVector e x b) ≤ ⨆ a, v (invDiffVector e x a) :=
      Finite.le_ciSup_of_le b le_rfl
    have h3 : v (invDiffVector e x a - invDiffVector e x b) ≤
        v (invDiffVector e x a) + v (invDiffVector e x b) := by
      rw [InfinitePlace.coe_apply, InfinitePlace.coe_apply, InfinitePlace.coe_apply]
      have h := v.1.sub_le (invDiffVector e x a) 0 (invDiffVector e x b)
      rwa [sub_zero, zero_sub, AbsoluteValue.map_neg] at h
    linarith
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hsub _ _
  · exact hsub _ _

private lemma finite_pair_sup_le_triple_max {M : ℕ} [NeZero M] (e : Fin M → K) (x : K)
    (v : FinitePlace K) (k : Fin M) :
    ⨆ j, v (cyclicDifferencePair e x k j) ≤ max (v (invDiffVector e x k))
      (max (v (invDiffVector e x (k + 1))) (v (invDiffVector e x (k + 2)))) := by
  have hsub : ∀ y z : K, v (y - z) ≤ max (v y) (v z) := fun y z ↦ by
    rw [sub_eq_add_neg]
    simpa using v.add_le y (-z)
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_right _ _))
  · exact (hsub _ _).trans (max_le_max le_rfl (le_max_left _ _))


private lemma reciprocal_mul_norm_le_one_of_pole {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (hGood : IsGoodPlace e Q) (hUpperEstimate : 1 < Q.valuation K x)
    (a : Fin M) : FinitePlace.mk Q (invDiffVector e x a) * Ideal.absNorm Q.asIdeal ≤ 1 := by
  have hValEq14 : Q.valuation K (x - e a) = Q.valuation K x :=
    Valuation.map_sub_eq_of_lt_left _ (by rw [(hGood a).1]; exact hUpperEstimate)
  have hn : 0 < WithZero.log (Q.valuation K (x - e a)) := by
    rw [hValEq14, WithZero.lt_log_iff_exp_lt (zero_lt_one.trans hUpperEstimate).ne', WithZero.exp_zero]
    exact hUpperEstimate
  have hN : (Ideal.absNorm Q.asIdeal : ℝ) ≠ 0 := (zero_lt_one.trans (one_lt_abs_norm_real Q)).ne'
  change FinitePlace.mk Q (x - e a)⁻¹ * _ ≤ 1
  rw [map_inv₀, finite_place_eq_norm_pow_log Q (sub_ne_zero.mpr (hx a)), ← zpow_neg, ← zpow_add_one₀ hN]
  exact zpow_le_one_of_nonpos₀ (one_lt_abs_norm_real Q).le (by omega)

private lemma finite_reciprocal_difference_eq_mul {M : ℕ} {e : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a)
    (Q : HeightOneSpectrum (𝓞 K)) (hGood : IsGoodPlace e Q) {a c : Fin M} (hac : a ≠ c) :
    FinitePlace.mk Q (invDiffVector e x a - invDiffVector e x c) =
      FinitePlace.mk Q (invDiffVector e x a) * FinitePlace.mk Q (invDiffVector e x c) := by
  rw [show invDiffVector e x a - invDiffVector e x c =
      (e a - e c) * invDiffVector e x a * invDiffVector e x c from inv_sub_inv_factorization (hx a) (hx c),
    map_mul, map_mul, finite_place_eq_one_of_valuation Q ((hGood a).2 c hac), one_mul]

private lemma pair_sup_mul_norm_le_sup_of_pole {M : ℕ} [NeZero M] (hM : 3 ≤ M) {e : Fin M → K}
    {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (hGood : IsGoodPlace e Q)
    (hUpperEstimate : 1 < Q.valuation K x) (k : Fin M) :
    (⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j)) * Ideal.absNorm Q.asIdeal ≤
      ⨆ a, FinitePlace.mk Q (invDiffVector e x a) := by
  have hbound : ∀ c, k ≠ c → FinitePlace.mk Q (invDiffVector e x k - invDiffVector e x c) *
      Ideal.absNorm Q.asIdeal ≤ ⨆ a, FinitePlace.mk Q (invDiffVector e x a) := by
    intro c hc
    rw [finite_reciprocal_difference_eq_mul hx Q hGood hc, mul_assoc]
    calc _ ≤ FinitePlace.mk Q (invDiffVector e x k) * 1 :=
          mul_le_mul_of_nonneg_left (reciprocal_mul_norm_le_one_of_pole hx Q hGood hUpperEstimate c)
            (apply_nonneg _ _)
      _ ≤ _ := by rw [mul_one]; exact Finite.le_ciSup_of_le k le_rfl
  obtain ⟨hkBound5, hkBound6, -⟩ := cyclic_triple_distinct hM k
  rw [Real.iSup_mul_of_nonneg (Nat.cast_nonneg _)]
  refine ciSup_le fun j ↦ ?_
  fin_cases j
  · exact hbound _ hkBound6
  · exact hbound _ hkBound5

private lemma collision_max_and_pair_product_le {M : ℕ} [NeZero M] {e : Fin M → K} {x : K}
    (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) (hGood : IsGoodPlace e Q) {i : Fin M}
    (hi : Q.valuation K (x - e i) < 1) :
    (∀ a, FinitePlace.mk Q (invDiffVector e x a) ≤ FinitePlace.mk Q (invDiffVector e x i)) ∧
      ∏ k, ⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j) ≤
        FinitePlace.mk Q (invDiffVector e x i) ^ 3 := by
  classical
  set R := FinitePlace.mk Q (invDiffVector e x i)
  have hBase4 : ∀ a, a ≠ i → FinitePlace.mk Q (invDiffVector e x a) = 1 := by
    intro a ha
    have hValEq14 : Q.valuation K (x - e a) = 1 := by
      rw [show x - e a = (e i - e a) + (x - e i) by ring,
        Valuation.map_add_eq_of_lt_left _ (by rw [(hGood i).2 a (Ne.symm ha)]; exact hi),
        (hGood i).2 a (Ne.symm ha)]
    change FinitePlace.mk Q (x - e a)⁻¹ = 1
    rw [map_inv₀, finite_place_eq_one_of_valuation Q hValEq14, inv_one]
  have hR : 1 ≤ R := by
    have hlt : FinitePlace.mk Q (x - e i) < 1 := by
      rw [finite_place_eq_norm_pow_log Q (sub_ne_zero.mpr (hx i))]
      refine zpow_lt_one_of_neg₀ (one_lt_abs_norm_real Q) ?_
      rw [WithZero.log_lt_iff_lt_exp (by simpa using sub_ne_zero.mpr (hx i)), WithZero.exp_zero]
      exact hi
    change 1 ≤ FinitePlace.mk Q (x - e i)⁻¹
    rw [map_inv₀]
    exact one_le_inv₀ (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr (hx i))) |>.mpr hlt.le
  have hle : ∀ a, FinitePlace.mk Q (invDiffVector e x a) ≤ R := fun a ↦ by
    rcases eq_or_ne a i with rfl | ha
    · exact le_rfl
    · rw [hBase4 a ha]
      exact hR
  refine ⟨hle, ?_⟩
  set T : Finset (Fin M) := {i, i - 1, i - 2}
  calc ∏ k, ⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j) ≤ ∏ k, if k ∈ T then R else 1 := by
        refine Finset.prod_le_prod₀ (fun k _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
          fun k _ ↦ (finite_pair_sup_le_triple_max e x _ k).trans ?_
        split_ifs with hk
        · exact max_le (hle _) (max_le (hle _) (hle _))
        · simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          obtain ⟨h0, h1, h2⟩ := hk
          rw [hBase4 k h0, hBase4 (k + 1) fun h ↦ h1 (eq_sub_of_add_eq h),
            hBase4 (k + 2) fun h ↦ h2 (eq_sub_of_add_eq h), max_self, max_self]
    _ = R ^ T.card := by rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
    _ ≤ R ^ 3 := pow_le_pow_right₀ hR Finset.card_le_three


lemma finite_pair_product_norm_bound {M : ℕ} [NeZero M] (hM : 6 ≤ M)
    {e e' : Fin M → K} {x : K} (hx : ∀ a, x ≠ e a) (Q : HeightOneSpectrum (𝓞 K)) :
    (∏ k, ⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j)) * primeNormFactor (IsPoleOrCollisionPrime e e' x) Q ^ M ≤
      (⨆ a, FinitePlace.mk Q (invDiffVector e x a)) ^ M *
        primeNormFactor (IsSimpleCollisionPrime e e' x) Q ^ 3 := by
  set pathValue := ⨆ a, FinitePlace.mk Q (invDiffVector e x a)
  set N : ℝ := (Ideal.absNorm Q.asIdeal : ℝ)
  have hN : 1 < N := one_lt_abs_norm_real Q
  have hSupNonneg2 : ∀ k, 0 ≤ ⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j) :=
    fun k ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hValueNonneg3 : 0 ≤ pathValue := Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  have hle : ∀ a, FinitePlace.mk Q (invDiffVector e x a) ≤ pathValue :=
    fun a ↦ Finite.le_ciSup_of_le a le_rfl
  have hS : pathValue ^ M ≤ pathValue ^ M * primeNormFactor (IsSimpleCollisionPrime e e' x) Q ^ 3 :=
    le_mul_of_one_le_right (pow_nonneg hValueNonneg3 _) (one_le_pow₀ (one_le_prime_norm_factor _ _))
  by_cases hG : IsPoleOrCollisionPrime e e' x Q
  swap
  · rw [prime_norm_factor_of_false hG, one_pow, mul_one]
    refine le_trans ?_ hS
    calc ∏ k, ⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j) ≤ ∏ _k : Fin M, pathValue :=
          Finset.prod_le_prod₀ (fun k _ ↦ hSupNonneg2 k) fun k _ ↦ (finite_pair_sup_le_triple_max e x _ k).trans
            (max_le (hle _) (max_le (hle _) (hle _)))
      _ = pathValue ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [prime_norm_factor_of_true hG]
  obtain ⟨hGood, hGenericAux3, hUpperEstimate | ⟨i, hi⟩⟩ := hG
  · refine le_trans ?_ hS
    calc (∏ k, ⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j)) * N ^ M =
          ∏ k, (⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j)) * N := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ _k : Fin M, pathValue :=
          Finset.prod_le_prod₀ (fun k _ ↦ mul_nonneg (hSupNonneg2 k) (by positivity)) fun k _ ↦
            pair_sup_mul_norm_le_sup_of_pole (by omega) hx Q hGood hUpperEstimate k
      _ = pathValue ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  obtain ⟨hRAux4, hProdBound⟩ := collision_max_and_pair_product_le hx Q hGood hi
  set R := FinitePlace.mk Q (invDiffVector e x i)
  have h0 : Q.valuation K (x - e i) ≠ 0 := by simpa using sub_ne_zero.mpr (hx i)
  set n := WithZero.log (Q.valuation K (x - e i)) with hnDef
  have hn : n < 0 := by
    rw [hnDef, WithZero.log_lt_iff_lt_exp h0, WithZero.exp_zero]
    exact hi
  have hRStep2 : R = N ^ (-n) := by
    change FinitePlace.mk Q (x - e i)⁻¹ = _
    rw [map_inv₀, finite_place_eq_norm_pow_log Q (sub_ne_zero.mpr (hx i)), zpow_neg]
  have hRBound : 0 ≤ R := apply_nonneg _ _
  have hSqrtBound2 : R ^ M ≤ pathValue ^ M := pow_le_pow_left₀ hRBound (hle i) M
  have hProdAux : (∏ k, ⨆ j, FinitePlace.mk Q (cyclicDifferencePair e x k j)) * N ^ M ≤ R ^ 3 * N ^ M :=
    mul_le_mul_of_nonneg_right hProdBound (by positivity)
  by_cases h1 : n = -1
  · have hs : IsSimpleCollisionPrime e e' x Q :=
      ⟨hGood, hGenericAux3, i, (WithZero.exp_log h0).symm.trans (congrArg WithZero.exp h1)⟩
    have hRatio : R = N := by rw [hRStep2, h1, neg_neg, zpow_one]
    rw [prime_norm_factor_of_true hs]
    calc _ ≤ R ^ 3 * N ^ M := hProdAux
      _ = R ^ M * N ^ 3 := by rw [hRatio, mul_comm]
      _ ≤ pathValue ^ M * N ^ 3 := mul_le_mul_of_nonneg_right hSqrtBound2 (by positivity)
  · have hNSqLeR : N ^ 2 ≤ R := by
      rw [hRStep2, ← zpow_natCast]
      exact zpow_le_zpow_right₀ hN.le (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 6 := ⟨M - 6, by omega⟩
    refine le_trans ?_ hS
    calc _ ≤ R ^ 3 * N ^ (m + 6) := hProdAux
      _ ≤ R ^ 3 * (N ^ 2) ^ (m + 3) := by
          rw [← pow_mul]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hN.le (by omega)) (by positivity)
      _ ≤ R ^ 3 * R ^ (m + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hNSqLeR _) (by positivity)
      _ = R ^ (m + 6) := by ring
      _ ≤ pathValue ^ (m + 6) := hSqrtBound2

end ArithmeticResults.ConjugateSquareBounds.ReciprocalDifferenceEstimates
