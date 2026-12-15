import RationalAbc.UniformTransfer.Pointwise

/-!
# The preliminary data of the pointwise transfer

The pointwise transfer applies the preliminary bound at height 4kJ to the
factor values. Assume the cardinalities are at most k, 0 < n ≤ k, s ≤ k,
0 < J, the selection input at height J, M ≠ 0 and h(M) ≤ kJ, as in
`ExtendedInputBounds`. Since τ_l ≤ 1/4, the rounded weights are at most (n + 1) k²
(`roundedWeight_le`), and every extended weight lies in [0, 1/4]. At
height 4kJ the stage condition γ_j + 1/k ≤ Σ g h / J becomes
(γ_j + 1/k) / (4k) ≤ Σ g h / (4kJ). The new threshold
(γ_j + 1/(2k)) / (4k) leaves the margin 1/(8k²), which is at least the
required 1/(1000 k⁸). The modulus, M times the product of the factor
values, has height at most k J + k⁹ J / 4, which is at most
1000 k⁸ · 4kJ. `extended_input_bounds` proves these conclusions.
-/

open MvPolynomial

noncomputable section

namespace RationalAbcReading.UniformTransfer

-- Project 11 · P.M14996 · lines 8–83
-- Heights of products, weighted degrees and the size of the rounding constants.
private theorem integerLogHeight_mul_le (a b : ℤ) :
    integerLogHeight (a * b) ≤ integerLogHeight a + integerLogHeight b := by
  unfold integerLogHeight
  have ha : (0 : ℝ) < max 1 |(a : ℝ)| := lt_max_of_lt_left one_pos
  have hb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_max_of_lt_left one_pos
  rw [← Real.log_mul ha.ne' hb.ne']
  refine Real.log_le_log (lt_max_of_lt_left one_pos) (max_le ?_ ?_)
  · nlinarith [le_max_left 1 |(a : ℝ)|, le_max_left 1 |(b : ℝ)|]
  · push_cast
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) ha.le

private theorem integerLogHeight_prod_le {α : Type} (t : Finset α) (x : α → ℤ) :
    integerLogHeight (∏ i ∈ t, x i) ≤ ∑ i ∈ t, integerLogHeight (x i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [integerLogHeight]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (integerLogHeight_mul_le _ _).trans (by linarith)

private theorem maxWeight_le {ι : Type} {w : ι → ℕ} {B : ℕ} (U : MvPolynomial ι ℤ)
    (hw : ∀ i, w i ≤ B) :
    maxWeight w U ≤ U.totalDegree * B := by
  refine Finset.sup_le fun a ha => ?_
  calc Finsupp.weight w a ≤ (a.sum fun _ e => e) * B := by
        rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hw i)
    _ ≤ U.totalDegree * B := Nat.mul_le_mul_right _ (le_totalDegree ha)

private theorem weightDenominator_cast {n k : ℕ} :
    (weightDenominator n k : ℝ) = 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
  simp [weightDenominator]

private theorem roundedWeight_le {ι : Type} {n k : ℕ} {τ : ι → ℝ} {l : ι} (h : τ l ≤ 1 / 4) :
    roundedWeight n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [roundedWeight, Nat.ceil_le, weightDenominator_cast]
  push_cast
  have : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

private theorem weightSlack_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 < weightSlack k ∧ weightSlack k ≤ 1 / 40 := by
  have hPow : (1 : ℝ) ≤ (k : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hk)
  exact ⟨by unfold weightSlack; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

private theorem inverse_weightDenominator_bounds {n k : ℕ} (hk : 1 ≤ k) :
    0 < 1 / (weightDenominator n k : ℝ) ∧ 1 / (weightDenominator n k : ℝ) ≤ 1 / 4 := by
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hk)
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [weightDenominator_cast]
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩

private theorem unitWeight_bounds {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) :
    0 ≤ unitWeight n k ∧
      ((n : ℝ) + 1) * (k : ℝ) ^ 2 * unitWeight n k ≤ 3 / (40 * (k : ℝ)) := by
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN : (n : ℝ) ≤ k := by exact_mod_cast hnk
  have hFourth : (k : ℝ) ≤ (k : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have e : ((n : ℝ) + 1) * (k : ℝ) ^ 2 * unitWeight n k =
      (1 / 4 + ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4)) / (4 * k) := by
    unfold unitWeight weightSlack heightScale
    rw [weightDenominator_cast]
    push_cast
    field_simp
  have h : ((n : ℝ) + 1) / (40 * (k : ℝ) ^ 4) ≤ 1 / 20 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine ⟨?_, ?_⟩
  · unfold unitWeight
    have := (weightSlack_bounds hk).1
    have := (inverse_weightDenominator_bounds (n := n) hk).1
    positivity
  · rw [e, show (3 : ℝ) / (40 * k) = (3 / 10) / (4 * k) by ring]
    gcongr
    linarith

-- Project 11 · P.M14996 · lines 100–206
theorem extended_input_bounds : ExtendedInputBounds := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hs Q J z ρ u g τ γ M hJ hC hM hMHeight
  obtain ⟨hz, -, hu⟩ := hC
  have hk : 1 ≤ k := by omega
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : (0 : ℝ) < k := by linarith
  have hScale : (heightScale k : ℝ) = 4 * k := by simp [heightScale]
  have hSize : (extendedSize k : ℝ) = 1000 * (k : ℝ) ^ 8 := by simp [extendedSize]
  obtain ⟨hUnit0, hUnit⟩ := unitWeight_bounds hk hnk
  obtain ⟨hSlack0, hSlack⟩ := weightSlack_bounds hk
  obtain ⟨hInv0, hInv⟩ := inverse_weightDenominator_bounds (n := n) hk
  have hThreeK : 3 / (40 * (k : ℝ)) ≤ 3 / 40 := by gcongr; linarith
  have hN1 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hK
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hRounded : ∀ l, (roundedWeight n k τ l : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 := fun l => by
    exact_mod_cast roundedWeight_le (hz l).2
  refine ⟨fun l => ?_, fun j hj => ?_, ?_, ?_⟩
  · rcases l with l | _ | ⟨⟨j, f⟩, a⟩
    · change 0 ≤ (roundedWeight n k τ l : ℝ) * unitWeight n k ∧
        (roundedWeight n k τ l : ℝ) * unitWeight n k ≤ 1 / 4
      exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_right (hRounded l) hUnit0]⟩
    · change 0 ≤ unitWeight n k ∧ unitWeight n k ≤ 1 / 4
      exact ⟨hUnit0, by nlinarith [mul_le_mul_of_nonneg_right hN1 hUnit0]⟩
    · fin_cases a
      · change 0 ≤ 1 / (4 * (heightScale k : ℝ)) ∧ 1 / (4 * (heightScale k : ℝ)) ≤ 1 / 4
        rw [hScale]
        exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
      · change 0 ≤ (maxWeight (roundedWeight n k τ) (u j f) : ℝ) * unitWeight n k ∧
          (maxWeight (roundedWeight n k τ) (u j f) : ℝ) * unitWeight n k ≤ 1 / 4
        have hE : (maxWeight (roundedWeight n k τ) (u j f) : ℝ) ≤
            k * (((n : ℝ) + 1) * (k : ℝ) ^ 2) := by
          have := (maxWeight_le (u j f) fun l => roundedWeight_le (hz l).2).trans
            (Nat.mul_le_mul_right ((n + 1) * k ^ 2) ((hu j j.isLt).1 f).1.1)
          exact_mod_cast this
        have : (k : ℝ) * (3 / (40 * k)) = 3 / 40 := by field_simp
        refine ⟨by positivity, ?_⟩
        nlinarith [mul_le_mul_of_nonneg_right hE hUnit0, mul_le_mul_of_nonneg_left hUnit hK0.le]
      · change 0 ≤ (1 / 4 + weightSlack k) / (heightScale k : ℝ) ∧
          (1 / 4 + weightSlack k) / (heightScale k : ℝ) ≤ 1 / 4
        rw [hScale, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
      · change 0 ≤ (1 / (weightDenominator n k : ℝ) + 2 * weightSlack k) / (heightScale k : ℝ) ∧
          (1 / (weightDenominator n k : ℝ) + 2 * weightSlack k) / (heightScale k : ℝ) ≤ 1 / 4
        rw [hScale, div_le_iff₀ (by linarith)]
        exact ⟨by positivity, by linarith⟩
  · obtain ⟨hf, hCoprime, hγ0, hγ⟩ := hu j hj
    refine ⟨fun f => ⟨?_, (hf f).2.2.1, ?_, ?_⟩, hCoprime, ?_, ?_⟩
    · have := Nat.le_self_pow (by norm_num : 8 ≠ 0) k
      have := (hf f).2.1
      unfold extendedSize
      omega
    · have h1 : eval z (u j f) ∣ ∏ f', eval z (u ((⟨j, hj⟩ : Fin s) : ℕ) f') :=
        Finset.dvd_prod_of_mem (fun f' => eval z (u j f')) (Finset.mem_univ f)
      exact dvd_mul_of_dvd_right (h1.trans (Finset.dvd_prod_of_mem
        (fun j' : Fin s => ∏ f', eval z (u j' f')) (Finset.mem_univ _))) M
    · rw [hScale]
      nlinarith [(hf f).2.2.2, mul_le_mul_of_nonneg_right hK hJ.le]
    · exact div_nonneg (add_nonneg hγ0 (by positivity)) (Nat.cast_nonneg _)
    · have hsum : ∑ f, (g j f : ℝ) * (integerLogHeight (eval z (u j f)) / (heightScale k * J)) =
          (∑ f, (g j f : ℝ) * (integerLogHeight (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [hScale]
        ring
      have hMargin : 1 / (1000 * (k : ℝ) ^ 8) ≤ 1 / (2 * k) / (4 * k) := by
        rw [div_div]
        refine one_div_le_one_div_of_le (by positivity) ?_
        nlinarith [pow_le_pow_right₀ hK (by norm_num : 2 ≤ 8)]
      rw [hsum, extendedThreshold, hScale, hSize]
      calc (γ j + 1 / (2 * (k : ℝ))) / (4 * k) + 1 / (1000 * (k : ℝ) ^ 8)
          ≤ (γ j + 1 / k) / (4 * k) := by
            rw [show (γ j + 1 / k) / (4 * k) = (γ j + 1 / (2 * (k : ℝ))) / (4 * k) +
              1 / (2 * k) / (4 * k) by ring]
            linarith
        _ ≤ _ := by gcongr
  · exact mul_ne_zero hM (Finset.prod_ne_zero_iff.mpr fun j _ =>
      Finset.prod_ne_zero_iff.mpr fun f _ => ((hu j j.isLt).1 f).2.2.1.ne')
  · have hProduct : integerLogHeight (∏ j : Fin s, ∏ f, eval z (u j f)) ≤
        (s * Fintype.card φ : ℕ) * (J / 4) :=
      calc integerLogHeight (∏ j : Fin s, ∏ f, eval z (u j f))
          ≤ ∑ j : Fin s, ∑ f, integerLogHeight (eval z (u j f)) :=
            (integerLogHeight_prod_le _ _).trans
              (Finset.sum_le_sum fun j _ => integerLogHeight_prod_le _ _)
        _ ≤ ∑ _j : Fin s, ∑ _f : φ, J / 4 :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun f _ => ((hu j j.isLt).1 f).2.2.2
        _ = (s * Fintype.card φ : ℕ) * (J / 4) := by simp [mul_assoc]
    have hCount : ((s * Fintype.card φ : ℕ) : ℝ) ≤ (k : ℝ) ^ 9 := by
      have : s * Fintype.card φ ≤ k ^ 9 :=
        (Nat.mul_le_mul hs hφ).trans (sq k ▸ Nat.pow_le_pow_right hk (by norm_num))
      exact_mod_cast this
    have hNinth : (k : ℝ) ≤ (k : ℝ) ^ 9 := le_self_pow₀ hK (by norm_num)
    rw [extendedModulus, hSize, hScale]
    nlinarith [integerLogHeight_mul_le M (∏ j : Fin s, ∏ f, eval z (u j f)),
      mul_le_mul_of_nonneg_right hNinth hJ.le,
      mul_le_mul_of_nonneg_right hCount (by linarith : (0 : ℝ) ≤ J / 4)]

end RationalAbcReading.UniformTransfer
