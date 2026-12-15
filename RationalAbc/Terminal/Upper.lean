import RationalAbc.Terminal.Grid

/-!
# A strict upper bound for each rule length

Add η = 1 / Parameters.sz k to each length and sum over earlier stages.
The rule inequalities give a one-step recurrence for these partial sums.
The cost hypothesis caps the final sum at one. The positive margin η
then makes every individual length strictly smaller than one.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

attribute [local instance] slotDecidableEq

-- Project 11 · P.M97954 · lines 12–29
section lists

private theorem filter_map_sum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem filter_map_sum_univ {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filter_map_sum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

-- Project 11 · P.M97954 · lines 129–152
section StageScale

private theorem positive_lossRate {k : ℕ} (hk : 1 ≤ k) : 0 < lossRate k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold lossRate
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk_pos 2))

private theorem lossRatio_le_one {k : ℕ} (hk : 1 ≤ k) : lossRate k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_real
  rw [div_le_one (by linarith)]
  unfold lossRate
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem first_stageScale_le {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : stageScale k s 1 ≤
    stageScale k s j := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold stageScale
  rw [ite_eq_right one_ne_zero, ite_eq_right (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold stageCost; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (positive_lossRate hk).le (sq_nonneg _)) (lossRatio_le_one hk) (by omega)

end StageScale

-- Project 11 · P.M33131 · lines 16–17
theorem lossRate_nonneg (k : ℕ) : 0 ≤ lossRate k := by
  unfold lossRate; positivity

-- Project 11 · P.M67705 · lines 15–37
theorem weighted_sum_le {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ)
    (h : ∀ f ∈ L, 0 ≤ w f ∧ c f ≤ D) :
    (L.map fun f => w f * c f).sum ≤ (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)).2 (h a (by simp)).1)
      (ih fun f hf => h f (List.mem_cons_of_mem a hf))

theorem partial_sums_le {r : ℕ → ℝ} {A B : ℝ} {s : ℕ} (hr : ∀ j, 0 ≤ r j) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ i < s, r i ≤ A * ∑ j ∈ Finset.range i, r j + B) :
    ∀ j ≤ s, ∑ j' ∈ Finset.range j, r j' + B ≤ (A + 2) ^ j * B := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h' := step j (by omega)
    have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr j
    have h4 := mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith : (0 : ℝ) ≤ A + 2)
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [mul_nonneg hA hB]

-- Project 11 · P.M67705 · lines 71–76
variable [Parameters] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ}
  [Fact p.Prime]
  {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {N e : ℝ}
  {y' : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℤ}
  {len : LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) →
      LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) → ℝ}

-- Project 11 · P.M67705 · lines 164–302
theorem rule_length_lt_one (span : ChosenGridExtension) (hL : LocalBounds ι κ φ n s k) (hk : 1 ≤ k) (hn : 0 < n)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ (p : ℤ) ^ n ∣ eval z (ρ c))
    (hu : ∀ j, j < s → ∀ f, (u j f).totalDegree ≤ k)
    (hp : Parameters.sz k < p) (hN : 0 < N) (hy : CongruentPoints p n y'
        (expandedPoint (s := s) (k := k) n z ρ u)) (he : 0 ≤ e)
    (herror : (2 * s + 8) * e ≤ slack k s) (hcost :
        (8 * (k : ℝ) ^ 4 + 2) ^ s * (32 * k ^ 4 + 1 + 1 / slack k s) ≤ Parameters.sz k)
    (hlen : LengthBounds p (slotDepth ι κ φ n s) N e (Parameters.sz k) y' len) {x : Choices ι φ s k}
    {dp : Vertex ι s (fullGrid ι n s k) → Slot ι κ φ s → ℝ} {dq : Fin s → φ → ℝ}
    (hdp : ∀ (i : Fin s) (f : φ), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) = dq i f)
    (hfactorBounds : FactorBounds x dq)
    (hR : RuleInequalities (stageSystem ι κ φ n s k x) (vertexThreshold e) len dp (2 * e) (1 / (Parameters.sz k : ℕ)))
    (i : Fin s) :
    len (.atom (.atPoint (.inr (.inl i)) (activeSlots κ i)
        (vertexThreshold e (.inr (.inl i) : Vertex ι s (fullGrid ι n s k)))))
        (ruleTest κ n x i) < 1 := by
  have hθ := hL.pos
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsize_pos : (0 : ℝ) < Parameters.sz k := by
    exact_mod_cast (show 0 < Parameters.sz k by have := Parameters.size_lower k; omega)
  have s0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (Parameters.sz k : ℕ) := ⟨_, rfl⟩
  have hη_pos : 0 < η := hη ▸ one_div_pos.2 hsize_pos
  let S : Fin s → LatticeExpression (Constraint (Slot ι κ φ s) (Vertex ι s (fullGrid ι n s k))) := fun i =>
    .atom (.atPoint (.inr (.inl i)) (activeSlots κ i)
        (vertexThreshold e (.inr (.inl i) : Vertex ι s (fullGrid ι n s k))))
  have top : ∀ i : Fin s, vertexThreshold e (.inr (.inl i) :
      Vertex ι s (fullGrid ι n s k)) + 5 * e ≤
      slack k s :=
      fun i => by
    linarith [(vertex_threshold_bounds (ι := ι) (B := fullGrid ι n s k) he i).2]
  let r : ℕ → ℝ := fun j => if h : j < s then len (S ⟨j, h⟩) (ruleTest κ n x ⟨j, h⟩) + η else 0
  have hrj : ∀ i : Fin s, r i = len (S i) (ruleTest κ n x i) + η := fun i => dite_eq_left i.2
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact add_nonneg (hlen.nonneg _ _) hη_pos.le
    · exact le_rfl
  -- The base, earlier stage and grid tests each cost at most η.
  have hbase : ∀ i : Fin s, len (S i) (baseTest κ n) ≤ η := fun i => hη ▸
    length_point_le hlen hN.le ⟨_, extra_mem_base⟩ (baseSlots_subset i) (by linarith [top i])
      fun l hl => representative_congr hn hy (expanded_base_eq z ρ u i l hl)
  have hearlier : ∀ i j : Fin s, j < i → len (S i) (S j) ≤ η := fun i j h => by
    rw [hη]
    refine length_point_le hlen hN.le ⟨_, extra_mem_active j⟩ (activeSlots_mono h.le) ?_
      fun l hl => representative_congr hn hy (expanded_stage_eq z ρ u h.le l hl)
    have : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from h)
    show (3 + 2 * ((s : ℝ) - (i : ℕ))) * e + 2 * e ≤ (3 + 2 * ((s : ℝ) - (j : ℕ))) * e
    nlinarith
  have hgrid : ∀ i : Fin s, len (S i) (gridTest κ n i) ≤ η := fun i => hη ▸
    length_grid_le span hL hk hn hρ hu hp hN hy he hlen i (top i)
  -- Induct on the number of stage tests accumulated so far.
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i → len (S i) (accumulatedTest κ n x j) ≤ ∑ j' ∈ Finset.range j,
      r j' + η := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add]
      exact hbase i
    | succ j ih =>
      intro hj
      have hjs : j < s := lt_of_le_of_lt (Nat.le_of_succ_le hj) i.2
      rw [accumulatedTest, dite_eq_left hjs, Finset.sum_range_succ]
      refine (hlen.inf_le _ _ _).trans ?_
      have h₁ := hlen.triangle (S i) (S ⟨j, hjs⟩) (ruleTest κ n x ⟨j, hjs⟩)
      have h₂ := hearlier i ⟨j, hjs⟩ hj
      have h₃ : r j = _ := hrj ⟨j, hjs⟩
      have h₄ := ih (by omega)
      change _ + len (S i) (ruleTest κ n x ⟨j, hjs⟩) ≤ _
      linarith
  -- Reduce the rule inequality to a scalar recurrence. The three terms
  -- in each factor test cost at most the prefix sum plus 3η. Its
  -- accompanying singleton test costs at most one more η.
  have hstep : ∀ i : Fin s, r i ≤ 8 * (k : ℝ) ^ 4 * ∑ j ∈ Finset.range i,
      r j + (32 * k ^ 4 + 1 + 1 / slack k s) * η := by
    intro i
    rw [hrj i]
    have hprefix_nonneg : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
    have hD : len (S i) (accumulatedTest κ n x i ⊓ gridTest κ n i ⊓ baseTest κ n) ≤
        ∑ j ∈ Finset.range i,
        r j + 3 * η := by
      linarith [hlen.inf_le (S i) (accumulatedTest κ n x i ⊓ gridTest κ n i) (baseTest κ n),
          hlen.inf_le (S i) (accumulatedTest κ n x i) (gridTest κ n i),
        hbase i, hgrid i, hpre i i le_rfl]
    have hlength_nonneg := hlen.nonneg (S i) (ruleTest κ n x i)
    have hsum : ((stageRule κ n x i (accumulatedTest κ n x i)).pl.map fun f =>
        dp (stageRule κ n x i (accumulatedTest κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * factorExponent k s (i + 1) (x.2.2.1 i f) := by
      simp only [stageRule, List.map_map, Function.comp_def, hdp]
      exact filter_map_sum_univ _ _
    have hrule := (hR _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)).trans (add_le_add
      (weighted_sum_le _ _ _ (∑ j ∈ Finset.range i, r j + 3 * η + η) fun f hf => by
        obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.1 hf
        refine ⟨mul_nonneg ((hfactorBounds.1 i f₀ (List.mem_filter.1 hf₀).2).trans_eq (hdp i f₀).symm)
            (le_max_left _ _),
          add_le_add hD ?_⟩
        rw [hη]
        exact length_point_le hlen hN.le (Finset.singleton_nonempty _)
          (Finset.singleton_subset_iff.2 (factor_mem_active i i f₀))
          ((add_le_add le_rfl (by linarith : 2 * e ≤ 5 * e)).trans (top i))
          fun l _ => Int.ModEq.refl _) hη.ge)
    erw [hsum] at hrule
    change (_ - stageThreshold k s (i + 1) (stageTarget x i) - 2 * e) * len (S i)
        (ruleTest κ n x i) ≤ _ at hrule
    have hlower := hfactorBounds.2.1 i
    have hupper := hfactorBounds.2.2 i
    -- The coefficient left after paying the target and 2e is at least
    -- half of stageScale times lossRate. The upper factor bound costs
    -- at most 8k⁴ times this half.
    have hc1 : stageScale k s 1 * lossRate k = 20 * (k : ℝ) ^ 2 * slack k s := by
      unfold slack; field_simp
    have hc : 20 * slack k s ≤ stageScale k s (i + 1) * lossRate k :=
      calc 20 * slack k s ≤ 20 * (k : ℝ) ^ 2 * slack k s :=
            mul_le_mul_of_nonneg_right (by nlinarith) hθ.le
        _ ≤ _ := hc1 ▸ mul_le_mul_of_nonneg_right (first_stageScale_le hk (by omega)) (lossRate_nonneg k)
    have hscale : stageScale k s (i + 1) * (k : ℝ) ^ 2 / 3 =
        stageScale k s (i + 1) * lossRate k / 2 * (8 * k ^ 4) := by
      unfold lossRate; field_simp; ring
    rw [hscale] at hupper
    generalize ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * factorExponent k s (i + 1) (x.2.2.1 i f) = S₀
      at hrule hlower hupper
    generalize len (S i) (ruleTest κ n x i) = X at hrule hlength_nonneg
    generalize ∑ j ∈ Finset.range i, r j = prefixSum at hrule hprefix_nonneg
    generalize stageScale k s (i + 1) * lossRate k = c at hc hlower hupper
    have h₁ : c / 2 * X ≤ (S₀ - stageThreshold k s (i + 1) (stageTarget x i) - 2 * e) * X :=
      mul_le_mul_of_nonneg_right (by nlinarith) hlength_nonneg
    have h₂ : S₀ * (prefixSum + 3 * η + η) ≤ c / 2 * (8 * k ^ 4) * (prefixSum + 3 * η + η) :=
      mul_le_mul_of_nonneg_right hupper (by linarith)
    have h₃ : η ≤ c / 2 * (1 / slack k s * η) := by
      rw [← mul_assoc, mul_one_div]
      exact le_mul_of_one_le_left hη_pos.le ((one_le_div hθ).2 (by linarith))
    have h₄ : X ≤ 8 * k ^ 4 * (prefixSum + 3 * η + η) + 1 / slack k s * η :=
      le_of_mul_le_mul_left (a := c / 2) (by rw [mul_add, ← mul_assoc]; linarith) (by linarith)
    linarith
  -- Sum the recurrence and remove the positive margin.
  have hB : 0 < (32 * (k : ℝ) ^ 4 + 1 + 1 / slack k s) * η := by positivity
  have htotal := partial_sums_le hr0 (by positivity) hB.le (fun j hj => hstep ⟨j, hj⟩) s le_rfl
  have one := Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_range.2 i.2)
  have last : (8 * (k : ℝ) ^ 4 + 2) ^ s * ((32 * k ^ 4 + 1 + 1 / slack k s) * η) ≤ 1 := by
    rw [← mul_assoc, hη, mul_one_div, div_le_one hsize_pos]
    exact hcost
  have := hrj i
  change len (S i) (ruleTest κ n x i) < 1
  linarith

end RationalAbcReading.Preliminary
