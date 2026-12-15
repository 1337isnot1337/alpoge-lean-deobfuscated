import RationalAbc.Product.GridTransfers

/-!
# Building the product required for terminal vanishing

Induct on the stage. The cutoff estimate treats one leaf of the rule.
For each retained factor, expand powers of the sum defining the new
stage. The factor and relation branches use their transfer estimates
directly. The branch from the old space returns to an earlier rule
after expanding about the copied coordinates.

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

-- Project 11 · P.M81211 · lines 74–75
theorem weightBelow_of_le {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}
    {K : Type} [CommRing K] {ω : ι → ℝ} {γ γ' : ℝ} {Q : WittCoordinatePolynomial K dep}
    (hQ : Q ∈ weightAtMost p dep K ω γ) (hγ : γ < γ') : Q ∈ weightBelow p dep K ω γ' :=
  mem_weightBelow_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans_lt hγ

-- Project 11 · P.M13230 · lines 12–15
variable [Parameters]

section TestInclusions
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M13230 · lines 37–65
set_option linter.unusedSectionVars false in -- Match the archive’s implicit parameter instance.
private theorem active_indicator_mono {i j : Fin s} (h : j ≤ i) (l : Slot ι κ φ s) : indicatorWeight
    (activeSlots κ j) l ≤ indicatorWeight
    (activeSlots κ i) l := by
  have sub : l ∈ activeSlots (ι := ι) (φ := φ) κ j → l ∈ activeSlots (ι := ι)
      (φ := φ) κ i := by
    simp only [activeSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases l with l | l | l | ⟨a, l⟩ | l
    exacts [id, id, id, fun h' => h'.trans h, id]
  unfold indicatorWeight
  split_ifs with h1 h2
  exacts [le_rfl, absurd (sub h1) h2, zero_le_one, le_rfl]

-- All previous rule spaces are contained in the space of the accumulated test.
private theorem earlier_rule_le {N : ℝ} {y : Vertex ι s (fullGrid ι n s k) →
    Slot ι κ φ s → ℤ}
    (x : Choices ι φ s k) (j : Fin s) {i : ℕ}
    (h : (j : ℕ) < i) : ambientConstraints p (slotDepth ι κ φ n s) N y (ruleTest κ n x j)
        ≤ ambientConstraints p (slotDepth ι κ φ n s) N y
        (accumulatedTest κ n x i) := by
  induction i, h using Nat.le_induction with
  | base =>
    rw [accumulatedTest, dite_eq_left j.2, ambientConstraints_inf]
    exact le_sup_right
  | succ i _ ih =>
    rw [accumulatedTest]
    split_ifs
    · rw [ambientConstraints_inf]
      exact le_sup_of_le_left ih
    · exact ih
end TestInclusions

-- Project 11 · P.M65210 · lines 166–168
def ProductReduction : Prop := CongruentPointMono → ProductCutoff →
    ProductWeights → RelationTransfer chosenTests →
    FactorTransfer chosenTests → CopyTransfer chosenTests → ProductExtension

-- Project 11 · P.M13230 · lines 68–291
theorem product_reduction : ProductReduction := by
  intro hcongr hcutoff hweights hrelations hfactors hcopies
      ι κ φ _ _ _ n s k hι hκ hφ hn hnk hbounds z ρ u g τ γ x p _ N y' hA hρ
      hu _ hN _ hy
  have hsk := hbounds.le
  have hk : 1 ≤ k := by omega
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hθ := positive_slack (s := s) hk
  have hslackN : 3 ≤ slack k s * N := hbounds.theta.trans (mul_le_mul_of_nonneg_left hN hθ.le)
  have hN_pos : 0 < N := (mul_pos_iff_of_pos_left hθ).1 (by linarith)
  have hq : stageCost k = k * k + k := by rw [stageCost]; ring
  have hk_square : (k : ℝ) ≤ k * k := le_mul_of_one_le_left (by linarith) hk'
  -- Set up the two weight estimates and the three transfer statements.
  obtain ⟨hlifted, hsubstitution⟩ := hweights ι κ φ n s k ρ u p hn hρ hu
  obtain ⟨r, hr⟩ : ∃ r : WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n),
    r = fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ c) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℕ → φ → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n,
    U = fun j f => liftForm p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f := ⟨_, rfl⟩
  have hY := hrelations hcongr ι κ φ n s k hι hκ hφ hn hnk hsk z ρ u p N y' hρ hy
  have hπ := hfactors hcongr ι κ φ n s k hι hκ hφ hn hnk hsk z ρ u p N y' hu hy
  have hcp := hcopies hcongr ι κ φ n s k hι hκ hφ hn hnk hsk z ρ u p N y' hy
  have hrestricted := hcutoff ι κ φ n s k hι hκ hφ hn hnk hsk g τ γ x p N hA hN
  rw [← hr] at hsubstitution hY ⊢
  rw [← hU]
  have hm : ∀ j, (stageMultiplicity k s (j + 1) N : ℝ) ≤ stageScale k s (j + 1) * N :=
      fun j =>
    Nat.floor_le (mul_pos (stageScale_succ_pos hk j) hN_pos).le
  -- Every product of new-stage elements uses at most N / 4 of the weight.
  have hquarter : ∀ (j : ℕ) (P : Fin (stageMultiplicity k s (j + 1) N) → WittCoordinatePolynomial (PrimeFieldClosure p)
      fun _ : ι => n),
      (∀ a, P a ∈ newStage p n k r τ γ U j) →
      ∏ a, embedPolynomial (κ := κ) (φ := φ) (s := s) p n (P a) ∈ weightAtMost p (slotDepth
          ι κ φ n s) _ 1 (N / 4) :=
          fun j P hP => by
    rw [← map_prod, embedPolynomial_totalWeight_iff]
    refine raise_weight_limit ?_ (power_le_weightAtMost (newStage_le_weight j) _ (product_mem_power
        hP))
    have h1 := mul_le_mul_of_nonneg_right (stageCost_mul_scale_le (s := s) hk (j + 1))
        hN_pos.le
    have h2 := mul_le_mul (hm j) (show
        (k : ℝ) ≤ stageCost k
            by linarith) (by linarith) (mul_pos (stageScale_succ_pos hk j) hN_pos).le
    linarith
  -- Relations of weight at most k become elements of weight at most k².
  have hI : relationSpace p (PrimeFieldClosure p) n k r ≤ weightAtMost p _ _ 1 (k * k) := by
    rintro _ ⟨B, hB, rfl⟩
    refine eval_mem_of_monomials (evalWitt (PrimeFieldClosure p)
        (fun _ : κ => n) r) fun a ha => raise_weight_limit ?_
        (embedPolynomial_totalWeight_iff.1 (hsubstitution a))
    exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hB.2 a ha) (by linarith)
  -- Induct in the ambient polynomial ring. Subtype membership is recovered
  -- by mem_ambientConstraints when the induction concludes.
  suffices H : ∀ (j : ℕ) (i : Fin s), (i : ℕ) = j →
      ∀ P : Fin (stageMultiplicity k s (i + 1) N) → WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n, (∀ a,
          P a ∈ newStage p n k r τ γ U i) →
      ∀ R : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s), R ∈ weightAtMost p _ _ (indicatorWeight
          (activeSlots κ i)) (stageSlack k s
          (i + 1) * N) →
        R ∈ weightAtMost p _ _ 1 (cumulativeWeight k s (i + 1) * N) →
        (∏ a, embedPolynomial (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ ambientConstraints
            p (slotDepth ι κ φ n s) N y'
            (ruleTest κ n x i) from
    fun i P hP R h1 h2 => mem_ambientConstraints.1 (H _ i rfl P hP R h1 h2)
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro i hij P hP R hR1 hRtotal
  subst hij
  have hs : 0 < s := i.pos
  have hnext_budget := mul_le_mul_of_nonneg_right (cumulativeWeight_le hk hs (show (i : ℕ) + 1 ≤ s from i.2))
      hN_pos.le
  have hbudget := mul_le_mul_of_nonneg_right (cumulativeWeight_le hk hs i.2.le) hN_pos.le
  have hqm : stageCost k * stageMultiplicity k s (i + 1) N + cumulativeWeight k s (i + 1)
      * N ≤ cumulativeWeight k s i * N := by
    have := mul_le_mul_of_nonneg_left (hm i) (stageCost_pos hk).le
    rw [cumulativeWeight_step i.2]
    linarith
  -- First check the outer truncation and the restricted-weight leaf.
  have htruncated : (∏ a, embedPolynomial (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈ truncatedSpace p
      (slotDepth ι κ φ n s)
      (PrimeFieldClosure p) N :=
    weightBelow_of_le (Membership.mul_mem_weightAtMost (hquarter i P hP) hRtotal) (by linarith)
  refine mem_ambient_joinList (mem_ambientConstraints.2 ⟨htruncated, hrestricted i _ P (hm i)
      (fun a => (hP a).1) R hR1⟩) fun w hw => ?_
  -- It remains to handle each selected factor separately.
  obtain ⟨pl, hretained, rfl⟩ := List.mem_map.1 hw
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hretained
  obtain ⟨hexponent, hg_pos⟩ := hA.1 i f (List.mem_filter.1 hf).2
  have hg_le : g i f ≤ k := hexponent ▸ Nat.lt_succ_iff.1 (x.2.2.1 i f).2
  have hg_one : (1 : ℝ) ≤ g i f := Nat.one_le_cast.2 hg_pos
  have hg_real : (g i f : ℝ) ≤ k := Nat.cast_le.2 hg_le
  show _ ∈ ambientConstraints p (slotDepth ι κ φ n s) N y' (((accumulatedTest κ n x i ⊓
      gridTest κ n i) ⊓ baseTest κ n) ⊓
    .atom (.atPoint (.inl ()) {.inr (.inr (.inl (i, f)))} (factorExponent k s (i + 1) (x.2.2.1 i
        f) + slack k s)))
  rw [ambientConstraints_inf, ambientConstraints_inf, ambientConstraints_inf, hexponent]
  -- Name the sum of the four test spaces. The previous stage, grid, base
  -- and singleton tests can each put a term in this sum.
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀, Z₀ = ambientConstraints p (slotDepth ι κ φ n s) N y'
      (accumulatedTest κ n x i) ⊔ ambientConstraints p
      (slotDepth ι κ φ n s) N y' (gridTest κ n i) ⊔
    ambientConstraints p (slotDepth ι κ φ n s) N y' (baseTest κ n) ⊔
        ambientConstraints p (slotDepth ι κ φ n s) N y'
      (.atom (.atPoint (.inl ()) {.inr (.inr (.inl (i, f)))} (factorExponent k s (i + 1) (g i f) +
          slack k s))) := ⟨_,
          rfl⟩
  have hprevious_le : ambientConstraints p (slotDepth ι κ φ n s) N y' (accumulatedTest κ n x i) ≤ Z₀ :=
    hZ₀ ▸ le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  have hgrid_le : ambientConstraints p (slotDepth ι κ φ n s) N y' (gridTest κ n i) ≤ Z₀ := hZ₀ ▸
      le_sup_of_le_left
      (le_sup_of_le_left le_sup_right)
  have hbase_le : ambientConstraints p (slotDepth ι κ φ n s) N y' (baseTest κ n) ≤
      Z₀ := hZ₀ ▸ le_sup_of_le_left le_sup_right
  have hsingleton_le : ambientConstraints p (slotDepth ι κ φ n s) N y'
      (.atom (.atPoint (.inl ()) {.inr (.inr (.inl (i, f)))} (factorExponent k s (i + 1)
          (g i f) + slack k s))) ≤ Z₀ := hZ₀ ▸ le_sup_right
  rw [← hZ₀]
  -- Pull the target back under embedding followed by multiplication by R.
  obtain ⟨Z, hZ⟩ : ∃ Z : Submodule (PrimeFieldClosure p) (WittCoordinatePolynomial (PrimeFieldClosure p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ embedPolynomial (κ := κ) (φ := φ) (s := s) p n X * R ∈ Z₀ :=
    ⟨Z₀.comap (LinearMap.mulRight _ R ∘ₗ (embedPolynomial (κ := κ) (φ := φ) (s := s) p
        n).toLinearMap),
        fun _ => Iff.rfl⟩
  rw [← map_prod, ← hZ]
  -- Reserve b factors for relations and c for the earlier spaces.
  -- E is what remains for the current factor.
  obtain ⟨b, hb⟩ : ∃ b, b = ⌊3 * slack k s * N⌋₊ + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + ∑ a ∈ Finset.range i, stageMultiplicity k s (a + 1) N := ⟨_, rfl⟩
  have hb_lower : 3 * slack k s * N < b :=
      by rw [hb]; push_cast; exact Nat.lt_floor_add_one _
  have hb_upper : (b : ℝ) ≤ 3 * slack k s * N + 1 := by
    rw [hb]; push_cast; linarith [Nat.floor_le (show 0 ≤ 3 * slack k s * N by positivity)]
  have hc_upper : (c : ℝ) ≤ 1 + 2 * stageScale k s i * N := by
    have h1 := mul_le_mul_of_nonneg_right (sum_stageScale_le hk i.2.le) hN_pos.le
    have h2 := Finset.sum_le_sum fun a (_ : a ∈ Finset.range i) => hm a
    rw [Finset.sum_mul] at h1
    rw [hc]; push_cast; linarith
  have m1 : stageScale k s (i + 1) * N < stageMultiplicity k s (i + 1) N + 1 :=
      Nat.lt_floor_add_one _
  have s1 := stageScale_growth hk i.2
  have s2 := stageScale_succ_lower hk i.2
  have hgrowth := mul_le_mul_of_nonneg_right s1 hN_pos.le
  have hslack_scale := mul_le_mul_of_nonneg_right s2 hN_pos.le
  obtain ⟨E, hE⟩ : ∃ E, stageMultiplicity k s (i + 1) N = E + b + c := by
    have : b + c ≤ stageMultiplicity k s (i + 1) N := by
      have : ((b + c : ℕ) : ℝ) ≤ stageMultiplicity k s (i + 1) N := by push_cast; linarith
      exact_mod_cast this
    exact ⟨stageMultiplicity k s (i + 1) N - (b + c), by omega⟩
  have hsplit : (stageMultiplicity k s (i + 1) N : ℝ) = E + b + c := by exact_mod_cast hE
  have hE_nonneg : (0 : ℝ) ≤ E := Nat.cast_nonneg _
  have hb_nonneg : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  rw [hsplit, hq] at hqm
  have hle : ((Submodule.span _
      {U i f} ⊔ relationSpace p _ n k r ⊔ nullFiltration p _ n k r τ γ U i) * weightAtMost p _ _ 1 k) ^
      stageMultiplicity k s (i + 1) N ≤ Z := by
    rw [hE]
    refine split_three_powers (y := k * k) ?_ hI ((filtration_le_weight i).trans
        (raise_weight_limit hk_square)) ?_ ?_ ?_
    · rw [Submodule.span_singleton_le_iff_mem, hU]
      exact raise_weight_limit (mul_le_mul_of_nonneg_right hg_real
          (by linarith)) (pow_mem_weightAtMost (embedPolynomial_totalWeight_iff.1 (hlifted i i.2 f)) _)
    -- The lifted factor branch. Its power exceeds the singleton threshold.
    · rw [Submodule.span_pow, Set.singleton_pow, Submodule.mul_le]
      intro a ha C hC
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 ha
      rw [smul_mul_assoc]
      refine Z.smul_mem t ((hZ _).2 ?_)
      have hg : factorExponent k s (i + 1) (g i f) = g i f * (stageScale k s
          (i + 1) - 2 * stageScale k s i - 4 * slack k s) - 4 *
              slack k s := by
        rw [factorExponent, rawExponent, Nat.add_sub_cancel]
        refine max_eq_right ?_
        have := le_mul_of_one_le_left (show 0 ≤ stageScale k s
            (i + 1) - 2 * stageScale k s i - 4 * slack k s by linarith) hg_one
        linarith
      have := mem_ambientConstraints.2 (hπ i f (factorExponent k s (i + 1) (g i f)) (g i f *
          E) _ _ (le_max_left _ _) (by
        have h1 : (stageScale k s (i + 1) - 2 * stageScale k s i - 4 *
            slack k s) * N ≤ E := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ g i f)
        rw [hg]; push_cast; linarith) (Membership.mul_mem_weightAtMost (embedPolynomial_totalWeight_iff.2 hC) hRtotal) (by
        have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hg_real hE_nonneg)
            (by linarith : (0 : ℝ) ≤ k)
        push_cast; linarith))
      rw [ambientConstraints_inf] at this
      rw [hU, map_mul, ← pow_mul, map_pow, mul_assoc]
      exact sup_le hgrid_le hsingleton_le this
    -- The relation branch. Expand into monomials before applying the transfer.
    · rw [relationSpace, ← Submodule.map_pow, Submodule.mul_le]
      rintro _ ⟨B, hB, rfl⟩ C hC
      refine eval_mem_of_monomials (evalWitt (PrimeFieldClosure p) (fun _ : κ => n) r) (Z := Z.comap
          (LinearMap.mulRight _ C))
        fun a ha => (hZ _).2 ?_
      have h1 := mem_weightAtLeast_iff.1 (power_le_weightAtLeast inf_le_left b hB) a ha
      have h2 := mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 (power_le_weightAtMost inf_le_right b hB) a
          ha)
          (by linarith : (0 : ℝ) ≤ k)
      have := mem_ambientConstraints.2 (hY i a _ _
          (by linarith) (Membership.mul_mem_weightAtMost (embedPolynomial_totalWeight_iff.2 hC) hRtotal) (by push_cast; linarith))
      rw [ambientConstraints_inf] at this
      rw [LinearMap.mulRight_apply, map_mul, mul_assoc]
      exact sup_le hgrid_le hbase_le this
    -- The old-space branch. Select an earlier stage with sufficiently many
    -- terms. A Taylor expansion leaves a grid remainder and terms to which
    -- the induction hypothesis applies.
    · rw [hc]
      refine filtration_power_le
          (fun a => stageMultiplicity k s (a + 1) N) i _ fun j hj => ?_
      rw [← hc, Submodule.mul_le]
      intro a ha C hC
      refine power_le_of_products (Z := Z.comap (LinearMap.mulRight _ C))
          (fun P' hP' => (hZ _).2 ?_) ha
      have hC' : C ∈ weightAtMost p _ _ 1 ((k * k + k) * (E + b + c)) := by
        refine raise_weight_limit ?_ hC
        have := mul_le_mul_of_nonneg_left hk_square c0
        push_cast; linarith
      obtain ⟨S, hS, hΓ⟩ := hcp i C _ _ _
          (by omega) hC' (Membership.mul_mem_weightAtMost (hquarter j P' hP') hRtotal) (by linarith)
      rw [LinearMap.mulRight_apply, map_mul, map_prod, mul_comm _ (embedPolynomial p n C),
          mul_assoc]
      refine (Submodule.sub_mem_iff_left _ (Z₀.sum_mem
          fun J hJ => ?_)).1 (hgrid_le (mem_ambientConstraints.2 hΓ))
      have hjs : j < s := hj.trans i.2
      rw [mul_left_comm]
      -- Check the two budgets for the multiplier at the earlier stage.
      refine hprevious_le (earlier_rule_le x ⟨j, hjs⟩ hj (ih j hj ⟨j, hjs⟩ rfl P' hP' _ ?_ ?_))
      · have h1 : R ∈ weightAtMost p _ _ (indicatorWeight (activeSlots κ (⟨j, hjs⟩ : Fin s))) (stageSlack
          k s (i + 1) * N) :=
          mem_weightAtMost_iff.2 fun a ha =>
          (Membership.indexWeight_mono (active_indicator_mono (show (⟨j, hjs⟩ : Fin s) ≤ i from hj.le)) a).trans
              (mem_weightAtMost_iff.1 hR1 a ha)
        refine raise_weight_limit ?_ (Membership.mul_mem_weightAtMost ((hS J hJ).2.2 ⟨j, hjs⟩ hj) h1)
        have := mul_le_mul_of_nonneg_right (stageSlack_step hk (show j + 1 < i + 1
            by omega) i.2) hN_pos.le
        show _ ≤ stageSlack k s (j + 1) * N
        linarith
      · refine raise_weight_limit ?_ (Membership.mul_mem_weightAtMost (hS J hJ).2.1 hRtotal)
        have := mul_le_mul_of_nonneg_right (cumulativeWeight_antitone hk (show j + 1 ≤ i from hj)
            i.2.le) hN_pos.le
        show _ ≤ cumulativeWeight k s (j + 1) * N
        linarith
  exact hle (product_mem_power fun a => (Submodule.mem_iInf _).1 (hP a).2 f)

-- Project 11 · P.M86123 · lines 97–100 · adapted
-- The only inputs left in this product argument are on the full grid.
theorem product_extension (relations : RelationTransfer fullTests)
    (factors : FactorTransfer fullTests) (copies : CopyTransfer fullTests) : ProductExtension :=
  product_reduction congruent_point_mono product_cutoff product_weights
    (restrict_relations relations) (restrict_factors factors) (restrict_copies copies)

omit [Parameters] in
theorem terminal_of_transfers (relations : RelationTransfer fullTests)
    (factors : FactorTransfer fullTests) (copies : CopyTransfer fullTests) : TerminalReduction := by
  apply terminal_reduction
  intro _
  exact product_extension relations factors copies

end RationalAbcReading.Preliminary
