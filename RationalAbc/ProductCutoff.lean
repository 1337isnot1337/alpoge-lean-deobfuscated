import RationalAbc.TerminalReduction

/-!
# The strict cutoff for products of embedded polynomials

A monomial of initial total weight at most k gains at most twice
the loss rate when its weights are discretized. The chosen target
absorbs that gain. On multiplying by the auxiliary polynomial we
spend the stage slack and retain the original slack as a strict margin.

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

section
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K dep}

-- Project 11 · P.M28137 · lines 127–134
theorem pow_mem_weightAtMost (h : Q ∈ weightAtMost p dep K ω γ) (k : ℕ) : Q ^ k ∈ weightAtMost p dep K ω (k * γ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact mem_weightAtMost_iff.2 fun a ha => (Membership.weight_of_one ha).le
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact Membership.mul_mem_weightAtMost ih h

end

variable [Parameters]

-- Project 11 · P.M65210 · lines 151–164
def ProductCutoff : Prop := ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (g : ℕ → φ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : Choices ι φ s k) (p : ℕ) [Fact p.Prime]
      (N : ℝ),
    Approximates x g τ γ → (Parameters.sz k : ℝ) ≤ N → ∀ (i : Fin s) (m : ℕ) (P : Fin m → WittCoordinatePolynomial (PrimeFieldClosure p)
        (fun _ : ι => n)),
    (m : ℝ) ≤ stageScale k s (i + 1) * N → (∀ a, P a ∈ weightAtMost p _ _ 1 k ⊓ weightAtMost p _ _ τ (γ i)) →
    ∀ R : WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s), R ∈ weightAtMost p _ _ (indicatorWeight
        (activeSlots κ i)) (stageSlack k s
        (i + 1) * N) →
      (∏ a, embedPolynomial (κ := κ) (φ := φ) (s := s) p n (P a)) * R ∈
        weightBelow p (slotDepth ι κ φ n s) (PrimeFieldClosure p)
                (fun l => (restrictedWeight κ x i l : ℝ)) (stageThreshold k s
                (i + 1) (stageTarget x i) * N)

-- Project 11 · P.M92240 · lines 12–29
section arith

private theorem size_ge_two (k : ℕ) : 2 ≤ Parameters.sz k := by have := Parameters.size_lower k; omega

private theorem size_ge_cubic (k : ℕ) : 36 * k ^ 3 ≤ Parameters.sz k := by have := Parameters.size_lower k; omega

private theorem cutoff_size_pos (k : ℕ) : (0 : ℝ) < Parameters.sz k := by
  have := size_ge_two k
  exact_mod_cast (show 0 < Parameters.sz k by omega)

private theorem rounding_cost_le_lossRate {k : ℕ} (hk : 0 < k) : (3 * k : ℝ) / Parameters.sz k ≤ lossRate k := by
  have hR : (36 * (k : ℝ) ^ 3) ≤ Parameters.sz k := by exact_mod_cast size_ge_cubic k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsize_pos := cutoff_size_pos k
  have hden_pos : (0 : ℝ) < 12 * (k : ℝ) ^ 2 := by positivity
  rw [lossRate, div_le_div_iff₀ hsize_pos hden_pos]
  nlinarith

end arith

-- Project 11 · P.M92240 · lines 44–45
section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

-- Project 11 · P.M92240 · lines 65–135 · adapted
-- The slot bound comes from slot_weight_le_one, which is independent of depth.
private theorem restrictedWeight_inl (x : Choices ι φ s k) (i : Fin s) (l : ι) : (restrictedWeight κ x i
    (.inl l) : ℝ) = variableWeight x l := by
  have hT : (Sum.inl l : Slot ι κ φ s) ∈ activeSlots κ i :=
      by simp [activeSlots]
  simp only [restrictedWeight, hT, ↓reduceIte]
  rfl

private theorem restrictedWeight_le_indicator (hk : 1 ≤ k) (x : Choices ι φ s k) (i : Fin s) (l : Slot ι κ φ s) :
    (restrictedWeight κ x i l : ℝ) ≤ indicatorWeight (activeSlots κ i) l := by
  by_cases h : l ∈ activeSlots κ i
  · simp only [restrictedWeight, indicatorWeight, h, ↓reduceIte]
    have hw : slotWeight x l ≤ 1 := slot_weight_le_one ι κ φ 1 s k x hk l
    exact_mod_cast hw
  · simp [restrictedWeight, indicatorWeight, h]

-- Adding the same cost to each variable charges the total weight.
omit [Parameters]
private theorem indexWeight_shift {ι' : Type} {dep : ι' → ℕ} (τ : ι' → ℝ) (c : ℝ) (b : WittMultiIndex dep) :
    indexWeight p (fun l => τ l + c) b = indexWeight p τ b + c * indexWeight p 1 b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb =>
    rw [indexWeight_add, indexWeight_add, indexWeight_add, ha, hb]; ring
  | single v e =>
    simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply]; ring

omit [Fact p.Prime] [Fintype ι] [Fintype κ] [Fintype φ] in
theorem originalCoordinate_injective : Function.Injective (originalCoordinate (ι := ι) (κ := κ) (φ := φ)
    (s := s) n) :=
    by
  intro v w h
  have h' := congrArg (fun u : WittCoordIdx (slotDepth ι κ φ n s) => u.1) h
  simp only [originalCoordinate, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

-- Embedding only changes the slot label. It preserves the depth and digit.
omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem indexWeight_originalCoordinate (ω : Slot ι κ φ s → ℝ) (b : WittMultiIndex (fun _ : ι => n)) :
    indexWeight p ω (Finsupp.mapDomain (originalCoordinate (κ := κ) (φ := φ) (s := s) n) b) =
      indexWeight p (fun l => ω (.inl l)) b := by
  induction b using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [Finsupp.mapDomain_add, indexWeight_add, indexWeight_add, ha, hb]
  | single v e =>
    rw [Finsupp.mapDomain_single]
    simp only [indexWeight, Finsupp.weight_single]
    rfl

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem embedPolynomial_weight {ω : Slot ι κ φ s → ℝ} {γ : ℝ} {P : WittCoordinatePolynomial (PrimeFieldClosure p)
    (fun _ : ι => n)}
    (h : P ∈ weightAtMost p _ (PrimeFieldClosure p) (fun l => ω (.inl l)) γ) :
    embedPolynomial (κ := κ) (φ := φ) (s := s) p n P ∈ weightAtMost p (slotDepth ι κ φ n s)
        (PrimeFieldClosure p) ω γ := by
  classical
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  change a ∈ (rename (originalCoordinate (κ := κ) (φ := φ) (s := s) n) P).support at ha
  rw [support_rename_of_injective originalCoordinate_injective] at ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
  rw [indexWeight_originalCoordinate]
  exact mem_weightAtMost_iff.1 h b hb

-- This includes the empty product, whose only possible weight is zero.
private theorem prod_mem_weightAtMost {K : Type} [CommRing K] {ι' : Type} {dep : ι' → ℕ} {ω : ι' → ℝ}
    {γ : ℝ} :
    ∀ (m : ℕ) (Q : Fin m → WittCoordinatePolynomial K dep), (∀ a, Q a ∈ weightAtMost p dep K ω γ) → ∏ a, Q a ∈ weightAtMost p dep K ω (m * γ)
  | 0, Q, _ => by
    rw [Fin.prod_univ_zero]
    simpa using pow_mem_weightAtMost (Submodule.zero_mem (weightAtMost p dep K ω γ)) 0
  | m + 1, Q, h => by
    rw [Fin.prod_univ_succ]
    have hh := Membership.mul_mem_weightAtMost (h 0) (prod_mem_weightAtMost m (fun a => Q a.succ) fun a => h a.succ)
    have e : ((m + 1 : ℕ) : ℝ) * γ = γ + m * γ := by push_cast; ring
    rw [e]
    exact hh

end

-- Project 11 · P.M92240 · lines 137–182 · adapted
-- Use the previously established positivity of slack.
theorem product_cutoff : ProductCutoff := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk g τ γ x p _ N happrox hN i m P hm hP R hR
  have hk : 0 < k := lt_of_lt_of_le hn hnk
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨-, hfτ, htarget⟩ := happrox
  have htarget_nonneg : 0 ≤ stageTarget x i := by unfold stageTarget; positivity
  have hround := rounding_cost_le_lossRate hk
  have he : 0 ≤ lossRate k := by unfold lossRate; positivity
  -- Treat each factor before multiplying, to charge the rounding error
  -- against its original bound k.
  have hfac : ∀ a, embedPolynomial (κ := κ) (φ := φ) (s := s) p n (P a) ∈
      weightAtMost p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (fun l => (restrictedWeight κ x i l : ℝ))
              (stageTarget x i) := by
    intro a
    apply embedPolynomial_weight
    refine mem_weightAtMost_iff.2 fun b hb => ?_
    have h1 : indexWeight p 1 b ≤ k := mem_weightAtMost_iff.1 (hP a).1 b hb
    have h2 : indexWeight p τ b ≤ γ i := mem_weightAtMost_iff.1 (hP a).2 b hb
    have hc : 0 ≤ lossRate k / k + 3 / Parameters.sz k :=
        by unfold lossRate; positivity
    have h3 : (lossRate k / k + 3 / Parameters.sz k) * indexWeight p 1 b ≤ (lossRate k / k +
        3 / Parameters.sz k) * k :=
      mul_le_mul_of_nonneg_left h1 hc
    have hloss_cancel : lossRate k / k * k = lossRate k := by field_simp
    have hround_eq : 3 / (Parameters.sz k : ℝ) * k = 3 * k / Parameters.sz k := by ring
    have h4 : (lossRate k / k + 3 / Parameters.sz k) * k = lossRate k + 3 * k /
        Parameters.sz k := by rw [add_mul, hloss_cancel, hround_eq]
    have h5 := htarget i
    have key : indexWeight p
        (fun l => τ l + (lossRate k / k + 3 / Parameters.sz k)) b ≤ stageTarget x i := by
      rw [indexWeight_shift]
      linarith
    refine (Membership.indexWeight_mono (fun l => ?_) b).trans key
    show (restrictedWeight κ x i (.inl l) : ℝ) ≤ _
    rw [restrictedWeight_inl]
    linarith [(hfτ l).2]
  -- The multiplier is bounded with the indicator weight. Its restricted
  -- weight can only be smaller, and the final slack gives strictness.
  have hprod := prod_mem_weightAtMost m
      (fun a => embedPolynomial (κ := κ) (φ := φ) (s := s) p n (P a)) hfac
  have hR' := Membership.relax_weight_bound (restrictedWeight_le_indicator (κ := κ) hk x i) le_rfl hR
  have hmul := Membership.mul_mem_weightAtMost hprod hR'
  have hθ := slack_pos k s hk
  have hN_pos : 0 < N := lt_of_lt_of_le (cutoff_size_pos k) hN
  have hscale := mul_le_mul_of_nonneg_right hm htarget_nonneg
  have hslack_pos := mul_pos hθ hN_pos
  refine mem_weightBelow_iff.2 fun a ha => ?_
  have hd := mem_weightAtMost_iff.1 hmul a ha
  unfold stageThreshold
  nlinarith

end RationalAbcReading.Preliminary
