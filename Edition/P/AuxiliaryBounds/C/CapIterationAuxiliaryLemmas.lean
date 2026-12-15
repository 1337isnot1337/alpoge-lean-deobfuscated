/- Reading edition
Collects slot-index injectivity facts, telescoping and coordinate-swap inequalities, grid
scale bounds, and an existence statement for constants driving the cap iteration under a
band approximation hypothesis.
-/

module
public import P.AuxiliaryBounds.C.CapPairingAndErrorBudget
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.P.PrimePowerSingleRectangleChange
public import P.AuxiliaryBounds.S.SphereCapStageModuliAndGridExtension
public import P.AuxiliaryBounds.B.BandApproximantThresholdAssembly
public import P.AuxiliaryBounds.R.ResidueDegreeLowerBound
public import P.AuxiliaryBounds.D.DigitCombinationsAndWeightedDigitSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ZeroEstimates.Field.Quantitative2.LowerBound.CapIteration
open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem slotIndex_coord_inj {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (h : (copyIndex3 p j α : CopyIndex2 κ Ps n) = copyIndex3 p j' α') : α = α' := by
  unfold copyIndex3 at h
  split_ifs at h <;> simp_all

theorem slotIndex_of_ne_zero {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≠ 0) (α : κ) :
    (copyIndex3 p j α : CopyIndex2 κ Ps n) =
      Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := if_neg hj

theorem slotIndex_ne_succ {κ : Type} {Ps : Finset (Place2 L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≤ 2 * n) (α : κ) :
    (copyIndex3 p j α : CopyIndex2 κ Ps n) ≠ copyIndex3 p (j + 1) α := by
  intro h
  rw [slotIndex_of_ne_zero p (Nat.succ_ne_zero j)] at h
  by_cases h0 : j = 0
  · subst h0
    simp [copyIndex3] at h
  · rw [slotIndex_of_ne_zero p h0] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem le_add_card_mul_of_swaps {κ ν : Type} [Fintype κ] [DecidableEq κ] (F : (κ → ν) → ℝ) (a b : κ → ν) (ε : ℝ)
    (h : ∀ (M : Finset κ) (α₀ : κ), α₀ ∉ M →
      F (fun α => if α ∈ M then b α else a α) ≤
        F (Function.update (fun α => if α ∈ M then b α else a α) α₀ (b α₀)) + ε) :
    F a ≤ F b + Fintype.card κ * ε := by
  have key : ∀ M : Finset κ, F a ≤ F (fun α => if α ∈ M then b α else a α) + M.card * ε := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert x M hx ih =>
      have h1 := h M x hx
      have e : Function.update (fun α => if α ∈ M then b α else a α) x (b x) =
          fun α => if α ∈ insert x M then b α else a α := by
        funext α
        by_cases hα : α = x
        · subst hα; simp
        · simp [Function.update, hα]
      rw [e] at h1
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have := key Finset.univ
  simpa using this

theorem telescope_le_add_mul (G : ℕ → ℝ) (n k : ℕ) (ε : ℝ) (h : ∀ j, n ≤ j → j < n + k → G j ≤ G (j + 1) + ε) :
    G n ≤ G (n + k) + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (n + k) (by omega) (by omega)
    show G n ≤ G (n + k + 1) + ((k + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

theorem pow_mul_exp_le_half (β η a t P : ℝ) (f : ℕ) (hβ : 0 < β) (hf : 1 ≤ f) (hP : 0 < P)
    (hSixteenLe : 16 * Real.exp ((t - a) * η) ≤ P) :
    P ^ (f - 1) * (β * Real.exp (t * η)) ≤ P ^ f * (β * Real.exp (a * η)) / 2 := by
  have hA : 0 ≤ P ^ (f - 1) * (β * Real.exp (a * η)) := by positivity
  have he : Real.exp (t * η) = Real.exp (a * η) * Real.exp ((t - a) * η) := by
    rw [← Real.exp_add]; ring_nf
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  rw [he, hPf]
  have h2 : Real.exp ((t - a) * η) ≤ P / 2 := by linarith [Real.exp_pos ((t - a) * η)]
  calc P ^ (f - 1) * (β * (Real.exp (a * η) * Real.exp ((t - a) * η)))
      = (P ^ (f - 1) * (β * Real.exp (a * η))) * Real.exp ((t - a) * η) := by ring
    _ ≤ (P ^ (f - 1) * (β * Real.exp (a * η))) * (P / 2) := mul_le_mul_of_nonneg_left h2 hA
    _ = P ^ (f - 1) * P * (β * Real.exp (a * η)) / 2 := by ring

theorem pow_mul_le_half (x y P : ℝ) (f : ℕ) (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  have hq : 0 ≤ P ^ (f - 1) := by positivity
  have h' : 4 * x ≤ y * P := by rwa [div_le_iff₀ hP] at h
  rw [hPf]
  nlinarith [mul_le_mul_of_nonneg_left h' hq, mul_nonneg hq hx]

theorem grid_value_mono (g : ExtendedGridPoint) {i i' : ℕ} (h : i ≤ i') : gridValue g i ≤ gridValue g i' := by
  unfold gridValue
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) g.eta_pos.le)) g.beta_pos.le

theorem beta_le_gridScale (g : ExtendedGridPoint) (i : ℕ) : g.β ≤ gridValue g i := by
  have := grid_value_mono g (Nat.zero_le i)
  simpa [gridValue] using this

theorem exp_neg_mul_gridScale_succ (g : ExtendedGridPoint) (i : ℕ) : Real.exp (-g.η) * gridValue g (i + 1) = gridValue g i := by
  unfold gridValue
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

end ZeroEstimates.Field.Quantitative2.LowerBound.CapIteration

namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_cap_iteration_constants (hH : BandApproximantExists L) : ∃ cMin2 : ℕ, 10 ≤ cMin2 ∧ ∀ c₂ : ℕ, cMin2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
      σ ≠ 1 →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero; ∀ p (hp : p ∈ Ps),
      pairing2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints))
               (w.restrictValue p ((U.ctx p hp).U.sumAdmissibleExtensions _ ((U.ctx p hp).extension_of_admissible_moduli fun α => (U.contextCondition p hp).2 _)
                 fun α => U.lv.copyPoints (copyIndex3 ⟨p, hp⟩ sc.n α))) ≤
        pairing2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints))
          (w.restrictValue p ((U.ctx p hp).U.sumAdmissibleExtensions _ ((U.ctx p hp).extension_of_admissible_moduli fun α => (U.contextCondition p hp).2 _)
            fun α => U.lv.copyPoints (copyIndex3 ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by

  obtain ⟨boundA, hBoundALower, hA⟩ := exists_single_rectangle_change_bound hH
  obtain ⟨boundB, hBoundBLower, hB⟩ := single_rectangle_change_of_graded hH
  refine ⟨max boundA boundB, le_trans (by norm_num) (le_trans hBoundALower (le_max_left _ _)), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨c1, h1⟩ := eventually_stage_context_condition (L := L) c₂ cF
  obtain ⟨c2, h2⟩ := eventually_stage_modulus_bound (L := L) c₂ cF
  obtain ⟨thresholdThree, h3⟩ := eventually_stage_relations (L := L) c₂ cF
  obtain ⟨thresholdFour, h4⟩ := BandApproximantAssembly.exists_threshold_of_band_approximant hH c₂ cF
  refine ⟨max (max c1 c2) (max thresholdThree thresholdFour), ?_⟩
  intro c hc w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.modulusNeZero
  have hc1 : c1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hSecondThresholdLe : c2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : thresholdThree ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hFourthThresholdLe : thresholdFour ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hUniformResult := h4 c hFourthThresholdLe w sc g σ κ iA tA S q J Θ X V Ps s hyp U
  have hPrimeContext := U.contextCondition p hp
  have hCtxIAEq : (U.ctx p hp).iA = iA := U.hIndexEq16 p hp
  have hPrimeResult := h3 c hc3 w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp hσ
  have hn1 : 1 ≤ sc.n := sc.one_le_n
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hExpKEtaLeT : Real.exp (g.K * g.η) ≤ sc.T := hyp.hGood14.1.2.2.1
  have hf := ResidueDegreeBounds.one_le_residue_degree p
  have hPrimeCastPos : (0 : ℝ) < underlyingPrime p := by exact_mod_cast p.1.P.2.pos
  have hOneLePrimePow : (1 : ℝ) ≤ residuePrimePower p := one_le_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le)
  have hunif : Uniform2 (fun o γ => U.lv.copyPoints γ o) := (AuxiliaryTheory.PrimeCoordinates.DigitPartitions.nondegenerate_prod_components_indep U.lv.nondegenerate).1
  have hε : sc.T ^ (-30 : ℤ) = (sc.T ^ 30)⁻¹ := by rw [zpow_neg]; norm_cast
  have hForNonzeroK : ∀ k, k ≠ 0 → k ≤ 2 * sc.n + 1 → ∀ α,
      (U.ctx p hp).IsAdmissibleModulus4 (copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ k α)) := by
    intro k hk _ α
    rw [CapIteration.slotIndex_of_ne_zero _ hk]
    exact h1 c hc1 w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α _
  have hIndexedBound : ∀ i, i ≤ g.K → gridValue g i ≤ g.β * sc.T ^ 2 := by
    intro i hi
    unfold gridValue
    refine mul_le_mul_of_nonneg_left ?_ g.beta_pos.le
    calc Real.exp (i * g.η) ≤ Real.exp (g.K * g.η) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) g.eta_pos.le)
      _ ≤ sc.T := hExpKEtaLeT
      _ ≤ sc.T ^ 2 := by nlinarith
  have hSixteenLe : ∀ α : κ, (16 : ℝ) ≤ underlyingPrime p := by
    intro α
    have h := (hyp.primeDivisors p hp).2.2.2 α
    have : (1 : ℝ) ≤ Real.exp ((tA α - iA α : ℝ) * g.η) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles α).1)) g.eta_pos.le)
    linarith
  let F : (κ → CopyIndex2 κ Ps sc.n) → ℝ := fun pos =>
    pairing2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints))
      (w.restrictValue p ((U.ctx p hp).U.sumAdmissibleExtensions (fun α => copyModulus (Ps := Ps) g sc.T sc.n q (pos α))
        ((U.ctx p hp).extension_of_admissible_moduli fun α => hPrimeContext.2 (pos α)) fun α => U.lv.copyPoints (pos α)))
  have hForUpperRange : ∀ j, sc.n ≤ j → j < sc.n + (sc.n + 1) →
      F (fun α => copyIndex3 ⟨p, hp⟩ j α) ≤
        F (fun α => copyIndex3 ⟨p, hp⟩ (j + 1) α) + Fintype.card κ * (sc.T ^ 30)⁻¹ := by
    intro j hj1 hj2
    apply CapIteration.le_add_card_mul_of_swaps
    intro M α₀ hα₀
    have hj0 : j ≠ 0 := by omega
    have hxy := CapIteration.slotIndex_ne_succ (κ := κ) (Ps := Ps) (n := sc.n) ⟨p, hp⟩
      (by omega : j ≤ 2 * sc.n) α₀
    have hinj : Function.Injective (fun α => if α ∈ M then copyIndex3 ⟨p, hp⟩ (j + 1) α
        else (copyIndex3 ⟨p, hp⟩ j α : CopyIndex2 κ Ps sc.n)) := by
      intro α α' h
      simp only at h
      split_ifs at h <;> exact CapIteration.slotIndex_coord_inj _ h
    have hy : (copyIndex3 ⟨p, hp⟩ (j + 1) α₀ : CopyIndex2 κ Ps sc.n) ∉ Set.range (fun α => if α ∈ M then
        copyIndex3 ⟨p, hp⟩ (j + 1) α else (copyIndex3 ⟨p, hp⟩ j α : CopyIndex2 κ Ps sc.n)) := by
      rintro ⟨α, hα⟩
      have e : α = α₀ := by
        simp only at hα
        split_ifs at hα <;> exact CapIteration.slotIndex_coord_inj _ hα
      subst e
      simp only [hα₀, if_false] at hα
      exact hxy hα
    have hpos : (fun α => if α ∈ M then copyIndex3 ⟨p, hp⟩ (j + 1) α
        else (copyIndex3 ⟨p, hp⟩ j α : CopyIndex2 κ Ps sc.n)) α₀ = copyIndex3 ⟨p, hp⟩ j α₀ := by
      simp [hα₀]
    have hCtxForAllAlpha : ∀ α, (U.ctx p hp).IsAdmissibleModulus4 (copyModulus (Ps := Ps) g sc.T sc.n q ((fun α => if α ∈ M then
        copyIndex3 ⟨p, hp⟩ (j + 1) α else (copyIndex3 ⟨p, hp⟩ j α : CopyIndex2 κ Ps sc.n)) α)) := by
      intro α
      simp only
      split_ifs
      · exact hForNonzeroK (j + 1) (by omega) (by omega) α
      · exact hForNonzeroK j hj0 (by omega) α
    have hΓ : (copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        copyModulus (Ps := Ps) g sc.T sc.n q (copyIndex3 ⟨p, hp⟩ j α₀) := by
      exact_mod_cast h2 c hSecondThresholdLe w sc g σ κ iA tA S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have hCoeffSupport : ∀ m μ, (interiorBandProfile (extendedGrid g sc.T) ((U.ctx p hp).iA α₀) (residuePrimePower p) m μ : ℝ) ≠ 0 →
        gridValue g (iA α₀ + 1) ≤ μ ∧ μ ≤ gridValue g (iA α₀) * residuePrimePower p * Real.exp (-g.η) := by
      intro m μ hm
      have hP := (interior_band_profile_bounds (extendedGrid g sc.T) ((U.ctx p hp).iA α₀) hOneLePrimePow).2.2.2 m μ
        (fun h => hm (by rw [h, NNReal.coe_zero]))
      rw [hCtxIAEq] at hP
      exact ⟨hP.1.le, hP.2⟩
    have hIndexedNonneg : 0 ≤ gridValue g (iA α₀) := le_trans g.beta_pos.le (CapIteration.beta_le_gridScale g _)
    rcases Nat.lt_or_ge j (sc.n + 1) with hjn | hjn
    ·
      have hj : j = sc.n := by omega
      subst hj
      have := hA c₂ (le_trans (le_max_left _ _) hc₂) cF hcF w U.sc₂ (extendedGrid g sc.T) sc.T σ p κ (U.ctx p hp)
        (CopyIndex2 κ Ps sc.n) (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S) _ U.lv.Λ le_rfl
        hPrimeContext hUniformResult.1 U.lv.copyPoints hunif hUniformResult.2
        (copyIndex3 ⟨p, hp⟩ sc.n α₀) (copyIndex3 ⟨p, hp⟩ (sc.n + 1) α₀) (gridValue g (iA α₀)) (gridValue g (tA α₀))
        hxy hσ (CapIteration.beta_le_gridScale g _) (CapIteration.grid_value_mono g (hyp.tiles α₀).1)
        (hIndexedBound _ (hyp.tiles α₀).2)
        (hForNonzeroK _ hj0 (by omega) α₀) (hForNonzeroK _ (by omega) (by omega) α₀) hΓ
        _ hinj hCtxForAllAlpha α₀ hpos hy _ _ hCoeffSupport (hPrimeResult α₀).2.1
        (CapIteration.grid_value_mono g (Nat.le_succ _))
        (by
          have := CapIteration.pow_mul_exp_le_half g.β g.η (iA α₀) (tA α₀) (underlyingPrime p) (residueDegree3 p) g.beta_pos hf hPrimeCastPos
            ((hyp.primeDivisors p hp).2.2.2 α₀)
          unfold gridValue residuePrimePower
          exact this)
        (le_of_eq (by show _ = Real.exp (-g.η) * _ * _; ring))
      rw [hε] at this
      exact this
    ·
      obtain ⟨r, hr⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
      subst hr
      have hrn : r < sc.n := by omega
      have hO := (hPrimeResult α₀).2.2 r hrn
      rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by ring] at hO
      have hFourLePrime : 4 ≤ underlyingPrime p := by
        have := hSixteenLe α₀
        exact_mod_cast (by linarith : (4 : ℝ) ≤ underlyingPrime p)
      have hPrimeEstimate := lower_grid_value_bounds g (iA α₀) (underlyingPrime p) hFourLePrime
      have := hB c₂ (le_trans (le_max_right _ _) hc₂) cF hcF w U.sc₂ (extendedGrid g sc.T) sc.T σ p κ (U.ctx p hp)
        (CopyIndex2 κ Ps sc.n) (copyModulus (Ps := Ps) g sc.T sc.n q) (copyProfile g σ sc.n iA tA S) _ U.lv.Λ le_rfl
        hPrimeContext hUniformResult.1 U.lv.copyPoints hunif hUniformResult.2
        (copyIndex3 ⟨p, hp⟩ (sc.n + 1 + r) α₀) (copyIndex3 ⟨p, hp⟩ (sc.n + 1 + r + 1) α₀)
        (gridValue g (lowerGridIndex g (iA α₀) (underlyingPrime p))) (gridValue g (iA α₀))
        hxy hσ (CapIteration.beta_le_gridScale g _) (CapIteration.grid_value_mono g (Nat.sub_le _ _))
        (hIndexedBound _ ((hyp.tiles α₀).1.trans (hyp.tiles α₀).2))
        (hForNonzeroK _ hj0 (by omega) α₀) (hForNonzeroK _ (by omega) (by omega) α₀) hΓ
        _ hinj hCtxForAllAlpha α₀ hpos hy _ _ hCoeffSupport hO
        (le_of_eq (CapIteration.exp_neg_mul_gridScale_succ g (iA α₀)).symm)
        (mul_le_of_le_one_right (mul_nonneg hIndexedNonneg (by linarith))
          (Real.exp_le_one_iff.2 (by linarith [g.eta_pos, (extendedGrid g sc.T).eta_pos])))
        (by
          have := CapIteration.pow_mul_le_half (gridValue g (iA α₀)) (gridValue g (lowerGridIndex g (iA α₀) (underlyingPrime p))) (underlyingPrime p) (residueDegree3 p)
            hIndexedNonneg hf hPrimeCastPos hPrimeEstimate.1
          unfold residuePrimePower
          rw [mul_comm (gridValue g (iA α₀))]
          exact this)
      rw [hε] at this
      exact this
  have hch := CapIteration.telescope_le_add_mul (fun j => F (fun α => copyIndex3 ⟨p, hp⟩ j α)) sc.n (sc.n + 1) _ hForUpperRange
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring] at hch
  have e : ((sc.n + 1 : ℕ) : ℝ) * (Fintype.card κ * (sc.T ^ 30)⁻¹) =
      (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by push_cast; ring
  rw [e] at hch
  exact hch

end ZeroEstimates.Field.Quantitative2.LowerBound
