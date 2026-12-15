/- Reading edition
Derives a uniform exponent so that under bounded prime, index cardinality, and scale
assumptions, a prime-place distance between modular realizations and their shifted box-sum
splitting is at most |σ| β / T³.
-/

module

public import P.ZeroEstimates.S.ScaledFactorizationDataExistence
public import P.ZeroEstimates.M.MultiStepPrimePlaceDistanceBound
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.ZeroEstimates.F.FlatSubconeFiniteBoxSums
public import P.ZeroEstimates.I.IndependenceTransferUnderDeterminedMaps
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory MetricCone AuxiliaryTheory.PrimeCoordinates

theorem exists_exponent_shift_error_bound (hS : ProfilePerturbationBound) : ∃ cS : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → RectangleRepresentation g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.VanishingWeights sc (q α) (S α).toBoundedStep) (P : Nat.Primes) (s : σ → ℝ)
    (ST : FactorizationScaleData w sc g S hi q J P s cS),
    (∀ α, (S α).ImportedBelow (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → (P : ℝ) ≤ sc.T → (Fintype.card σ : ℝ) ≤ sc.T →
    (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (U : ∀ α, SampleDomain → ZMod (ST.hU2 α)) (values4 : ∀ α, SampleDomain → ZMod (ST.D α * ST.h ^ 2)),
      Uniform2 (fun ω α => (U α ω, values4 α ω)) →
      dist ((w.A.pl P).nu2 (w.weightedVanishingSum ST.ballData (fun α => (s α).toNNReal) U ⊞₂
          w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4))
        ((w.A.pl P).nu2 (w.weightedVanishingSum ST.ballData (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (values4 α ω).val : ℕ) : ZMod (ST.hU2 α))) ⊞₂
          w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := exists_stage_dist_bound hS
  refine ⟨c, ?_⟩
  intro w sc g σ _ _ S hi q _ J P s ST hVSub hf hPLe hcard hs U values4 hU
  obtain ⟨hOmegaEq, hn', hGEq, hY', hT'⟩ := ST.hParamsEq2
  have hApply : ScaleConditions2 c ST.sc' g := ST.hBalance7
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTLeTCube : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg hTPos.le (by linarith)) (by linarith)
    nlinarith [h3]
  have hOneLeTPrime : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, hPowLe2, -⟩ := hApply.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) hPowLe2
  have hBetaTPrimePos : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have hPLeT : (P : ℝ) ≤ ST.sc'.T := by rw [hT']; exact hPLe.trans hTLeTCube
  have hCardLeT : (2 * Fintype.card σ + 1 : ℝ) ≤ ST.sc'.T := by
    rw [hT']
    have hTSqLarge : (10000 : ℝ) ≤ sc.T * sc.T := by nlinarith
    have : sc.T * 10000 ≤ sc.T ^ 3 := by
      rw [show sc.T ^ 3 = sc.T * (sc.T * sc.T) by ring]
      exact mul_le_mul_of_nonneg_left hTSqLarge hTPos.le
    linarith
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le hTPos hTLeTCube) h1,
        h2.trans (mul_le_mul_of_nonneg_left hTLeTCube hβ.le)⟩
  obtain ⟨residueMap, hResidueMap⟩ : ∃ residueMap : Finset σ → ∀ α, SampleDomain → ZMod (ST.hU2 α), residueMap = fun A α =>
      if α ∈ A then (fun ω => U α ω - ((P * (values4 α ω).val : ℕ) : ZMod (ST.hU2 α))) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → SampleDomain → ℤ,
      V = fun A k => k.elim (fun α => lift2 (residueMap A α)) (fun α => lift2 (values4 α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.A.M.F, x = fun A => coneSum Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.ballData α).Y (residueMap A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.excluded α).Y (values4 α)) := ⟨_, rfl⟩
  have hPairNondeg : ∀ A : Finset σ, Uniform2 (fun ω α => (residueMap A α ω, values4 α ω)) := by
    intro A
    let e : (∀ α, ZMod (ST.hU2 α) × ZMod (ST.D α * ST.h ^ 2)) ≃
        (∀ α, ZMod (ST.hU2 α) × ZMod (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then (t α).1 - ((P * (t α).2.val : ℕ) : ZMod (ST.hU2 α)) else (t α).1,
          (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 + ((P * (t α).2.val : ℕ) : ZMod (ST.hU2 α)) else (t α).1,
          (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h] }
    have h := Locality.nondegenerate_comp_equiv hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [hResidueMap, e, hα]
  have hCompNondegIndep : ∀ A α, Uniform2 (residueMap A α) ∧ Uniform2 (values4 α) ∧ Indep (residueMap A α) (values4 α) := fun A α =>
    nondegenerate_pair_iff.1 ((nondegenerate_family_iff.1 (hPairNondeg A)).1 α)
  have hEncode : ∀ A, w.IsGoodCombinedPoint ST.sc' (fun k : σ ⊕ σ => k.elim
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 0)
      (fun α => scaledTowerProfile g (S α) (hi α) (s α) P (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.hTransfer41 (residueMap A) values4 (fun α => (hCompNondegIndep A α).1) (fun α => (hCompNondegIndep A α).2.1)
  have hExistsE : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : σ ⊕ σ → SampleDomain → ZMod ((P' : ℕ) ^ ST.sc'.n),
      Uniform2 (fun ω k => E k ω) ∧ ∀ k, prob (fun ω => E k ω ≠ project2 _ (V A k) ω) ≤ ST.sc'.τ / 4 := by
    intro A P' hP'
    let sizeFn : σ ⊕ σ → ℕ := fun k => k.elim ST.hU2 (fun α => ST.D α * ST.h ^ 2)
    haveI hNeZero30 : ∀ k, NeZero (sizeFn k) := fun k => by
      cases k with
      | inl α => exact ST.hNeZero23 α
      | inr α => exact ST.hNeZeroProd α
    let X : (k : σ ⊕ σ) → SampleDomain → ZMod (sizeFn k) := fun k => match k with
      | .inl α => residueMap A α
      | .inr α => values4 α
    let e : (∀ α, ZMod (ST.hU2 α) × ZMod (ST.D α * ST.h ^ 2)) ≃ (∀ k, ZMod (sizeFn k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : Uniform2 fun ω k => X k ω := by
      have h := Locality.nondegenerate_comp_equiv (hPairNondeg A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have hPPrimeLeY : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.bounded2 P' hP').2
    have hP0 : (0 : ℝ) ≤ (P' : ℝ) := Nat.cast_nonneg _
    have hPPrimePowLeYPow : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 hPPrimeLeY _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT2)
    have hTauPos : 0 < ST.sc'.τ := ST.sc'.tauPos
    have hModBound : ∀ k, 4 * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (sizeFn k : ℝ) ∧ ST.sc'.Y ^ ST.sc'.n ≤ (sizeFn k : ℝ) := by
      intro k
      have hYPowNonneg : 0 ≤ ST.sc'.Y ^ ST.sc'.n := pow_nonneg (hP0.trans hPPrimeLeY) _
      cases k with
      | inl α =>
        have h1 := ST.hTauD α
        have h2 := ST.hDScaledLe α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.hU2 α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeTPrime)) h2
        have h4 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * (ST.hU2 α : ℝ) :=
          mul_le_mul_of_nonneg_left h3 hTauPos.le
        have h5 : ST.sc'.τ * (ST.hU2 α : ℝ) ≤ (ST.hU2 α : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.hU2 α)]
        exact ⟨h1.trans h4, by simp only [sizeFn, Sum.elim_inl]; linarith⟩
      | inr α =>
        have h1 := ST.hTauD α
        have h5 : ST.sc'.τ * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by
          nlinarith [Nat.cast_nonneg (α := ℝ) (ST.D α * ST.h ^ 2)]
        exact ⟨h1, by simp only [sizeFn, Sum.elim_inr]; linarith⟩
    have hm : ∀ k, (P' : ℕ) ^ ST.sc'.n ≤ sizeFn k := fun k => by
      have := hPPrimePowLeYPow.trans (hModBound k).2
      exact_mod_cast this
    haveI : NeZero ((P' : ℕ) ^ ST.sc'.n) := ⟨pow_ne_zero _ P'.2.ne_zero⟩
    obtain ⟨E, hE, hEBound⟩ := exists_reduction_close hX hm
    refine ⟨E, hE, fun k => ?_⟩
    have hModPos : (0 : ℝ) < (sizeFn k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (hNeZero30 k).out
    have hb : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) / (sizeFn k : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ hModPos]
      linarith [(hModBound k).1]
    refine le_trans (le_of_eq ?_) ((hEBound k).trans hb)
    rw [hV]
    cases k <;> rfl
  have key := hc w ST.sc' g hApply P hPLeT σ hCardLeT S hi hVSub hf' s hs' ST.hU2 (fun α => ST.D α * ST.h ^ 2)
    ST.hDLower5 ST.hDScaledLe ST.hProdLe9 ST.hLogSumLe4 U values4 hU V
    (fun A α => by
      rw [hV, hResidueMap]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) hExistsE x hEncode
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.weightedVanishingSum ST.ballData (fun α => (s α).toNNReal) (residueMap A) ⊞₂ w.weightedVanishingSum ST.excluded (fun α => (s α).toNNReal) values4 := by
    intro A
    have hI := mutually_indep_split_pairs (Z := residueMap A) (Z' := values4) (nondegenerate_family_iff.1 (hPairNondeg A)).2 fun α => (hCompNondegIndep A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.ballData α).Y (residueMap A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.excluded α).Y (values4 α))) fun k => by
      cases k with
      | inl α =>
        have hu := (hCompNondegIndep A α).1
        refine ⟨polar_of_firstMoment_eq_zero ?_, (stabilizer_fixed_closed_subcone (X := w.A.M.F) (residueMap A α)).1.smul _ _ ((ST.ballData α).fix _ hu)⟩
        simp only [Sum.elim_inl]
        rw [Filtration2.degree_smul, (ST.ballData α).mean _ hu, mul_zero]
      | inr α =>
        have hu := (hCompNondegIndep A α).2.1
        refine ⟨polar_of_firstMoment_eq_zero ?_, (stabilizer_fixed_closed_subcone (X := w.A.M.F) (values4 α)).1.smul _ _ ((ST.excluded α).fix _ hu)⟩
        simp only [Sum.elim_inr]
        rw [Filtration2.degree_smul, (ST.excluded α).mean _ hu, mul_zero]
    have hMulDivToNNReal : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul hBetaTPrimePos.le, mul_div_cancel₀ _ hBetaTPrimePos.ne']
    rw [hx]
    simp only []
    rw [boxSum_univ_sum_split hK hmem, smul_box, smul_box_sum, smul_box_sum]
    simp only [Setup2.weightedVanishingSum, Sum.elim_inl, Sum.elim_inr, smul_smul, hMulDivToNNReal]
  have e0 : residueMap ∅ = U := by
    funext α
    simp [hResidueMap]
  have e1 : residueMap Finset.univ = fun α ω => U α ω - ((P * (values4 α ω).val : ℕ) : ZMod (ST.hU2 α)) := by
    funext α
    simp [hResidueMap]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end ZeroEstimates
