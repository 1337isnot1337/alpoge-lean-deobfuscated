/- Reading edition
Over a Galois number field, shows that residue approximation bounds are monotone in τ and
invariant under renaming, that even–odd decomposition commutes with scaling, and derives
midpoint averaging from shear pairs.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldBranchingData
public import P.AuxiliaryBounds.N.NumberFieldRationalApproximation
public import P.AuxiliaryBounds.F.FieldApproximationMonotonicity
public import P.AuxiliaryBounds.W.WeightedPrimeRationalSumApproximation
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.AuxiliaryBounds.S.ShearPairMidpointAveraging
public import P.AuxiliaryBounds.T.TwoProfileConeSymmetrization
public import P.AuxiliaryBounds.R.RationalPointApproximationQuality
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.I.InvariantApproximantErrorBounds
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field
namespace TwoProfileCone
open ZeroEstimates.TwoProfileCone (averageProfile isDecreasingProfile_average)
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem bounds_mono_tau {σ : Type} [Fintype σ] [DecidableEq σ] {w : Setup2 L} {P : Nat.Primes} {n : ℕ} {τ τ' : ℝ}
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : σ → SampleDomain → 𝓞 L} (h : w.Bounds5 P n τ E V) (hτ : τ ≤ τ') :
    w.Bounds5 P n τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

private theorem bounds_rename2 {σ : Type} [Fintype σ] [DecidableEq σ] {w : Setup2 L} {P : Nat.Primes} {n : ℕ}
    {τ : ℝ} {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : σ → SampleDomain → 𝓞 L} (h : w.Bounds5 P n τ E V)
    (hV : ∀ α, Loc (V α)) (g : RenamingGroup) : w.Bounds5 P n τ (fun α => rename2 g (E α)) (fun α => rename2 g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.rename2 g
  · have hloc : Loc fun o => E α o ≠ w.primePowerReduction P n (V α o) :=
      ((h.1.1.comp fun x => x α).pair2 ((hV α).comp fun v => w.primePowerReduction P n v)).comp fun p => p.1 ≠ p.2
    have := prob_rename g hloc
    calc prob (fun o => rename2 g (E α) o ≠ w.primePowerReduction P n (rename2 g (V α) o)) =
          prob (rename2 g fun o => E α o ≠ w.primePowerReduction P n (V α o)) := rfl
      _ = prob (fun o => E α o ≠ w.primePowerReduction P n (V α o)) := this
      _ ≤ τ := h.2 α

private theorem prime_reduction_smul2 (w : Setup2 L) (P : Nat.Primes) (t : ℝ≥0) (y : w.W.M.F) :
    w.reduce2 P (t • y) = t • w.reduce2 P y := by
  unfold Setup2.reduce2
  split_ifs with hP
  · exact ZeroEstimates.Field.ReductionData6.reduce_smul _ t y
  · exact (MetricCone.smul_zero2 t).symm

theorem midpointAveraging_of_shearPair (w : Setup2 L) {ω : PrimeWeights2} {S G : ℝ} (hreg : w.GrowthScale ω S G) {n : ℕ} {V : Fin 2 → SampleDomain → 𝓞 L}
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] (hR : w.shearCompatiblePair ω S n V β q) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    w.midpointAveragingStep ω S G n V := by
  obtain ⟨hloc, ⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, hRAux⟩ := hR
  obtain ⟨hRegular, hω, hCLarge⟩ := id hreg
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, hRegularAux, hRegularBound, hΛ⟩ := id hRegular
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hSLeG2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans hRegularAux
  have hG : (100 : ℝ) ≤ G := hS.trans hSLeG2
  have hCLeS : w.supportedSet ≤ S := by
    rcases le_or_gt w.supportedSet 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1.le (by norm_num : (10 : ℕ) ≠ 0)).trans hCLarge
  have hCLeG : w.supportedSet ≤ G := hCLeS.trans hSLeG2
  have hab : ∀ α, IsDecreasingProfile n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have hPairLeS : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hcard : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hst : HasUniformProfileBounds ω S n (fun _ => ![a, c]) := ⟨fun P _ => ⟨hab, hPairLeS⟩, hcard, hn⟩
  have hExistsBounds : ∀ P ∈ ω.S, ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), w.Bounds5 P n (tau2 S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := hRAux P hP
    exact ⟨E, hE⟩
  choose! E hE using hExistsBounds
  have hMove := Setup2.HasWeightedApprox.move hst hω hloc h g
  obtain ⟨y, f, hy, hFNonneg, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, hFTwoNonneg, hFTwoSpec, hYTwoSpec⟩ := hMove
  have hCastHalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul (1 / 2 : ℝ≥0)
  have hYHalfSmul := hy₂.smul (1 / 2 : ℝ≥0)
  rw [hCastHalf] at hyh hYHalfSmul
  have hCubeAddOneLeFourth : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have hSCubeLeG : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans hRegularAux
  have hGTenthLeLambda : G ^ 10 ≤ ω.Λ :=
    (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, hZSpec⟩ := exists_rat_box_sum_approx w ω hω (S := G) (δ := G⁻¹) hG hCLeG (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) hGTenthLeLambda hyh hYHalfSmul
  have hb : IsDecreasingProfile n (averageProfile a c) := isDecreasingProfile_average ha hc
  have hWeightLeS : ∀ m μ, ((averageProfile a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [averageProfile, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have hDiagonalSpec : w.ShiftChainCondition ω S n (fun _ => ![averageProfile a c, averageProfile a c]) V := by
    refine ⟨hloc, hcard, fun P hP => ⟨?_, ?_, hn P hP, E P, hE P hP⟩⟩
    · intro α
      fin_cases α <;> exact hb
    · intro α m μ
      fin_cases α <;> exact hWeightLeS m μ
  have hTauNonneg : 0 ≤ tau2 S := by unfold tau2; positivity
  have hτ1 : 3 * tau2 S ≤ 1 := by
    have : tau2 S ≤ 1 / 100 := by
      unfold tau2
      have hi : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
      calc S⁻¹ ^ 20 ≤ S⁻¹ ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by norm_num)
        _ ≤ 1 / 100 := by simpa using hi
    linarith
  have hx0 : (0 : ℝ) ≤ S⁻¹ := by positivity
  have hx1 : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have hInvGLeInvSNinth : G⁻¹ ≤ S⁻¹ ^ 9 := by
    rw [inv_pow]
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans hRegularAux)
  have hInvSumLeInvSSq : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have hInvNinthLeFourth : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.reduce2 P z) (w.reduce2 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.reduce2 P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.reduce2 P z) (w.toBase5.coneSum2 P n ![averageProfile a c, averageProfile a c] (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP hGood10
    have hSevenLeP : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hESpec := hE P hP
    set E₀ := E P 0 with hEZero
    set E₁ := E P 1 with hWithin
    have hEPairEq : E P = ![E₀, E₁] := ZeroEstimates.TwoProfileCone.fin_two_eq_vec2 _
    have hEPairNondeg : Uniform2 fun o α => ![E₀, E₁] α o := by rw [← hEPairEq]; exact hESpec.1
    set β : (ZMod ((P : ℕ) ^ n))ˣ := 1 with hBetaDef
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = 1 := Units.val_one
    set shearedCoord : SampleDomain → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with hDetMulNe
    have d1 : dist (w.reduce2 P y) (w.toBase5.coneSum2 P n ![a, c] ![E₀, shearedCoord]) ≤ f P := by
      rw [ZeroEstimates.TwoProfileCone.conePoint_row_operation_invariant w.toBase5 hSevenLeP ha hc (fun m μ => hca m μ) hEPairNondeg β 1, ← hEPairEq]
      exact hfy P hP (E P) hESpec
    set G' : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n) := fun α => rename2 g (E P α) with hG'
    have hRenamedBounds : w.Bounds5 P n (tau2 S) G' (fun α => rename2 g (V α)) := bounds_rename2 hESpec hloc g
    have hRenamedSpec := hYTwoSpec P hP G' hRenamedBounds
    set F' : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n) := ![shearedCoord, fun o => -E₁ o] with hF'
    have hFPrimeNondeg : Uniform2 fun o α => F' α o := by
      have h1 := hEPairNondeg.comp (uniform_fibers_equiv (ZeroEstimates.TwoProfileCone.shearNegEquiv β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, rename2 g (V 0) o = V 0 o + V 1 o := fun o => congrFun hg0 o
    have hRenameVOneEqNeg : ∀ o, rename2 g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, prob (fun o => G' α o ≠ F' α o) ≤ 3 * tau2 S := by
      have hVZeroBound := hRenamedBounds.2 0
      have hv1 := hRenamedBounds.2 1
      have he0 := hESpec.2 0
      have he1 := hESpec.2 1
      intro α
      fin_cases α
      · have hsub := (EventMeasure.event_measure_le_add_of_imp_or (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ w.primePowerReduction P n (rename2 g (V 0) o))
          (C := fun o => E P 0 o ≠ w.primePowerReduction P n (V 0 o) ∨ E P 1 o ≠ w.primePowerReduction P n (V 1 o)) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1, hvm o, map_add]
            simp only [hF', hDetMulNe, Matrix.cons_val_zero, hβ]
            linear_combination -h2 - h3).trans (add_le_add le_rfl (EventMeasure.event_measure_le_add_of_imp_or fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (EventMeasure.event_measure_le_add_of_imp_or (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ w.primePowerReduction P n (rename2 g (V 1) o))
          (C := fun o => E P 1 o ≠ w.primePowerReduction P n (V 1 o)) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1, hRenameVOneEqNeg o, map_neg]
            simp only [hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
            linear_combination h3)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have hDistGFLe : dist (w.toBase5.coneSum2 P n ![a, c] G') (w.toBase5.coneSum2 P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have hNLogNonneg : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.toBase5.dist_conePoint_le_of_prob_ne P hab hPairLeS hRenamedBounds.1 hFPrimeNondeg (τ' := 3 * tau2 S) (by linarith) hτ1 hpr
      have hk := scaled_entropy_error_le_inv_pow (τ' := 3 * tau2 S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) hNLogNonneg (hn P hP)
      have hκ : 0 ≤ hKBound6 (3 * tau2 S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * hKBound6 (3 * tau2 S) (n * Real.log P) ≤
          4 * S * S * hKBound6 (3 * tau2 S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * hKBound6 (3 * tau2 S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have hCardFinTwoLeS : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have hSwapConeEq : w.toBase5.coneSum2 P n ![a, c] F' = w.toBase5.coneSum2 P n ![c, a] ![E₀, shearedCoord] := by
      have hs := ZeroEstimates.TwoProfileCone.conePoint_row_operation_invariant w.toBase5 hSevenLeP ha hc (fun m μ => hca m μ) hFPrimeNondeg β 1
      have hShearCancel : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * shearedCoord o) = E₀ := by
        funext o
        simp only [hDetMulNe]
        ring
      rw [hShearCancel] at hs
      rw [hF', ← hs, ZeroEstimates.TwoProfileCone.conePoint_swap w.toBase5 hSevenLeP]
    have d2 : dist (w.reduce2 P y₂) (w.toBase5.coneSum2 P n ![c, a] ![E₀, shearedCoord]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← hSwapConeEq]
      exact (dist_triangle _ _ _).trans (add_le_add hRenamedSpec hDistGFLe)
    have hShearedPairNondeg : Uniform2 fun o α => ![E₀, shearedCoord] α o := by
      have h1 := hEPairNondeg.comp (uniform_fibers_equiv (ZeroEstimates.TwoProfileCone.lowerShearEquiv β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hConePairAux := ZeroEstimates.TwoProfileCone.half_sum_swap_eq_average w.toBase5 hSevenLeP ha hc hShearedPairNondeg
    have hT : w.toBase5.coneSum2 P n ![averageProfile a c, averageProfile a c] (E P) =
        w.toBase5.coneSum2 P n ![averageProfile a c, averageProfile a c] ![E₀, shearedCoord] := by
      rw [hEPairEq, ZeroEstimates.TwoProfileCone.conePoint_row_operation_invariant w.toBase5 hSevenLeP hb hb (fun _ _ => le_rfl) hEPairNondeg β 1]
    rw [hT, ← hConePairAux]
    calc dist (w.reduce2 P z) ((1 / 2 : ℝ≥0) • w.toBase5.coneSum2 P n ![a, c] ![E₀, shearedCoord] ⊞₂
          (1 / 2 : ℝ≥0) • w.toBase5.coneSum2 P n ![c, a] ![E₀, shearedCoord])
        ≤ dist (w.reduce2 P z) (w.reduce2 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.reduce2 P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.reduce2 P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.reduce2 P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.toBase5.coneSum2 P n ![a, c] ![E₀, shearedCoord] ⊞₂
              (1 / 2 : ℝ≥0) • w.toBase5.coneSum2 P n ![c, a] ![E₀, shearedCoord]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.reduce2 P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.toBase5.coneSum2 P n ![a, c] ![E₀, shearedCoord]) +
          dist (w.reduce2 P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.toBase5.coneSum2 P n ![c, a] ![E₀, shearedCoord])) :=
          add_le_add hGood10 (dist_box_eq_of_compatible _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.reduce2 P y) (w.toBase5.coneSum2 P n ![a, c] ![E₀, shearedCoord]) +
          1 / 2 * dist (w.reduce2 P y₂) (w.toBase5.coneSum2 P n ![c, a] ![E₀, shearedCoord])) := by
          rw [prime_reduction_smul2, prime_reduction_smul2]
          erw [MetricCone.dist_smul_smul, MetricCone.dist_smul_smul]
          rw [hCastHalf]
      _ ≤ G⁻¹ + (1 / 2 * f P + 1 / 2 * (f₂ P + S⁻¹ ^ 4)) := by gcongr
      _ ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by linarith
  have hAverageNonneg : ∀ P, 0 ≤ (f P + f₂ P) / 2 := fun P => by
    have := hFNonneg P
    have := hFTwoNonneg P
    positivity
  have hWeightedAverageLeE : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) ≤ e := by
    have h1 : ∑ P ∈ ω.S, ω.w P * ((f P + f₂ P) / 2) =
        (∑ P ∈ ω.S, ω.w P * f P + ∑ P ∈ ω.S, ω.w P * f₂ P) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun P _ => by ring
    rw [h1]
    linarith
  have hHalfCubeSumLeSeventh : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + G⁻¹ ≤ S ^ 7 := by
    have h1 : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : S ^ 4 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  have hDistApprox : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.reduce2 P z) (w.toBase5.coneSum2 P n ((fun _ => ![averageProfile a c, averageProfile a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    PrimeWeights2.ForMostGoodPrimes.mono ω hZSpec hInvGLeInvSNinth fun P hP hGood10 => key P hP hGood10.1
  have hFourTauBounds : ∀ P ∈ ω.S, w.Bounds5 P n (4 * tau2 S) (E P) V := fun P hP => bounds_mono_tau (hE P hP) (by linarith)
  have hfin := w.rational_approx_of_local_closeness hreg hDiagonalSpec hz hHalfCubeSumLeSeventh E hFourTauBounds hAverageNonneg (by linarith) hWeightedAverageLeE hDistApprox
  refine hfin.mono ?_ ?_
  · have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have hCubeSumNonneg : 0 ≤ 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 := by positivity
    have hA : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
    have h1 : 10 * w.supportedSet ≤ S ^ 2 := by nlinarith
    have h2 : 10 * w.supportedSet * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      calc 10 * w.supportedSet * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G =
            (10 * w.supportedSet) * ((1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G) := by ring
        _ ≤ S ^ 2 * ((1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G) :=
            mul_le_mul_of_nonneg_right h1 (mul_nonneg hCubeSumNonneg hLogGNonneg)
        _ ≤ S ^ 2 * (S ^ 4 * S) := by
            gcongr
        _ = S ^ 2 * S ^ 4 * S := by ring
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith

end TwoProfileCone
end ZeroEstimates.Field.Quantitative2
