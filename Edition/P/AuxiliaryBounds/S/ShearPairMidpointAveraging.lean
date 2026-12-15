/- Reading edition
Proves that integer bounds are monotone in τ, defines two explicit shear bijections of
pairs modulo m, and derives the midpoint averaging property from a shear-compatible pair
of integer families.
-/

module
public import P.AuxiliaryBounds.I.IntegerShearBranchingData
public import P.AuxiliaryBounds.T.TwoProfileConeSymmetrization
public import P.AuxiliaryBounds.R.RationalPointApproximationQuality
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.D.DegreeControlledRationalBoxSums
public import P.AuxiliaryBounds.I.InvariantApproximantErrorBounds
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
namespace TwoProfileCone

theorem bounds_mono_tau {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : σ → SampleDomain → ZMod m}
    {V : σ → SampleDomain → ℤ} (h : Bounds5 τ E V) (hτ : τ ≤ τ') : Bounds5 τ' E V :=
  ⟨h.1, fun α => (h.2 α).trans hτ⟩

theorem fin_two_eq_vec2 {X : Type} (F : Fin 2 → X) : F = ![F 0, F 1] := by
  funext α
  fin_cases α <;> rfl

def shearNegEquiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![(β : ZMod m) * x 1 + 1 * x 0, -x 1]
  invFun y := ![y 0 + (β : ZMod m) * y 1, -y 1]
  left_inv x := by
    funext α
    fin_cases α <;> simp <;> ring
  right_inv y := by
    funext α
    fin_cases α <;> simp <;> ring

def lowerShearEquiv {m : ℕ} (β : (ZMod m)ˣ) : (Fin 2 → ZMod m) ≃ (Fin 2 → ZMod m) where
  toFun x := ![x 0, (β : ZMod m) * x 1 + 1 * x 0]
  invFun y := ![y 0, ((β⁻¹ : (ZMod m)ˣ) : ZMod m) * (y 1 - y 0)]
  left_inv x := by
    funext α
    fin_cases α <;> simp [← mul_assoc]
  right_inv y := by
    funext α
    fin_cases α <;> simp [← mul_assoc]


theorem midpointAveraging_of_shearPair (w : Setup2) {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ} {V : Fin 2 → SampleDomain → ℤ}
    {q multiplier3 : ℕ} [NeZero q] (hR : shearCompatiblePair ω S n V q multiplier3) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    midpointAveragingStep w ω S G n V := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, hRRest⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, hSPowLeG, hGRegular, hΛ⟩ := id hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hSLeG2 : S ≤ G := (le_self_pow₀ hS1 (by norm_num : (50 : ℕ) ≠ 0)).trans hSPowLeG
  have hG : (100 : ℝ) ≤ G := hS.trans hSLeG2
  have hGPos : (0 : ℝ) < G := by linarith
  have hSNonempty : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.weightSum3
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hDivisorNeZero : multiplier3 ≠ 0 := by
    rintro rfl
    exact (hRRest P₀ hP₀).1 (dvd_zero _)
  have hLocVZero : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have hLocVOne : Loc (V 1) := by
    have hL := ((hLocVZero.rename2 g).pair2 hLocVZero).comp fun p : ℤ × ℤ => (p.1 - p.2) / (multiplier3 : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, pair2] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast hDivisorNeZero)]
  have hloc : ∀ α, Loc (V α) := by
    intro α
    fin_cases α
    · exact hLocVZero
    · exact hLocVOne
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
  have hExistsBoundedE : ∀ P ∈ ω.S, ∃ E : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V := by
    intro P hP
    obtain ⟨E, hE, -⟩ := (hRRest P hP).2
    exact ⟨E, hE⟩
  choose! E hE using hExistsBoundedE
  have hMoved := Setup2.HasWeightedApprox.move hst hloc h g
  obtain ⟨y, f, hy, hFNonneg, hfe, hfy⟩ := h
  obtain ⟨y₂, f₂, hy₂, hFTwoNonneg, hFTwoSpec, hYTwoSpec⟩ := hMoved
  have hCastHalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  have hyh := hy.smul w.additionLawsExistIff (1 / 2 : ℝ≥0)
  have hYTwoHalf := hy₂.smul w.additionLawsExistIff (1 / 2 : ℝ≥0)
  rw [hCastHalf] at hyh hYTwoHalf
  have hCubeAddOneLeFourth : S ^ 3 + 1 ≤ S ^ 4 := by
    have h3 : (1 : ℝ) ≤ S ^ 3 := one_le_pow₀ hS1
    nlinarith [show S ^ 4 = S * S ^ 3 by ring]
  have hSCubeLeG : S ^ 3 ≤ G := (pow_le_pow_right₀ hS1 (by norm_num : 3 ≤ 50)).trans hSPowLeG
  have hGTenthLeLambda : G ^ 10 ≤ ω.Λ := (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ G) (by norm_num : 10 ≤ 1000)).trans hΛ
  obtain ⟨z, hz, -, hZSpec⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω (S := G) (δ := G⁻¹) hG (by rw [one_div])
    (inv_le_one_of_one_le₀ (by linarith)) (by linarith : 1 / 2 * S ^ 3 ≤ G) (by linarith : 1 / 2 * S ^ 3 ≤ G)
    (by linarith : 1 / 2 * B ≤ G) (by linarith : 1 / 2 * B ≤ G) hGTenthLeLambda hyh hYTwoHalf
  have hb : IsDecreasingProfile n (averageProfile a c) := isDecreasingProfile_average ha hc
  have hWeightLeS : ∀ m μ, ((averageProfile a c m μ : ℝ≥0) : ℝ) ≤ S := by
    intro m μ
    have h1 := haS m μ
    have h2 : ((c m μ : ℝ≥0) : ℝ) ≤ S := (NNReal.coe_le_coe.2 (hca m μ)).trans h1
    simp only [averageProfile, NNReal.coe_div, NNReal.coe_add, NNReal.coe_ofNat]
    linarith
  have hRepeatedWeightSpec : ShiftChainCondition ω S n (fun _ => ![averageProfile a c, averageProfile a c]) V := by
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
    exact inv_anti₀ (by positivity) ((pow_le_pow_right₀ hS1 (by norm_num : 9 ≤ 50)).trans hSPowLeG)
  have hInvSumLeInvSSq : S⁻¹ ^ 9 + 1 / 2 * S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := by
    have hInvNinthLeFourth : S⁻¹ ^ 9 ≤ S⁻¹ ^ 4 := pow_le_pow_of_le_one hx0 (by linarith) (by norm_num)
    have h42 : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 * (1 / 100) ^ 2 := by
      rw [show S⁻¹ ^ 4 = S⁻¹ ^ 2 * S⁻¹ ^ 2 by ring]
      gcongr
    nlinarith [pow_nonneg hx0 2]
  have key : ∀ P ∈ ω.S,
      dist (w.A.restrictValue P z) (w.A.restrictValue P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.restrictValue P ((1 / 2 : ℝ≥0) • y₂)) ≤ G⁻¹ →
      dist (w.A.restrictValue P z) (w.coneSum2 P n ![averageProfile a c, averageProfile a c] (E P)) ≤ (f P + f₂ P) / 2 + S⁻¹ ^ 2 := by
    intro P hP hGood10
    have hSevenLeP : 7 ≤ (P : ℕ) := ω.primeGe P hP
    have hESpec := hE P hP
    set E₀ := E P 0 with hEZero
    set E₁ := E P 1 with hWithin
    have hEPairEq : E P = ![E₀, E₁] := fin_two_eq_vec2 _
    have hEPairNondeg : Uniform2 fun o α => ![E₀, E₁] α o := by rw [← hEPairEq]; exact hESpec.1
    have hunit : IsUnit ((multiplier3 : ℕ) : ZMod ((P : ℕ) ^ n)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd P.2).2 (hRRest P hP).1).symm
    set β := hunit.unit with hBetaDef
    have hβ : (β : ZMod ((P : ℕ) ^ n)) = (multiplier3 : ZMod ((P : ℕ) ^ n)) := hunit.unit_spec
    set shearedCoord : SampleDomain → ZMod ((P : ℕ) ^ n) := fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + 1 * E₀ o with hDetMulNe
    have d1 : dist (w.A.restrictValue P y) (w.coneSum2 P n ![a, c] ![E₀, shearedCoord]) ≤ f P := by
      rw [conePoint_row_operation_invariant w hSevenLeP ha hc (fun m μ => hca m μ) hEPairNondeg β 1, ← hEPairEq]
      exact hfy P hP (E P) hESpec
    set G' : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n) := fun α => rename2 g (E P α) with hG'
    have hRenamedBounds : Bounds5 (tau2 S) G' (fun α => rename2 g (V α)) := bounds_rename hESpec hloc g
    have hRenamedSpec := hYTwoSpec P hP G' hRenamedBounds
    set F' : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n) := ![shearedCoord, fun o => -E₁ o] with hF'
    have hFPrimeNondeg : Uniform2 fun o α => F' α o := by
      have h1 := hEPairNondeg.comp (uniform_fibers_equiv (shearNegEquiv β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hvm : ∀ o, rename2 g (V 0) o = V 0 o + (multiplier3 : ℤ) * V 1 o := fun o => congrFun hg0 o
    have hRenameVOneEqNeg : ∀ o, rename2 g (V 1) o = -V 1 o := fun o => congrFun hg1 o
    have hpr : ∀ α, prob (fun o => G' α o ≠ F' α o) ≤ 3 * tau2 S := by
      have hVZeroBound := hRenamedBounds.2 0
      have hv1 := hRenamedBounds.2 1
      have he0 := hESpec.2 0
      have he1 := hESpec.2 1
      intro α
      fin_cases α
      · have hsub := (EventMeasure.event_measure_le_add_of_imp_or (A := fun o => G' 0 o ≠ F' 0 o)
          (B := fun o => G' 0 o ≠ project2 _ (rename2 g (V 0)) o)
          (C := fun o => E P 0 o ≠ project2 _ (V 0) o ∨ E P 1 o ≠ project2 _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h2, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [project2, hvm, hF', hDetMulNe, Matrix.cons_val_zero] at h2 h3 ⊢
            rw [show E₀ o = _ from h2, show E₁ o = _ from h3, hβ]
            push_cast
            ring).trans (add_le_add le_rfl (EventMeasure.event_measure_le_add_of_imp_or fun o ho => ho))
        simp only [Fin.zero_eta, Fin.isValue] at hsub ⊢
        linarith
      · have hsub := (EventMeasure.event_measure_le_add_of_imp_or (A := fun o => G' 1 o ≠ F' 1 o)
          (B := fun o => G' 1 o ≠ project2 _ (rename2 g (V 1)) o)
          (C := fun o => E P 1 o ≠ project2 _ (V 1) o) fun o ho => by
            by_contra hno
            simp only [not_or, not_not] at hno
            obtain ⟨h1, h3⟩ := hno
            apply ho
            rw [h1]
            simp only [project2, hRenameVOneEqNeg, hF', Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at h3 ⊢
            rw [show E₁ o = _ from h3]
            push_cast
            ring)
        simp only [Fin.mk_one, Fin.isValue] at hsub ⊢
        linarith
    have hDistGFLeInvFourth : dist (w.coneSum2 P n ![a, c] G') (w.coneSum2 P n ![a, c] F') ≤ S⁻¹ ^ 4 := by
      have hNLogNonneg : 0 ≤ (n : ℝ) * Real.log P :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
      have hM := w.dist_conePoint_le_of_prob_ne P hab hPairLeS hRenamedBounds.1 hFPrimeNondeg (τ' := 3 * tau2 S) (by linarith) hτ1 hpr
      have hk := scaled_entropy_error_le_inv_pow (τ' := 3 * tau2 S) (h := (n : ℝ) * Real.log P) hS (by linarith)
        (by linarith) hNLogNonneg (hn P hP)
      have hκ : 0 ≤ hKBound6 (3 * tau2 S) (n * Real.log P) := Real.sqrt_nonneg _
      have hmul : 4 * S * ((Fintype.card (Fin 2) : ℕ) : ℝ) * hKBound6 (3 * tau2 S) (n * Real.log P) ≤
          4 * S * S * hKBound6 (3 * tau2 S) (n * Real.log P) := by
        have h0 : 0 ≤ 4 * S * hKBound6 (3 * tau2 S) (n * Real.log P) := mul_nonneg (by linarith) hκ
        have hCardFinTwoLeS : ((Fintype.card (Fin 2) : ℕ) : ℝ) ≤ S := by simp; linarith
        nlinarith
      exact hM.trans (hmul.trans hk)
    have hSwapEvalEq : w.coneSum2 P n ![a, c] F' = w.coneSum2 P n ![c, a] ![E₀, shearedCoord] := by
      have hs := conePoint_row_operation_invariant w hSevenLeP ha hc (fun m μ => hca m μ) hFPrimeNondeg β 1
      have hShearCancel : (fun o => (β : ZMod ((P : ℕ) ^ n)) * (fun o => -E₁ o) o + 1 * shearedCoord o) = E₀ := by
        funext o
        simp only [hDetMulNe]
        ring
      rw [hShearCancel] at hs
      rw [hF', ← hs, conePoint_swap w hSevenLeP]
    have d2 : dist (w.A.restrictValue P y₂) (w.coneSum2 P n ![c, a] ![E₀, shearedCoord]) ≤ f₂ P + S⁻¹ ^ 4 := by
      rw [← hSwapEvalEq]
      exact (dist_triangle _ _ _).trans (add_le_add hRenamedSpec hDistGFLeInvFourth)
    have hShearedPairNondeg : Uniform2 fun o α => ![E₀, shearedCoord] α o := by
      have h1 := hEPairNondeg.comp (uniform_fibers_equiv (lowerShearEquiv β))
      convert h1 using 1
      funext o α
      fin_cases α <;> rfl
    have hWeightIdentity := half_sum_swap_eq_average w hSevenLeP ha hc hShearedPairNondeg
    have hT : w.coneSum2 P n ![averageProfile a c, averageProfile a c] (E P) =
        w.coneSum2 P n ![averageProfile a c, averageProfile a c] ![E₀, shearedCoord] := by
      rw [hEPairEq, conePoint_row_operation_invariant w hSevenLeP hb hb (fun _ _ => le_rfl) hEPairNondeg β 1]
    rw [hT, ← hWeightIdentity]
    calc dist (w.A.restrictValue P z) ((1 / 2 : ℝ≥0) • w.coneSum2 P n ![a, c] ![E₀, shearedCoord] ⊞₂
          (1 / 2 : ℝ≥0) • w.coneSum2 P n ![c, a] ![E₀, shearedCoord])
        ≤ dist (w.A.restrictValue P z) (w.A.restrictValue P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.restrictValue P ((1 / 2 : ℝ≥0) • y₂)) +
          dist (w.A.restrictValue P ((1 / 2 : ℝ≥0) • y) ⊞₂ w.A.restrictValue P ((1 / 2 : ℝ≥0) • y₂))
            ((1 / 2 : ℝ≥0) • w.coneSum2 P n ![a, c] ![E₀, shearedCoord] ⊞₂ (1 / 2 : ℝ≥0) • w.coneSum2 P n ![c, a] ![E₀, shearedCoord]) :=
          dist_triangle _ _ _
      _ ≤ G⁻¹ + (dist (w.A.restrictValue P ((1 / 2 : ℝ≥0) • y)) ((1 / 2 : ℝ≥0) • w.coneSum2 P n ![a, c] ![E₀, shearedCoord]) +
          dist (w.A.restrictValue P ((1 / 2 : ℝ≥0) • y₂)) ((1 / 2 : ℝ≥0) • w.coneSum2 P n ![c, a] ![E₀, shearedCoord])) :=
          add_le_add hGood10 (dist_box_eq_of_compatible _ _ _ _)
      _ = G⁻¹ + (1 / 2 * dist (w.A.restrictValue P y) (w.coneSum2 P n ![a, c] ![E₀, shearedCoord]) +
          1 / 2 * dist (w.A.restrictValue P y₂) (w.coneSum2 P n ![c, a] ![E₀, shearedCoord])) := by
          rw [ArithmeticModel.reduce_smul, ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, MetricCone.dist_smul_smul, hCastHalf]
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
  have hMostDistBound : ω.ForMostGoodPrimes (S⁻¹ ^ 9) fun P =>
      dist (w.A.restrictValue P z) (w.coneSum2 P n ((fun _ => ![averageProfile a c, averageProfile a c]) P) (E P)) ≤
        (f P + f₂ P) / 2 + S⁻¹ ^ 2 :=
    PrimeWeights2.ForMostGoodPrimes.mono ω hZSpec hInvGLeInvSNinth fun P hP hGood10 => key P hP hGood10.1
  have hFourTauBounds : ∀ P ∈ ω.S, Bounds5 (4 * tau2 S) (E P) V := fun P hP => bounds_mono_tau (hE P hP) (by linarith)
  have hfin := w.rational_approx_of_local_closeness hreg hRepeatedWeightSpec hz hHalfCubeSumLeSeventh E hFourTauBounds hAverageNonneg (by linarith) hWeightedAverageLeE hMostDistBound
  refine hfin.mono ?_ ?_
  · have hLogGNonneg : 0 ≤ Real.log G := Real.log_nonneg (by linarith)
    have h1 : (10 : ℝ) ^ 4 ≤ S ^ 2 := by nlinarith
    have h2 : (10 : ℝ) ^ 4 * (1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1) * Real.log G ≤ S ^ 2 * S ^ 4 * S := by
      have h3 : 1 / 2 * S ^ 3 + 1 / 2 * S ^ 3 + 1 ≤ S ^ 4 := by linarith
      gcongr
    have h4 : S ^ 2 * S ^ 4 * S ≤ S ^ 30 := by
      rw [show S ^ 2 * S ^ 4 * S = S ^ 7 by ring]
      exact pow_le_pow_right₀ hS1 (by norm_num)
    linarith
  · have h1 : 0 ≤ 1 / S := by positivity
    have h2 : (2 : ℝ) / S = 2 * (1 / S) := by ring
    linarith


end TwoProfileCone
end ZeroEstimates
