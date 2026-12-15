/- Reading edition
Bounds the self cross energy by n log Y, shows a shifted sum map is balanced, bounds the
norm of a perpendicular box sum by √T, and shows shifted approximant boxes lie within the
level-two scale.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.G.GramLowerBoundsFromShiftData
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.L.LocalShiftInvariance
public import P.Zeta.C.CarryShiftComparison
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.PrimeCoordinates.N.NondegenerateVariablesAndDigitRecombination

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem le_of_eval_eq_right {Γ Δ' : Type} [Fintype Γ] [Fintype Δ'] {act : Γ → Δ' → Γ} {ξ : StructuralData w Γ} {y y' : StructuralData w Δ'}
    {δ : ℝ} (h : Le act ξ y δ) (hy : ∀ V, y.Y V = y'.Y V) : Le act ξ y' δ :=
  ⟨h.1, fun A V hPairNondegenerate6 => by rw [← hy V]; exact h.2 A V hPairNondegenerate6⟩

theorem crossEnergy_self_le_n_log_Y {Q' : ℕ} [NeZero Q'] (J : w.VanishingWeights sc Q' a) (hX : ∃ X : SampleDomain → ZMod Q', Uniform2 X) :
    crossEnergy sc.n a a ≤ sc.n * Real.log sc.Y := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨P, hPAdmissible, _⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω (J.names X hX) sc.e_lt_one
  have h7 := sc.ω.primeGe P hPAdmissible
  have hlo : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hPAdmissible).1
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hPAdmissible).2
  have hOneLeY : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2]⟩
  exact crossEnergy_le_log_Y J.toBoundedStep.1 J.le_one hOneLeY hs

theorem isBalanced_add_shift {Δ : Type} [Fintype Δ] (κ : Δ → ℤ) :
    isBalancedMap fun v : ZMod q × Δ => v.1 + ((κ v.2 : ℤ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × Δ // v.1 + ((κ v.2 : ℤ) : ZMod q) = c} ≃ Δ :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((κ d : ℤ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, hPairEq⟩ := v
        ext <;> simp [← hPairEq]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, mul_comm]

theorem sq_rpow_eq_rpow_two_mul2 {T : ℝ} (hT : 0 < T) (r : ℝ) : (T ^ r) ^ 2 = T ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  ring_nf

theorem norm_box_smul_le_sqrt {X' : Type*} [MetricSpace X'] [MetricCone X'] [CompleteCATZeroSpace X'] {x F : X'} {θ : ℝ≥0}
    (hThetaLeOne : θ ≤ 1) (hip : pairing2 x F = 0) {N T : ℝ} (hT : 0 < T) (hx : norm2 x ^ 2 ≤ N) (hF : norm2 F ^ 2 ≤ N)
    (hN : 2 * N ≤ T) : norm2 (x ⊞₂ θ • F) ≤ T ^ (1 / 2 : ℝ) := by
  have hThetaNonneg : (0 : ℝ) ≤ θ := θ.2
  have hThetaLeOne2 : (θ : ℝ) ≤ 1 := by exact_mod_cast hThetaLeOne
  have hThetaSqLeOne : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
  have hThetaSqMulBound := mul_le_mul hThetaSqLeOne hF (sq_nonneg _) zero_le_one
  have hs0 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT.le _
  have hSqrtAux2 : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by rw [sq_rpow_eq_rpow_two_mul2 hT]; norm_num
  have hsq : norm2 (x ⊞₂ θ • F) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [hSqrtAux2, normOf_box_sq, normOf_smul, inner_smul_right2, hip, mul_zero, mul_zero, add_zero, mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (normOf_nonneg _) hs0 two_ne_zero).1 hsq

theorem error_budget_le_level_two_sq (hT : isAdmissible2 sc) :
    2 / sc.T + 2 * lowDigitSum sc 1 + 80 * (lowDigitSum sc 1 * sc.T ^ (1 / 2000 : ℝ)) ≤ lowDigitSum sc 2 ^ 2 := by
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hOneLeT5 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  have hTPos : 0 < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have he1 : lowDigitSum sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by simp only [lowDigitSum]; norm_num
  have hLowDigitSumTwo : lowDigitSum sc 2 = sc.T ^ (-(1 / 9) : ℝ) := by simp only [lowDigitSum]; norm_num
  have hE : lowDigitSum sc 1 * sc.T ^ (1 / 2000 : ℝ) = sc.T ^ (-(1 / 3) + 1 / 2000 : ℝ) := by
    rw [he1, ← Real.rpow_add hTPos]
  have hOneLeScale5 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hInvTLe3 : 1 / sc.T ≤ lowDigitSum sc 1 * sc.T ^ (1 / 2000 : ℝ) := by
    rw [hE, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hLowDigitLe2 : lowDigitSum sc 1 ≤ lowDigitSum sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
    le_mul_of_one_le_right (by rw [he1]; exact Real.rpow_nonneg hTPos.le _) hOneLeScale5
  have hEightyFourLeTPow : (84 : ℝ) ≤ sc.T ^ (1991 / 18000 : ℝ) := by
    have hb : (84 : ℝ) ^ 10 ≤ sc.T := by
      have h1 : (84 : ℝ) ^ 10 ≤ 10 ^ 20 := by norm_num
      have h2 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h1.trans (h2.trans hTPos4)
    have hr := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hRootEq2 : ((84 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = 84 := by
      rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [hRootEq2] at hr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num))
  have hsplit : lowDigitSum sc 2 ^ 2 = sc.T ^ (1991 / 18000 : ℝ) * (lowDigitSum sc 1 * sc.T ^ (1 / 2000 : ℝ)) := by
    rw [hE, ← Real.rpow_add hTPos, hLowDigitSumTwo, sq_rpow_eq_rpow_two_mul2 hTPos]; norm_num
  have hEpos : 0 ≤ lowDigitSum sc 1 * sc.T ^ (1 / 2000 : ℝ) := by rw [hE]; exact Real.rpow_nonneg hTPos.le _
  rw [hsplit]
  have hTwoDivT : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [hTwoDivT, hInvTLe3, hLowDigitLe2, mul_le_mul_of_nonneg_right hEightyFourLeTPow hEpos]

theorem dist_shift_box_le_level_two {θ : ℝ≥0} (haLeTheta : ∀ m μ, a m μ ≤ θ) (hThetaLeOne : θ ≤ 1) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (_J : w.VanishingWeights sc Q a)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (hZetaAux : w.VanishingWeights sc Q₂ a) {ζ : CellStableFamily w sc q a} (hζ : CellApproximationBounds ζ)
    {Δ : Type} [Fintype Δ] {β : SampleDomain → Δ} (hβ : Loc β) (hBeta4 : Uniform2 β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) {X : SampleDomain → ZMod q} (hX : Uniform2 X)
    (hIndepXBeta : Indep X β) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (ζ.Y (shift2 X (κ ∘ β)) ⊞₂ θ • partitionValue w.A.toEquivariantModel β) (ζ.Y X ⊞₂ θ • partitionValue w.A.toEquivariantModel β) ≤
      lowDigitSum sc 2 := by
  have hTPos4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hOneLeT5 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPos4
  have hTPos : 0 < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hOneLeTTen : 1 ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hQCastNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hQLeUpper : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hQCastNonneg hOneLeTTen) hQ
  have hKappaAbsMulLeQ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q := fun d => (hκ d).trans hQLeUpper
  have hShiftProperties := Indep.shearMatrix hX hIndepXBeta fun d => Equiv.addRight ((κ d : ℤ) : ZMod q)
  have hShiftNondeg : Uniform2 (shift2 X (κ ∘ β)) := hShiftProperties.1
  have hShiftIndep5 : Indep (shift2 X (κ ∘ β)) β := hShiftProperties.2
  set F := partitionValue w.A.toEquivariantModel β with hFEq5
  set u := ζ.Y X with huEq
  set u' := ζ.Y (shift2 X (κ ∘ β)) with hUPrime3
  let y : StructuralData w (ZMod q × Δ) :=
    add (comap2 Prod.fst fst_isBalanced ζ.toStructuralData) (reweight θ Prod.snd (topPath : StructuralData w (ZMod q × Δ)))
  have hYDecomp : ∀ V : SampleDomain → ZMod q × Δ,
      y.Y V = ζ.Y (fun o => (V o).1) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2) := by
    intro V
    show ζ.Y (fun o => (V o).1) ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2)) = _
    rw [box_comm (0 : w.A.M.F), box_zero]
  have L1 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => addLiftedResidue Q q b v.1) _J.toRationalApproximantFamily.toStructuralData y (lowDigitSum sc 1) :=
    le_add_right2 (le_comap_right (le_regular_of_le (fun m μ => le_refl (a m μ)) _J _J hQ₂ hLogQTwoLe hZetaAux hζ hQ hLogQBound4 hT)
      (fst_isBalanced (Γ := ZMod q) (Φ := Δ))) _
  have hFiltLe : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toRationalApproximantFamily.toStructuralData
      (reweight θ Prod.snd (topPath : StructuralData w (ZMod q × Δ))) (lowDigitSum sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V hPairNondegenerate6 => ?_⟩
    obtain ⟨hA, hV, hAMemV⟩ := (nondegenerate_pair_iff (E := A) (E' := V)).1 hPairNondegenerate6
    obtain ⟨hV1, hV2, -⟩ := (nondegenerate_pair_iff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have hIndepSnd : Indep A (fun o => (V o).2) := hAMemV.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have hSecondEntropyBound : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [Uniform2.H hV2]; rw [Uniform2.H hBeta4] at hH; exact hH
    have h := ShiftEstimates2.local_shift_dist_le_lowDigitSum hT hLogQBound4 _J haLeTheta hA hV2.1 hIndepSnd hSecondEntropyBound κ hKappaAbsMulLeQ
    show dist (_J.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2)))
      (_J.Y (fun o => A o + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂
        ((0 : w.A.M.F) ⊞₂ θ • partitionValue w.A.toEquivariantModel (fun o => (V o).2))) ≤ lowDigitSum sc 1
    rw [box_comm (0 : w.A.M.F), box_zero, dist_comm]
    exact h
  have L2 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toRationalApproximantFamily.toStructuralData y
      (lowDigitSum sc 1) :=
    le_of_eval_eq_right (le_add_right2 hFiltLe (comap2 Prod.fst fst_isBalanced ζ.toStructuralData))
      (fun V => box_comm _ _)
  have hLevelsRelation := le_comp L1 L2
  let χ : ZMod q × Δ → ZMod q := fun v => v.1 + ((κ v.2 : ℤ) : ZMod q)
  have L : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + (((χ v).val : ℕ) : ZMod Q)) _J.toRationalApproximantFamily.toStructuralData y
      (4 * lowDigitSum sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V hPairNondegenerate6 => ?_⟩
    obtain ⟨hA, hV, hAMemV⟩ := (nondegenerate_pair_iff (E := A) (E' := V)).1 hPairNondegenerate6
    obtain ⟨hV1, hV2, hVAuxiliary⟩ := (nondegenerate_pair_iff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h1 := hLevelsRelation.2 A V hPairNondegenerate6
    have h2 := ShiftEstimates2.carry_shift_dist_le2 hT hLogQBound4 hQ _J hA hV1 hV2.1 hAMemV hVAuxiliary κ hκ
    calc dist (_J.Y A ⊞₂ y.Y V) (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V)
        ≤ dist (_J.Y A ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V) +
          dist (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V) := dist_triangle _ _ _
      _ ≤ (lowDigitSum sc 1 + lowDigitSum sc 1) + (2 * lowDigitSum sc 1 + 0) := by
          refine add_le_add h1 (le_trans (dist_box_eq_of_compatible _ _ _ _) ?_)
          rw [dist_self]
          exact add_le_add h2 le_rfl
      _ = 4 * lowDigitSum sc 1 := by ring
  have hG : crossEnergy sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (crossEnergy_self_le_n_log_Y _J ⟨_, (PrimeCoordinates.exists_nondegenerate_indep (ZMod Q) hX.1).choose_spec.1⟩).trans hT.2.1
  set sqrtBound : ℝ := sc.T ^ (1 / 2000 : ℝ) with hSqrtDef2
  have hOneLeScale5 : 1 ≤ sqrtBound := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hSqrtBoundLe : sqrtBound ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have hSqrtBoundSq : sqrtBound ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [hSqrtDef2, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hga : crossEnergy sc.n a a ≤ sqrtBound ^ 2 := hSqrtBoundSq ▸ hG
  have hPairNondeg : Uniform2 (pair2 X β) := nondegenerate_pair_iff.2 ⟨hX, hBeta4, hIndepXBeta⟩
  have hYNormBound : ∀ V : SampleDomain → ZMod q × Δ, Uniform2 V → norm2 (y.Y V) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro V hV
    obtain ⟨hV1, hV2, hVAuxiliary⟩ := (nondegenerate_pair_iff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    rw [hYDecomp]
    have hGramPartitionZero : pairing2 (ζ.Y fun o => (V o).1) (partitionValue w.A.toEquivariantModel fun o => (V o).2) = 0 :=
      (gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) hVAuxiliary (ζ.fix _ hV1)).2
    have hPartitionNormSqBound : norm2 (partitionValue w.A.toEquivariantModel fun o => (V o).2) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [normFromZero_partitionElement_sq hV2.1, Uniform2.H hV2]; rw [Uniform2.H hBeta4] at hH; exact hH
    have hnx := abs_le.1 (hζ.norm_sq_eq_weighted_step_sum _ hV1)
    have hInvTLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; exact hOneLeT5
    have hSmallPowLeSqrt : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    have hSqrtAux2 : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by rw [sq_rpow_eq_rpow_two_mul2 hTPos]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hTPos.le _
    have hNineLeT : (9 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (9 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTPos4
    have hThreeLeSqrtT : 3 ≤ sc.T ^ (1 / 2 : ℝ) := by nlinarith only [hSqrtAux2, hNineLeT, hs0]
    refine norm_box_smul_le_sqrt hThetaLeOne hGramPartitionZero hTPos (N := sc.T ^ (1 / 1000 : ℝ) + 1)
      (by linarith only [hnx.2, hG, hInvTLeOne]) (by linarith only [hPartitionNormSqBound]) ?_
    nlinarith only [hSmallPowLeSqrt, hSqrtAux2, hThreeLeSqrtT, hs0]
  have hip := gram_lower_bound_of_le hT hOneLeScale5 hSqrtBoundLe hga hga χ (isBalanced_add_shift κ) _J y hYNormBound L hQ hLogQBound4 _J hζ hPairNondeg
  rw [hYDecomp] at hip
  change crossEnergy sc.n a a - lowDigitSum sc 1 - 10 * (4 * lowDigitSum sc 1) * sqrtBound ≤ pairing2 (u ⊞₂ θ • F) u' at hip
  have hXNormSqBounds := abs_le.1 (hζ.norm_sq_eq_weighted_step_sum X hX)
  have hShiftNormSqBounds := abs_le.1 (hζ.norm_sq_eq_weighted_step_sum _ hShiftNondeg)
  have h0 : pairing2 u F = 0 := (gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) hIndepXBeta (ζ.fix X hX)).2
  have hGramShiftFZero : pairing2 u' F = 0 := (gram_pair_of_indep_fixed (W := w.A.toEquivariantModel) hShiftIndep5 (ζ.fix _ hShiftNondeg)).2
  set f := θ • F with hfEqSmul
  have hGramScaledZero : pairing2 u f = 0 := by rw [hfEqSmul, inner_smul_right2, h0, mul_zero]
  have hGramShiftScaledZero : pairing2 u' f = 0 := by rw [hfEqSmul, inner_smul_right2, hGramShiftFZero, mul_zero]
  have hn1 : norm2 (u ⊞₂ f) ^ 2 = norm2 u ^ 2 + norm2 f ^ 2 := by rw [normOf_box_sq, hGramScaledZero]; ring
  have hn2 : norm2 (u' ⊞₂ f) ^ 2 = norm2 u' ^ 2 + norm2 f ^ 2 := by rw [normOf_box_sq, hGramShiftScaledZero]; ring
  have hsup : pairing2 (u ⊞₂ f) u' + pairing2 (u ⊞₂ f) f ≤ pairing2 (u ⊞₂ f) (u' ⊞₂ f) := inner_box_left_of_compatible _ _ _
  have hff : norm2 f ^ 2 ≤ pairing2 (u ⊞₂ f) f := by
    have h := inner_box_left_of_compatible f u f
    rw [inner_comm f u, hGramScaledZero, inner_self, zero_add] at h
    rwa [inner_comm]
  have hTranslatedDistSqBound : dist (u' ⊞₂ f) (u ⊞₂ f) ^ 2 ≤ 2 / sc.T + 2 * lowDigitSum sc 1 + 80 * (lowDigitSum sc 1 * sqrtBound) := by
    rw [dist_sq_eq_norm_sq_sub_inner, hn1, hn2, inner_comm (u' ⊞₂ f)]
    have hTwoDivT : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith only [hsup, hff, hip, hXNormSqBounds.2, hShiftNormSqBounds.2, hTwoDivT]
  have hLowSumNonneg : 0 ≤ lowDigitSum sc 2 := Real.rpow_nonneg hTPos.le _
  exact (pow_le_pow_iff_left₀ dist_nonneg hLowSumNonneg two_ne_zero).1 (hTranslatedDistSqBound.trans (hSqrtDef2 ▸ error_budget_le_level_two_sq hT))

end ZetaTheory.PrimePowerApproximation
