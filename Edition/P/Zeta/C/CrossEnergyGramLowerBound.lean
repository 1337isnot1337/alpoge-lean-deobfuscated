/- Reading edition
Proves the shifted difference map is balanced, removes shift terms from an approximation
relation, records low digit sum budgets, and bounds cross-energy minus an error by a Gram
pairing.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.G.GramLowerBoundsFromShiftData
public import P.Zeta.I.IndependentSumGram
public import P.Zeta.C.CarryShiftComparison
public import P.Zeta.G.GramBoxEstimates
public import P.Zeta.B.BasicNormBounds
public import P.ZeroEstimates.C.ConeProfileTruncationSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

namespace GramLower

theorem log_bounds_of_exp_bounds {T x : ℝ} (hT : 1 ≤ T)
    (width_params_exist : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hTPos4 : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := width_params_exist

theorem exists_two_moduli_with_log_bounds {T : ℝ} (hT : 4 ≤ T)
    (width_params_exist : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (hqLeExp : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hOneLeExp : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have hOneLeTPowTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hOneLeT5
  have hOneLeExpMulTPowTen : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le hOneLeExp hOneLeTPowTen
  have hqLeExp2 : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have hqCastPos : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hqCastPos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hqLeExp
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, hQUpper9, hQLower10⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
      Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 ≤ Q :=
    ⟨⌊Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2⌋₊, Nat.floor_le (by positivity), by
      have h1 := Nat.lt_floor_add_one (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2)
      linarith⟩
  obtain ⟨Q₂, hQTwoLower3, hQTwoUpper⟩ : ∃ Q₂ : ℕ, (Q : ℝ) * T ^ 10 ≤ Q₂ ∧ (Q₂ : ℝ) < Q * T ^ 10 + 1 :=
    ⟨⌈(Q : ℝ) * T ^ 10⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hC : 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have h := mul_le_mul (mul_le_mul hOneLeExpMulTPowTen hOneLeTPowTen zero_le_one (by positivity)) hT (by norm_num) (by positivity)
    calc (4 : ℝ) = 1 * 1 * 4 := by norm_num
      _ ≤ _ := h
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by
    calc (Q : ℝ) * T ^ 10 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 * T ^ 10 :=
          mul_le_mul_of_nonneg_right hQUpper9 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have hExpLeQ : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) hOneLeTPowTen).trans hQLower10
  have hQLeQMulTPowTen : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) hOneLeTPowTen
  have hQPos9 : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hExpLeQ
  have hTPowElevenLeTwentyOne : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hQLeExpMulTPowTwentyOne : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left hTPowElevenLeTwentyOne hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast hQPos9, by exact_mod_cast (lt_of_lt_of_le hQPos9 (hQLeQMulTPowTen.trans hQTwoLower3)), ?_, hQTwoLower3,
    log_bounds_of_exp_bounds hOneLeT5 width_params_exist hExpLeQ hQLeExpMulTPowTwentyOne, log_bounds_of_exp_bounds hOneLeT5 width_params_exist (hExpLeQ.trans (hQLeQMulTPowTen.trans hQTwoLower3)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right hqLeExp2 (by positivity)).trans hQLower10


theorem isDecreasingProfile_smul8 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.IsDecreasingProfile n a) (t : ℝ≥0) :
    ZeroEstimates.IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun j => (hm j).const_smul t, ⟨t * B, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB j μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti j μ) (by positivity)
  · funext μ; simp [hz j hj]

theorem isBandConstant_smul3 {inducedMap : ExtendedGridPoint} {a : ℕ → ℝ → ℝ≥0} (ha : inducedMap.IsBandConstant a) (t : ℝ≥0) :
    inducedMap.IsBandConstant (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 m μ hμ, mul_zero]

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' : ℕ} [NeZero q] [NeZero q']

theorem shiftDifference_isBalanced : isBalancedMap (fun a : ZMod q × ZMod q' => a.1 - ((a.2.val : ℕ) : ZMod q)) := by
  intro c
  have e : {a : ZMod q × ZMod q' // a.1 - ((a.2.val : ℕ) : ZMod q) = c} ≃ ZMod q' :=
    { toFun := fun a => a.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod q), x), by simp⟩
      left_inv := by
        rintro ⟨⟨z, x⟩, h⟩
        simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true]
        rw [← h]; ring
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

theorem le_drop_shift_terms (hT : PrimePowerApproximation.isAdmissible2 sc) {Q : ℕ} [NeZero Q] (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq : (q : ℝ) * sc.T ^ 10 ≤ Q) (hq' : (q' : ℝ) * sc.T ^ 4 ≤ q) {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc Q a)
    {y : StructuralData w (ZMod q × ZMod q')} {δ : ℝ}
    (h : Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') =>
      B + (((d.1 - ((d.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + ((d.2.val : ℕ) : ZMod Q)) J.toRationalApproximantFamily.toStructuralData y δ) :
    Le (fun (B : ZMod Q) (d : ZMod q × ZMod q') => B + ((d.1.val : ℕ) : ZMod Q)) J.toRationalApproximantFamily.toStructuralData y
      (δ + 2 * PrimePowerApproximation.lowDigitSum sc 1) := by
  refine ⟨fun d => (Equiv.addRight _).bijective, fun A X hAX => ?_⟩
  let e : ZMod q × ZMod q' ≃ ZMod q × ZMod q' :=
    { toFun := fun v => (v.1 - ((v.2.val : ℕ) : ZMod q), v.2)
      invFun := fun v => (v.1 + ((v.2.val : ℕ) : ZMod q), v.2)
      left_inv := fun v => by simp
      right_inv := fun v => by simp }
  have hE : Uniform2 (pair2 A fun o => e (X o)) :=
    nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv ((Equiv.refl (ZMod Q)).prodCongr e)) _ hAX
  obtain ⟨hA, hSndNondeg, hIE⟩ := nondegenerate_pair_iff.1 hE
  obtain ⟨hX1, hβ, hI1⟩ := nondegenerate_pair_iff.1 (show Uniform2 (pair2 (fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (fun o => (X o).2)) from hSndNondeg)
  have hκ : ∀ x : ZMod q', |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 ≤ q := by
    intro x
    have hx : (x.val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt x).le
    have hTPowLe11 : (0 : ℝ) ≤ sc.T ^ 4 := by positivity
    calc |(((x.val : ℕ) : ℤ) : ℝ)| * sc.T ^ 4 = (x.val : ℝ) * sc.T ^ 4 := by
          rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
      _ ≤ q' * sc.T ^ 4 := mul_le_mul_of_nonneg_right hx hTPowLe11
      _ ≤ q := hq'
  have hw := PrimePowerApproximation.ShiftEstimates2.carry_shift_dist_le2 hT hLogQBound4 hq J (A := A) (X := fun o => (X o).1 - (((X o).2.val : ℕ) : ZMod q))
    (β := fun o => (X o).2) hA hX1 hβ.1 (show Indep A (pair2 _ _) from hIE) hI1 (fun x : ZMod q' => ((x.val : ℕ) : ℤ)) hκ
  have h1 := h.2 A X hAX
  calc dist (J.toRationalApproximantFamily.toStructuralData.Y A ⊞₂ y.Y X)
        (J.toRationalApproximantFamily.toStructuralData.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
      ≤ dist (J.toRationalApproximantFamily.toStructuralData.Y A ⊞₂ y.Y X) (J.toRationalApproximantFamily.toStructuralData.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
        + dist (J.toRationalApproximantFamily.toStructuralData.Y (fun o =>
            A o + ((((X o).1 - (((X o).2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q) + (((X o).2.val : ℕ) : ZMod Q)) ⊞₂ y.Y X)
          (J.toRationalApproximantFamily.toStructuralData.Y (fun o => A o + (((X o).1.val : ℕ) : ZMod Q)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ δ + 2 * PrimePowerApproximation.lowDigitSum sc 1 := by
        refine add_le_add h1 ((dist_add_right_le _ _ _).trans ?_)
        have hw' := hw
        simp only [Int.cast_natCast, sub_add_cancel] at hw'
        exact hw'


theorem lowDigitSum_budget_bounds {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) :
    PrimePowerApproximation.lowDigitSum sc 1 + 10 * (PrimePowerApproximation.lowDigitSum sc 1 + PrimePowerApproximation.lowDigitSum sc 1 + 2 * PrimePowerApproximation.lowDigitSum sc 1) * sc.T ^ (1 / 1000 : ℝ) ≤ PrimePowerApproximation.lowDigitSum sc 2 ∧
    ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) → x ≤ sc.T ^ (1 / 2 : ℝ) / 2 := by
  have hPowCompare : (2 : ℝ) ^ 9000 ≤ (10 : ℝ) ^ 5000 := by
    calc (2 : ℝ) ^ 9000 = 8 ^ 3000 := by rw [show (9000 : ℕ) = 3 * 3000 from rfl, pow_mul]; norm_num
      _ ≤ 10 ^ 3000 := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set r := sc.T ^ (1 / 9000 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hTPos4 _
  have hRpowEq : ∀ x : ℝ, sc.T ^ x = r ^ (9000 * x) := fun x => by
    rw [hr, ← Real.rpow_mul hTPos4.le]; ring_nf
  have hTwoLeR : (2 : ℝ) ≤ r := by
    have h : ((2 : ℝ) ^ (9000 : ℕ) : ℝ) ≤ sc.T := hPowCompare.trans hT.1
    calc (2 : ℝ) = ((2 : ℝ) ^ (9000 : ℕ)) ^ (1 / 9000 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ r := Real.rpow_le_rpow (by positivity) h (by norm_num)
  have hr1 : (1 : ℝ) ≤ r := by linarith
  have e1 : PrimePowerApproximation.lowDigitSum sc 1 = r ^ (-3000 : ℝ) := by unfold PrimePowerApproximation.lowDigitSum; rw [hRpowEq]; norm_num
  have e2 : PrimePowerApproximation.lowDigitSum sc 2 = r ^ (-1000 : ℝ) := by unfold PrimePowerApproximation.lowDigitSum; rw [hRpowEq]; norm_num
  have hT1000 : sc.T ^ (1 / 1000 : ℝ) = r ^ (9 : ℕ) := by rw [hRpowEq, ← Real.rpow_natCast]; norm_num
  have hTHalf : sc.T ^ (1 / 2 : ℝ) = r ^ (4500 : ℕ) := by rw [hRpowEq, ← Real.rpow_natCast]; norm_num
  have hR6 : (64 : ℝ) ≤ r ^ 6 := by
    have := pow_le_pow_left₀ (by norm_num) hTwoLeR 6; norm_num at this; linarith
  have hR9One : (1 : ℝ) ≤ r ^ 9 := one_le_pow₀ hr1
  refine ⟨?_, fun x hx0 hx => ?_⟩
  · have key : 1 + 40 * r ^ 9 ≤ r ^ (2000 : ℝ) := by
      rw [show (2000 : ℝ) = ((2000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      calc 1 + 40 * r ^ 9 ≤ 64 * r ^ 9 := by linarith
        _ ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right hR6 (by positivity)
        _ = r ^ 15 := by ring
        _ ≤ r ^ 2000 := pow_le_pow_right₀ hr1 (by norm_num)
    rw [e1, e2, hT1000]
    calc r ^ (-3000 : ℝ) + 10 * (r ^ (-3000 : ℝ) + r ^ (-3000 : ℝ) + 2 * r ^ (-3000 : ℝ)) * r ^ 9
        = r ^ (-3000 : ℝ) * (1 + 40 * r ^ 9) := by ring
      _ ≤ r ^ (-3000 : ℝ) * r ^ (2000 : ℝ) := mul_le_mul_of_nonneg_left key (by positivity)
      _ = r ^ (-1000 : ℝ) := by rw [← Real.rpow_add hr0]; norm_num
  · rw [hT1000] at hx
    rw [hTHalf]
    have hSqBound : 2 * r ^ 9 ≤ (r ^ 4500 / 2) ^ 2 := by
      have h1 : r ^ 15 ≤ r ^ 9000 := pow_le_pow_right₀ hr1 (by norm_num)
      have h2 : 8 * r ^ 9 ≤ r ^ 15 := by
        calc 8 * r ^ 9 ≤ r ^ 6 * r ^ 9 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = r ^ 15 := by ring
      calc 2 * r ^ 9 ≤ r ^ 9000 / 4 := by linarith
        _ = (r ^ 4500 / 2) ^ 2 := by ring
    by_contra hc
    push_neg at hc
    have := pow_lt_pow_left₀ hc (by positivity) (two_ne_zero)
    linarith

end GramLower

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem crossEnergy_sub_le_gram2 (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {approxQGPrime : CellStableFamily w sc q ((1 - lam) • g')} {approxQPrimeG : CellStableFamily w sc q' ((1 - lam) • g)} (hApproxQGPrime : PrimePowerApproximation.CellApproximationBounds approxQGPrime)
    (hApproxQPrimeG : PrimePowerApproximation.CellApproximationBounds approxQPrimeG) {d : ℕ → ℝ → ℝ≥0} (hd : ZeroEstimates.IsDecreasingProfile sc.n d) (hdt : inducedMap.IsBandConstant d)
    (hdLeTop : ∀ j μ, d j μ ≤ top j μ) {approxC : CellStableFamily w sc q d} (hApprox36 : PrimePowerApproximation.CellApproximationBounds approxC)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    ZeroEstimates.crossEnergy sc.n ((1 - lam) • g) d - PrimePowerApproximation.lowDigitSum sc 2 ≤
      pairing2 (approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X') (approxC.Y Z) := by
  classical
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.prime_power_scale_of_bounds.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPowLe11 : (4 : ℝ) ≤ sc.T := by linarith
  have hqPos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, hQPos9, hQTwoNonneg, hqLeQ, hQLeQTwo, ⟨hQLower10, hQUpper9⟩, ⟨hQTwoLower3, hQTwoUpper⟩⟩ :=
    GramLower.exists_two_moduli_with_log_bounds hTPowLe11 H.width_params_exist hqPos H.log_q_le
  haveI : NeZero Q := ⟨hQPos9.ne'⟩
  haveI : NeZero Q₂ := ⟨hQTwoNonneg.ne'⟩
  obtain ⟨-, sg, sgOther, -⟩ := H.toBoundedStep
  obtain ⟨-, tg, tg', -⟩ := H.tiles
  have hg' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_trans (le_add_of_nonneg_left (by positivity)) (H.le_top j μ)
  have hgg : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (H.hGLeGPrime j μ) (by positivity)
  have hg : ∀ j μ, ((1 - lam) • g) j μ ≤ top j μ := fun j μ => (hgg j μ).trans (hg' j μ)
  have hApplied := H.exists_good_modulus _ (GramLower.isDecreasingProfile_smul8 sgOther (1 - lam)) (GramLower.isBandConstant_smul3 tg' (1 - lam)) hg'
  have hScaledG := H.exists_good_modulus _ (GramLower.isDecreasingProfile_smul8 sg (1 - lam)) (GramLower.isBandConstant_smul3 tg (1 - lam)) hg
  have hAtD := H.exists_good_modulus d hd hdt hdLeTop
  have hVanishingScaledGPrime : w.VanishingWeights sc Q ((1 - lam) • g') := (hApplied.1 Q hQLower10 hQUpper9).some
  have hVanishingScaledG : w.VanishingWeights sc Q ((1 - lam) • g) := (hScaledG.1 Q hQLower10 hQUpper9).some
  have hVanishingScaledGQTwo : w.VanishingWeights sc Q₂ ((1 - lam) • g) := (hScaledG.1 Q₂ hQTwoLower3 hQTwoUpper).some
  have hVanishingD : w.VanishingWeights sc Q d := (hAtD.1 Q hQLower10 hQUpper9).some
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) (by positivity)).trans H.qq
  have hqCastLeQ : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT5)).trans hqLeQ
  have hQPrimeMulTPowLeQ : (q' : ℝ) * sc.T ^ 10 ≤ Q := H.qq.trans hqCastLeQ
  have L1 := PrimePowerApproximation.le_regular_of_le hgg hVanishingScaledG hVanishingScaledGPrime hQLeQTwo hQTwoUpper hVanishingScaledGQTwo hApproxQGPrime hqLeQ hQUpper9 H.prime_power_scale_of_bounds
  have L2 := PrimePowerApproximation.le_regular_of_le (fun _ _ => le_rfl) hVanishingScaledG hVanishingScaledG hQLeQTwo hQTwoUpper hVanishingScaledGQTwo hApproxQPrimeG hQPrimeMulTPowLeQ hQUpper9 H.prime_power_scale_of_bounds
  have hFirstMap := le_comap_right L1 (GramLower.shiftDifference_isBalanced (q := q) (q' := q'))
  have hSecondMap := le_comap_right L2 (snd_isBalanced (Φ := ZMod q) (Γ := ZMod q'))
  set u := comap2 _ (GramLower.shiftDifference_isBalanced (q := q) (q' := q')) approxQGPrime.toStructuralData with hu
  set v := comap2 _ (snd_isBalanced (Φ := ZMod q) (Γ := ZMod q')) approxQPrimeG.toStructuralData with hWitness
  have hAtV := le_add_right2 hFirstMap v
  have M2 := le_of_close_right (le_add_right2 hSecondMap u) (y' := add u v) (e := 0) (fun X _ => by
    rw [dist_le_zero]; exact box_comm _ _)
  have M := le_comp hAtV M2
  have M' := GramLower.le_drop_shift_terms H.prime_power_scale_of_bounds hQUpper9 hqLeQ hq hVanishingScaledG (y := add u v) (δ := PrimePowerApproximation.lowDigitSum sc 1 + (PrimePowerApproximation.lowDigitSum sc 1 + 2 * 0)) M
  obtain ⟨E, hE, -⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep (ZMod Q) hIndep.1
  have hOneLeTRpow : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT5 (by norm_num)
  have hsq : sc.T ^ (1 / 1000 : ℝ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 := by nlinarith
  have hga : crossEnergy sc.n ((1 - lam) • g) ((1 - lam) • g) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((PrimePowerApproximation.GramBoxEstimates.crossEnergy_self_le hVanishingScaledG hE).trans H.prime_power_scale_of_bounds.2.1).trans hsq
  have hgd : crossEnergy sc.n d d ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ 2 :=
    ((PrimePowerApproximation.GramBoxEstimates.crossEnergy_self_le hVanishingD hE).trans H.prime_power_scale_of_bounds.2.1).trans hsq
  obtain ⟨hfin, hnb⟩ := GramLower.lowDigitSum_budget_bounds H.prime_power_scale_of_bounds
  have hy : ∀ X : SampleDomain → ZMod q × ZMod q', Uniform2 X → norm2 ((add u v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro X hX
    have h1 := PrimePowerApproximation.DigitLift.norm_sq_approximant_le H.prime_power_scale_of_bounds hVanishingScaledGPrime hApproxQGPrime
      (nondegenerate_comp_balanced (GramLower.shiftDifference_isBalanced (q := q) (q' := q')) X hX)
    have h2 := PrimePowerApproximation.DigitLift.norm_sq_approximant_le H.prime_power_scale_of_bounds hVanishingScaledG hApproxQPrimeG (nondegenerate_comp_balanced snd_isBalanced X hX)
    have n1 := hnb _ (normOf_nonneg _) h1
    have hNormBound := hnb _ (normOf_nonneg _) h2
    calc norm2 ((add u v).Y X) ≤ norm2 (u.Y X) + norm2 (v.Y X) := PrimePowerApproximation.IndependentSums.norm_box_le_add _ _
      _ ≤ sc.T ^ (1 / 2 : ℝ) / 2 + sc.T ^ (1 / 2 : ℝ) / 2 := add_le_add n1 hNormBound
      _ = sc.T ^ (1 / 2 : ℝ) := by ring
  have hip := PrimePowerApproximation.gram_lower_bound_of_le H.prime_power_scale_of_bounds hOneLeTRpow le_rfl hga hgd (χ := Prod.fst) fst_isBalanced hVanishingScaledG (add u v) hy M' hqLeQ hQUpper9 hVanishingD
    hApprox36 hIndep
  have hAddY : (add u v).Y (fun o => (Z o, X' o)) = approxQGPrime.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ approxQPrimeG.Y X' := rfl
  rw [hAddY] at hip
  linarith

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
