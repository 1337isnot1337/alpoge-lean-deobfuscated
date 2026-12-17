/- Reading edition
Shows logarithms in an exponential range lie in the window between T^{1/2000} and
T^{1/1000}, produces two nested scales, and bounds the distance after cutting out the
doubled partition terms. The names hQLower10, hQLe7, hQTwoLower3 and hQTwoUpper each
hold a scale bound in one place and a logarithmic window bound in another. The name
width_params_exist states existence. It holds the width inequality between the two
powers of T.
-/

module
public import P.Zeta.M.MixingStepHypotheses
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.S.ShiftInvariantApproximantBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem log_mem_window_of_bounds {T x : ℝ} (hT : 1 ≤ T)
    (width_params_exist : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ))
    (hlo : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ x) (hhi : x ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) :
    T ^ (1 / 2000 : ℝ) ≤ Real.log x ∧ Real.log x ≤ T ^ (1 / 1000 : ℝ) := by
  have hE : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hTPos : 0 < T := by linarith
  constructor
  · calc T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log x := Real.log_le_log hE hlo
  · calc Real.log x ≤ Real.log (Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21) := Real.log_le_log (hE.trans_le hlo) hhi
      _ = T ^ (1 / 2000 : ℝ) + 21 * Real.log T := by
        rw [Real.log_mul hE.ne' (by positivity), Real.log_exp, Real.log_pow]; push_cast; ring
      _ ≤ _ := width_params_exist

theorem exists_two_nested_scales {T : ℝ} (hT : 4 ≤ T)
    (width_params_exist : T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ)) {q : ℕ} (hq : 0 < q)
    (hLogQLeTPowInv2000 : Real.log q ≤ T ^ (1 / 2000 : ℝ)) :
    ∃ Q Q₂ : ℕ, 0 < Q ∧ 0 < Q₂ ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧ Real.log Q ≤ T ^ (1 / 1000 : ℝ)) ∧
      (T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ ∧ Real.log Q₂ ≤ T ^ (1 / 1000 : ℝ)) := by
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hOneLeExp : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (by positivity)
  have hOneLeTPowTen : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ hOneLeT
  have hOneLeExpMulTPowTen : 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 := one_le_mul_of_one_le_of_one_le hOneLeExp hOneLeTPowTen
  have hqCastLeExp : (q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) := by
    have hqCastPos : (0 : ℝ) < q := by exact_mod_cast hq
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hqCastPos).symm
      _ ≤ _ := Real.exp_le_exp.mpr hLogQLeTPowInv2000
  have h2 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by
    have h4 : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    calc Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 + 1 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * 4 / 2 := by linarith
      _ ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 10 * T / 2 := by linarith
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 := by ring
  obtain ⟨Q, hQLe7, hQLower10⟩ : ∃ Q : ℕ, (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 / 2 ∧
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
          mul_le_mul_of_nonneg_right hQLe7 (by positivity)
      _ = Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 / 2 := by ring
  have hExpLeQ : Real.exp (T ^ (1 / 2000 : ℝ)) ≤ Q := (le_mul_of_one_le_right (by positivity) hOneLeTPowTen).trans hQLower10
  have hQLeQMulTPowTen : (Q : ℝ) ≤ Q * T ^ 10 := le_mul_of_one_le_right (by positivity) hOneLeTPowTen
  have hQPos : (0 : ℝ) < Q := lt_of_lt_of_le (by positivity) hExpLeQ
  have hTPowElevenLeTwentyOne : T ^ 11 ≤ T ^ 21 := pow_le_pow_right₀ hOneLeT (by norm_num)
  have hEpos : 0 < Real.exp (T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have hQLeExpMulTPowTwentyOne : (Q : ℝ) ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 := by
    have : Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 21 :=
      mul_le_mul_of_nonneg_left hTPowElevenLeTwentyOne hEpos.le
    have : 0 ≤ Real.exp (T ^ (1 / 2000 : ℝ)) * T ^ 11 := by positivity
    linarith
  refine ⟨Q, Q₂, by exact_mod_cast hQPos, by exact_mod_cast (lt_of_lt_of_le hQPos (hQLeQMulTPowTen.trans hQTwoLower3)), ?_, hQTwoLower3,
    log_mem_window_of_bounds hOneLeT width_params_exist hExpLeQ hQLeExpMulTPowTwentyOne, log_mem_window_of_bounds hOneLeT width_params_exist (hExpLeQ.trans (hQLeQMulTPowTen.trans hQTwoLower3)) (by linarith)⟩
  exact (mul_le_mul_of_nonneg_right hqCastLeExp (by positivity)).trans hQLower10

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem cut_out_two_dist_le (H : ProfileTransferHypotheses w sc inducedMap q q' p g g' top lam)
    {approx : CellStableFamily w sc q p} (hTerm : PrimePowerApproximation.CellApproximationBounds approx)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (cut2 w.A.toEquivariantModel 2 (approx.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • partitionValue w.A.toEquivariantModel X' ⊞₂
        (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X'))
      (approx.Y Z ⊞₂ lam • partitionValue w.A.toEquivariantModel X') ≤ PrimePowerApproximation.lowDigitSum sc 2 := by
  classical
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) H.prime_power_scale_of_bounds.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hFourLeT : (4 : ℝ) ≤ sc.T := by linarith
  have hqPos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Q, Q₂, hQPos, hQTwoPos, hqLeQ, hQLeQTwo, ⟨hQLower10, hQLe7⟩, ⟨hQTwoLower3, hQTwoUpper⟩⟩ :=
    exists_two_nested_scales hFourLeT H.width_params_exist hqPos H.log_q_le
  haveI : NeZero Q := ⟨hQPos.ne'⟩
  haveI : NeZero Q₂ := ⟨hQTwoPos.ne'⟩
  have hpLeTop : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_self_add.trans (H.le_top j μ)
  have hsup := H.exists_good_modulus p H.toBoundedStep.1 H.tiles.1 hpLeTop
  have J : w.VanishingWeights sc Q p := (hsup.1 Q hQLower10 hQLe7).some
  have J₂ : w.VanishingWeights sc Q₂ p := (hsup.1 Q₂ hQTwoLower3 hQTwoUpper).some
  have hZUniform : Uniform2 Z := Uniform2.toPaired (E' := X') hIndep
  have hX' : Uniform2 X' := Uniform2.snd (E := Z) hIndep
  have hI : Indep Z X' := Uniform2.linear_independent_of_cover hIndep
  have hq : (q' : ℝ) * sc.T ^ 4 ≤ q :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by norm_num)) (by positivity)).trans H.qq
  have hqPrimeLeQ : (q' : ℝ) ≤ q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)).trans hq
  have hqCastLeQ : (q : ℝ) ≤ Q := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)).trans hqLeQ
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V →
      Uniform2 fun o => (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) (V o) := by
    intro V hV
    have h := Uniform2.toPaired (Uniform2.pair_add_function_of_snd (E := fun o => (V o).1) (E' := fun o => (V o).2) hV
      (fun d : ZMod q' => -((d.val : ℕ) : ZMod q)))
    simpa only [sub_eq_add_neg] using h
  have hf2 : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => Uniform2.toPaired (E' := fun o => (V o).2) hV
  let shiftedFamily : StructuralData w (ZMod q × ZMod q') :=
    reweight lam Prod.snd (approx.toStructuralData.comap2 (fun v : ZMod q × ZMod q' => v.1 - ((v.2.val : ℕ) : ZMod q)) hf1)
  let firstCoordFamily : StructuralData w (ZMod q × ZMod q') := reweight lam Prod.snd (approx.toStructuralData.comap2 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have hFamilyComparison : ControlledApprox shiftedFamily firstCoordFamily (PrimePowerApproximation.lowDigitSum sc 2) := by
    intro V hV
    have hFstUniform : Uniform2 fun o => (V o).1 := hf2 V hV
    have hSndUniform : Uniform2 fun o => (V o).2 := Uniform2.snd (E := fun o => (V o).1) hV
    have key := PrimePowerApproximation.dist_shift_box_le_level_two (a := p) (θ := lam) H.hPLeLam H.lam_le_one hqLeQ hQLe7 H.prime_power_scale_of_bounds J hQLeQTwo hQTwoUpper J₂ hTerm
      (β := fun o => (V o).2) hSndUniform.1 hSndUniform
      (by
        rw [hSndUniform.H, ZMod.card]
        exact (Real.log_le_log hqPrimePos (hqPrimeLeQ.trans hqCastLeQ)).trans hQLe7)
      hFstUniform (Uniform2.linear_independent_of_cover (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => -((d.val : ℕ) : ℤ)) (fun d => by
        have hValLeQPrime : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have habs : |((-((d.val : ℕ) : ℤ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by
          push_cast; rw [abs_neg]; exact abs_of_nonneg (by positivity)
        rw [habs]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right hValLeQPrime (by positivity)
          _ ≤ (q : ℝ) := hq)
    have hShiftFstEq : shift2 (fun o => (V o).1) ((fun d : ZMod q' => -((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [shift2, sub_eq_add_neg]
    rw [hShiftFstEq] at key
    exact key
  have h1 := ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd hFamilyComparison (pair2 Z X') hIndep
  have hx : Invariant2 Z (approx.Y Z) := approx.fix Z hZUniform
  have hx' : Invariant2 X' (lam • partitionValue w.A.toEquivariantModel X') := StructuralData.scaledPartition_fixed (w := w) lam X' hX'
  have h2 := regularize_Y_eq_of_split (w := w) 2 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) firstCoordFamily (pair2 Z X')
    hIndep hI hx hx' (approx.mean Z hZUniform) (StructuralData.scaledPartition_mean_zero (w := w) lam X' hX') rfl
  have e1 : (doubleReweightAndCut 2 Prod.fst Prod.snd shiftedFamily).Y (pair2 Z X') =
      cut2 w.A.toEquivariantModel 2 (approx.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • partitionValue w.A.toEquivariantModel X' ⊞₂
        (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (2 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') := rfl
  have e2 : firstCoordFamily.Y (pair2 Z X') = approx.Y Z ⊞₂ lam • partitionValue w.A.toEquivariantModel X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
