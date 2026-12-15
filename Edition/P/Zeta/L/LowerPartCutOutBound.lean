/- Reading edition
Bounds the distance between the unit-weight cut-out of the lower truncated family at the
lifted point and the lower family shifted by the θ-scaled partition term, by the second
low digit sum.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.C.CutOutCompatibilityLemmas
public import P.Zeta.S.ShiftInvariantApproximantBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ProductInterpolation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem lower_cutOut_dist_le_lowDigitSum (hThetaLeOne : θ ≤ 1) (hT : isAdmissible2 sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (hVanishMin : w.VanishingWeights sc Q (fun m μ => min (a m μ) θ)) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ))
    (hVanishMinLarge : w.VanishingWeights sc Q₂ (fun m μ => min (a m μ) θ)) {hLower7 : CellStableFamily w sc q (fun m μ => min (a m μ) θ)} (hLowerApprox2 : CellApproximationBounds hLower7)
    {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (cut2 w.A.toEquivariantModel 1 (hLower7.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • partitionValue w.A.toEquivariantModel X' ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X'))
      (hLower7.Y Z ⊞₂ θ • partitionValue w.A.toEquivariantModel X') ≤ lowDigitSum sc 2 := by
  classical
  have hZNondegenerate : Uniform2 Z := Uniform2.toPaired (E' := X') hIndep
  have hX' : Uniform2 X' := Uniform2.snd (E := Z) hIndep
  have hI : Indep Z X' := Uniform2.linear_independent_of_cover hIndep
  have hOneLeT : (1 : ℝ) ≤ sc.T := by
    exact le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hQPrimeLeQ : (q' : ℝ) ≤ q := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 4 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)
    linarith
  have hQLeBigQ : (q : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ (q : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeT)
    linarith
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hf1 : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) (V o) :=
    fun V hV => Uniform2.toPaired (Uniform2.pair_add_function_of_snd (E := fun o => (V o).1) (E' := fun o => (V o).2) hV (fun d : ZMod q' => ((d.val : ℕ) : ZMod q)))
  have hf2 : ∀ V : SampleDomain → ZMod q × ZMod q', Uniform2 V → Uniform2 fun o => (fun v : ZMod q × ZMod q' => v.1) (V o) :=
    fun V hV => Uniform2.toPaired (E' := fun o => (V o).2) hV
  let sumFamily : StructuralData w (ZMod q × ZMod q') := reweight θ Prod.snd (hLower7.toStructuralData.comap2 (fun v : ZMod q × ZMod q' => v.1 + ((v.2.val : ℕ) : ZMod q)) hf1)
  let fstFamily : StructuralData w (ZMod q × ZMod q') := reweight θ Prod.snd (hLower7.toStructuralData.comap2 (fun v : ZMod q × ZMod q' => v.1) hf2)
  have hControlledApprox : ControlledApprox sumFamily fstFamily (lowDigitSum sc 2) := by
    intro V hV
    have hFstNondegenerate : Uniform2 fun o => (V o).1 := hf2 V hV
    have hSndNondegenerate : Uniform2 fun o => (V o).2 := Uniform2.snd (E := fun o => (V o).1) hV
    have hSecondEntropyBound : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [hSndNondegenerate.H, ZMod.card]
      calc Real.log (q' : ℝ) ≤ Real.log Q := Real.log_le_log hqPrimePos (hQPrimeLeQ.trans hQLeBigQ)
        _ ≤ _ := hLogQBound4
    have key := dist_shift_box_le_level_two (a := fun m μ => min (a m μ) θ) (θ := θ) (fun m μ => min_le_right _ _) hThetaLeOne hQ hLogQBound4 hT hVanishMin
      hQ₂ hLogQTwoLe hVanishMinLarge hLowerApprox2 (β := fun o => (V o).2) hSndNondegenerate.1 hSndNondegenerate hSecondEntropyBound hFstNondegenerate (Uniform2.linear_independent_of_cover (E := fun o => (V o).1) (E' := fun o => (V o).2) hV)
      (fun d : ZMod q' => ((d.val : ℕ) : ℤ)) (fun d => by
        have hValLeQPrime : ((d.val : ℕ) : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt d).le
        have : |(((d.val : ℕ) : ℤ) : ℝ)| = ((d.val : ℕ) : ℝ) := by push_cast; exact abs_of_nonneg (by positivity)
        rw [this]
        calc ((d.val : ℕ) : ℝ) * sc.T ^ 4 ≤ (q' : ℝ) * sc.T ^ 4 :=
              mul_le_mul_of_nonneg_right hValLeQPrime (by positivity)
          _ ≤ (q : ℝ) := hq)
    have hLiftedSndEq : shift2 (fun o => (V o).1) ((fun d : ZMod q' => ((d.val : ℕ) : ℤ)) ∘ fun o => (V o).2) =
        fun o => (V o).1 + (((V o).2.val : ℕ) : ZMod q) := by
      funext o; simp [shift2]
    rw [hLiftedSndEq] at key
    exact key
  have h1 := ControlledApprox.doubleReweightAndCut 1 Prod.fst Prod.snd hControlledApprox (pair2 Z X') hIndep
  have hx : Invariant2 Z (hLower7.Y Z) := hLower7.fix Z hZNondegenerate
  have hx' : Invariant2 X' (θ • partitionValue w.A.toEquivariantModel X') := StructuralData.scaledPartition_fixed (w := w) θ X' hX'
  have h2 := regularize_Y_eq_of_split (w := w) 1 (φ := Prod.fst) (ψ := Prod.snd) (fun a b h => by simpa using h) fstFamily (pair2 Z X') hIndep hI
    hx hx' (hLower7.mean Z hZNondegenerate) (StructuralData.scaledPartition_mean_zero (w := w) θ X' hX') rfl
  have e1 : (doubleReweightAndCut 1 Prod.fst Prod.snd sumFamily).Y (pair2 Z X') =
      cut2 w.A.toEquivariantModel 1 (hLower7.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ θ • partitionValue w.A.toEquivariantModel X' ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel Z ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel X') := rfl
  have e2 : fstFamily.Y (pair2 Z X') = hLower7.Y Z ⊞₂ θ • partitionValue w.A.toEquivariantModel X' := rfl
  rw [← e1, ← e2, ← h2]
  exact h1

end ZetaTheory.PrimePowerApproximation.ProductInterpolation
