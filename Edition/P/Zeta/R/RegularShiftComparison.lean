/- Reading edition
Shows nondegeneracy survives shifts and projections of pairs, and bounds the distance
between a regular family plus a background term and the corresponding shifted approximant.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.R.RegularizedFamilyProperties
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.P.PartitionBoxEntropyBounds
public import P.Zeta.S.ShiftedBoxEntropyBounds
public import P.Zeta.T.TripleShiftEstimates
public import P.Zeta.B.BoxCombinationEstimates
public import P.Zeta.B.BasicNormBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate AuxiliaryTheory.PrimeCoordinates.Locality

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

namespace Reindex2

theorem nondegenerate_add_shift {Θ R : Type} [Fintype Θ] [AddGroup Θ] [Fintype R] (h : R → Θ) {Y : SampleDomain → Θ × R}
    (hY : Uniform2 Y) : Uniform2 fun o => (Y o).1 + h (Y o).2 := by
  have hp : Uniform2 (pair2 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
  have := (Indep.shearMatrix (nondegenerate_fst_of_pair hp) (nondegenerate_pair_iff.1 hp).2.2 fun c => Equiv.addRight (h c)).1
  simpa using this

theorem nondegenerate_snd {Θ R : Type} [Fintype Θ] [Fintype R] {Y : SampleDomain → Θ × R} (hY : Uniform2 Y) :
    Uniform2 fun o => (Y o).2 :=
  nondegenerate_snd_of_pair (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

theorem nondegenerate_fst2 {Θ R : Type} [Fintype Θ] [Fintype R] {Y : SampleDomain → Θ × R} (hY : Uniform2 Y) :
    Uniform2 fun o => (Y o).1 :=
  nondegenerate_fst_of_pair (E := fun o => (Y o).1) (E' := fun o => (Y o).2) hY

end Reindex2

theorem dist_regular_shift_le {g : ℕ → ℝ → ℝ≥0} (hALeG : ∀ m μ, a m μ ≤ g m μ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (ballData : w.VanishingWeights sc Q a) (hVanishG : w.VanishingWeights sc Q g)
    {Q' : ℕ} [NeZero Q'] (hQ' : (Q : ℝ) * sc.T ^ 10 ≤ Q') (hLogQLe7 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (hGradedAux : w.VanishingWeights sc Q' a) {ζ : CellStableFamily w sc q a}
    (hζ : CellApproximationBounds ζ) {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod q} (hBX : Uniform2 fun o => (B o, X o)) :
    dist (ζ.Y X ⊞₂ hVanishG.Y B) (ballData.Y (fun o => B o + ((X o).val : ZMod Q)) ⊞₂ hVanishG.Y B) ≤ lowDigitSum sc 1 := by
  classical
  have hEightPowLeT : (8 : ℝ) ^ 24 ≤ sc.T :=
    ((pow_le_pow_left₀ (by norm_num) (by norm_num : (8 : ℝ) ≤ 10) 24).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 24 ≤ 5000))).trans hT.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hEightPowLeT
  have hTPos : 0 < sc.T := by linarith only [hOneLeT]
  obtain ⟨W, hWNondeg, hIndepW⟩ := exists_nondegenerate_indep (ZMod Q') hBX.1
  have hTripleNondeg : Uniform2 fun o => (W o, (B o, X o)) := nondegenerate_pair_iff.2 ⟨hWNondeg, hBX, hIndepW⟩
  have hNondegProjAux2 : ∀ Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q), Uniform2 Y →
      Uniform2 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') + (((Y o).2.1).val : ZMod Q') := by
    intro Y hY
    have h := Reindex2.nondegenerate_add_shift (fun r : ZMod Q × ZMod q => ((r.2.val : ZMod Q') + (r.1.val : ZMod Q'))) hY
    simpa only [add_assoc] using h
  have uH : ∀ Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q), Uniform2 Y →
      Uniform2 fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := fun Y hY =>
    Reindex2.nondegenerate_add_shift (fun r : ZMod Q × ZMod q => (r.2.val : ZMod Q')) hY
  have hNondegProjAux : ∀ Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q), Uniform2 Y →
      Uniform2 fun o => (Y o).2.1 + (((Y o).2.2).val : ZMod Q) := fun Y hY =>
    Reindex2.nondegenerate_add_shift (fun x : ZMod q => (x.val : ZMod Q)) (Reindex2.nondegenerate_snd hY)
  have hNondegMid : ∀ Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q), Uniform2 Y → Uniform2 fun o => (Y o).2.1 := fun Y hY =>
    Reindex2.nondegenerate_fst2 (Reindex2.nondegenerate_snd hY)
  have hNondegProj : ∀ Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q), Uniform2 Y → Uniform2 fun o => (Y o).2.2 := fun Y hY =>
    Reindex2.nondegenerate_snd (Reindex2.nondegenerate_snd hY)
  let graded2 : StructuralData w (ZMod Q' × (ZMod Q × ZMod q)) := hGradedAux.toRationalApproximantFamily.toStructuralData.comap2
    (fun y => y.1 + ((y.2.2).val : ZMod Q') + ((y.2.1).val : ZMod Q')) hNondegProjAux2
  let H1 : StructuralData w (ZMod Q' × (ZMod Q × ZMod q)) := hGradedAux.toRationalApproximantFamily.toStructuralData.comap2
    (fun y => y.1 + ((y.2.2).val : ZMod Q')) uH
  let specializations : StructuralData w (ZMod Q' × (ZMod Q × ZMod q)) := ballData.toRationalApproximantFamily.toStructuralData.comap2
    (fun y => y.2.1 + ((y.2.2).val : ZMod Q)) hNondegProjAux
  let traceFamily : StructuralData w (ZMod Q' × (ZMod Q × ZMod q)) := hVanishG.toRationalApproximantFamily.toStructuralData.comap2 (fun y => y.2.1) hNondegMid
  let projFamily : StructuralData w (ZMod Q' × (ZMod Q × ZMod q)) := ζ.toStructuralData.comap2 (fun y => y.2.2) hNondegProj
  have hKeyBound : ∀ (ρ : ℝ≥0) (y : StructuralData w (ZMod Q' × (ZMod Q × ZMod q)))
      (Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q)),
      Uniform2 Y → Invariant2 (fun o => (Y o).2) (y.Y Y) → (doubleReweightAndCut ρ Prod.fst Prod.snd y).Y Y = y.Y Y := by
    intro ρ y Y hY hfix
    have hp : Uniform2 (pair2 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    exact regularize_Y_eq_of_split ρ (fun u v h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)) y Y hY
      (nondegenerate_pair_iff.1 hp).2.2 (zero_fixedByStabilizer2 _) hfix zero_firstMoment (y.mean Y hY) (zero_box _).symm
  have hFixedGraded : ∀ Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q), Uniform2 Y → Invariant2 (fun o => (Y o).2) (specializations.Y Y) :=
    fun Y hY => Invariant2.mono (ballData.fix _ (hNondegProjAux Y hY)) (determined_comp _ (fun r : ZMod Q × ZMod q => r.1 + (r.2.val : ZMod Q)))
  have hFixedLeft2 : ∀ Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q), Uniform2 Y → Invariant2 (fun o => (Y o).2) (traceFamily.Y Y) :=
    fun Y hY => Invariant2.mono (hVanishG.fix _ (hNondegMid Y hY)) (determined_comp _ (fun r : ZMod Q × ZMod q => r.1))
  have hFixedRight : ∀ Y : SampleDomain → ZMod Q' × (ZMod Q × ZMod q), Uniform2 Y → Invariant2 (fun o => (Y o).2) (projFamily.Y Y) :=
    fun Y hY => Invariant2.mono (ζ.fix _ (hNondegProj Y hY)) (determined_comp _ (fun r : ZMod Q × ZMod q => r.2))
  have hTwoLeSqrtT : (2 : ℝ) ≤ √sc.T := (Real.le_sqrt (by norm_num) hTPos.le).2 (by nlinarith only [hEightPowLeT])
  have hLogQPrimeLeHalfT : Real.log Q' ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    rw [← Real.sqrt_eq_rpow] at h1
    nlinarith only [hLogQLe7, h1, hTwoLeSqrtT, Real.mul_self_sqrt hTPos.le]
  have hQTLe : (q : ℝ) * sc.T ^ 10 ≤ Q' :=
    hQ.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT)) hQ')
  have hA1 : ControlledApprox (reweight 1 Prod.fst graded2) (reweight 1 Prod.fst specializations) (2 / sc.T) := by
    intro Y hY
    have h := DigitLift.dist_box_triple_shift_le hQ hQ' hLogQLe7 hT ballData hGradedAux (W := fun o => (Y o).1)
      (B := fun o => (Y o).2.1) (X := fun o => (Y o).2.2) hY
    show dist (graded2.Y Y ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => (Y o).1)
      (specializations.Y Y ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => (Y o).1) ≤ 2 / sc.T
    rw [one_smul]
    exact h
  have hN1 : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd graded2) specializations (2 / sc.T) := by
    intro Y hY
    have h := ControlledApprox.cutOutInWeight 1 (ControlledApprox.reweight 1 Prod.snd hA1) Y hY
    rw [← hKeyBound 1 specializations Y hY (hFixedGraded Y hY)]
    exact h
  have hN2 : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd traceFamily) traceFamily (2 / sc.T) := by
    intro Y hY
    rw [hKeyBound 1 traceFamily Y hY (hFixedLeft2 Y hY), dist_self]
    positivity
  have hApproxFst : ControlledApprox (reweight 1 Prod.fst H1) (reweight 1 Prod.fst projFamily) (1 / sc.T) := by
    intro Y hY
    have hp : Uniform2 (pair2 (fun o => (Y o).1) (fun o => (Y o).2)) := hY
    have hNondegPair : Uniform2 fun o => ((Y o).1, (Y o).2.2) :=
      nondegenerate_pair_iff.2 ⟨Reindex2.nondegenerate_fst2 hY, hNondegProj Y hY, Indep.mono (nondegenerate_pair_iff.1 hp).2.2 (factors_through_self _)
        (determined_comp _ (fun r : ZMod Q × ZMod q => r.2))⟩
    have h := ζ.cell Q' hQTLe hLogQPrimeLeHalfT hGradedAux (fun o => (Y o).1) (fun o => (Y o).2.2) hNondegPair
    have hCastEq : shift2 (fun o => (Y o).1) (lift2 fun o => (Y o).2.2) = fun o => (Y o).1 + (((Y o).2.2).val : ZMod Q') := by
      funext o
      simp [shift2, lift2]
    rw [hCastEq] at h
    show dist (H1.Y Y ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => (Y o).1)
      (projFamily.Y Y ⊞₂ (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => (Y o).1) ≤ 1 / sc.T
    rw [one_smul]
    exact h
  have hApproxSum : ControlledApprox (doubleReweightAndCut 1 Prod.fst Prod.snd H1) projFamily (2 / sc.T) := by
    intro Y hY
    have h := ControlledApprox.cutOutInWeight 1 (ControlledApprox.reweight 1 Prod.snd hApproxFst) Y hY
    rw [← hKeyBound 1 projFamily Y hY (hFixedRight Y hY)]
    exact h.trans (div_le_div_of_nonneg_right (by norm_num) hTPos.le)
  have hApproxAdd : ControlledApprox (add graded2 traceFamily) (add H1 traceFamily) (100 / sc.T) := fun Y hY =>
    DigitLift.dist_box_drop_shift_le hALeG hQ' hT hGradedAux hVanishG (W := fun o => (Y o).1) (B := fun o => (Y o).2.1)
      (X := fun o => (Y o).2.2) hY
  have hM1 := DigitLift.dist_sq_add_cut_le (y₁ := graded2) (y₂ := traceFamily) (leftAlt := specializations) (y₂' := traceFamily)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hN1 hN2 hTripleNondeg
    (DigitLift.dist_sq_triple_shift_le hALeG hQ hLogQBound4 hT ballData hVanishG hQ' hLogQLe7 hGradedAux hζ hTripleNondeg)
  have hM2 := DigitLift.dist_sq_add_cut_le (y₁ := H1) (y₂ := traceFamily) (leftAlt := projFamily) (y₂' := traceFamily)
    (ε := 2 / sc.T) (s := sc.T ^ (-(3 / 4 : ℝ))) (by positivity) (by positivity) hApproxSum hN2 hTripleNondeg
    (DigitLift.dist_sq_lift_le_approximant hQTLe hLogQLe7 hT hVanishG hGradedAux hζ hTripleNondeg)
  have hS := ControlledApprox.doubleReweightAndCut 2 Prod.fst Prod.snd hApproxAdd _ hTripleNondeg
  have hNormGradedSq : norm2 (specializations.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    DigitLift.norm_sq_lift_le hT ballData (hNondegProjAux _ hTripleNondeg)
  have hNormSpecSq : norm2 (traceFamily.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    DigitLift.norm_sq_lift_le hT hVanishG (hNondegMid _ hTripleNondeg)
  have hNormTraceSq : norm2 (projFamily.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) :=
    DigitLift.norm_sq_approximant_le hT ballData hζ (hNondegProj _ hTripleNondeg)
  have hdn : ∀ x y : w.A.M.F, dist x y ^ 2 ≤ 2 * (norm2 x ^ 2 + norm2 y ^ 2) := by
    intro x y
    have h1 := dist_triangle x 0 y
    have h2 : dist (0 : w.A.M.F) y = norm2 y := dist_comm _ _
    have h0 : dist x 0 = norm2 x := rfl
    have hx : 0 ≤ norm2 x := dist_nonneg
    have hy : 0 ≤ norm2 y := dist_nonneg
    have hd : 0 ≤ dist x y := dist_nonneg
    nlinarith [sq_nonneg (norm2 x - norm2 y)]
  set N : ℝ := sc.T ^ (1 / 1000 : ℝ) with hNEq3
  set u : ℝ := sc.T ^ (-(1 / 24 : ℝ)) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hTPos _
  have hPowRpow : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 24 : ℝ) * k) := fun k => by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
  have hUPowEqInvT : u ^ 24 = sc.T⁻¹ := by rw [hPowRpow]; norm_num; exact Real.rpow_neg_one _
  have hPowEighteen : u ^ 18 = sc.T ^ (-(3 / 4 : ℝ)) := by rw [hPowRpow]; norm_num
  have hPowEightEq : u ^ 8 = lowDigitSum sc 1 := by rw [hPowRpow, lowDigitSum, pow_one]; norm_num
  have hN1 : 1 ≤ N := Real.one_le_rpow hOneLeT (by norm_num)
  have hNMulULe : N * u ≤ 1 := by
    rw [hNEq3, hu, ← Real.rpow_add hTPos]
    exact Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have huSmall : u ≤ 1 / 8 := by
    by_contra h
    push_neg at h
    have h1 := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (24 : ℕ) ≠ 0)
    rw [hUPowEqInvT] at h1
    have h2 : sc.T⁻¹ ≤ ((8 : ℝ) ^ 24)⁻¹ := inv_anti₀ (by positivity) hEightPowLeT
    have h3 : ((1 : ℝ) / 8) ^ 24 = ((8 : ℝ) ^ 24)⁻¹ := by norm_num
    linarith only [h1, h2, h3]
  have hε : 2 / sc.T = 2 * u ^ 24 := by rw [hUPowEqInvT, div_eq_mul_inv]
  have hPowFiveLe : u ^ 5 ≤ 1 / 24 := (pow_le_pow_left₀ hu0.le huSmall 5).trans (by norm_num)
  have hUThirtyLe : u ^ 30 ≤ 1 / 16 := (pow_le_pow_left₀ hu0.le huSmall 30).trans (by norm_num)
  have hPowSixteenLe : u ^ 16 ≤ 1 / 200 := (pow_le_pow_left₀ hu0.le huSmall 16).trans (by norm_num)
  have hUEighteenLeN : u ^ 18 ≤ N := le_trans (pow_le_one₀ hu0.le (huSmall.trans (by norm_num))) hN1
  have key : ∀ d D : ℝ, 0 ≤ d → D ^ 2 ≤ 8 * N →
      d ^ 2 ≤ sc.T ^ (-(3 / 4 : ℝ)) + 4 * (2 / sc.T) * √(D ^ 2 + sc.T ^ (-(3 / 4 : ℝ))) + 4 * (2 / sc.T) ^ 2 →
      d ≤ 2 * u ^ 9 := by
    intro d D hd hD h
    rw [← hPowEighteen, hε] at h
    have hsq : √(D ^ 2 + u ^ 18) ≤ 3 * N := by
      calc √(D ^ 2 + u ^ 18) ≤ √((3 * N) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hD, hUEighteenLeN, hN1])
        _ = 3 * N := Real.sqrt_sq (by positivity)
    have e1 : 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) * √(D ^ 2 + u ^ 18) ≤ 4 * (2 * u ^ 24) * (3 * N) := by gcongr
        _ = 24 * u ^ 5 * u ^ 18 * (N * u) := by ring
        _ ≤ 24 * (1 / 24) * u ^ 18 * 1 := by gcongr
        _ = u ^ 18 := by ring
    have e2 : 4 * (2 * u ^ 24) ^ 2 ≤ u ^ 18 := by
      calc 4 * (2 * u ^ 24) ^ 2 = 16 * u ^ 30 * u ^ 18 := by ring
        _ ≤ 16 * (1 / 16) * u ^ 18 := by gcongr
        _ = u ^ 18 := by ring
    have h3 : d ^ 2 ≤ (2 * u ^ 9) ^ 2 := by nlinarith only [h, e1, e2, pow_pos hu0 18]
    exact (pow_le_pow_iff_left₀ hd (by positivity) two_ne_zero).1 h3
  have hD1 : dist (specializations.Y fun o => (W o, (B o, X o))) (traceFamily.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (specializations.Y fun o => (W o, (B o, X o))) (traceFamily.Y fun o => (W o, (B o, X o)))
    linarith only [this, hNormGradedSq, hNormSpecSq]
  have hDistSqLe : dist (projFamily.Y fun o => (W o, (B o, X o))) (traceFamily.Y fun o => (W o, (B o, X o))) ^ 2 ≤ 8 * N := by
    have := hdn (projFamily.Y fun o => (W o, (B o, X o))) (traceFamily.Y fun o => (W o, (B o, X o)))
    linarith only [this, hNormTraceSq, hNormSpecSq]
  have hDistFirst := key _ _ dist_nonneg hD1 hM1
  have hDistSecond := key _ _ dist_nonneg hDistSqLe hM2
  change dist ((add projFamily traceFamily).Y fun o => (W o, (B o, X o))) ((add specializations traceFamily).Y fun o => (W o, (B o, X o))) ≤ lowDigitSum sc 1
  rw [← hPowEightEq]
  have hS' : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd (add H1 traceFamily)).Y fun o => (W o, (B o, X o)))
      ((doubleReweightAndCut 2 Prod.fst Prod.snd (add graded2 traceFamily)).Y fun o => (W o, (B o, X o))) ≤ 100 * u ^ 24 := by
    rw [dist_comm, hUPowEqInvT, ← div_eq_mul_inv]
    exact hS
  have hDistSecondSymm := hDistSecond
  rw [dist_comm] at hDistSecondSymm
  calc _ ≤ _ := dist_triangle4 _ ((doubleReweightAndCut 2 Prod.fst Prod.snd (add H1 traceFamily)).Y fun o => (W o, (B o, X o)))
        ((doubleReweightAndCut 2 Prod.fst Prod.snd (add graded2 traceFamily)).Y fun o => (W o, (B o, X o))) _
    _ ≤ 2 * u ^ 9 + 100 * u ^ 24 + 2 * u ^ 9 := by gcongr
    _ = u ^ 8 * (4 * u + 100 * u ^ 16) := by ring
    _ ≤ u ^ 8 * 1 := by
        gcongr
        nlinarith only [huSmall, hPowSixteenLe]
    _ = u ^ 8 := by ring

end ZetaTheory.PrimePowerApproximation
