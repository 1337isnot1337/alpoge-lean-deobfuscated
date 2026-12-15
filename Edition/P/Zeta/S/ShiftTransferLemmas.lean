/- Reading edition
Supplies an equivalence adding a trivial Fin 1 coordinate, invariance of partitions and
projections under injective relabeling, small error inequalities, and comparisons for
shifts of modular approximations by bounded integers.
-/

module
public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.A.ActionCloseness
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.T.TruncatedTableComparison
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.S.StackedLiftsApproximateApproximants
public import P.Zeta.R.RegularApproximantExists

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.ShiftTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

section ScaledLevelEstimates

def finOneEquiv2 (σ : Type) (Q : ℕ) : (σ → ZMod Q) ≃ (σ × Fin 1 → ZMod Q) where
  toFun B p := B p.1
  invFun C α := C (α, 0)
  left_inv _ := rfl
  right_inv C := funext fun p => by
    obtain ⟨α, l⟩ := p
    rw [Fin.fin_one_eq_zero l]

variable {w : ZeroEstimates.Setup2}

theorem le_congr_weaken {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : StructuralData w Γ}
    {y y' : StructuralData w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hact : act = act') (hy : ∀ X, y.Y X = y'.Y X)
    (hδ : δ ≤ δ') : Le act' ξ y' δ' := by
  subst hact
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun A X hX2 => ?_⟩
  rw [← hy X]
  exact (h2 A X hX2).trans hδ

theorem partition_congr_fibers {Γ Δ Δ' : Type} (X : SampleDomain → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    partitionValue w.A.toEquivariantModel (fun o => f (X o)) = partitionValue w.A.toEquivariantModel (fun o => f' (X o)) := by
  unfold partitionValue
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem partition_element_comp_injective {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : SampleDomain → Γ) :
    partitionValue w.A.toEquivariantModel (fun o => f (X o)) = partitionValue w.A.toEquivariantModel X :=
  partition_congr_fibers X f id fun _ _ => hf.eq_iff

theorem stabilizerProj_comp_injective {Γ Γ' : Type} {f : Γ → Γ'} (hf : Function.Injective f) (X : SampleDomain → Γ)
    (u : w.A.M.F) : stabilizerProj (fun o => f (X o)) u = stabilizerProj X u := by
  unfold stabilizerProj
  congr 1
  ext y
  simp only [Set.mem_setOf_eq, AuxiliaryTheory.PrimeCoordinates.Invariant2]
  refine forall_congr' fun g => imp_congr_left ⟨fun h => funext fun o => hf ?_, fun h => funext fun o => ?_⟩
  · have := congrFun h o
    simpa [rename2] using this
  · have := congrFun h o
    simp only [rename2, Function.comp_apply] at this ⊢
    rw [this]

theorem boxSum_range_zero (u : ℕ → w.A.M.F) : coneSum (Finset.range 0) u = 0 := by
  simp [coneSum]

theorem comap_finOne_relabel {σ : Type} [Fintype σ] [DecidableEq σ] {Q Q' : ℕ} [NeZero Q] [NeZero Q']
    (y : StructuralData w (σ → ZMod Q')) (X : SampleDomain → (σ → ZMod Q)) :
    (TransferCertificate.comap2 (finOneEquiv2 σ Q) (TransferCertificate.uniform_fibers_equiv (finOneEquiv2 σ Q))
        (GradedFlag.pushNodeFamily (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (TransferCertificate.comap2 (finOneEquiv2 σ Q').symm (TransferCertificate.uniform_fibers_equiv (finOneEquiv2 σ Q').symm) y))).Y X =
      (TransferCertificate.restrict2 1 (fun _ : σ => Q) y).Y X := by
  dsimp only [TransferCertificate.comap2, StructuralData.comap2, GradedFlag.pushNodeFamily, TransferCertificate.restrict2]
  by_cases hU : ∃ U' : SampleDomain → (σ → ZMod Q'), Uniform2 (pair2 X U')
  · obtain ⟨U', hU'⟩ := hU
    have hPairNondeg17 : Uniform2 (pair2 (fun o => finOneEquiv2 σ Q (X o)) (fun o => finOneEquiv2 σ Q' (U' o))) :=
      TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv ((finOneEquiv2 σ Q).prodCongr (finOneEquiv2 σ Q'))) _ hU'
    rw [TransferCertificate.push_apply_of_nondegenerate_pair _ _ _ hPairNondeg17, TransferCertificate.push_apply_of_nondegenerate_pair _ _ _ hU', stabilizerProj_comp_injective (finOneEquiv2 σ Q).injective]
    congr 1
    dsimp only [GradedFlag.pairedFamily, GradedFlag.pushedEval, TransferCertificate.swapLiftModulusFamily, TransferCertificate.comap2, StructuralData.comap2, pair2]
    rw [boxSum_range_zero, zero_box, partition_element_comp_injective (finOneEquiv2 σ Q').injective U']
    congr 2
    funext o α
    simp [finOneEquiv2, GradedFlag.addLift, GradedFlag.transformRows, ZetaTheory.Filter.rowTransform, GradedFlag.lift, liftAdd]
  · have hPairNondeg17 : ¬ ∃ U : SampleDomain → (σ × Fin 1 → ZMod Q'), Uniform2 (pair2 (fun o => finOneEquiv2 σ Q (X o)) U) := by
      rintro ⟨U, hUSpec⟩
      exact hU ⟨fun o => (finOneEquiv2 σ Q').symm (U o),
        TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv ((finOneEquiv2 σ Q).prodCongr (finOneEquiv2 σ Q')).symm) _ hUSpec⟩
    change TransferCertificate.pushY _ (fun o => finOneEquiv2 σ Q (X o)) = TransferCertificate.pushY _ X
    unfold TransferCertificate.pushY
    rw [dif_neg hPairNondeg17, dif_neg hU]

theorem ten_le_T_pow {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {x : ℝ} (hx : 1 ≤ 5000 * x) : (10 : ℝ) ≤ sc.T ^ x := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : (10 : ℝ) ^ (5000 * x) = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := by
    rw [Real.rpow_mul (by norm_num)]
    norm_cast
  calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
    _ ≤ (10 : ℝ) ^ (5000 * x) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hx
    _ = ((10 : ℝ) ^ (5000 : ℕ)) ^ x := h1
    _ ≤ sc.T ^ x := Real.rpow_le_rpow (by positivity) hT.1 hx0

theorem error_five_add_le_six {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ sc.T ^ (1 / 1000 : ℝ)) :
    PrimePowerApproximation.lowDigitSum sc 5 + 2 * (PrimePowerApproximation.lowDigitSum sc 1 * √s) ≤ PrimePowerApproximation.lowDigitSum sc 6 := by
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hOneLeT5 : 1 ≤ sc.T := le_trans (by norm_num) (ten_le_T_pow hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have hLowDigitSumFive : PrimePowerApproximation.lowDigitSum sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; norm_num
  have hLowDigitSumSix : PrimePowerApproximation.lowDigitSum sc 6 = sc.T ^ (2 / 729 : ℝ) * sc.T ^ (-(1 / 243 : ℝ)) := by
    unfold PrimePowerApproximation.lowDigitSum; rw [← Real.rpow_add hTPos]; norm_num
  have e1 : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold PrimePowerApproximation.lowDigitSum; norm_num
  have hsq : √s ≤ sc.T ^ (1 / 2000 : ℝ) := by
    calc √s ≤ √(sc.T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hs
      _ = sc.T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hTPos.le]; norm_num
  have h13 : sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 243 : ℝ)) := by
    calc sc.T ^ (-(1 / 3 : ℝ)) * √s ≤ sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = sc.T ^ (-(1 / 3 : ℝ) + 1 / 2000) := (Real.rpow_add hTPos _ _).symm
      _ ≤ sc.T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have h3 : (3 : ℝ) ≤ sc.T ^ (2 / 729 : ℝ) := le_trans (by norm_num) (ten_le_T_pow hT (by norm_num))
  have hp : 0 ≤ sc.T ^ (-(1 / 243 : ℝ)) := by positivity
  rw [hLowDigitSumFive, hLowDigitSumSix, e1]
  nlinarith


theorem le_shift_of_approx_pair {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q Q' : ℕ) [NeZero Q]
    [NeZero Q'] (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2) (hScaledQLe : (Q : ℝ) * sc.T ^ 10 ≤ Q')
    (hQPrime6 : Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ)) (J' : ∀ α, w.VanishingWeights sc Q' (p α))
    (J : ∀ α, w.VanishingWeights sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)
      (GradedFlag.scaledPartitionFamily2 (w := w) ρ t) (PrimePowerApproximation.lowDigitSum sc 6) := by
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hOneLeT5 : 1 ≤ sc.T := le_trans (by norm_num) (ten_le_T_pow hT (x := 1) (by norm_num) |>.trans_eq (Real.rpow_one _))
  have ha0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  have hLogQNonneg : 0 ≤ Real.log (Q : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q))
  have hLogQPrimeNonneg : 0 ≤ Real.log (Q' : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q'))
  have hLogUpperQLeTRoot : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hcell := fun α => PrimePowerApproximation.exists_regular_of_approximant hT hLogUpperQLeTRoot (J α)
  choose ζ hZetaSpec2 hZeta5 using hcell
  have hStackEq : (StructuralData.stack fun α => (ζ α).toStructuralData) = StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData := by
    congr 1
    funext α
    exact hZetaSpec2 α
  have hN1 := PrimePowerApproximation.restrict_stack_approx (w := w) (sc := sc) (qs := fun _ : σ => Q) (Qs := fun _ : σ => Q')
    (fun _ => hScaledQLe) (fun _ => hQPrime6) hT hσ J' hZeta5
  rw [hStackEq] at hN1
  have hq : Real.log (∏ _α : σ × Fin (0 + 1), (Q' : ℝ)) + Real.log (∏ _α : σ × Fin (0 + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, mul_one,
      Real.log_pow]
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hTPos]; norm_num
    have hsplit : sc.T ^ (1 / 100 : ℝ) = sc.T ^ (1 / 125 : ℝ) * sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add hTPos]; norm_num
    have hTenLeTPow : (10 : ℝ) ≤ sc.T ^ (1 / 125 : ℝ) := ten_le_T_pow hT (by norm_num)
    have hTPowNonneg : 0 ≤ sc.T ^ (1 / 500 : ℝ) := by positivity
    have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    have e1 : (Fintype.card σ : ℝ) * Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ hQPrime6 hLogQPrimeNonneg ha0
    have e2 : (Fintype.card σ : ℝ) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul hσ hLogUpperQLeTRoot hLogQNonneg ha0
    rw [hsplit]
    push_cast
    nlinarith
  have hLogCardGammaBound : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hΓ.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num))
  have hnm : (Fintype.card (σ × Fin (0 + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa [Fintype.card_prod] using hσ
  have hE := GradedFlag.shift_le_scaledFamily (w := w) (Φ := σ) (r := 0) (q := fun _ : σ × Fin (0 + 1) => Q')
    (q' := fun _ : σ × Fin (0 + 1) => Q) (Γ := Γ) hT none 1 (by push_cast; linarith)
    (TransferCertificate.comap2 (finOneEquiv2 σ Q').symm (TransferCertificate.uniform_fibers_equiv (finOneEquiv2 σ Q').symm)
      (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData))
    (fun γ p => t γ p.1) (fun γ p => ht γ p.1) hq hLogCardGammaBound hnm
  have hL := TransferCertificate.le_comap_equiv_left hE (finOneEquiv2 σ Q)
  have hN2 : TransferCertificate.ControlledApprox (TransferCertificate.comap2 (finOneEquiv2 σ Q) (TransferCertificate.uniform_fibers_equiv (finOneEquiv2 σ Q))
        (GradedFlag.pushNodeFamily (r := 0) (q := fun _ : σ × Fin 1 => Q') (fun _ : σ × Fin 1 => Q) none 1
          (TransferCertificate.comap2 (finOneEquiv2 σ Q').symm (TransferCertificate.uniform_fibers_equiv (finOneEquiv2 σ Q').symm)
            (StructuralData.stack fun α => (J' α).toRationalApproximantFamily.toStructuralData))))
      (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (PrimePowerApproximation.lowDigitSum sc 1 * √(Fintype.card σ)) := by
    intro X hX
    rw [comap_finOne_relabel]
    exact hN1 X hX
  have hL2 := TransferCertificate.le_of_close_left hL hN2
  have hTranslateLe : Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q))
      (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (GradedFlag.scaledPartitionFamily2 (w := w) 1 t) (PrimePowerApproximation.lowDigitSum sc 6) := by
    refine le_congr_weaken hL2 ?_ ?_ ?_
    · funext B γ
      funext α
      rfl
    · intro X
      show ((((0 : ℕ) : ℝ≥0) + 1) • partitionValue w.A.toEquivariantModel fun o => (fun p : σ × Fin (0 + 1) => t (X o) p.1)) =
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => t (X o)
      rw [partition_congr_fibers X (fun γ (p : σ × Fin (0 + 1)) => t γ p.1) t fun a a' =>
        ⟨fun h => funext fun α => congrFun h (α, 0), fun h => by rw [h]⟩]
      simp
    · exact error_five_add_le_six hT (Nat.cast_nonneg _) hσ
  have hRhoSubOneAux := TransferCertificate.le_add_right2 hTranslateLe (GradedFlag.scaledPartitionFamily2 (w := w) (ρ - 1) t)
  refine le_congr_weaken hRhoSubOneAux rfl (fun X => ?_) le_rfl
  show (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => t (X o)) ⊞₂ (ρ - 1) • partitionValue w.A.toEquivariantModel (fun o => t (X o)) =
    ρ • partitionValue w.A.toEquivariantModel (fun o => t (X o))
  rw [smul_box_smul_same, add_tsub_cancel_of_le hρ]

end ScaledLevelEstimates

theorem le_shift_of_approx {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {σ Γ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Γ] (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 1000 : ℝ)) {p : σ → ℕ → ℝ → ℝ≥0} (Q : ℕ) [NeZero Q]
    (hQ : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    (hLogQPlusLe : Real.log Q + 11 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hex : ∀ (Q' : ℕ) [NeZero Q'], Q ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      ∀ α, Nonempty (w.VanishingWeights sc Q' (p α)))
    (J : ∀ α, w.VanishingWeights sc Q (p α)) (t : Γ → σ → ℤ) (ht : ∀ γ α, (|t γ α| : ℝ) * sc.T ^ 4 ≤ Q)
    (ρ : ℝ≥0) (hρ : 1 ≤ ρ) :
    Le (fun (B : σ → ZMod Q) γ α => B α + ((t γ α : ℤ) : ZMod Q)) (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)
      (GradedFlag.scaledPartitionFamily2 (w := w) ρ t) (PrimePowerApproximation.lowDigitSum sc 6) := by
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hTwoPowTenLeT : (1024 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1024 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hCeilTPos : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr hTPos
  haveI : NeZero (Q * ⌈sc.T⌉₊ ^ 10) := ⟨Nat.mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ hCeilTPos.ne')⟩
  have hScaledQLe : (Q : ℝ) * sc.T ^ 10 ≤ ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) := by
    push_cast
    gcongr
    exact Nat.le_ceil _
  have hQQ' : Q ≤ Q * ⌈sc.T⌉₊ ^ 10 := Nat.le_mul_of_pos_right _ (pow_pos hCeilTPos _)
  have hLogQMulCeilTPowBound : Real.log ((Q * ⌈sc.T⌉₊ ^ 10 : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hQCastPos : (0 : ℝ) < Q := Nat.cast_pos.mpr (NeZero.pos Q)
    have hCeilTCastPos : (0 : ℝ) < (⌈sc.T⌉₊ : ℝ) := Nat.cast_pos.mpr hCeilTPos
    have hN2 : Real.log (⌈sc.T⌉₊ : ℝ) ≤ Real.log 2 + Real.log sc.T := by
      rw [← Real.log_mul (by norm_num) hTPos.ne']
      apply Real.log_le_log hCeilTCastPos
      have := Nat.ceil_lt_add_one hTPos.le
      linarith
    have hTenLogTwoLeLogT : 10 * Real.log 2 ≤ Real.log sc.T := by
      have hLogTwoPowTen : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; norm_num
      rw [← hLogTwoPowTen]
      exact Real.log_le_log (by norm_num) hTwoPowTenLeT
    push_cast
    rw [Real.log_mul hQCastPos.ne' (by positivity), Real.log_pow]
    push_cast
    linarith
  exact le_shift_of_approx_pair hT hσ hΓ Q (Q * ⌈sc.T⌉₊ ^ 10) hQ hScaledQLe hLogQMulCeilTPowBound
    (fun α => Classical.choice (hex _ hQQ' hLogQMulCeilTPowBound α)) J t ht ρ hρ

end ZetaTheory.Base.ShiftTransfer
