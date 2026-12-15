/- Reading edition
Bounds the entropy and approximation cost of binary shear carries and derives quantitative
estimates for sheared graded families and stacks of good approximants.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy
public import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem filtered_shifted_of_witt_inputs {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R D o : ℝ} (h : HasUniformPathApproximation y R D o) :
    HasUniformBoundedApproximation y R o := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, hu.range, hd⟩

private theorem up_injective {σ Pl Rest : Type} (e : PairDecomposition Pl Rest σ) : Function.Injective e.up := by
  intro π π' h
  have h' := e.injective h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h'
  exact h'.1

private theorem shear_carry_entropy_le {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {q : σ → ℕ} (v : ℤ) {X : SampleDomain → Box q} (hX : Loc X) {z : ℝ} (hz : 1 ≤ z) :
    H (fun o => e.shearCarryIndicator v (X o)) ≤ (Fintype.card σ : ℝ) * z := by
  have hloc : Loc (fun o => e.shearCarryIndicator v (X o)) := Loc.comp hX (e.shearCarryIndicator v)
  have h1 := ZeroEstimates.entropy_le_log_card hloc
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h1
  have hc : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective _ (up_injective e)
  have hLogTwoLe : Real.log 2 ≤ z := by linarith [Real.log_two_lt_d9]
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm : (Fintype.card Pl : ℝ) * Real.log ((2 : ℕ) : ℝ) ≤ Fintype.card σ * z := by
    push_cast
    exact mul_le_mul hc hLogTwoLe hLogTwoNonneg (Nat.cast_nonneg _)
  linarith

theorem witt_inputs_shear_reweight {w : ZeroEstimates.Setup2} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {y : StructuralData w (Box q)} {R D o z S S₁ deltaR : ℝ}
    (v : ℤ) (hr : TransferCertificate.ApproxRegime S S₁ deltaR) (hq : ∀ α, Real.log (q α) ≤ z) (hz : 1 ≤ z)
    (hM : (Fintype.card σ : ℝ) * z ≤ S₁) (hR : R ≤ S₁ / 2) (hD : D ≤ S / 10 ^ 10) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (e.transformedFamily2 v y) (R + 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (D + S₁ ^ 6 * Real.log S)
      (o + 3 * deltaR) := by
  have hTenPow : (10 : ℝ) ^ 9 = 1000000000 := by norm_num
  have hS₁ : (1000000000 : ℝ) ≤ S₁ := hTenPow ▸ hr.hBase3
  have hS : (100 : ℝ) ≤ S := hr.hHundredLe7
  have hS1Pos : 0 < S₁ := by linarith
  have hDeltaPos : 0 < deltaR := lt_of_lt_of_le (by positivity) hr.lo_le2
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hOneLeL4 : 1 ≤ Real.log S₁ := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ S₁ by linarith [Real.exp_one_lt_d9])
    rwa [Real.log_exp] at this
  have hc := pathApprox_comap (e.shear_matrix_balanced v) h
  have hD' : D ≤ S / 10 ^ 9 := by
    have : S / 10 ^ 10 ≤ S / 10 ^ 9 := div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  have hDLeSum : D ≤ D + S₁ ^ 6 * Real.log S := le_add_of_nonneg_right (by positivity)
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have key : ∀ X : SampleDomain → Box q, (e.transformedFamily2 v y).Y X = (comap2 (e.shearMatrix v) (e.shear_matrix_balanced v) y).Y X := by
      intro X
      have hconst : (fun o => e.shearCarryIndicator v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
        funext o π
        exact isEmptyElim π
      show (comap2 (e.shearMatrix v) (e.shear_matrix_balanced v) y).Y X ⊞₂
          (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => e.shearCarryIndicator v (X o)) = _
      rw [hconst, partitionElement_const, AuxiliaryTheory.MetricCone.smul_zero2, AuxiliaryTheory.MetricCone.box_zero]
    have h0 : HasUniformPathApproximation (e.transformedFamily2 v y) R D o := by
      intro X hX
      rw [key X]
      exact hc X hX
    refine pathApprox_mono h0 ?_ hDLeSum (by linarith)
    have : 0 ≤ 100 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (by linarith)
    linarith
  ·
    set N := Real.sqrt (Fintype.card σ * z) with hNEq3
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hOneLeCardMulZ : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    have hN1 : 1 ≤ N := by
      rw [hNEq3, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hOneLeCardMulZ
    have hNSqAux : N ^ 2 = Fintype.card σ * z := Real.sq_sqrt (by linarith)
    have hNLeS1 : N ≤ S₁ := by nlinarith
    have hH : ∀ X : SampleDomain → Box q, Uniform2 X → H (fun o => e.shearCarryIndicator v (X o)) ≤ N ^ 2 := by
      intro X hX
      rw [hNSqAux]
      exact shear_carry_entropy_le e v hX.1 hz
    have ha := pathApprox_reweight hr 1 (by simp; linarith) (e.shearCarryIndicator v) (σ := N) hN1 hNLeS1 hH (by linarith) hD' hc
    have hl : Real.log (N / deltaR) ≤ 2 * Real.log S₁ := by
      have hNPos : 0 < N := by linarith
      have h1 : N / deltaR ≤ N * S₁ := by
        have := div_le_div_of_nonneg_left hNPos.le (by positivity : (0 : ℝ) < 1 / S₁) hr.lo_le2
        simpa [div_div_eq_mul_div] using this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hNPos.ne' hS1Pos.ne'] at h2
      have h3 := Real.log_le_log hNPos hNLeS1
      linarith
    refine pathApprox_mono ha ?_ le_rfl (by norm_num)
    simp only [NNReal.coe_one, mul_one]
    have hNNonneg : 0 ≤ N := by linarith
    have e1 : 20 * N * (1 + Real.log (N / deltaR)) ≤ 20 * N * (1 + 2 * Real.log S₁) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

private theorem exists_bounded_shear_carry_approx {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] (e : PairDecomposition Pl Rest σ) {q : σ → ℕ} (v : ℤ) {X : SampleDomain → Box q} (hX : Loc X)
    (hT : PrimePowerApproximation.isAdmissible2 sc) (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    ∃ u : w.A.M.F, IsBoundedBy u (60 * Real.sqrt (Fintype.card σ) * Real.log sc.T) ∧
      dist u ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o)) ≤ 1 / sc.T := by
  have hTLower : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTLower
  have hOneLeT : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTLower
  have hOneLeL4 : 1 ≤ Real.log sc.T := by
    have h3 : Real.exp 1 ≤ sc.T := by
      have hTenLeTenPow : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
      have : Real.exp 1 ≤ (10 : ℝ) ^ 5000 :=
        (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hTenLeTenPow
      linarith
    have := Real.log_le_log (Real.exp_pos 1) h3
    rwa [Real.log_exp] at this
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : IsEmpty Pl := ⟨fun π => hσ.false (e.up π)⟩
    have hconst : (fun o => e.shearCarryIndicator v (X o)) = fun _ => (fun π => isEmptyElim π : Pl → Fin 2) := by
      funext o π
      exact isEmptyElim π
    refine ⟨0, ((IsRat.topPath w.additionLawsExistIff).range).mono (by positivity), ?_⟩
    rw [hconst, partitionElement_const, AuxiliaryTheory.MetricCone.smul_zero2, dist_self]
    positivity
  · set N := Real.sqrt (Fintype.card σ) with hNEq3
    have hcard : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hN1 : 1 ≤ N := by
      rw [hNEq3, show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hcard
    have hNSqAux : N ^ 2 = Fintype.card σ := Real.sq_sqrt (by linarith)
    have hH : H (fun o => e.shearCarryIndicator v (X o)) ≤ N ^ 2 := by
      rw [hNSqAux]
      simpa using shear_carry_entropy_le e v hX (le_refl (1 : ℝ))
    have hloc : Loc (fun o => e.shearCarryIndicator v (X o)) := Loc.comp hX (e.shearCarryIndicator v)
    obtain ⟨y, hy, hyDist, -⟩ := exists_rat_near_partition w.additionLawsExistIff hloc hN1 (δ := 1 / sc.T) (by positivity)
      (by rw [div_le_one hTPos]; exact hOneLeT) hH
    refine ⟨(1 : ℝ≥0) • y, ?_, ?_⟩
    · refine (hy.range.smul 1).mono ?_
      simp only [NNReal.coe_one, one_mul]
      have hNPos : 0 < N := by linarith
      have hTwoLogN : 2 * Real.log N ≤ Real.log sc.T / 1000 := by
        have h1 : Real.log (N ^ 2) ≤ Real.log (sc.T ^ (1 / 1000 : ℝ)) :=
          Real.log_le_log (by positivity) (hNSqAux ▸ hM)
        rw [Real.log_pow, Real.log_rpow hTPos] at h1
        push_cast at h1
        linarith
      have hDivEq : N / (1 / sc.T) = N * sc.T := by field_simp
      rw [hDivEq, Real.log_mul hNPos.ne' hTPos.ne']
      have hLogNNonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
      nlinarith
    · rw [AuxiliaryTheory.MetricCone.dist_smul_smul]
      simpa using hyDist

theorem filtered_shifted_shear_stack {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] (e : PairDecomposition Pl Rest σ) {q : σ → ℕ} [∀ α, NeZero (q α)] {st : σ → ℕ → ℝ → ℝ≥0}
    (ζ : ∀ α, CellStableFamily w sc (q α) (st α)) (hζ : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) (v : ℤ) (hT : PrimePowerApproximation.isAdmissible2 sc)
    (hM : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    HasUniformBoundedApproximation (e.transformedFamily2 v (StructuralData.stack fun α => (ζ α).toStructuralData))
      (sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1) ((Fintype.card σ + 3) / sc.T) := by
  intro X hX
  have hX' : Uniform2 fun o => e.shearMatrix v (X o) := nondegenerate_comp_balanced (e.shear_matrix_balanced v) X hX
  have hc : ∀ α, Uniform2 fun o => e.shearMatrix v (X o) α := fun α =>
    ((nondegenerate_family_iff (E := fun α o => e.shearMatrix v (X o) α)).1 hX').1 α
  have hap := fun α => (hζ α).approx _ (hc α)
  choose u hu hd using hap
  obtain ⟨p, hp, hpd⟩ := exists_bounded_shear_carry_approx (w := w) e v hX.1 hT hM
  have hU : IsBoundedBy (coneSum Finset.univ u) (∑ _α : σ, sc.G) :=
    relation_finset_box_sum (r := fun x (a : ℝ) => IsBoundedBy x a) (IsRat.topPath w.additionLawsExistIff).range (fun _ _ _ _ hx hy => hx.box hy)
      (fun i _ => (hu i).range)
  have hDistBound : dist (coneSum Finset.univ u) (coneSum Finset.univ fun α => (ζ α).Y fun o => e.shearMatrix v (X o) α) ≤
      ∑ _α : σ, 1 / sc.T :=
    (dist_finset_box_sum_le_sum_dist _ _ _).trans (Finset.sum_le_sum fun α _ => hd α)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hU hDistBound
  refine ⟨AuxiliaryTheory.MetricCone.box (coneSum Finset.univ u) p, ?_, ?_⟩
  · refine (hU.box hp).mono ?_
    nlinarith [Real.sqrt_nonneg (Fintype.card σ)]
  · show dist _ (AuxiliaryTheory.MetricCone.box (coneSum Finset.univ fun α => (ζ α).Y fun o => e.shearMatrix v (X o) α)
      ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o))) ≤ _
    refine (dist_triangle _ (AuxiliaryTheory.MetricCone.box (coneSum Finset.univ u)
      ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o))) _).trans ?_
    have h1 := AuxiliaryTheory.EffectiveMixedShimuraModelForm.cone_dist_box_left_le (coneSum Finset.univ u) p
      ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o))
    have h2 := AuxiliaryTheory.EffectiveMixedShimuraModelForm.cone_dist_box_left_le ((1 : ℝ≥0) • partitionValue w.A.toEquivariantModel fun o => e.shearCarryIndicator v (X o))
      (coneSum Finset.univ u) (coneSum Finset.univ fun α => (ζ α).Y fun o => e.shearMatrix v (X o) α)
    rw [AuxiliaryTheory.MetricCone.box_comm _ (coneSum Finset.univ u), AuxiliaryTheory.MetricCone.box_comm _ (coneSum Finset.univ _)] at h2
    have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
    have : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T ≤ (Fintype.card σ + 3) / sc.T := by
      have he : (Fintype.card σ : ℝ) * (1 / sc.T) + 1 / sc.T = (Fintype.card σ + 1) / sc.T := by ring
      rw [he]
      exact div_le_div_of_nonneg_right (by linarith) hTPos.le
    linarith

end ZetaTheory.WeightedStepFiberCompatibility
