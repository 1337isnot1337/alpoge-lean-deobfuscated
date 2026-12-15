/- Reading edition
Combines approximant transport, sum-to-product stack equivalence, step-function cap and
subtraction identities, and modulus choice to construct a threshold-split state on a
doubled index with updated complexity bounds.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.M.ModulusChangeStability
public import P.Zeta.P.PointwiseWeightOrdering
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.C.ControlledApproximationStability
public import P.ZeroEstimates.F.FlatSubconeFiniteBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WeightThresholdSplit

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

section Approximation8

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem exists_approximant_of_profile_eq {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (ζ : CellStableFamily w sc n a) (hζ : PrimePowerApproximation.CellApproximationBounds ζ) : ∃ ζ' : CellStableFamily w sc n b, ζ'.toStructuralData = ζ.toStructuralData ∧ PrimePowerApproximation.CellApproximationBounds ζ' := by
  subst hab
  exact ⟨ζ, rfl, hζ⟩

private theorem controlled_approx_comap_box_stack {w : ZeroEstimates.Setup2} {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, StructuralData w (ZMod (Q s))) :
    ControlledApprox (comap2 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (PrimeCoordinates.uniform_fibers_equiv _)
        (StructuralData.box (StructuralData.stack fun i => F (Sum.inl i)) (StructuralData.stack fun i => F (Sum.inr i)))) (StructuralData.stack F) 0 := by
  intro X hX
  have hZ' := (nondegenerate_family_iff (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨polar_of_firstMoment_eq_zero ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := boxSum_univ_sum_split hK hmem
  have hL : (comap2 (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (PrimeCoordinates.uniform_fibers_equiv _)
        (StructuralData.box (StructuralData.stack fun i => F (Sum.inl i)) (StructuralData.stack fun i => F (Sum.inr i)))).Y X =
      coneSum Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        coneSum Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (StructuralData.stack F).Y X = coneSum Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit, dist_self]

end Approximation8

section Estimates18

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem to_bounded_step_cap_eq_min2 (K : σ → WeightSystem) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (cappedWeights θ K α).toBoundedStep h η = fun m μ => min (boundedStepFamily h η K α m μ) θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, cappedWeights, boundedStepFamily]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem to_bounded_step_sub_threshold {K P : σ → WeightSystem} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).toBoundedStep h η = fun m μ => boundedStepFamily h η K α m μ - θ := by
  funext j μ
  simp only [WeightSystem.toBoundedStep, boundedStepFamily]
  split_ifs
  · exact (hKP α j _).symm
  · simp

private lemma within_bounds_comp_monotone {P : WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.withinBounds m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (hErrorNonneg19 : f 0 = 0) (hf1 : ∀ x, x ≤ 1 → f x ≤ 1) : WeightSystem.withinBounds (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hf.comp_antitone (h1 k), fun j k => hf1 _ (h2 j k), fun j k hj => ?_, fun j k hIndexRel => ?_⟩
  · simp [h3 j k hj, hErrorNonneg19]
  · exact h4 j k fun h => hIndexRel (by simp [h, hErrorNonneg19])

private lemma to_bounded_step_comp_map2 (P : WeightSystem) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (hErrorNonneg19 : f 0 = 0) :
    WeightSystem.toBoundedStep (fun j k => f (P j k)) h η = fun j μ => f (WeightSystem.toBoundedStep P h η j μ) := by
  funext j μ
  unfold WeightSystem.toBoundedStep
  split_ifs <;> simp [hErrorNonneg19]

private lemma exists_nat_exp_le_log_le2 (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ, 0 < Q ∧ Real.exp t ≤ Q ∧ Real.log Q ≤ t + Real.log 2 := by
  refine ⟨⌈Real.exp t⌉₊, Nat.ceil_pos.mpr (Real.exp_pos t), Nat.le_ceil _, ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
    have := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith
  have h3 : (0 : ℝ) < ⌈Real.exp t⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos t)
  calc Real.log ⌈Real.exp t⌉₊ ≤ Real.log (2 * Real.exp t) := Real.log_le_log h3 h2
    _ = t + Real.log 2 := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp]; ring

private lemma mul_sqrt_le_mul_sqrt_add_self {x n : ℝ} (hn : 0 ≤ n) (h : 0 ≤ x * Real.sqrt n) :
    x * Real.sqrt n ≤ x * Real.sqrt (n + n) := by
  rcases (Real.sqrt_nonneg n).eq_or_lt with h0 | h0
  · have hNEqZero : n = 0 := (Real.sqrt_eq_zero hn).1 h0.symm
    simp [hNEqZero]
  · have hx : 0 ≤ x := by
      by_contra hx
      have := mul_neg_of_neg_of_pos (not_le.1 hx) h0
      linarith
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hx

end Estimates18

theorem exists_threshold_split_state : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → WeightSystem} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ auxScale S₁ deltaR s : ℝ} (θ : ℝ≥0) (u : StructuralData w (∀ α, ZMod (q α))),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).withinBounds m k₀ k₁) → (∀ α, (P' α).withinBounds m k₀ k₁) → (∀ α, (P α).withinBounds m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η K α),
      ControlledApprox u (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    HasUniformPathApproximation u R D o → PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η K) u lo U δ →
    (∀ ζ : ∀ α, CellStableFamily w sc (q₁ α) (boundedStepFamily h η P' α), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le liftAdd u (StructuralData.stack fun α => (ζ α).toStructuralData) (δ₁ * Real.sqrt (Fintype.card σ))) →
    AsympMonotone u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ApproxRegime auxScale S₁ deltaR → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / deltaR)) + 20 ≤ S₁ → D ≤ auxScale / 10 ^ 9 →
    ∃ st : HasLocalProductExpansion w sc h η (Sum.elim (cappedWeights θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log auxScale)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / deltaR)) + 20) (o + (20 + 4 * θ) * deltaR) (ε + PrimePowerApproximation.thirdOrderTolerance sc),
      st.y = PrimePowerApproximation.reweightedSumFamily θ qx u := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ auxScale S₁ deltaR s θ u
    hT _ hSup hK _ hP hThetaNonneg7 hThetaLeOne hKP _ hcard hUT hlo _ hLt hLogQUpper4 hLogSumLe7 hQxLe _ hQ1Le _ hQ3Le _ _ hControlledApprox hProductLe hwAux7 _ _ _ _ _
    hRegular34 hs1 hsS hSizeLe20 hRS hR' hRadiusLe10
  have hTenLeT : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogTwoLeLogT : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have pos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => Nat.cast_pos.mpr (NeZero.pos n)
  have hOneLeTPow : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ hOneLeT
  have hQxMulLe : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [hQxLe α]
  have hxq : ∀ α, (qx α : ℝ) ≤ q α := fun α => by nlinarith [pos (qx α), hQxLe α, hOneLeTPow 10]
  have hQThreeLeQx : ∀ α, (q₃ α : ℝ) ≤ qx α := fun α => by
    have a1 : (q₃ α : ℝ) ≤ q₁' α := by nlinarith [pos (q₃ α), hQ3Le α, hOneLeTPow c]
    have a2 : (q₁' α : ℝ) ≤ qx α := by nlinarith [pos (q₁' α), hQ1Le α, hOneLeTPow 10]
    linarith
  have hZcLeLogQx : ∀ α, zc ≤ Real.log (qx α) := fun α => (hLogSumLe7 α).trans (Real.log_le_log (pos _) (hQThreeLeQx α))
  have hZcLeLogQ : ∀ α, zc ≤ Real.log (q α) := fun α => (hZcLeLogQx α).trans (Real.log_le_log (pos _) (hxq α))
  have hLogQUpper : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogQUpper4 α]
  have hUx : ∀ α, Real.log (qx α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (pos _) (hxq α)).trans (hLogQUpper α)
  have hLogQLeTPow : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogQUpper4 α]
  have hMonotoneMapAux2 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      Nonempty (w.VanishingWeights sc n fun j μ => f (boundedStepFamily h η K α j μ)) := by
    intro f hf hErrorNonneg19 hf1 α n _ h1 h2
    have := (hSup _ (within_bounds_comp_monotone (hK α) f hf hErrorNonneg19 hf1)).1 n h1 h2
    rwa [to_bounded_step_comp_map2 _ _ _ f hErrorNonneg19] at this
  have hMonotoneMapAux : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : CellStableFamily w sc n (fun j μ => f (boundedStepFamily h η K α j μ)), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro f hf hErrorNonneg19 hf1 α n _ h1 h2
    have := (hSup _ (within_bounds_comp_monotone (hK α) f hf hErrorNonneg19 hf1)).2 n h1 h2
    rwa [to_bounded_step_comp_map2 _ _ _ f hErrorNonneg19] at this
  have hExpLogMulTPow : ∀ x : ℝ, 0 < x → Real.exp (Real.log x + 10 * Real.log sc.T) = x * sc.T ^ 10 := fun x hx => by
    rw [Real.exp_add, Real.exp_log hx, show (10 : ℝ) * Real.log sc.T = ((10 : ℕ) : ℝ) * Real.log sc.T by norm_num,
      Real.exp_nat_mul, Real.exp_log hTPos]
  choose Q₀ hQ0Pos3 hExpLeQZero2 hLogQAux using fun α => exists_nat_exp_le_log_le2 (max lo (Real.log (q α) + 10 * Real.log sc.T))
    (le_max_of_le_right (by have := Real.log_natCast_nonneg (q α); linarith))
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(hQ0Pos3 α).ne'⟩
  have hQMulTPowLeQZero : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => by
    rw [← hExpLogMulTPow _ (pos _)]
    exact (Real.exp_le_exp.mpr (le_max_right _ _)).trans (hExpLeQZero2 α)
  have hLoLeLogQZero : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (hExpLeQZero2 α)
    rw [Real.log_exp] at this
    exact (le_max_left _ _).trans this
  have hLogQZeroUpperAux : ∀ α, Real.log (Q₀ α) ≤ U - 20 * Real.log sc.T + Real.log 2 := fun α => by
    have h1 := hLogQAux α
    have h2 : max lo (Real.log (q α) + 10 * Real.log sc.T) ≤ U - 20 * Real.log sc.T :=
      max_le (by linarith) (by linarith [hLogQUpper4 α])
    linarith
  choose Q₂ hQTwoPos hExpLeQTwo hLogQTwoUpperAux using fun α => exists_nat_exp_le_log_le2 (Real.log (Q₀ α) + 10 * Real.log sc.T)
    (by have := Real.log_natCast_nonneg (Q₀ α); linarith)
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(hQTwoPos α).ne'⟩
  have hQZeroMulTPowLeQTwo : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => by
    rw [← hExpLogMulTPow _ (pos _)]; exact hExpLeQTwo α
  have hLoLeLogQTwo : ∀ α, lo ≤ Real.log (Q₂ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (hExpLeQTwo α)
    rw [Real.log_exp] at this
    linarith [hLoLeLogQZero α]
  have hLogQZeroUpper : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogQZeroUpperAux α]
  have hLogQTwoUpper : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogQTwoUpperAux α, hLogQZeroUpperAux α]
  have hLogQZeroLeTPow : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hLogQZeroUpper α).trans hUT
  have hLogQTwoLeTPow : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hLogQTwoUpper α).trans hUT
  have hMinMono : Monotone fun x : ℝ≥0 => min x θ := fun x y hxy => min_le_min_right θ hxy
  have hTsubMono : Monotone fun x : ℝ≥0 => x - θ := fun x y hxy => tsub_le_tsub_right hxy θ
  have hHalfMonotone : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * x := fun x y hxy => mul_le_mul_of_nonneg_left hxy zero_le
  have hMeanMinMonotone : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x θ) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (min_le_min_right θ hxy)) zero_le
  have hMeanSubMonotone : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + (x - θ)) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (tsub_le_tsub_right hxy θ)) zero_le
  have hMinLeOne : ∀ x : ℝ≥0, x ≤ 1 → min x θ ≤ 1 := fun x hx => (min_le_left _ _).trans hx
  have heightAt : ∀ x : ℝ≥0, x ≤ 1 → x - θ ≤ 1 := fun x hx => tsub_le_self.trans hx
  have hHalfLeOne : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * x ≤ 1 := fun x hx =>
    (mul_le_of_le_one_left zero_le (by norm_num)).trans hx
  have hMeanMinLeOne : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + min x θ) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + min x θ) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx ((min_le_left _ _).trans hx)) zero_le
      _ = 1 := by norm_num
  have hMeanSubLeOne : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx (tsub_le_self.trans hx)) zero_le
      _ = 1 := by norm_num
  let J : ∀ α, w.VanishingWeights sc (q α) (boundedStepFamily h η K α) := fun α =>
    (hMonotoneMapAux2 id monotone_id rfl (fun _ hx => hx) α (q α) (hProductLe α) (hLogQUpper α)).some
  choose refined3 hGradedEq hControlled5 using fun α => PrimePowerApproximation.exists_regular_of_approximant hT (hLogQLeTPow α) (J α)
  choose hLower7 hLowerApprox2 using fun α => hMonotoneMapAux _ hMinMono (by simp) hMinLeOne α (q α) (hZcLeLogQ α) (hLogQUpper α)
  choose upperFamily hRangeAux3 using fun α => hMonotoneMapAux _ hTsubMono (by simp) heightAt α (qx α) (hZcLeLogQx α) (hUx α)
  choose residualFamily hResidualFamily using fun α => hMonotoneMapAux _ hTsubMono (by simp) heightAt α (q α) (hZcLeLogQ α) (hLogQUpper α)
  choose hFamilyLeft hFamilyBound4 using fun α => hMonotoneMapAux _ hHalfMonotone (by simp) hHalfLeOne α (q α) (hZcLeLogQ α) (hLogQUpper α)
  choose hFamilyRight hFamilyBoundAux using fun α => hMonotoneMapAux _ hMeanMinMonotone (by simp) hMeanMinLeOne α (q α) (hZcLeLogQ α) (hLogQUpper α)
  choose hFamilyAux3 hFamilyProps using fun α => hMonotoneMapAux _ hMeanSubMonotone (by simp) hMeanSubLeOne α (q α) (hZcLeLogQ α) (hLogQUpper α)
  have hPrimePowerApprox := PrimePowerApproximation.thresholdLift_approx_box (a := boundedStepFamily h η K) hThetaNonneg7 hThetaLeOne hT hσ refined3 hLower7 upperFamily residualFamily hControlled5 hLowerApprox2 hRangeAux3 hResidualFamily hFamilyLeft hFamilyRight hFamilyAux3
    hFamilyBound4 hFamilyBoundAux hFamilyProps hQxMulLe hQMulTPowLeQZero hLogQZeroLeTPow
    (fun α => ⟨hMonotoneMapAux2 id monotone_id rfl (fun _ hx => hx) α (Q₀ α) (hLoLeLogQZero α) (hLogQZeroUpper α),
      hMonotoneMapAux2 _ hMinMono (by simp) hMinLeOne α (Q₀ α) (hLoLeLogQZero α) (hLogQZeroUpper α),
      hMonotoneMapAux2 _ hTsubMono (by simp) heightAt α (Q₀ α) (hLoLeLogQZero α) (hLogQZeroUpper α)⟩)
    (fun α => ⟨hMonotoneMapAux2 _ hHalfMonotone (by simp) hHalfLeOne α (Q₀ α) (hLoLeLogQZero α) (hLogQZeroUpper α),
      hMonotoneMapAux2 _ hMeanMinMonotone (by simp) hMeanMinLeOne α (Q₀ α) (hLoLeLogQZero α) (hLogQZeroUpper α),
      hMonotoneMapAux2 _ hMeanSubMonotone (by simp) hMeanSubLeOne α (Q₀ α) (hLoLeLogQZero α) (hLogQZeroUpper α)⟩)
    Q₂ hQZeroMulTPowLeQTwo hLogQTwoLeTPow (fun α => hMonotoneMapAux2 _ hMinMono (by simp) hMinLeOne α (Q₂ α) (hLoLeLogQTwo α) (hLogQTwoUpper α))
  have hStackApprox3 : ControlledApprox u (StructuralData.stack fun α => (refined3 α).toStructuralData) (ε * Real.sqrt (Fintype.card σ)) := by
    have e : (fun α => (J α).toRationalApproximantFamily.toStructuralData) = fun α => (refined3 α).toStructuralData := funext fun α => (hGradedEq α).symm
    have := hControlledApprox J
    rwa [e] at this
  have h1 := ZetaTheory.PrimePowerApproximation.ControlledApprox.thresholdLift (q' := qx) θ hStackApprox3
  have hExistsSameGradedFamily : ∀ i, ∃ ζ' : CellStableFamily w sc (q i) ((cappedWeights θ K i).toBoundedStep h η), ζ'.toStructuralData = (hLower7 i).toStructuralData ∧ PrimePowerApproximation.CellApproximationBounds ζ' :=
    fun i => exists_approximant_of_profile_eq (to_bounded_step_cap_eq_min2 K θ h η i).symm (hLower7 i) (hLowerApprox2 i)
  have hSR : ∀ i, ∃ ζ' : CellStableFamily w sc (qx i) ((P i).toBoundedStep h η), ζ'.toStructuralData = (upperFamily i).toStructuralData ∧ PrimePowerApproximation.CellApproximationBounds ζ' :=
    fun i => exists_approximant_of_profile_eq (to_bounded_step_sub_threshold hKP h η i).symm (upperFamily i) (hRangeAux3 i)
  choose zeta2 hLeftGradedEq hInl using hExistsSameGradedFamily
  choose cellAt hRightGradedEq hInr using hSR
  let combinedFamily : ∀ s, CellStableFamily w sc (Sum.elim q qx s) ((Sum.elim (cappedWeights θ K) P s).toBoundedStep h η) := fun s =>
    match s with
    | Sum.inl i => zeta2 i
    | Sum.inr i => cellAt i
  have hThetaLeSOne : (θ : ℝ) ≤ S₁ := by
    have : (θ : ℝ) ≤ 1 := by exact_mod_cast hThetaLeOne
    linarith
  have hPrimePowerComparison := PrimePowerApproximation.pathApprox_thresholdLift (q' := qx) hRegular34 θ hThetaLeSOne hs1 hsS hSizeLe20 hRS hR' hRadiusLe10 hwAux7
  have h3 := controlled_approx_comap_box_stack (Q := Sum.elim q qx) (fun s => (combinedFamily s).toStructuralData)
  have eL : (StructuralData.stack fun i => (combinedFamily (Sum.inl i)).toStructuralData : StructuralData w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) = (StructuralData.stack fun i => (hLower7 i).toStructuralData : StructuralData w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) :=
    congrArg StructuralData.stack (funext fun i => hLeftGradedEq i)
  have hInrStackEqUpperStack : (StructuralData.stack fun i => (combinedFamily (Sum.inr i)).toStructuralData : StructuralData w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) = (StructuralData.stack fun i => (upperFamily i).toStructuralData : StructuralData w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) :=
    congrArg StructuralData.stack (funext fun i => hRightGradedEq i)
  refine ⟨⟨combinedFamily, fun s => ?_, PrimePowerApproximation.reweightedSumFamily θ qx u, pathApprox_comap _ hPrimePowerComparison, fun X hX => ?_⟩, rfl⟩
  · cases s with
    | inl i => exact hInl i
    | inr i => exact hInr i
  · have a1 := ControlledApprox.comap2 (PrimeCoordinates.uniform_fibers_equiv (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h1 X hX
    have a2 := ControlledApprox.comap2 (PrimeCoordinates.uniform_fibers_equiv (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) hPrimePowerApprox X hX
    have a3 := h3 X hX
    rw [eL, hInrStackEqUpperStack] at a3
    have t := (dist_triangle _ _ _).trans (add_le_add a1 ((dist_triangle _ _ _).trans (add_le_add a2 a3)))
    refine t.trans ?_
    rw [Fintype.card_sum, Nat.cast_add, add_zero, ← add_mul]
    exact mul_sqrt_le_mul_sqrt_add_self (Nat.cast_nonneg _) (by rw [add_mul]; linarith [dist_nonneg.trans t])

end ZetaTheory.SieveParams.WeightThresholdSplit
