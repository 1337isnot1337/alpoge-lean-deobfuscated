/- Reading edition
Transports approximants across equal moduli and constructs enlarged comparison moduli to
transfer valuation domination under a weight dependent change of moduli.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.N.NestedModulusComparison
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private def castApproximantModulus {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r] [NeZero r']
    (e : r = r') (ζ : CellStableFamily w sc r a) : CellStableFamily w sc r' a := by
  subst e
  exact ζ

private theorem cast_approximant_modulus_eval {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : CellStableFamily w sc r a) (X : SampleDomain → ZMod r') :
    (castApproximantModulus e ζ).Y X = ζ.Y (fun o => ((X o).val : ZMod r)) := by
  subst e
  change ζ.Y X = _
  congr 1
  funext o
  exact (ZMod.natCast_zmod_val _).symm

private theorem cast_modulus_preserves_estimates {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : CellStableFamily w sc r a) (h : PrimePowerApproximation.CellApproximationBounds ζ) : PrimePowerApproximation.CellApproximationBounds (castApproximantModulus e ζ) := by
  subst e
  exact h

private theorem le_of_action_eq_on_family {w : ZeroEstimates.Setup2} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ}
    {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hb : ∀ d, Function.Bijective fun a => act' a d)
    (he : ∀ (A : SampleDomain → Γ) (X : SampleDomain → Δ),
      ξ.Y (fun o => act (A o) (X o)) = ξ.Y (fun o => act' (A o) (X o))) :
    Le act' ξ y δ := by
  refine ⟨hb, fun A X hAX => ?_⟩
  rw [← he A X]
  exact h.2 A X hAX

private theorem sqrt_inv_add_rpow_le_rpow {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    4 * Real.sqrt (1 / T) + 2 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have hTPos4 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hPowerLowerBound : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans hPowerLowerBound hT
  have hs : Real.sqrt (1 / T) = T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hTPos4.le, Real.rpow_neg hTPos4.le]
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
  have h2 : 6 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 5)) = T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) * T ^ (-((1 / 3 : ℝ) ^ 1)) := by
      rw [← Real.rpow_add hTPos4]
      congr 1
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hTPos4.le _)
    calc (6 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          calc (6 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
            _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * ((1 / 3 : ℝ) - (1 / 3) ^ 5)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  rw [hs]
  linarith [Real.rpow_nonneg hTPos4.le (-(1 / 2 : ℝ))]

private theorem combined_modulus_size_bounds {T U : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (hLogBigQGap : Real.log Q + 10 * Real.log T ≤ U) (hLogQGap2 : Real.log q + 30 * Real.log T ≤ U) :
    (Q : ℝ) * T ^ 4 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧ (q : ℝ) * T ^ 10 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧
      Real.log (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ≤ U := by
  have hPowerLowerBound : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have hOneLeT5 : (1 : ℝ) ≤ T := le_trans hPowerLowerBound hT
  have hTPos4 : 0 < T := lt_of_lt_of_le one_pos hOneLeT5
  have hHundredLeT : 100 ≤ T := le_trans (by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hN1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hN2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one hTPos4.le
    linarith only [this, hOneLeT5]
  have hQPos2 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hqPos : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : ((Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) : ℝ) = Q * (⌈T⌉₊ : ℝ) ^ 4 + q * (⌈T⌉₊ : ℝ) ^ 10 := by
    push_cast; ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul hQPos2.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [hLogBigQGap]
  have hB : (q : ℝ) * T ^ 30 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul hqPos.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [hLogQGap2]
  have hTPowFourNonneg : (0 : ℝ) ≤ T ^ 4 := by positivity
  have hTPowTenNonneg : (0 : ℝ) ≤ T ^ 10 := by positivity
  have hTPowFourLeCeil : T ^ 4 ≤ (⌈T⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ hTPos4.le hN1 4
  have hTPowTenLeCeil : T ^ 10 ≤ (⌈T⌉₊ : ℝ) ^ 10 := pow_le_pow_left₀ hTPos4.le hN1 10
  have hCeilPowFourLe : (⌈T⌉₊ : ℝ) ^ 4 ≤ (2 * T) ^ 4 := pow_le_pow_left₀ (by positivity) hN2 4
  have hCeilPowTenLe : (⌈T⌉₊ : ℝ) ^ 10 ≤ (2 * T) ^ 10 := pow_le_pow_left₀ (by positivity) hN2 10
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left hTPowFourLeCeil hQPos2.le
    have a2 : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
    linarith only [a1, a2]
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left hTPowTenLeCeil hqPos.le
    have a2 : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
    linarith only [a1, a2]
  · rw [Real.log_le_iff_le_exp (by rw [hcast]; positivity), hcast]
    have e1 : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 ≤ Real.exp U / 2 := by
      have h6 : (2 : ℝ) ^ 5 ≤ T ^ 6 := by
        calc (2 : ℝ) ^ 5 ≤ 100 ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hHundredLeT 6
      have : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ 16 * Real.exp U := by
        calc (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ Q * (2 * T) ^ 4 * T ^ 6 := by gcongr
          _ = 16 * (Q * T ^ 10) := by ring
          _ ≤ 16 * Real.exp U := by linarith only [hA]
      have hx : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
      nlinarith only [this, h6, hx]
    have e2 : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 ≤ Real.exp U / 2 := by
      have hTPowTwentyBound : (2 : ℝ) ^ 11 ≤ T ^ 20 := by
        calc (2 : ℝ) ^ 11 ≤ 100 ^ 20 := by norm_num
          _ ≤ T ^ 20 := pow_le_pow_left₀ (by norm_num) hHundredLeT 20
      have : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ 1024 * Real.exp U := by
        calc (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ q * (2 * T) ^ 10 * T ^ 20 := by gcongr
          _ = 1024 * (q * T ^ 30) := by ring
          _ ≤ 1024 * Real.exp U := by linarith only [hB]
      have hx : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
      nlinarith only [this, hTPowTwentyBound, hx]
    linarith only [e1, e2]

theorem exists_weighted_modulus_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    (q₂ : σ → ℕ) [∀ α, NeZero (q₂ α)] [∀ α, NeZero (replaceZeroModuli P q q₂ α)],
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, zc ≤ Real.log (q₂ α) ∧ Real.log (q₂ α) ≤ z) → (∀ α, Real.log (q₂ α) + 30 * Real.log sc.T ≤ U) → 1 ≤ Fintype.card σ →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η P (replaceZeroModuli P q q₂) (D + S₁ ^ 6 * Real.log S) (R + deltaR) (o + 2 * deltaR) (ε + o₁ sc),
        s'.y = changeZeroModuli P q₂ s.y ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR q₂ _ _ hT hScale7 hsup hWithin hBound hLocal10 hHeightBound hMz
    hr hR hRadiusBound2 hD hLogQGap2 hSizeBound7 hULower hUT hq₂ hLogSmallQTwoLe hStepBound s
  classical
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT5
  set M : ℝ := (Fintype.card σ : ℝ) with hMDef
  have hMNonneg : 0 ≤ M := Nat.cast_nonneg _
  have hSqrtMNonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  set b : ℝ := Real.sqrt (1 / sc.T) with hbDef
  have hbNonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hnum := sqrt_inv_add_rpow_le_rpow hT.1
  have hTRpowNonneg : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_nonneg hTPos4.le _
  have hsq : Real.sqrt (∑ _α : σ, b ^ 2) = b * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul hMNonneg, Real.sqrt_sq hbNonneg, mul_comm]
  have hBoundedStepZero : ∀ α, IsZeroWeightAt P α → (P α).toBoundedStep h η = fun _ _ => 0 := by
    intro α hα
    funext j μ
    simp only [WeightSystem.toBoundedStep]
    split_ifs <;> simp [hα j]
  have hSelfTermZero : ∀ α, IsZeroWeightAt P α → crossEnergy sc.n ((P α).toBoundedStep h η) ((P α).toBoundedStep h η) = 0 := by
    intro α hα
    rw [hBoundedStepZero α hα]
    simp [crossEnergy]
  have hDistZeroLeB : ∀ (x : w.A.M.F) (g : ℝ), |norm2 x ^ 2 - g| ≤ 1 / sc.T → g = 0 → dist x 0 ≤ b := by
    intro x g hx hg
    subst hg
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
    exact (le_abs_self _).trans (Real.abs_le_sqrt hx)
  have he : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have hTPowTwentyBound : sc.e ≤ (sc.T ^ (20 : ℕ))⁻¹ := by
      have := hT.2.2
      rwa [Real.rpow_neg hTPos4.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have hHundredLeT : (100 : ℝ) ≤ sc.T := le_trans (by
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
    have hp : 100 * sc.T ^ 2 ≤ sc.T ^ 20 := by
      have e : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans hHundredLeT (le_self_pow₀ hOneLeT5 (by norm_num))) (sq_nonneg _)
    have hTPowPos : 0 < sc.T ^ 20 := by positivity
    rw [le_div_iff₀ hTPos4]
    calc 100 * sc.e * sc.T * sc.T ≤ 100 * (sc.T ^ 20)⁻¹ * sc.T * sc.T := by gcongr
      _ = 100 * sc.T ^ 2 / sc.T ^ 20 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := by rw [div_le_one hTPowPos]; exact hp
  have hcell : ∀ α, IsZeroWeightAt P α → ∃ ζ : CellStableFamily w sc (q₂ α) ((P α).toBoundedStep h η), PrimePowerApproximation.CellApproximationBounds ζ := by
    intro α _
    exact (hsup (P α) (hWithin α)).2 (q₂ α) (hq₂ α).1 (by linarith [hLogSmallQTwoLe α, hLogTNonneg])
  have hQEqIfNot : ∀ α, ¬ IsZeroWeightAt P α → q α = replaceZeroModuli P q q₂ α := fun α hα => by simp [replaceZeroModuli, hα]
  have hQTwoEq : ∀ α, IsZeroWeightAt P α → q₂ α = replaceZeroModuli P q q₂ α := fun α hα => by simp [replaceZeroModuli, hα]
  let ζ' : ∀ α, CellStableFamily w sc (replaceZeroModuli P q q₂ α) ((P α).toBoundedStep h η) := fun α =>
    if hα : IsZeroWeightAt P α then castApproximantModulus (hQTwoEq α hα) (hcell α hα).choose else castApproximantModulus (hQEqIfNot α hα) (s.ζ α)
  have hZetaSpec : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ' α) := by
    intro α
    by_cases hα : IsZeroWeightAt P α
    · simp only [ζ', hα, ↓reduceDIte]
      exact cast_modulus_preserves_estimates _ _ (hcell α hα).choose_spec
    · simp only [ζ', hα, ↓reduceDIte]
      exact cast_modulus_preserves_estimates _ _ (s.good α)
  have : Nonempty (Box q) := ⟨fun _ => 0⟩
  have hUpdatedBound : HasUniformPathApproximation (changeZeroModuli P q₂ s.y) (R + deltaR) (D + S₁ ^ 6 * Real.log S) (o + 2 * deltaR) := by
    have hS₁ := hr.hBase3
    have hS := hr.hHundredLe7
    exact pathApprox_push hr (by linarith) (by linarith) (pathApprox_comap _ s.rat)
  let F : ∀ α, StructuralData w (ZMod (q α)) := fun α => if IsZeroWeightAt P α then topPath else (s.ζ α).toStructuralData
  let G : ∀ α, StructuralData w (ZMod (replaceZeroModuli P q q₂ α)) := fun α => if IsZeroWeightAt P α then topPath else (ζ' α).toStructuralData
  have hApproxStackF : ControlledApprox (StructuralData.stack fun α => (s.ζ α).toStructuralData) (StructuralData.stack F) (b * Real.sqrt M) := by
    rw [← hsq]
    refine ControlledApprox.stack fun α X hX => ?_
    by_cases hα : IsZeroWeightAt P α
    · simp only [F, hα, ↓reduceIte]
      exact hDistZeroLeB _ _ ((s.good α).norm_sq_eq_weighted_step_sum X hX) (hSelfTermZero α hα)
    · simp only [F, hα, ↓reduceIte, dist_self]
      exact hbNonneg
  have hApproxStackG : ControlledApprox (StructuralData.stack fun α => (ζ' α).toStructuralData) (StructuralData.stack G) (b * Real.sqrt M) := by
    rw [← hsq]
    refine ControlledApprox.stack fun α X hX => ?_
    by_cases hα : IsZeroWeightAt P α
    · simp only [G, hα, ↓reduceIte]
      exact hDistZeroLeB _ _ ((hZetaSpec α).norm_sq_eq_weighted_step_sum X hX) (hSelfTermZero α hα)
    · simp only [G, hα, ↓reduceIte, dist_self]
      exact hbNonneg
  have hForallNondeg : ∀ X : SampleDomain → Box (replaceZeroModuli P q q₂), Uniform2 X →
      (changeZeroModuli P q₂ (StructuralData.stack F)).Y X = (StructuralData.stack G).Y X := by
    intro X hX
    obtain ⟨U', hU', hind⟩ := exists_nondegenerate_indep (Box q) hX.1
    have hPairXUNondeg : Uniform2 (pair2 X U') := nondegenerate_pair_iff.mpr ⟨hX, hU', hind.symm⟩
    have hStackYEq : (comap2 (restoreZeroCoordinates P) (restore_zero_coordinates_balanced P) (StructuralData.stack F)).Y (pair2 X U') = (StructuralData.stack G).Y X := by
      show StructuralData.lowerProfile F (fun o => restoreZeroCoordinates P (pair2 X U' o)) = StructuralData.lowerProfile G X
      unfold StructuralData.lowerProfile
      congr 1
      funext α
      by_cases hα : IsZeroWeightAt P α
      · simp only [F, G, hα, ↓reduceIte]
        rfl
      · simp only [F, G, hα, ζ', ↓reduceDIte, ↓reduceIte]
        rw [cast_approximant_modulus_eval]
        congr 1
        funext o
        simp [restoreZeroCoordinates, hα]
    show (push _).Y X = _
    rw [push_apply_of_nondegenerate_pair _ X U' hPairXUNondeg, hStackYEq]
    exact TowerApproximation.stabilizer_proj_eq_of_fixed ((StructuralData.stack G).fix X hX)
  have hn1 : ControlledApprox (changeZeroModuli P q₂ s.y) (changeZeroModuli P q₂ (StructuralData.stack fun α => (s.ζ α).toStructuralData)) (ε * Real.sqrt M) :=
    ControlledApprox.push (ControlledApprox.comap2 (restore_zero_coordinates_balanced P) s.controlled_approx_of_same_point)
  have hn2 : ControlledApprox (changeZeroModuli P q₂ (StructuralData.stack fun α => (s.ζ α).toStructuralData)) (changeZeroModuli P q₂ (StructuralData.stack F)) (b * Real.sqrt M) :=
    ControlledApprox.push (ControlledApprox.comap2 (restore_zero_coordinates_balanced P) hApproxStackF)
  have hbo : 2 * b ≤ o₁ sc := by
    unfold o₁ PrimePowerApproximation.lowDigitSum
    linarith [hnum, hTRpowNonneg, hbNonneg]
  have hApproxYStack : ControlledApprox (changeZeroModuli P q₂ s.y) (StructuralData.stack fun α => (ζ' α).toStructuralData) ((ε + o₁ sc) * Real.sqrt M) := by
    intro X hX
    have e1 := hn1 X hX
    have e2 := hn2 X hX
    have hEstX := hApproxStackG X hX
    rw [hForallNondeg X hX] at e2
    rw [dist_comm] at hEstX
    have hMulSqrtM := mul_le_mul_of_nonneg_right hbo hSqrtMNonneg
    calc dist _ _ ≤ dist ((changeZeroModuli P q₂ s.y).Y X) ((changeZeroModuli P q₂ (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X) +
          dist ((changeZeroModuli P q₂ (StructuralData.stack fun α => (s.ζ α).toStructuralData)).Y X) ((StructuralData.stack G).Y X) +
          dist ((StructuralData.stack G).Y X) ((StructuralData.stack fun α => (ζ' α).toStructuralData).Y X) := dist_triangle4 _ _ _ _
      _ ≤ (ε + o₁ sc) * Real.sqrt M := by nlinarith
  refine ⟨⟨ζ', hZetaSpec, changeZeroModuli P q₂ s.y, hUpdatedBound, hApproxYStack⟩, rfl, ?_⟩
  intro δ hDelta
  unfold PrimePowerApproximation.UniformStackApproximation at hDelta ⊢
  intro Q _ hQq hQl J
  have hσ : M ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (le_mul_of_one_le_right hMNonneg hHeightBound) hMz
  have hN : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr hTPos4
  have hQPos : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  have hQ0Bounds := fun α => combined_modulus_size_bounds hT.1 (hQPos α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
    (by linarith [(hQl α).2]) (hLogQGap2 α)
  let Q₀ : σ → ℕ := fun α => Q α * ⌈sc.T⌉₊ ^ 4 + q α * ⌈sc.T⌉₊ ^ 10
  have hQ0Pos : ∀ α, 0 < Q₀ α := fun α =>
    lt_of_lt_of_le (Nat.mul_pos (hQPos α) (pow_pos hN 4)) (Nat.le_add_right _ _)
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(hQ0Pos α).ne'⟩
  have hqTPowLeQ0 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hQ0Bounds α).2.1
  have hQTPowLeQ0 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => (hQ0Bounds α).1
  have hLogQ0Bounds : ∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U := fun α => by
    refine ⟨?_, (hQ0Bounds α).2.2⟩
    have hle : (Q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hOneLeT5)) (hQTPowLeQ0 α)
    exact le_trans (hQl α).1 (Real.log_le_log (by exact_mod_cast hQPos α) hle)
  have J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) ((P α).toBoundedStep h η) := fun α =>
    Classical.choice ((hsup (P α) (hWithin α)).1 (Q₀ α) (hLogQ0Bounds α).1 (by linarith [(hLogQ0Bounds α).2, hLogTNonneg]))
  have h0 : Le liftAdd (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) s.y (δ * Real.sqrt M) :=
    hDelta Q₀ hqTPowLeQ0 hLogQ0Bounds J₀
  let K : ∀ α, StructuralData w (ZMod (Q₀ α)) := fun α => if IsZeroWeightAt P α then topPath else (J₀ α).toRationalApproximantFamily.toStructuralData
  have hK : ControlledApprox (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) (StructuralData.stack K) (b * Real.sqrt M) := by
    rw [← hsq]
    refine ControlledApprox.stack fun α X hX => ?_
    by_cases hα : IsZeroWeightAt P α
    · simp only [K, hα, ↓reduceIte]
      exact hDistZeroLeB _ _ (((J₀ α).normSq_sub_crossEnergy_le w hX).trans he) (hSelfTermZero α hα)
    · simp only [K, hα, ↓reduceIte, dist_self]
      exact hbNonneg
  have hAgreeOff : ∀ Z Z' : SampleDomain → (∀ α, ZMod (Q₀ α)), (∀ o α, ¬ IsZeroWeightAt P α → Z o α = Z' o α) →
      (StructuralData.stack K).Y Z = (StructuralData.stack K).Y Z' := by
    intro Z Z' hRel
    show StructuralData.lowerProfile K Z = StructuralData.lowerProfile K Z'
    unfold StructuralData.lowerProfile
    congr 1
    funext α
    by_cases hα : IsZeroWeightAt P α
    · simp only [K, hα, ↓reduceIte]
      rfl
    · rw [show (fun o => Z o α) = (fun o => Z' o α) from funext fun o => hRel o α hα]
  let shiftBox : (∀ α, ZMod (Q₀ α)) → Box q → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if IsZeroWeightAt P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  let regionGrowthPlacement : (∀ α, ZMod (Q₀ α)) → Box (replaceZeroModuli P q q₂) → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if IsZeroWeightAt P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  have hbq : ∀ d, Function.Bijective fun a => shiftBox a d := by
    intro d
    have e : (fun a => shiftBox a d) =
        fun a => a + (fun α => if IsZeroWeightAt P α then 0 else ((d α).val : ZMod (Q₀ α))) := by
      funext a α
      by_cases hα : IsZeroWeightAt P α <;> simp [shiftBox, hα]
    rw [e]
    exact (Equiv.addRight _).bijective
  have hBijective : ∀ d : Box (replaceZeroModuli P q q₂), Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => liftAdd a d :=
    fun d => (Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))).bijective
  have h1 := le_of_close_left h0 hK
  have h2 : Le shiftBox (StructuralData.stack K) s.y (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    le_of_action_eq_on_family h1 hbq (fun A X => hAgreeOff _ _ (fun o α hα => by simp [liftAdd, shiftBox, hα]))
  have h3 := le_comap_right h2 (restore_zero_coordinates_balanced (q := q) (q₂ := q₂) P)
  have h4 : Le regionGrowthPlacement (StructuralData.stack K) (changeZeroModuli P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) := by
    refine le_push_right (actPair := regionGrowthPlacement) ?_ h3
    intro a p
    funext α
    by_cases hα : IsZeroWeightAt P α
    · simp [shiftBox, regionGrowthPlacement, hα]
    · have hlt : (p.1 α).val < q α := lt_of_lt_of_eq (ZMod.val_lt _) (hQEqIfNot α hα).symm
      have hm : restoreZeroCoordinates P p α = (((p.1 α).val : ℕ) : ZMod (q α)) := by
        simp only [restoreZeroCoordinates, hα, ↓reduceIte]
      simp only [shiftBox, regionGrowthPlacement, hα, ↓reduceIte]
      rw [hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h5 : Le liftAdd (StructuralData.stack K) (changeZeroModuli P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    le_of_action_eq_on_family h4 hBijective (fun A X => hAgreeOff _ _ (fun o α hα => by simp [liftAdd, regionGrowthPlacement, hα]))
  have hKs : ControlledApprox (StructuralData.stack K) (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) (b * Real.sqrt M) := fun X hX => by
    rw [dist_comm]
    exact hK X hX
  have h6 := le_of_close_left h5 hKs
  have h7 : Le liftAdd (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) (changeZeroModuli P q₂ s.y) ((δ + 4 * b) * Real.sqrt M) :=
    le_mono_error2 h6 (le_of_eq (by ring))
  have hApprox := PrimePowerApproximation.transfer_le (p := boundedStepFamily h η P) hT hσ (changeZeroModuli P q₂ s.y) (Q₀ := Q₀) (Q := Q)
    (fun α => le_trans (hLogQ0Bounds α).2 (by linarith [hUT, hLogTNonneg])) J₀ h7
    (fun α => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT5 (by norm_num)) (Nat.cast_nonneg _))
      (hQq α)) hQTPowLeQ0 J
  refine le_mono_error2 hApprox (mul_le_mul_of_nonneg_right ?_ hSqrtMNonneg)
  unfold o₁ PrimePowerApproximation.lowDigitSum
  linarith [hnum]

end ZetaTheory.WeightedStepFiberCompatibility
