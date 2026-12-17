/- Reading edition
Proves that structural data are determined by their underlying map and bounds the
weighted simplex cardinality under injectivity and coordinate bound hypotheses. The main
theorem compares three families at a node equal to some (-1), some (-2), or none. The
lifted additive family is compared against the pushed weighted stack family and the
filter family. Both of those families are scaled by the node weight. Thresholds for the
comparison exist under band approximation and wide scale hypotheses. The name
branchSpace_le_of_first_row_proportional asserts a branch space, rows, and proportionality
that its statement does not contain. The name gradedFamily_ext3 carries a suffix with no
meaning, and the FamilyExt namespace also holds a cardinality bound. The name hB asserts
a fact about B that its statement does not contain. It is a size bound.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.A.ActiveBandIndicesAndStepIdentity
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.T.TruncatedTableComparison
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.A.ActionBalanceAndSaturation
public import P.Zeta.N.NodeFilterFamilies

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.LiftedBox

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.Filter ZetaTheory.BlockIndex3 ZetaTheory.DefectVanishesOn ZetaTheory.ProjectiveLineShells

namespace FamilyExt

theorem gradedFamily_ext3 {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {ξ ζ : StructuralData w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  cases h
  rfl

theorem card_le_of_injective_bounded {κ m : ℕ} (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (N e : ℕ) [NeZero N]
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) (hb : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ 2 ^ e) :
    Fintype.card (weightedSimplex 𝓔 N) ≤ (2 ^ (e + 2)) ^ Fintype.card (CoordIndex2 κ m) := by
  classical
  have hmem : ∀ x, gridLiftInt 𝓔 N x ∈ Fintype.piFinset fun _ : CoordIndex2 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h := abs_le.1 (hb x α)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h1 := Fintype.card_le_of_injective
    (fun x => (⟨gridLiftInt 𝓔 N x, hmem x⟩ : Fintype.piFinset fun _ : CoordIndex2 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e)))
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
  rw [Fintype.card_coe, Fintype.card_piFinset] at h1
  refine h1.trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun _ _ => ?_
  rw [Int.card_Icc, Int.toNat_le]
  have h2 : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; norm_num
  push_cast
  rw [h3]
  linarith

end FamilyExt

open FamilyExt in
theorem branchSpace_le_of_first_row_proportional (hH : ZeroEstimates.BandApproximantExists) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce → ∀ degree : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ : ℝ) (m κ kl logTwoSteps N R : ℕ) [NeZero N],
    ∀ hS : WideScaleApproximationBounds ce C c B x sc h η ε Θ m κ kl logTwoSteps N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, ZeroEstimates.crossEnergy sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.VanishingWeights sc q (a φ),
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), isBoundedInjectiveSet degree 𝓔 N →
      (N : ℝ) * (degree : ℝ) ^ m * ((κ : ℝ) * m) ^ degree * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : IntegralProjectivePoint, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (addLiftMod 𝓔 N (2 ^ e)) (StructuralData.smul (nodeWeight v) (GradedFlag.pushNodeFamily (fun _ : CoordIndex2 κ m => 2 ^ e) v 0 (GradedFlag.weightedStackFamily (Q := fun _ : CoordIndex2 κ m => q) 0 fun α => J₀ α.1)))
        (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (4 * PrimePowerApproximation.lowDigitSum sc 5) := by
  refine ⟨0, fun _ _ degree => ⟨0, fun _ _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl logTwoSteps N R _ hS e q _ he1 hECondition hEQCondition hQBound24 a _ J₀ 𝓔 hFamilyCondition hB v _
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.prime_power_scale_of_bounds.1
  have hTPos : 0 < sc.T := by linarith
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  set u := sc.T ^ (1 / 1000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hTPos.le _
  have hUPowThousandEqT : u ^ 1000 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hTRpowEqUPowTen : sc.T ^ (1 / 100 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hThetaCubeLeU : Θ ^ 3 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hu0 ?_
    rw [hUPowThousandEqT, ← pow_mul]
    exact (pow_le_pow_right₀ hOneLeTheta (by omega)).trans hS.hThetaPowBound
  have hThetaLeCube : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneLeTheta (by norm_num)
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hULeT : u ≤ sc.T := by
    rw [← hUPowThousandEqT]
    exact le_self_pow₀ hu1 (by norm_num)
  have hUMulSelfLeUPowTen : u * u ≤ u ^ 10 := by
    calc u * u = u ^ 2 := by ring
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have hK : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ u := by
    show (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ u
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hS.hKappaLeTheta (by linarith [hS.hmLeTheta2]) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ))
          (by linarith [hS.theta_ge_hundred] : (0 : ℝ) ≤ Θ - 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ - 1)]
    linarith
  have hAbsCoeffMulTPowLeTwoPow : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| * sc.T ^ 4 ≤ 2 ^ e := fun x α =>
    (mul_le_mul_of_nonneg_right (hFamilyCondition.2.2 x α) (by positivity)).trans hB
  have hAbsCoeffLeTwoPow : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ 2 ^ e := fun x α =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hOneLeT)).trans (hAbsCoeffMulTPowLeTwoPow x α)
  have hLogTwoLtOne : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hLogTwoPos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ : Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hpos : 0 < Fintype.card (weightedSimplex 𝓔 N) := by
      obtain ⟨y, hy⟩ := hFamilyCondition.1
      exact Fintype.card_pos_iff.2 ⟨(⟨y, hy⟩, 0)⟩
    have hcR : (Fintype.card (weightedSimplex 𝓔 N) : ℝ) ≤ ((2 : ℝ) ^ (e + 2)) ^ Fintype.card (CoordIndex2 κ m) := by
      exact_mod_cast card_le_of_injective_bounded 𝓔 N e hFamilyCondition.2.1 hAbsCoeffLeTwoPow
    have hLogPowBound := Real.log_le_log (by exact_mod_cast hpos) hcR
    rw [Real.log_pow, Real.log_pow] at hLogPowBound
    have hE : ((e + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
      push_cast
      rw [add_mul]
      linarith [hS.theta_ge_hundred]
    calc Real.log (Fintype.card (weightedSimplex 𝓔 N)) ≤ (Fintype.card (CoordIndex2 κ m) : ℝ) * (((e + 2 : ℕ) : ℝ) * Real.log 2) := hLogPowBound
      _ ≤ u * u := mul_le_mul hK hE (mul_nonneg (Nat.cast_nonneg _) hLogTwoPos.le) hu0
      _ ≤ u ^ 10 := hUMulSelfLeUPowTen
      _ = sc.T ^ (1 / 100 : ℝ) := hTRpowEqUPowTen.symm
  have hq : Real.log (∏ _α : CoordIndex2 κ m, (q : ℝ)) + Real.log (∏ _α : CoordIndex2 κ m, ((2 ^ e : ℕ) : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
    have hLogQNonneg : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h1 : Real.log q + e * Real.log 2 ≤ u := by linarith
    have key : (Fintype.card (CoordIndex2 κ m) : ℝ) * (Real.log q + e * Real.log 2) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [hTRpowEqUPowTen]
      exact (mul_le_mul hK h1 (by positivity) hu0).trans hUMulSelfLeUPowTen
    rw [mul_add] at key
    linarith
  have hF : GradedFlag.tableFamily (w := w) (m := m) v 0 (gridLiftInt 𝓔 N) = filterFamily (w := w) m v (gridLiftInt 𝓔 N) :=
    gradedFamily_ext3 (funext fun X => by simp only [GradedFlag.tableFamily, GradedFlag.tableEval, MetricCone.zero_smul2, MetricCone.box_zero])
  have h1 := GradedFlag.shift_le_tableFamily (w := w) (Φ := Fin κ) (r := m) (q := fun _ => q) (q' := fun _ => 2 ^ e)
    (Γ := weightedSimplex 𝓔 N) hS.prime_power_scale_of_bounds v 0 (by simp only [NNReal.coe_zero, add_zero]; linarith [hS.hmLeTheta2])
    (GradedFlag.weightedStackFamily (Q := fun _ : CoordIndex2 κ m => q) 0 fun α => J₀ α.1) (gridLiftInt 𝓔 N)
    (fun γ α => by push_cast; exact hAbsCoeffMulTPowLeTwoPow γ α) hq hΓ hK
  rw [hF] at h1
  have h2 := TransferCertificate.le_smul h1 (nodeWeight v)
  have hValueLeFour : (nodeWeight v : ℝ) ≤ 4 := by rcases v with _ | k <;> norm_num [nodeWeight]
  have hLowFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTPos.le _
  exact TransferCertificate.le_mono_error2 h2 (mul_le_mul_of_nonneg_right hValueLeFour hLowFiveNonneg)

end ZetaTheory.Base.LiftedBox
