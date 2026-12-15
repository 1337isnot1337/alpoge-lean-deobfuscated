/- Reading edition
Establishes monotonicity, stacking, and combination rules for graded-family transfer
certificates and derives quantitative certificates for bounded injective integer families
and their scaled node-indexed variants.
-/

module
public import P.Zeta.F.FrameGramDefinitions
public import P.Zeta.F.FoldAndEncodingBoundedApproximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.BlockIndex3

theorem filteredShifted_mono_radius {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {r r' o o' : ℝ}
    (h : TransferCertificate.HasUniformBoundedApproximation y r o) (hr : r ≤ r') (ho : o ≤ o') : TransferCertificate.HasUniformBoundedApproximation y r' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, IsBoundedBy.mono hu hr, hd.trans ho⟩

theorem transfer_cert_stack {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {F : ∀ α, StructuralData w (Γ α)} {r o : ℝ} (h : ∀ α, TransferCertificate.HasUniformBoundedApproximation (F α) r o) :
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.stack F) (Fintype.card σ * r) (Fintype.card σ * o) := by
  intro X hX
  have hEachNondeg : ∀ α, Uniform2 fun ω => X ω α := fun α => ((nondegenerate_family_iff (E := fun α ω => X ω α)).mp hX).1 α
  have hl : ∀ x ∈ ((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α),
      ∃ u : w.A.M.F, IsBoundedBy u r ∧ dist u x ≤ o := by
    intro x hx
    obtain ⟨α, -, rfl⟩ := List.mem_map.mp hx
    exact h α _ (hEachNondeg α)
  obtain ⟨u, hu, hd⟩ := ZetaTheory.ImportedBelow.exists_bounded_approx_foldr _ hl
  have hlen : (((Finset.univ : Finset σ).toList.map fun α => (F α).Y fun o => X o α).length : ℝ) =
      Fintype.card σ := by
    simp
  rw [hlen] at hu hd
  exact ⟨u, hu, hd⟩

theorem transfer_cert_combine {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {r r' o o' : ℝ}
    (ρ : ℝ≥0) (hy : TransferCertificate.HasUniformBoundedApproximation y r o) (hp : TransferCertificate.HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := Γ) 1) r' o') :
    TransferCertificate.HasUniformBoundedApproximation (TransferCertificate.reweight ρ id y) (r + ρ * r') (o + ρ * o') := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := hy X hX
  obtain ⟨u', hu', hd'⟩ := hp X hX
  refine ⟨u ⊞₂ ρ • u', hu.box (hu'.smul ρ), ?_⟩
  have hDistLeOffset : dist u' (partitionValue w.A.toEquivariantModel fun o => id (X o)) ≤ o' := by
    have : (StructuralData.scaledPartitionFamily (w := w) (Γ := Γ) 1).Y X = partitionValue w.A.toEquivariantModel X := one_smul _ _
    rw [this] at hd'
    exact hd'
  have h1 : dist (ρ • u') (ρ • partitionValue w.A.toEquivariantModel fun o => id (X o)) ≤ ρ * o' := by
    rw [MetricCone.dist_smul_smul]
    exact mul_le_mul_of_nonneg_left hDistLeOffset ρ.2
  exact (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add hd h1)

theorem transfer_cert_of_bounded_inj {w : ZeroEstimates.Setup2} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)}
    (hinj : Function.Injective (gridLiftInt 𝓔 N)) {radius9 : ℝ} (h1 : 1 ≤ radius9)
    (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) {σ δ : ℝ} (hσ : 1 ≤ σ)
    (hKappaLogLeSq : κ * (m + 1) * Real.log (3 * radius9) ≤ σ ^ 2) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := weightedSimplex 𝓔 N) 1) (20 * σ * (1 + Real.log (σ / δ))) δ := by
  intro X hX
  obtain ⟨y, hy, hYSpec, -⟩ := exists_rat_near_partition w.additionLawsExistIff (Z := X) hX.1 hσ hδ hδ₁
    ((EntropyEstimate.entropy_le_log_three_bound hinj h1 hR X hX).trans hKappaLogLeSq)
  refine ⟨y, hy.range, ?_⟩
  have : (StructuralData.scaledPartitionFamily (w := w) (Γ := weightedSimplex 𝓔 N) 1).Y X = partitionValue w.A.toEquivariantModel X := one_smul _ _
  rw [this]
  exact hYSpec


set_option maxHeartbeats 800000 in
theorem transfer_cert_scaled_family {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {c C : ℕ} (hc : 1 ≤ c) (hC : 1 ≤ C)
    {ε Θ : ℝ} {m κ N : ℕ} [NeZero N] (hε : 0 < ε) (hkAux4 : ε ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hm : 1 ≤ m) (hmLeTheta : (m : ℝ) ≤ Θ) (hKappaLeTheta3 : (κ : ℝ) ≤ Θ) (hΘ : 100 ≤ Θ) (hCLeTheta2 : (C : ℝ) ≤ Θ)
    (hThetaPowLe : Θ ^ c ≤ sc.T)
    (hN : ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N) (hLogNLe3 : Real.log N ≤ Θ)
    {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (hinj : Function.Injective (gridLiftInt 𝓔 N))
    (hAbsBound8 : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    {ϖ : ℝ≥0} (hϖ : 0 < (ϖ : ℝ)) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) :
    (∀ v : IntegralProjectivePoint, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N))) (R / ϖ)
        (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    (∀ (v : IntegralProjectivePoint) (ρ' : ℕ), (ρ' : ℝ) ≤ 4 * Θ →
        TransferCertificate.HasUniformBoundedApproximation (TransferCertificate.reweight (ρ' : ℝ≥0) id (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N)))) (R / ϖ)
          (8 * Θ * (sc.T ^ 10)⁻¹)) ∧
    TransferCertificate.HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := weightedSimplex 𝓔 N) 1) (R / ϖ) (8 * Θ * (sc.T ^ 10)⁻¹) := by
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeC : (1 : ℝ) ≤ C := by exact_mod_cast (by omega : 1 ≤ C)
  have hOneLeKappa : 1 ≤ κ := by rw [hκ]; exact Nat.ceil_pos.mpr (by positivity)
  have hOneLeKappaReal : (1 : ℝ) ≤ κ := by exact_mod_cast hOneLeKappa
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hOneLeKappaMulM : (1 : ℝ) ≤ (κ : ℝ) * m := one_le_mul_of_one_le_of_one_le hOneLeKappaReal hm1
  have hOneLeCDivEps : (1 : ℝ) ≤ (C : ℝ) / ε := by
    rw [le_div_iff₀ hε]; linarith
  have hTLeN : sc.T ≤ (N : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeCDivEps) (one_le_pow₀ hOneLeKappaMulM)
    have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
    have h4 : sc.T ^ c ≤ ((C : ℝ) / ε) ^ (2 * m) * ((κ : ℝ) * m) ^ C * sc.T ^ c :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  have hNPos : (0 : ℝ) < N := by linarith
  have hLogTLeTheta : Real.log sc.T ≤ Θ := (Real.log_le_log hTPos hTLeN).trans hLogNLe3
  have hLogThetaLeSubOne : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos hThetaPos
  have hLogThetaNonneg : 0 ≤ Real.log Θ := Real.log_nonneg hOneLeTheta
  obtain ⟨radius9, hRDef⟩ : ∃ r : ℝ, r = N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C := ⟨_, rfl⟩
  rw [← hRDef] at hAbsBound8
  have hOneLeCPowM : (1 : ℝ) ≤ (C : ℝ) ^ m := one_le_pow₀ hOneLeC
  have hOneLeKappaMulMPowC : (1 : ℝ) ≤ ((κ : ℝ) * m) ^ C := one_le_pow₀ hOneLeKappaMulM
  have hOneLeR : 1 ≤ radius9 := by
    have : (1 : ℝ) ≤ N := by linarith
    rw [hRDef]; exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hOneLeCPowM) hOneLeKappaMulMPowC
  have hLogThreeRBound : Real.log (3 * radius9) ≤ 2 + Θ + 3 * Θ * Real.log Θ := by
    have e1 : Real.log (3 * radius9) = Real.log 3 + Real.log N + m * Real.log C + C * Real.log ((κ : ℝ) * m) := by
      rw [hRDef, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
      ring
    have e2 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hMLogCBound : (m : ℝ) * Real.log C ≤ Θ * Real.log Θ :=
      mul_le_mul hmLeTheta (Real.log_le_log (by linarith) hCLeTheta2) (Real.log_nonneg hOneLeC) hThetaPos.le
    have hCLogKappaMulMBound : (C : ℝ) * Real.log ((κ : ℝ) * m) ≤ Θ * (2 * Real.log Θ) := by
      have : Real.log ((κ : ℝ) * m) ≤ 2 * Real.log Θ := by
        rw [← Real.log_rpow hThetaPos, show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact Real.log_le_log (by linarith) (by nlinarith)
      exact mul_le_mul hCLeTheta2 this (Real.log_nonneg hOneLeKappaMulM) hThetaPos.le
    rw [e1]; nlinarith
  obtain ⟨σ, hSigmaDef⟩ : ∃ s : ℝ, s = 2 * Θ ^ 2 := ⟨_, rfl⟩
  have hSigmaPos : 0 < σ := by rw [hSigmaDef]; positivity
  have hσ : 1 ≤ σ := by rw [hSigmaDef]; nlinarith
  have hKappaLogLeSq : (κ : ℝ) * (m + 1) * Real.log (3 * radius9) ≤ σ ^ 2 := by
    have hLogThreeRNonneg : 0 ≤ Real.log (3 * radius9) := Real.log_nonneg (by linarith)
    have k1_2 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul hKappaLeTheta3 (by linarith) (by positivity) (by positivity)
    have k2 : Real.log (3 * radius9) ≤ 3 * Θ ^ 2 := by
      have hThreeThetaLe : 3 * Θ * Real.log Θ ≤ 3 * Θ * (Θ - 1) := mul_le_mul_of_nonneg_left hLogThetaLeSubOne (by positivity)
      have complement_mul_add : 3 * Θ * (Θ - 1) = 3 * Θ ^ 2 - 3 * Θ := by ring
      linarith
    have hLower8 : (κ : ℝ) * (m + 1) * Real.log (3 * radius9) ≤ Θ * (Θ + 1) * (3 * Θ ^ 2) :=
      mul_le_mul k1_2 k2 hLogThreeRNonneg (by positivity)
    have hThetaProductLeSigmaSq : Θ * (Θ + 1) * (3 * Θ ^ 2) ≤ σ ^ 2 := by
      have hThreeThetaLe : 3 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have complement_mul_add : Θ * (Θ + 1) * (3 * Θ ^ 2) = 3 * Θ ^ 4 + 3 * Θ ^ 3 := by ring
      have hSigmaSqEq : σ ^ 2 = 4 * Θ ^ 4 := by rw [hSigmaDef]; ring
      have hThetaMulCubeEq : Θ * Θ ^ 3 = Θ ^ 4 := by ring
      linarith
    linarith
  obtain ⟨δ, hDeltaDef⟩ : ∃ d : ℝ, d = (sc.T ^ 10)⁻¹ := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hDeltaDef]; positivity
  have hδ₁ : δ ≤ 1 := by rw [hDeltaDef]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hL : Real.log (σ / δ) ≤ 12 * Θ := by
    have : Real.log (σ / δ) = Real.log σ + 10 * Real.log sc.T := by
      rw [Real.log_div hSigmaPos.ne' hδ.ne', hDeltaDef, Real.log_inv, Real.log_pow]; push_cast; ring
    rw [this]
    have hs : Real.log σ ≤ 2 * Θ := by
      rw [hSigmaDef, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      push_cast; nlinarith
    linarith only [hs, hLogTLeTheta]
  have hLogSigmaDivDeltaNonneg : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hA : 20 * σ * (1 + Real.log (σ / δ)) ≤ 520 * Θ ^ 3 := by
    have : 1 + Real.log (σ / δ) ≤ 13 * Θ := by linarith
    calc 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (13 * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
      _ = 520 * Θ ^ 3 := by rw [hSigmaDef]; ring
  have hSigmaLogTermNonneg : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := mul_nonneg (by linarith) (by linarith)
  have hThetaPowLeRDivVarpi : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    linarith
  have hScaledThetaFourthLeEighth : 4160 * Θ ^ 4 ≤ Θ ^ 8 := by
    have h4 : (4160 : ℝ) ≤ Θ ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 4]
    have : Θ ^ 8 = Θ ^ 4 * Θ ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have hDeltaNonneg : 0 ≤ δ := hδ.le
  have hEvalAux : ∀ v : IntegralProjectivePoint, TransferCertificate.HasUniformBoundedApproximation (StructuralData.smul (nodeWeight v) (filterFamily (w := w) m v (gridLiftInt 𝓔 N)))
      (2080 * Θ ^ 4) (4 * Θ * δ) := by
    intro v
    have h := ZetaTheory.ImportedBelow.approx_bounded_of_encoding_bound (w := w) hinj hOneLeR hAbsBound8 v (nodeWeight v) hσ hKappaLogLeSq hδ hδ₁
    have hFactorLeFour : ((nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [nodeWeight]
    have hFactorNonneg : (0 : ℝ) ≤ ((nodeWeight v : ℝ≥0) : ℝ) := (nodeWeight v).2
    refine filteredShifted_mono_radius h ?_ ?_
    · have k2 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (520 * Θ ^ 3) :=
        mul_le_mul hmLeTheta hA hSigmaLogTermNonneg hThetaPos.le
      have hLower8 : ((nodeWeight v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (520 * Θ ^ 3)) :=
        mul_le_mul hFactorLeFour k2 (by positivity) (by norm_num)
      nlinarith
    · have k1_2 : (m : ℝ) * δ ≤ Θ * δ := mul_le_mul_of_nonneg_right hmLeTheta hDeltaNonneg
      have : ((nodeWeight v : ℝ≥0) : ℝ) * (m * δ) ≤ 4 * (Θ * δ) := mul_le_mul hFactorLeFour k1_2 (by positivity) (by norm_num)
      linarith
  have hShiftedFamily : TransferCertificate.HasUniformBoundedApproximation (StructuralData.scaledPartitionFamily (w := w) (Γ := weightedSimplex 𝓔 N) 1) (520 * Θ ^ 3) δ :=
    filteredShifted_mono_radius (transfer_cert_of_bounded_inj (w := w) hinj hOneLeR hAbsBound8 hσ hKappaLogLeSq hδ hδ₁) hA le_rfl
  have hDeltaLe5 : δ ≤ 8 * Θ * δ := by nlinarith
  rw [← hDeltaDef]
  have hThetaFourthPos : 0 < Θ ^ 4 := pow_pos hThetaPos 4
  refine ⟨fun v => filteredShifted_mono_radius (hEvalAux v) (by linarith) (by nlinarith), fun v ρ' hRhoBound => ?_,
    filteredShifted_mono_radius hShiftedFamily (by nlinarith [pow_pos hThetaPos 3]) hDeltaLe5⟩
  have h := transfer_cert_combine (ρ' : ℝ≥0) (hEvalAux v) hShiftedFamily
  have hRhoNonneg : (0 : ℝ) ≤ ρ' := by positivity
  refine filteredShifted_mono_radius h ?_ ?_
  · have : ((ρ' : ℝ≥0) : ℝ) * (520 * Θ ^ 3) ≤ 4 * Θ * (520 * Θ ^ 3) := by
      push_cast; exact mul_le_mul_of_nonneg_right hRhoBound (by positivity)
    nlinarith
  · have : ((ρ' : ℝ≥0) : ℝ) * δ ≤ 4 * Θ * δ := by
      push_cast; exact mul_le_mul_of_nonneg_right hRhoBound hDeltaNonneg
    linarith

end ZetaTheory.TransferCertBounds
