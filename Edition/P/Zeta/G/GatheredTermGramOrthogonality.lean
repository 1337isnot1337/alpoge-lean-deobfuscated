/- Reading edition
Establishes pair-set membership and renaming invariance for gathered terms and proves
approximate Gram orthogonality when adding an independent gathered term to a
stabilizer-fixed bounded-strip element.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure
public import P.Zeta.N.NormBoundsForGatheredProfiles
public import P.Zeta.S.SingleGatheredTermStripBound
public import P.Zeta.G.GramPerturbationBoundFromIndep
public import P.Zeta.S.StabilizerFixedSetPairRelation
public import P.Zeta.H.HeightTransferSiteEquivariance
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GatheredSumEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.ZeroDensityData2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem shift_chain_of_integer_lifts (E : ZeroDensityData2 L) {m q : ℕ} {a : GaloisWeightFamily L} (h : E.SizeParams m a q) :
    ShiftChainCondition E.w E.sc E.depth6 E.B m a :=
  ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩

theorem gatherAt_diag_mem_pairs (E : ZeroDensityData2 L) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {X : SampleDomain → ResidueVector E.w.D q}
    (h : E.SizeParams m a q) (hX : Uniform2 X) : (E.ℛ.evalOrZero a q X, E.ℛ.evalOrZero a q X) ∈ gatheredPairSet E.ℛ E.g :=
  ⟨m, q, inferInstance, a, a, X, h.1, h.2.1, h.2.2.2.1, h.2.2.2.1, h.2.2.2.2, hX, rfl⟩

theorem smul_mem_gather_pairs (E : ZeroDensityData2 L) (g : finiteRenamingGroup CoordSlot) (y u : E.w.W.M.F) (h : (y, u) ∈ gatheredPairSet E.ℛ E.g) :
    (g • y, g • u) ∈ gatheredPairSet E.ℛ E.g := by
  obtain ⟨m, q, hq, a, a', X, h1, h2, ha, ha', hadm, hX, he⟩ := h
  have hy : y = E.ℛ.evalOrZero a q X := congrArg Prod.fst he
  have hu : u = E.ℛ.evalOrZero a' q X := congrArg Prod.snd he
  refine ⟨m, q, hq, a, a', rename2 g X, h1, h2, ha, ha', hadm, hX.rename2 g, ?_⟩
  rw [hy, hu, E.ℛ.eqv ⟨h1, h2, E.g, E.width_params_exist, E.hAdmit, ha⟩ hadm g X hX,
    E.ℛ.eqv ⟨h1, h2, E.g, E.width_params_exist, E.hAdmit, ha'⟩ hadm g X hX]

theorem gram_box_gather_le_gram_add_inv_pow : ∀ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q) {Γ : Type} [Fintype Γ] (T' : SampleDomain → Γ)
      (z v : E.w.W.M.F), E.SizeParams m a q → Uniform2 (fun ω => (X ω, T' ω)) → Invariant2 T' z → Invariant2 T' v → E.IsFlatAt z →
      E.IsFlatAt v → pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a q X ⊞₂ z)) (E.S.reduce2 v) ≤ pairing2 (E.S.reduce2 z) (E.S.reduce2 v) + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 1, fun E hE m q _ a X Γ _ T' z v hConstantCase2 hU hz hWitness hzt hvt => ?_⟩
  obtain ⟨-, hPowLeExp, hLeInvPow⟩ := hE
  have hX : Uniform2 X := (show Uniform2 (pair2 X T') from hU).toPaired
  have hfix : Invariant2 X (E.ℛ.evalOrZero a q X) := E.ℛ.fix X (shift_chain_of_integer_lifts E hConstantCase2) hConstantCase2.2.2.2.2 hX
  have hap : IsSeparatedSupport E.w.toExt {E.ℛ.evalOrZero a q X} {z, v} := by
    refine ZetaTheory.ImportedHeightTransferSite.fixedByStabilizer_pair_relation (T := X) (T' := T') hU ?_ ?_
    · intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact hfix
    · intro y hy
      rcases hy with hy | hy
      · rw [hy]; exact hz
      · rw [Set.mem_singleton_iff] at hy
        rw [hy]; exact hWitness
  have hStrip3 := E.indep.strip _ _ (gatherAt_diag_mem_pairs E hConstantCase2 hX) z v hzt.1 hvt.1 hap _
    (inv_nonneg.2 (sq_nonneg _)) hvt.2
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPowPos : 0 < E.Z ^ k := pow_pos (by linarith) k
  have hOneLeZPow : (1 : ℝ) ≤ E.Z ^ k := one_le_pow₀ (by linarith)
  have hOneLeT5 : E.Z * E.Z ^ k ≤ E.sc.T := by rw [← pow_succ']; exact hPowLeExp
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by nlinarith
  have hTPos : 0 < E.sc.T := by linarith
  have hγ : E.γ ≤ E.sc.T⁻¹ :=
    hLeInvPow.trans (inv_anti₀ hTPos (le_self_pow₀ hOneLeT (by omega)))
  have hTNeZero : E.sc.T ≠ 0 := hTPos.ne'
  have h3 : 3 * E.sc.T * (E.sc.T ^ 2)⁻¹ = 3 * E.sc.T⁻¹ := by
    field_simp
  have h4 : 4 * E.sc.T⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZPowLeQuarterT : E.Z ^ k ≤ E.sc.T / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ E.Z by linarith) hZPowPos.le]
    calc 4 * E.sc.T⁻¹ = (E.sc.T / 4)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ hZPowPos hZPowLeQuarterT
  linarith

theorem exists_disjoint_support_swaps (k κ : ℕ) {Z s γ : ℝ} (hDataZ : 100 ≤ Z) (hs : Z ^ (5 * k + κ + 10) ≤ s) (hGammaNonneg14 : 0 ≤ γ)
    (hγ : γ ≤ (s ^ 2)⁻¹) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * N * (Z + Z ^ κ) ≤ s ^ 2 ∧ 2 * (N : ℝ) ≤ s ∧ 2 * N * Z ^ κ ≤ s ∧
      Z / Real.sqrt N + 4 * N * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (Z ^ k)⁻¹ := by
  have hOneLeZ : (1 : ℝ) ≤ Z := by linarith
  have hZPos : (0 : ℝ) < Z := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Z ^ k := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Z ^ κ := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = A ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hA, ← hB]
  have hA1 : 1 ≤ A := by rw [hA]; exact one_le_pow₀ hOneLeZ
  have hB1 : 1 ≤ B := by rw [hB]; exact one_le_pow₀ hOneLeZ
  have hAPos : 0 < A := by linarith
  have hM1 : 1 ≤ M := by rw [hM]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ hOneLeZ)
  have hAFifthMulBZPowLeS : A ^ 5 * B * Z ^ 10 ≤ s := by
    have e : Z ^ (5 * k + κ + 10) = A ^ 5 * B * Z ^ 10 := by rw [hA, hB]; ring
    rw [← e]; exact hs
  have hEightyLeBZSq : 80 ≤ B * Z ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right hB1 (sq_nonneg Z)]
  have hK1 : 80 * (A * M ^ 2) ≤ s :=
    calc 80 * (A * M ^ 2) = 80 * (A ^ 5 * Z ^ 8) := by rw [hM]; ring
      _ ≤ (B * Z ^ 2) * (A ^ 5 * Z ^ 8) := mul_le_mul_of_nonneg_right hEightyLeBZSq (by positivity)
      _ = A ^ 5 * B * Z ^ 10 := by ring
      _ ≤ s := hAFifthMulBZPowLeS
  have hEightLeACubeZPow : 8 ≤ A ^ 3 * Z ^ 5 := by
    have h1 : 1 ≤ A ^ 3 := one_le_pow₀ hA1
    have h2 : Z ≤ Z ^ 5 := le_self_pow₀ hOneLeZ (by norm_num)
    nlinarith
  have hMZBNonneg : 0 ≤ M * Z * B := mul_nonneg (mul_nonneg (by linarith) hZPos.le) (by linarith)
  have hK2 : 8 * (M * Z * B) ≤ s :=
    calc 8 * (M * Z * B) ≤ (A ^ 3 * Z ^ 5) * (M * Z * B) := mul_le_mul_of_nonneg_right hEightLeACubeZPow hMZBNonneg
      _ = A ^ 5 * B * Z ^ 10 := by rw [hM]; ring
      _ ≤ s := hAFifthMulBZPowLeS
  have hOneLeZB : 1 ≤ Z * B := one_le_mul_of_one_le_of_one_le hOneLeZ hB1
  have hMLeMZB : M ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left hOneLeZB (show 0 ≤ M by linarith)]
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  obtain ⟨N, hNEqCeilM⟩ : ∃ N : ℕ, N = ⌈M⌉₊ := ⟨_, rfl⟩
  have hMN : M ≤ N := by rw [hNEqCeilM]; exact Nat.le_ceil M
  have hNM : (N : ℝ) ≤ 2 * M := by
    have := Nat.ceil_lt_add_one (show 0 ≤ M by linarith)
    rw [← hNEqCeilM] at this
    linarith
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have hNPos7 : (0 : ℝ) < N := by linarith
  refine ⟨N, hN1, ?_, by linarith, ?_, ?_⟩
  · have hZAddBLeTwiceProd : Z + B ≤ 2 * (Z * B) := by nlinarith
    calc 2 * (N : ℝ) * (Z + B) ≤ 2 * (2 *     M) * (2 * (Z * B)) :=
          mul_le_mul (by linarith) hZAddBLeTwiceProd (by linarith) (by linarith)
      _ = 8 * (M * Z * B) := by ring
      _ ≤ s := hK2
      _ ≤ s ^ 2 := by nlinarith
  · have h1 : 2 * (N : ℝ) * B ≤ 2 * (2 * M) * B := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : M * B ≤ M * Z * B := by nlinarith [mul_le_mul_of_nonneg_left hOneLeZ (show 0 ≤ M * B by nlinarith)]
    linarith
  · have hAZSqLeSqrtN : A * Z ^ 2 ≤ Real.sqrt N := by
      have h : (A * Z ^ 2) ^ 2 ≤ (N : ℝ) := by
        rw [show (A * Z ^ 2) ^ 2 = M by rw [hM]; ring]; exact hMN
      calc A * Z ^ 2 = Real.sqrt ((A * Z ^ 2) ^ 2) := (Real.sqrt_sq (mul_nonneg hAPos.le (sq_nonneg Z))).symm
        _ ≤ Real.sqrt N := Real.sqrt_le_sqrt h
    have hr0 : 0 < Real.sqrt N := lt_of_lt_of_le (mul_pos hAPos (by positivity)) hAZSqLeSqrtN
    have hinv : 0 ≤ (2 * A)⁻¹ := inv_nonneg.2 (by linarith)
    have h4 : Z / Real.sqrt N ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hr0]
      calc Z ≤ (2 * A)⁻¹ * (A * Z ^ 2) := by
            rw [show (2 * A)⁻¹ * (A * Z ^ 2) = Z ^ 2 / 2 by field_simp]
            nlinarith
        _ ≤ (2 * A)⁻¹ * Real.sqrt N := mul_le_mul_of_nonneg_left hAZSqLeSqrtN hinv
    have hInvSSqPos : 0 < (s ^ 2)⁻¹ := by positivity
    have hg : γ + 4 * N * (s ^ 2)⁻¹ ≤ 9 * M * (s ^ 2)⁻¹ := by
      nlinarith [mul_le_mul_of_nonneg_right hNM hInvSSqPos.le, mul_le_mul_of_nonneg_right hM1 hInvSSqPos.le]
    have hg0 : 0 ≤ γ + 4 * N * (s ^ 2)⁻¹ := by positivity
    have hNMulGammaSumLeSq : (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (5 * M / s) ^ 2 :=
      calc (N : ℝ) * (γ + 4 * N * (s ^ 2)⁻¹) ≤ (2 * M) * (9 * M * (s ^ 2)⁻¹) :=
            mul_le_mul hNM hg hg0 (by linarith)
        _ = 18 * (M ^ 2 * (s ^ 2)⁻¹) := by ring
        _ ≤ 25 * (M ^ 2 * (s ^ 2)⁻¹) := by nlinarith [mul_nonneg (sq_nonneg M) hInvSSqPos.le]
        _ = (5 * M / s) ^ 2 := by field_simp; ring
    have hsq : Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 5 * M / s :=
      calc Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ Real.sqrt ((5 * M / s) ^ 2) := Real.sqrt_le_sqrt hNMulGammaSumLeSq
        _ = 5 * M / s := Real.sqrt_sq (div_nonneg (by linarith) hs0.le)
    have hFortyMSqDivSLeInv : 40 * M ^ 2 / s ≤ (2 * A)⁻¹ := by
      rw [div_le_iff₀ hs0]
      calc 40 * M ^ 2 = (2 * A)⁻¹ * (80 * (A * M ^ 2)) := by field_simp; ring
        _ ≤ (2 * A)⁻¹ * s := mul_le_mul_of_nonneg_left hK1 hinv
    have h5 : 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ (2 * A)⁻¹ :=
      calc 4 * (N : ℝ) * Real.sqrt (N * (γ + 4 * N * (s ^ 2)⁻¹)) ≤ 4 * (2 * M) * (5 * M / s) :=
            mul_le_mul (by linarith) hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 40 * M ^ 2 / s := by ring
        _ ≤ (2 * A)⁻¹ := hFortyMSqDivSLeInv
    have e : (2 * A)⁻¹ + (2 * A)⁻¹ = A⁻¹ := by field_simp; ring
    linarith

theorem gram_mapRefl_gatherAt_add_le : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m q : ℕ) [NeZero q] (a : GaloisWeightFamily L) (X : SampleDomain → ResidueVector E.w.D q) {Γ : Type} [Fintype Γ] (T' : SampleDomain → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.SizeParams m a q → Uniform2 (fun ω => (X ω, T' ω)) → Invariant2 T' z → Invariant2 T' v →
      z.mean2 = 0 → norm2 z ≤ E.Z ^ κ → NearBoundedPoint E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      pairing2 (E.S.reduce2 (E.ℛ.evalOrZero a q X ⊞₂ z)) v ≤ pairing2 (E.S.reduce2 z) v + norm2 v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := boundedStrip_gatherAt (L := L)
  obtain ⟨c₂, hc₂⟩ := ZetaTheory.ZeroDensityData2.norm_gather_sq_le (L := L)
  refine ⟨max (max c₁ c₂) (10 * k + 2 * κ + 20),
    fun E hE m q _ a X Γ _ T' z v hConstantCase2 hU hz hWitness hZAux hVAux hPairAux => ?_⟩
  have hEFirst : E.withinBounds c₁ := hE.mono (by omega)
  have hEAtCTwo : E.withinBounds c₂ := hE.mono (by omega)
  obtain ⟨-, hPowLeExp, hLeInvPow⟩ := hE
  have hX : Uniform2 X := (show Uniform2 (pair2 X T') from hU).toPaired
  have hGatherPrereq := shift_chain_of_integer_lifts E hConstantCase2
  have hfix : Invariant2 X (E.ℛ.evalOrZero a q X) := E.ℛ.fix X hGatherPrereq hConstantCase2.2.2.2.2 hX
  have hGatherProperty : InFixedPolar (E.ℛ.evalOrZero a q X) := E.ℛ.outputNode X hGatherPrereq hConstantCase2.2.2.2.2 hX
  have hFirstEstimate := hc₁ E hEFirst m q a X hConstantCase2 hX
  have hSecondEstimate := hc₂ E hEAtCTwo m q a X hConstantCase2 hX
  have hDataZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hGatherNormNonneg : 0 ≤ norm2 (E.ℛ.evalOrZero a q X) := dist_nonneg
  have hny : norm2 (E.ℛ.evalOrZero a q X) ≤ E.Z := by nlinarith
  have hT : E.Z ^ (10 * k + 2 * κ + 20) ≤ E.sc.T := (pow_le_pow_right₀ hOneLeZ (by omega)).trans hPowLeExp
  have hOneLeT5 : 1 ≤ E.sc.T := (one_le_pow₀ hOneLeZ).trans hT
  have hTPos : 0 < E.sc.T := by linarith
  have hTNeZero : E.sc.T ≠ 0 := hTPos.ne'
  have hss : Real.sqrt E.sc.T ^ 2 = E.sc.T := Real.sq_sqrt hTPos.le
  have hs : E.Z ^ (5 * k + κ + 10) ≤ Real.sqrt E.sc.T :=
    calc E.Z ^ (5 * k + κ + 10) = Real.sqrt ((E.Z ^ (5 * k + κ + 10)) ^ 2) :=
          (Real.sqrt_sq (pow_nonneg (by linarith) _)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt (by
          rw [← pow_mul, show (5 * k + κ + 10) * 2 = 10 * k + 2 * κ + 20 by ring]; exact hT)
  have hγ : E.γ ≤ (Real.sqrt E.sc.T ^ 2)⁻¹ := by
    rw [hss]
    exact hLeInvPow.trans (inv_anti₀ hTPos (le_self_pow₀ hOneLeT5 (by omega)))
  obtain ⟨N, hN1, hNScaleBound, hNSqrtBound, hNBound9, hNErrorBound⟩ := exists_disjoint_support_swaps k κ hDataZ hs E.hRadiusPos5.le hγ
  rw [hss] at hNScaleBound hNErrorBound
  have hNPos7 : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨γ', hγ'⟩ : ∃ g : ℝ, g = E.γ + 4 * N * E.sc.T⁻¹ := ⟨_, rfl⟩
  rw [← hγ'] at hNErrorBound
  have hFourNInvTNonneg : 0 ≤ 4 * (N : ℝ) * E.sc.T⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 hTPos.le)
  have hGammaPrimeNonneg : 0 ≤ γ' := by rw [hγ']; linarith [E.hRadiusPos5]
  have hS' : Indep E.S (gatheredPairSet E.ℛ E.g) (E.g.β * E.Z).toNNReal E.sc.T γ' :=
    ZetaTheory.Indep.mono E.S E.indep subset_rfl (by rw [hγ']; linarith)
  have ho : (E.sc.T ^ 2)⁻¹ ≤ γ' / (4 * N * E.sc.T) := by
    rw [le_div_iff₀ (mul_pos (mul_pos (by norm_num) hNPos7) hTPos)]
    have e : (E.sc.T ^ 2)⁻¹ * (4 * N * E.sc.T) = 4 * N * E.sc.T⁻¹ := by field_simp <;> ring
    rw [e, hγ']
    linarith [E.hRadiusPos5]
  have hInvTCubeLeInvTSq : (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT5 (by norm_num))
  have hr : ∀ r : ℝ, 0 ≤ r → 2 * N * r ≤ Real.sqrt E.sc.T →
      r * Real.sqrt E.sc.T ≤ E.sc.T / (2 * N) := by
    intro r hr0 h
    rw [le_div_iff₀ (mul_pos (by norm_num) hNPos7)]
    have hs0 : 0 ≤ Real.sqrt E.sc.T := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right h hs0]
  have hGatherEstimate : NearBoundedPoint E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) (E.ℛ.evalOrZero a q X) := by
    obtain ⟨y', h1, h2⟩ := hFirstEstimate
    refine ⟨y', h1.mono ?_, h2.trans (hInvTCubeLeInvTSq.trans ho)⟩
    have := hr 1 (by norm_num) (by linarith)
    simpa using this
  have hApproxZ2 : NearBoundedPoint E.w.toExt (E.sc.T / (2 * N)) (γ' / (4 * N * E.sc.T)) z := by
    obtain ⟨z', h1, h2⟩ := hPairAux
    exact ⟨z', h1.mono (hr _ (pow_nonneg (by linarith) _) hNBound9), h2.trans ho⟩
  have hTwoNMulNormSumLeT : 2 * (N : ℝ) * (norm2 (E.ℛ.evalOrZero a q X) + norm2 z) ≤ E.sc.T := by
    have : 2 * (N : ℝ) * (norm2 (E.ℛ.evalOrZero a q X) + norm2 z) ≤ 2 * N * (E.Z + E.Z ^ κ) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hStrip3 := ZetaTheory.ImportedHeightTransferSite.gram_reduce_boxAdd_le_of_indep E.S hS' (smul_mem_gather_pairs E) (gatherAt_diag_mem_pairs E hConstantCase2 hX) hGatherProperty
    (T := X) (T' := T') hU hfix hz hZAux v hWitness N hN1 hGammaPrimeNonneg hTwoNMulNormSumLeT hGatherEstimate hApproxZ2
  have hNormVNonneg : 0 ≤ norm2 v := dist_nonneg
  have hGatherDivSqrtNLe : norm2 (E.ℛ.evalOrZero a q X) / Real.sqrt N ≤ E.Z / Real.sqrt N :=
    div_le_div_of_nonneg_right hny (Real.sqrt_nonneg _)
  have hErrorLeInvZPow : norm2 (E.ℛ.evalOrZero a q X) / Real.sqrt N + 4 * N * Real.sqrt (N * γ') ≤ (E.Z ^ k)⁻¹ := by
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hErrorLeInvZPow hNormVNonneg]

end ZetaTheory.GatheredSumEstimates

end
