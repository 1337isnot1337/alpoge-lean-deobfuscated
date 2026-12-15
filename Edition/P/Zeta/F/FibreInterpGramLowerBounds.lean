/- Reading edition
Defines pair block Gram sums, window moment differences, and scaled fiber perturbations,
then proves lower bounds on Gram pairings of fibre interpolations via finite-degree
filtrations and three-branch level assignments.
-/

module
public import P.ZeroEstimates.I.InvariantFiltrationApproximation
public import P.ZeroEstimates.U.UniformProfileInterpolationTransfer
public import P.ZeroEstimates.P.ProjectiveProfileGramEstimates
public import P.ZeroEstimates.N.NondegeneratePairCutOutAction
public import P.ZeroEstimates.P.ProjectiveAveragesWithPartitionTerms
public import P.Zeta.T.ThreeBranchProfileIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.IsAdmissibleZeta.SinglePairFibreGramBounds
open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

theorem gram_fibreInterp_bound_of_filtration (N : Finset (OnePoint (ZMod p))) (z ℓ : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, FixedByFiniteCoordStabilizer e ∧ z v = ℓ v ⊞₂ e) (η : FrobeniusProjectiveFiltration p W.M) (hfin : η.HasFiniteDegree2)
    (hAdapted5 : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η) (s : OnePoint (ZMod p)) (x : W.M.F) {d : ℝ}
    (hd : dist (η.eval2 (embed2 (K := PrimeFieldClosure p) p s)) x ≤ d) :
    ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => ℓ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) η -
        norm2 (fibreInterp p N z s) * d ≤ pairing2 (fibreInterp p N z s) x := by
  have h1 : ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => ℓ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) η ≤
      ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) η := by
    unfold ProjectiveFiltration.filtrationScore
    rw [Finset.sum_map, Finset.sum_map]
    simp only [ImportedGap.invFun_projective_embedding]
    refine sub_le_sub_right (Finset.sum_le_sum fun v hWitness => ?_) _
    obtain ⟨e, he, hEq⟩ := hz v hWitness
    rw [hEq]
    have hb := ProjectiveFiltration.local_pairing_add_limit_le η (embed2 (K := PrimeFieldClosure p) p v) (ℓ v) e
    linarith [hAdapted5 e he]
  have h2 := (projective_filtration_supporting N z).le η hfin
  have h3 := ProjectiveFiltration.gram_le_gram_genericFiber η (hEval6 N z) (embed2 (K := PrimeFieldClosure p) p s)
  rw [filtration_generic_fiber_eq] at h3
  have h4 := (le_abs_self _).trans (AuxiliaryTheory.MetricCone.abs_inner_sub_le_norm_mul_dist (fibreInterp p N z s) (η.eval2 (embed2 (K := PrimeFieldClosure p) p s)) x)
  have h5 := mul_le_mul_of_nonneg_left hd (normOf_nonneg (fibreInterp p N z s))
  have h6 := inner_comm (η.eval2 (embed2 (K := PrimeFieldClosure p) p s)) (fibreInterp p N z s)
  linarith

open ZetaTheory.IsAdmissibleZeta.ThreeBranchProfileIdentities

variable {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

theorem le_gram_fibreInterp_of_branchLevels (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hOneLeA3 : ∀ m μ, a m μ ≤ 1)
    {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : Uniform2 (pair2 E₁ E₂)) (hn : 0 < n)
    (N : Finset (OnePoint (ZMod p))) (indexMap9 : OnePoint (ZMod p) → Fin 3)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, FixedByFiniteCoordStabilizer e ∧
      z v = pairedCone S n (branchUpperProfile n σ lo hi a (indexMap9 v)) (branchLowerProfile σ c (indexMap9 v)) E₁ E₂ v ⊞₂ e)
    (s : OnePoint (ZMod p)) (hNormSmall2 : 8 * √(n : ℝ) * norm2 (fibreInterp p N z s) ≤ p) :
    ∑ v ∈ N, branchTargetValue p n σ lo hi a c (indexMap9 v) -
        ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p - 2 ≤
      pairing2 (fibreInterp p N z s) (pairedCone S n a c E₁ E₂ s) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hOneLeHi : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans hlh
  have hNCardNonneg : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hP : 16 * ((N.card : ℝ) + 1) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * ((N.card : ℝ) + 1) ≤ 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * hi := by nlinarith
      nlinarith
    linarith
  set N' : Finset (OnePoint (ZMod p)) :=
    (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))) \ N with hN'
  have hPSubNCardLeNPrimeCard : (p : ℝ) - N.card ≤ N'.card := by
    have h1 : (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))).card = p := by
      rw [Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_univ, ZMod.card]
    have h2 := Finset.le_card_sdiff N (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p)))
    rw [h1] at h2
    have h3 : (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := by
      rcases le_total N.card p with hkp | hkp
      · rw [Nat.cast_sub hkp]
      · have : (p : ℝ) ≤ N.card := by exact_mod_cast hkp
        linarith [Nat.cast_nonneg (α := ℝ) (p - N.card)]
    calc (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := h3
      _ ≤ N'.card := by exact_mod_cast h2
  have hNPrimeCardPos : (0 : ℝ) < N'.card := by linarith
  have hThreeLeNPrimeCard : 3 ≤ N'.card := by
    have : (3 : ℝ) ≤ N'.card := by linarith
    exact_mod_cast this
  set δ : ℝ := 1 / (4 * ((N.card : ℝ) + 1) * (norm2 (fibreInterp p N z s) + 1)) with hDeltaEq8
  have hFibreInterpSpec := normOf_nonneg (fibreInterp p N z s)
  have hδ : 0 < δ := by positivity
  have hZeroAdmissible : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have haJ : ∀ j, IsDecreasingProfile n (branchUpperProfile n σ lo hi a j) := by
    intro j
    fin_cases j
    · exact ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 σ ha
    · exact ProjectiveApproximation.ConstantCone.constant_layers_decreasing n lo
    · exact ProjectiveApproximation.ConstantCone.constant_layers_decreasing n hi
  have hEachJSpec : ∀ j, IsDecreasingProfile n (branchLowerProfile σ c j) := by
    intro j
    fin_cases j
    · exact ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 σ hc
    · exact hZeroAdmissible
    · exact hZeroAdmissible
  have hρ : ∀ j m, Measurable (branchGapProfile σ lo hi a c j m) ∧
      ∀ μ ∈ admissibleWindow p, (branchGapProfile σ lo hi a c j m μ : ℝ) ≤ μ := by
    intro j m
    refine ⟨measurable_branchGapProfile ha hc j m, fun μ hμ => ?_⟩
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
      have h := hμ
      unfold admissibleWindow at h
      exact h
    have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
    fin_cases j
    · show ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ μ
      by_cases h0 : a m μ = 0
      · rw [h0, zero_tsub, mul_zero, NNReal.coe_zero]
        exact hμ0
      · have h1 := (hsupp m μ h0).1
        have h2 : σ * (a m μ - c m μ) ≤ lo :=
          (mul_le_of_le_one_right zero_le (tsub_le_self.trans (hOneLeA3 m μ))).trans hσ
        have h3 : ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ lo := by exact_mod_cast h2
        linarith
    · show ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
    · show ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
  have hWindowStrictStep : ∀ j m, ∀ μ ∈ admissibleWindow p, c m μ < a m μ →
      branchLowerProfile σ c j m μ + branchGapProfile σ lo hi a c j m μ ≤ branchUpperProfile n σ lo hi a j m μ := by
    intro j m μ _ hlt
    have hmn : m < n := by
      by_contra hmn
      have h0 : a m μ = 0 := by rw [ha.2.2.2 m (not_lt.1 hmn)]; rfl
      rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    fin_cases j
    · show σ * c m μ + σ * (a m μ - c m μ) ≤ σ * a m μ
      rw [← mul_add, add_tsub_cancel_of_le hlt.le]
    · show (0 : ℝ≥0) + min lo μ.toNNReal ≤ prefixProfile n (fun _ => lo) m μ
      simp [prefixProfile, hmn]
    · show (0 : ℝ≥0) + min hi μ.toNNReal ≤ prefixProfile n (fun _ => hi) m μ
      simp [prefixProfile, hmn]
  have hWindowBoundExists : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ admissibleWindow p, branchGapProfile σ lo hi a c j m μ ≤ t ∧
      t ≤ branchUpperProfile n σ lo hi a j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ admissibleWindow p, branchLowerProfile σ c j m μ ≤ branchUpperProfile n σ lo hi a j m μ ∧
        branchUpperProfile n σ lo hi a j (m + 1) μ ≤ branchLowerProfile σ c j m μ := by
    intro j
    fin_cases j
    · right
      intro m μ hμ
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 zero_le, mul_le_mul_of_nonneg_left (hac m μ hμ).2 zero_le⟩
    · left
      refine ⟨lo, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show lo ≤ prefixProfile n (fun _ => lo) (n - 1) μ
      simp [prefixProfile, show n - 1 < n by omega]
    · left
      refine ⟨hi, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show hi ≤ prefixProfile n (fun _ => hi) (n - 1) μ
      simp [prefixProfile, show n - 1 < n by omega]
  obtain ⟨η, hfin, -, hEtaSpec, -, hAdapted5, -, -, hEtaEstimate⟩ := exists_cone_section S hW hThreeLeNPrimeCard ha hc hac hE hδ
    (branchUpperProfile n σ lo hi a) (branchLowerProfile σ c) (branchGapProfile σ lo hi a c) haJ hEachJSpec hρ hWindowStrictStep hWindowBoundExists
  have hD := hEtaEstimate N Finset.disjoint_sdiff indexMap9 (fun v => projectiveForm E₁ E₂ v) (fun v => projectiveCompanion E₁ E₂ v)
    (fun v _ => ZeroEstimates.canonical_pair_satisfies_relation E₁ E₂ v)
  have hC := gram_fibreInterp_bound_of_filtration N z (fun v => pairedCone S n (branchUpperProfile n σ lo hi a (indexMap9 v)) (branchLowerProfile σ c (indexMap9 v)) E₁ E₂ v) hz
    η hfin hAdapted5 s (pairedCone S n a c E₁ E₂ s) (hEtaSpec s)
  have hC' : ProjectiveFiltration.filtrationScore (N.map (embed2 (K := PrimeFieldClosure p) p)) (fun v => layeredDigitSum S n (branchUpperProfile n σ lo hi a
        (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) (projectiveForm E₁ E₂ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)) ⊞₂
      layeredDigitSum S n (branchLowerProfile σ c (indexMap9 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v)))
        (projectiveCompanion E₁ E₂ (Function.invFun (embed2 (K := PrimeFieldClosure p) p) v))) η -
      norm2 (fibreInterp p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * blockMinGram p n (a - c) (a - c)) + δ) ≤
      pairing2 (fibreInterp p N z s) (pairedCone S n a c E₁ E₂ s) := hC
  have hAdjustedSumUpper : ∑ v ∈ N, (branchTargetValue p n σ lo hi a c (indexMap9 v) - 4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤
      ∑ v ∈ N, (blockMinGram p n (branchUpperProfile n σ lo hi a (indexMap9 v) + branchLowerProfile σ c (indexMap9 v)) c +
        ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (branchLowerProfile σ c (indexMap9 v) m + branchGapProfile σ lo hi a c (indexMap9 v) m))
          (ZeroEstimates.cut2 p (a m - c m)) -
        4 * n * (N'.card : ℝ)⁻¹ *
          ∑ m ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (branchGapProfile σ lo hi a c (indexMap9 v) m)) (ZeroEstimates.cut2 p (a m - c m))) :=
    Finset.sum_le_sum fun v _ => branchTarget_sub_error_le ha hc hac hOneLeA3 hσ hlo hlh hhi hsupp (indexMap9 v) (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hAdjustedSumUpper
  have hG := blockMinGram_sub_self_le (p := p) ha hc hOneLeA3 hlo hlh hhi hsupp
  have e1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤ 1 / 2 := by
    have h1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) = 4 * ((n : ℝ) ^ 2 * hi * N.card) / N'.card := by
      field_simp
    rw [h1, div_le_iff₀ hNPrimeCardPos]
    have h2 : 0 ≤ (n : ℝ) ^ 2 * hi := by positivity
    linarith
  have e2 : (N.card : ℝ) * δ ≤ 1 / 4 := by
    rw [hDeltaEq8, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ norm2 (fibreInterp p N z s) + 1 by linarith)
      (show (0 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)]
  have hNormErrorLeFiveEighths : norm2 (fibreInterp p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * blockMinGram p n (a - c) (a - c)) + δ) ≤ 5 / 8 := by
    have hs1 : √(2 * blockMinGram p n (a - c) (a - c)) ≤ √2 * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hSqrtTwoLeThreeHalves : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have hSqrtGramLeScaledSqrtN : √(2 * blockMinGram p n (a - c) (a - c)) ≤ 3 / 2 * √(n : ℝ) :=
      hs1.trans (mul_le_mul_of_nonneg_right hSqrtTwoLeThreeHalves hsn)
    have h4 : norm2 (fibreInterp p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * blockMinGram p n (a - c) (a - c))) ≤
        3 / 2 * (norm2 (fibreInterp p N z s) * √(n : ℝ)) / N'.card := by
      rw [le_div_iff₀ hNPrimeCardPos]
      have h5 := mul_le_mul_of_nonneg_left hSqrtGramLeScaledSqrtN hFibreInterpSpec
      have h6 : norm2 (fibreInterp p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * blockMinGram p n (a - c) (a - c))) * N'.card =
          norm2 (fibreInterp p N z s) * √(2 * blockMinGram p n (a - c) (a - c)) := by
        field_simp
      rw [h6]
      linarith
    have h7 : 3 / 2 * (norm2 (fibreInterp p N z s) * √(n : ℝ)) / N'.card ≤ 3 / 8 := by
      rw [div_le_iff₀ hNPrimeCardPos]
      linarith
    have hNormDeltaLeQuarter : norm2 (fibreInterp p N z s) * δ ≤ 1 / 4 := by
      rw [hDeltaEq8, mul_one_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)
        (show (0 : ℝ) ≤ norm2 (fibreInterp p N z s) + 1 by linarith)]
    rw [mul_add]
    linarith
  linarith

end ZetaTheory.IsAdmissibleZeta.SinglePairFibreGramBounds

namespace ZetaTheory.IsAdmissibleZeta
open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}
  {E₁ E₂ : SampleDomain → ZMod (p ^ n)}

def pairBlockMinGram (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ := blockMinGram p n a a + blockMinGram p n c c

def windowMomentDiff (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p

def IsScaledFiberPerturbation (a c : ℕ → ℝ → ℝ≥0) (σ : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) : Prop :=
  ∀ v ∈ N, ∃ e : W.M.F, FixedByFiniteCoordStabilizer e ∧ z v = pairedCone S n (σ • a) (σ • c) E₁ E₂ v ⊞₂ e

theorem fibreInterp_gram_lower_of_scaled (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hOneLeA3 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : Uniform2 (pair2 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hNotInfty : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : IsScaledFiberPerturbation S (E₁ := E₁) (E₂ := E₂) a c σ N z) (s : OnePoint (ZMod p)) (hs : s ∉ N)
    (hNormSmall2 : 8 * √(n : ℝ) * norm2 (fibreInterp p N z s) ≤ p) :
    N.card * σ * pairBlockMinGram p n a c - windowMomentDiff p n a c - 2 ≤ pairing2 (fibreInterp p N z s) (pairedCone S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : pairedCone S 0 a c E₁ E₂ s = 0 := by
      unfold pairedCone component2
      rw [ZeroEstimates.Cone.ConeBounds3.weighted_sum_depth_zero, ZeroEstimates.Cone.ConeBounds3.weighted_sum_depth_zero, box_zero]
    rw [hl]
    simp [pairBlockMinGram, windowMomentDiff, blockMinGram]
  · have hp' : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p := by
      have : 0 ≤ 16 * (n : ℝ) ^ 2 * hi := by positivity
      nlinarith
    have h := SinglePairFibreGramBounds.le_gram_fibreInterp_of_branchLevels S hW ha hc hac hOneLeA3 hσ hlo hlh hhi hsupp hE hn N (fun _ => 0) hp' z
      (fun v hWitness => hz v hWitness) s hNormSmall2
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hg : ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c 0 = σ * pairBlockMinGram p n a c := rfl
    rw [hg] at h
    unfold windowMomentDiff
    linarith

open Classical in
theorem fibreInterp_insert_gram_lower (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hOneLeA3 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : Uniform2 (pair2 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hNotInfty : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : IsScaledFiberPerturbation S (E₁ := E₁) (E₂ := E₂) a c σ N z) (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, FixedByFiniteCoordStabilizer e ∧
      z v₀ = pairedCone S n (prefixProfile n fun _ => lo) 0 E₁ E₂ v₀ ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (hNormSmall2 : 8 * √(n : ℝ) * norm2 (fibreInterp p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * pairBlockMinGram p n a c - windowMomentDiff p n a c + lo * mass2 p n a - 2 ≤
      pairing2 (fibreInterp p (insert (v₀ : OnePoint (ZMod p)) N) z s) (pairedCone S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : pairedCone S 0 a c E₁ E₂ s = 0 := by
      unfold pairedCone component2
      rw [ZeroEstimates.Cone.ConeBounds3.weighted_sum_depth_zero, ZeroEstimates.Cone.ConeBounds3.weighted_sum_depth_zero, box_zero]
    rw [hl]
    simp [pairBlockMinGram, windowMomentDiff, blockMinGram, ZeroEstimates.Cone.mass2]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨indexMap9, hFunDef⟩ : ∃ indexMap9 : OnePoint (ZMod p) → Fin 3, ∀ v, indexMap9 v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∃ e : W.M.F, FixedByFiniteCoordStabilizer e ∧
        z v = pairedCone S n (ThreeBranchProfileIdentities.branchUpperProfile n σ lo hi a (indexMap9 v)) (ThreeBranchProfileIdentities.branchLowerProfile σ c (indexMap9 v)) E₁ E₂ v ⊞₂ e := by
      intro v hWitness
      rcases Finset.mem_insert.1 hWitness with rfl | hVVanish
      · rw [hFunDef, if_pos rfl]
        exact hz₀
      · have hNonzero : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ hVVanish)
        rw [hFunDef, if_neg hNonzero]
        exact hz v hVVanish
    have h := SinglePairFibreGramBounds.le_gram_fibreInterp_of_branchLevels S hW ha hc hac hOneLeA3 hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) indexMap9 hp' z hz' s hNormSmall2
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c (indexMap9 v) = ∑ _v ∈ N, ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v hVVanish => by rw [hFunDef, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ hVVanish))]
    have h0 : ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c 0 = σ * pairBlockMinGram p n a c := rfl
    have h1 : ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c (indexMap9 (v₀ : OnePoint (ZMod p))) = lo * ZeroEstimates.Cone.mass2 p n a := by
      rw [hFunDef, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    unfold windowMomentDiff
    linarith

open Classical in
theorem fibreInterp_full_gram_lower (hW : StandardWindowConventions) {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hac : ∀ m, ∀ μ ∈ admissibleWindow p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (hOneLeA3 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : Uniform2 (pair2 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hNotInfty : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : IsScaledFiberPerturbation S (E₁ := E₁) (E₂ := E₂) a c σ N z)
    (hzi : ∃ e : W.M.F, FixedByFiniteCoordStabilizer e ∧
      z OnePoint.infty = pairedCone S n (prefixProfile n fun _ => hi) 0 E₁ E₂ OnePoint.infty ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (hNormSmall2 : 8 * √(n : ℝ) * norm2 (fibreInterp p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * pairBlockMinGram p n a c + hi * mass2 p n c - 2 ≤
      pairing2 (fibreInterp p (insert OnePoint.infty N) z s) (pairedCone S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : pairedCone S 0 a c E₁ E₂ s = 0 := by
      unfold pairedCone component2
      rw [ZeroEstimates.Cone.ConeBounds3.weighted_sum_depth_zero, ZeroEstimates.Cone.ConeBounds3.weighted_sum_depth_zero, box_zero]
    rw [hl]
    simp [pairBlockMinGram, windowMomentDiff, blockMinGram, ZeroEstimates.Cone.mass2]
  · have hcard : (insert OnePoint.infty N).card = N.card + 1 := Finset.card_insert_of_notMem hNotInfty
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert OnePoint.infty N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨indexMap9, hFunDef⟩ : ∃ indexMap9 : OnePoint (ZMod p) → Fin 3, ∀ v, indexMap9 v = if v = OnePoint.infty then 2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert OnePoint.infty N, ∃ e : W.M.F, FixedByFiniteCoordStabilizer e ∧
        z v = pairedCone S n (ThreeBranchProfileIdentities.branchUpperProfile n σ lo hi a (indexMap9 v)) (ThreeBranchProfileIdentities.branchLowerProfile σ c (indexMap9 v)) E₁ E₂ v ⊞₂ e := by
      intro v hWitness
      rcases Finset.mem_insert.1 hWitness with rfl | hVVanish
      · rw [hFunDef, if_pos rfl]
        exact hzi
      · have hNonzero : v ≠ OnePoint.infty := fun h => hNotInfty (h ▸ hVVanish)
        rw [hFunDef, if_neg hNonzero]
        exact hz v hVVanish
    have h := SinglePairFibreGramBounds.le_gram_fibreInterp_of_branchLevels S hW ha hc hac hOneLeA3 hσ hlo hlh hhi hsupp hE hn
      (insert OnePoint.infty N) indexMap9 hp' z hz' s hNormSmall2
    rw [Finset.sum_insert hNotInfty] at h
    have hs : ∑ v ∈ N, ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c (indexMap9 v) = ∑ _v ∈ N, ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v hVVanish => by rw [hFunDef, if_neg (fun h : v = OnePoint.infty => hNotInfty (h ▸ hVVanish))]
    have h0 : ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c 0 = σ * pairBlockMinGram p n a c := rfl
    have h1 : ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi a c (indexMap9 OnePoint.infty) =
        hi * ZeroEstimates.Cone.mass2 p n c + ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((a m μ : ℝ) - c m μ) * μ ∂logMeasure p := by
      rw [hFunDef, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    linarith

end ZetaTheory.IsAdmissibleZeta
