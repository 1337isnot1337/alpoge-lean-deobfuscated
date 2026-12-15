/- Reading edition
Bounds the height error of a homogeneous map and proves convergence, nonnegativity,
scaling, and representative independence of its canonical height in degree at least two.
-/

import P.AdditionalResults.A.AssemblyOfHomogeneousMapCertificates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace DynamicalHeightBounds
open TwoEmbeddingInterpolation TwoEmbeddingInterpolation.Resultant3 TwoEmbeddingInterpolation.M Polynomial NumberField Module Height Filter Topology
open scoped Classical

def transferCost (de : ℕ) : ℕ := (4 * de + 1) * (4 * de + 2)

theorem one_le_transferCost (de : ℕ) : (1 : ℝ) ≤ transferCost de := by
  exact_mod_cast Nat.mul_pos (by omega : 0 < 4 * de + 1) (by omega : 0 < 4 * de + 2)

theorem logHeight_map_sub_le {de : ℕ} (hde : 1 ≤ de) (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (v : Fin 2 → K)
    (hWitness : v ≠ 0) : |logHeight (f.act2 v) - de * logHeight v| ≤ transferCost de * budget f := by
  have h4 := C.siegel_small_kernel_vector
  have h0 := homogeneous_map_basic_facts
  obtain ⟨n, rfl⟩ : ∃ n, de = n + 1 := ⟨de - 1, by omega⟩
  rw [show (transferCost (n + 1) : ℝ) = (4 * (n : ℝ) + 5) ^ 2 + 4 * n + 5 by rw [transferCost]; push_cast; ring]
  have hL := degree_mul_log_height_le h4 h0 n f v hWitness
  have hU := log_height_image_le h0 n f v hWitness
  have hLogHeightNonneg : 0 ≤ coeffLogHeight (n + 1) ![f.F, f.G] := logHeight_nonneg _
  have hFinrankNonneg : (0 : ℝ) ≤ finrank ℚ K := by positivity
  have hBudget8 : Resultant3.budget f = finrank ℚ K + coeffLogHeight (n + 1) ![f.F, f.G] := rfl
  have hLogLe : Real.log (((n : ℝ) + 1) * 2) ≤ ((n : ℝ) + 1) * 2 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hLogLeSub : Real.log ((n : ℝ) + 2) ≤ (n : ℝ) + 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hNNonneg : (0 : ℝ) ≤ n := by positivity
  rw [hBudget8, abs_le]
  push_cast
  constructor
  · nlinarith [mul_nonneg hFinrankNonneg hNNonneg, mul_nonneg hLogHeightNonneg hNNonneg, mul_nonneg hFinrankNonneg (mul_nonneg hNNonneg hNNonneg),
      mul_nonneg hLogHeightNonneg (mul_nonneg hNNonneg hNNonneg), mul_le_mul_of_nonneg_left hLogLe hFinrankNonneg]
  · nlinarith [mul_nonneg hFinrankNonneg hNNonneg, mul_nonneg hLogHeightNonneg hNNonneg, mul_nonneg hFinrankNonneg (mul_nonneg hNNonneg hNNonneg),
      mul_nonneg hLogHeightNonneg (mul_nonneg hNNonneg hNNonneg), mul_le_mul_of_nonneg_left hLogLeSub hFinrankNonneg]

def CanonicalHeightProperties4 (de : ℕ) (C : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de)
  (v : Fin 2 → K), v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.act2^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (hWitness f v)) ∧
    0 ≤ hWitness f v ∧ |hWitness f v - logHeight v| ≤ C * budget f ∧ hWitness f (f.act2 v) = de * hWitness f v ∧
    (∀ c : K, c ≠ 0 → hWitness f (c • v) = hWitness f v) ∧ hWitness f (projCoords (projRatio v)) = hWitness f v

theorem canonicalHeight_props {de : ℕ} (hde : 2 ≤ de) : CanonicalHeightProperties4 de (transferCost de) := by
  have m0 := homogeneous_map_basic_facts
  have hStepBound27 := logHeight_map_sub_le (de := de) (by omega)
  rw [← max_eq_left (one_le_transferCost de)]
  generalize (transferCost de : ℝ) = C at hStepBound27
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have hDePos : (0 : ℝ) < de := by linarith
  intro K _ _ f
  obtain ⟨-, -, -, -, -, -, -, ne, hM0Spec⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.act2^[n] v ≠ 0 := fun v hWitness n => by
    induction n with
    | zero => exact hWitness
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ budget f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have hBudgetNonneg : 0 ≤ max C 1 * budget f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.act2^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.act2^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * budget f / 2 / 2 ^ n := fun v hWitness n => by
    have h := (hStepBound27 K f _ (it v hWitness n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.act2 (f.act2^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.act2^[n] v) / (de : ℝ) ^ n = (logHeight (f.act2 (f.act2^[n] v)) - de * logHeight (f.act2^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos hDePos _), div_div, ← pow_succ']
    exact div_le_div₀ hBudgetNonneg h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.act2^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (hWitness f v)) :=
    fun v hWitness => (cauchySeq_of_le_geometric_two (step v hWitness)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → hWitness f (c • v) = hWitness f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.act2^[n] (c • v) = c' • f.act2^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, hM0Spec]⟩
    unfold hWitness
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := CoordinateFamily.exists_smul_projective_rep h0
    rw [e, scale v c hc]

theorem heightProperty_four {de : ℕ} (hde : 2 ≤ de) : SmallHeightBasisAndInterpolation de (4 * transferCost de) := by
  have t := supporting_conditions_hold
  have m0 := t.m0
  have keyEst := t.keyEst
  have localBound7 := t.localBound7 m0
  have hExpansion13 := t.hExpansion13
  have hProductBound13 := t.hProductBound13 m0 t.m1 (t.hBound2_2 m0 (t.hStepBound27 proof_ingredients_hold.slotLabels m0))
  have h3 := canonicalHeight_props hde
  have hDeSpec := one_le_transferCost de
  generalize (transferCost de : ℝ) = curve_evaluation_finrank at h3 hDeSpec
  have fac : ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (v : Fin 2 → K), v ≠ 0 →
      0 ≤ Resultant3.hWitness f v ∧ |Resultant3.hWitness f v - logHeight v| ≤ curve_evaluation_finrank * Resultant3.budget f ∧ Resultant3.hWitness f (f.act2 v) = de * Resultant3.hWitness f v :=
    fun K _ _ f v hWitness => ⟨(h3 K f v hWitness).2.1, (h3 K f v hWitness).2.2.1, (h3 K f v hWitness).2.2.2.1⟩
  have hActionNeZero : ∀ (K : Type) [Field K] (f : HomogeneousMap2 K de) (v : Fin 2 → K), v ≠ 0 → f.act2 v ≠ 0 :=
    fun K _ f => (m0 K de f).2.2.2.2.2.2.2.1
  have hExpansionNonneg : ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de), 0 ≤ Resultant3.budget f := by
    intro K _ _ f
    unfold Resultant3.budget coeffLogHeight
    have := logHeight_nonneg (coefficientVector de ![f.F, f.G])
    positivity
  intro K _ _ f U hU
  have hFinrankPos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine ⟨fun i hi => iterate_low_height_set_bound keyEst localBound7 hde f curve_evaluation_finrank _ (hActionNeZero K f) (fac K f) (by linarith) i hi, ?_⟩
  intro P i₀ i₁ J X hs₀ hs₁ hE hX L _ _ s
  obtain ⟨g, hlift⟩ := hExpansion13 K L s de f
  obtain ⟨hBudget8, -, hvs⟩ := hProductBound13 de hde K L s f g hlift
  obtain ⟨g', hg'⟩ := keyEst L de J g
  obtain ⟨hFactorF, hFactorG, hcop, htop, -, -, hFactorSpec, -, -⟩ := m0 L (de ^ J) g'
  have hDegPos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hUg : 4 * curve_evaluation_finrank * Resultant3.budget g ≤ U * finrank ℚ L := by
    have h : (finrank ℚ K : ℝ) * (4 * curve_evaluation_finrank * Resultant3.budget g) ≤ finrank ℚ K * (U * finrank ℚ L) := by
      calc (finrank ℚ K : ℝ) * (4 * curve_evaluation_finrank * Resultant3.budget g) = 4 * curve_evaluation_finrank * (finrank ℚ K * Resultant3.budget g) := by ring
        _ = 4 * curve_evaluation_finrank * (finrank ℚ L * Resultant3.budget f) := by rw [hBudget8]
        _ = finrank ℚ L * (4 * curve_evaluation_finrank * Resultant3.budget f) := by ring
        _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hU hDegPos.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h hFinrankPos
  have hOneLePow : 1 ≤ de ^ J := Nat.one_le_pow _ _ (by omega)
  obtain ⟨hB₁, hB₀⟩ := coprime_sub_multiple_ne_zero (Resultant3.dehomogenize3 g'.F) (Resultant3.dehomogenize3 g'.G) (de ^ J) hOneLePow hcop htop
  have hFac := fac L g
  have hPairingSpec := iterate_canonical_height_scaling g (hActionNeZero L g) (fun v hWitness => (hFac v hWitness).2.2)
  have hi₀ : 1 ≤ i₀ := by
    rcases Nat.eq_zero_or_pos i₀ with h | h
    · exfalso
      have h1 := P.hm
      have h2 := P.m_ge_three
      rw [hs₀, h, pow_zero, one_pow] at h1
      omega
    · exact h
  have hi₁ : 1 ≤ i₁ := by
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · exfalso
      have h1 := P.hs₁
      have h2 := P.m_ge_three
      rw [hs₁, h, pow_zero] at h1
      omega
    · exact h
  have hGlobal := hExpansionNonneg L g
  refine ⟨⟨fun x => Resultant3.hWitness g ![x, 1], fun x => (hFac _ (projective_rep_ne_zero x)).1, fun x => ?_,
    Resultant3.dehomogenize3 g'.F, Resultant3.dehomogenize3 g'.G, by rw [hE]; exact hFactorF, by rw [hE]; exact hFactorG, hB₁, hB₀,
    fun x hx => ?_, ?_, ?_⟩, ?_⟩
  ·
    show |Resultant3.hWitness g ![x, 1] - logHeight₁ x| ≤ U * finrank ℚ L
    rw [logHeight₁_eq_logHeight]
    have h := (hFac _ (projective_rep_ne_zero x)).2.1
    nlinarith
  ·
    have hw : (![(Resultant3.dehomogenize3 g'.F).eval x, (Resultant3.dehomogenize3 g'.G).eval x] : Fin 2 → L) ≠ 0 := fun h =>
      hx (by simpa using congrFun h 1)
    have e1 : (![(Resultant3.dehomogenize3 g'.F).eval x / (Resultant3.dehomogenize3 g'.G).eval x, 1] : Fin 2 → L) =
        ((Resultant3.dehomogenize3 g'.G).eval x)⁻¹ • ![(Resultant3.dehomogenize3 g'.F).eval x, (Resultant3.dehomogenize3 g'.G).eval x] := by
      funext i
      fin_cases i
      · simp [div_eq_inv_mul]
      · simp [hx]
    show Resultant3.hWitness g ![(Resultant3.dehomogenize3 g'.F).eval x / (Resultant3.dehomogenize3 g'.G).eval x, 1] = (P.E : ℝ) * Resultant3.hWitness g ![x, 1]
    rw [e1, (h3 L g _ hw).2.2.2.2.1 _ (inv_ne_zero hx), ← hFactorSpec, hg', (hPairingSpec J _ (projective_rep_ne_zero x)).2, hE]
    push_cast
    ring
  ·
    show HasSmallEvaluationBasis (U * finrank ℚ L) P.s₀ {x | (P.s₀ : ℝ) * Resultant3.hWitness g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₀]
    exact iterate_low_height_set_bound keyEst localBound7 hde g curve_evaluation_finrank _ (hActionNeZero L g) hFac hUg i₀ hi₀
  ·
    show HasSmallEvaluationBasis (U * finrank ℚ L) P.s₁ {x | (P.s₁ : ℝ) * Resultant3.hWitness g ![x, 1] ≤ U * finrank ℚ L}
    rw [hs₁]
    exact iterate_low_height_set_bound keyEst localBound7 hde g curve_evaluation_finrank _ (hActionNeZero L g) hFac hUg i₁ hi₁
  ·
    intro x hx
    obtain ⟨hx1, hxh⟩ := hX x hx
    obtain ⟨hXLocal, hvsSpec⟩ := hvs ![x, 1] (projective_rep_ne_zero x)
    have hEvalVec : (fun i => s ((![x, 1] : Fin 2 → K) i)) = ![s x, 1] := by
      funext i
      fin_cases i <;> simp
    rw [hEvalVec] at hXLocal hvsSpec
    obtain ⟨c, hc, hBEq⟩ := hvsSpec J
    have hB : (![(Resultant3.dehomogenize3 g'.F).eval (s x), (Resultant3.dehomogenize3 g'.G).eval (s x)] : Fin 2 → L) =
        c • fun i => s (f.act2^[J] ![x, 1] i) := by
      rw [← hFactorSpec, hg', hBEq]
    have hb1 := congrFun hB 1
    have hB0 := congrFun hB 0
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at hB0 hb1
    refine ⟨?_, ?_, ?_⟩
    · show (Resultant3.dehomogenize3 g'.G).eval (s x) ≠ 0
      rw [hb1]
      exact mul_ne_zero hc ((_root_.map_ne_zero s).mpr hx1)
    · show s (f.act2^[J] ![x, 1] 0 / f.act2^[J] ![x, 1] 1) =
        (Resultant3.dehomogenize3 g'.F).eval (s x) / (Resultant3.dehomogenize3 g'.G).eval (s x)
      rw [hB0, hb1, map_div₀, mul_div_mul_left _ _ hc]
    · show (P.E : ℝ) * P.s₀ * Resultant3.hWitness g ![s x, 1] ≤ U * finrank ℚ L
      have h : (finrank ℚ K : ℝ) * ((P.E : ℝ) * P.s₀ * Resultant3.hWitness g ![s x, 1]) ≤
          finrank ℚ K * (U * finrank ℚ L) := by
        calc _ = (P.E : ℝ) * P.s₀ * (finrank ℚ K * Resultant3.hWitness g ![s x, 1]) := by ring
          _ = (P.E : ℝ) * P.s₀ * (finrank ℚ L * Resultant3.hWitness f ![x, 1]) := by rw [hXLocal]
          _ = finrank ℚ L * ((P.E : ℝ) * P.s₀ * Resultant3.hWitness f ![x, 1]) := by ring
          _ ≤ finrank ℚ L * (U * finrank ℚ K) := mul_le_mul_of_nonneg_left hxh         hDegPos.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h hFinrankPos

end DynamicalHeightBounds
