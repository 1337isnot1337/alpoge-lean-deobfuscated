/- Reading edition
Uses the three projective points 1, 2, 3 modulo p to show a scaled weight table is
decreasing and that summed cone energies are bounded by the squared norm of a cone point.
-/

module

public import P.Zeta.L.LevelOneInterpolationEnergy
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.R.RecombinedProfileStabilityAndEnergy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.ThreePointConeEnergy

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

open Classical in
theorem card_prime_projective_line (hp : 3 < p) :
    ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))).card = 3 := by
  have key : ∀ k l : ℕ, k < p → l < p → k ≠ l → (k : ZMod p) ≠ (l : ZMod p) := by
    intro k l hk hl hkNeL h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at h
    exact hkNeL h
  have h12 : (1 : ZMod p) ≠ 2 := by exact_mod_cast key 1 2 (by omega) (by omega) (by omega)
  have h13 : (1 : ZMod p) ≠ 3 := by exact_mod_cast key 1 3 (by omega) (by omega) (by omega)
  have h23 : (2 : ZMod p) ≠ 3 := by exact_mod_cast key 2 3 (by omega) (by omega) (by omega)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h23]
  · simp [h12, h13]

theorem rho_weight_mem_icc {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {μ : ℝ} (h1 : (a : ℝ) ≤ μ) (h2 : μ ≤ 1.4 * a)
    (i : Fin (r + 1)) :
    0 ≤ (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i ∧
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i ≤ r := by
  have ha' : (0 : ℝ) < a := ha
  have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at h2; linarith
  have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hiNonneg : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hOneSubRatioNonneg : 0 ≤ 1 - 2 * μ / (3 * a) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith
  have hOneSubRatioLeOne : 1 - 2 * μ / (3 * a) ≤ 1 := by
    have : 0 ≤ 2 * μ / (3 * a) := div_nonneg (by linarith) (by positivity)
    linarith
  set t := 1 - 2 * μ / (3 * a)
  unfold ZetaTheory.ProjectiveLineShells.rho2
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hOneSubRatioLeOne) hr0, mul_nonneg hOneSubRatioNonneg (sub_nonneg.2 hi)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hOneSubRatioLeOne) hr0, mul_nonneg hOneSubRatioNonneg hiNonneg]

theorem decreasing_scaled_table {n r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile n b)
    (hc : ZeroEstimates.IsDecreasingProfile n c) (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ admissibleWindow p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (table2 : ProfileFamily r)
    (hTableEq : ∀ i j μ, table2 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b j μ) :
    IsDecreasingTable n ((3 * a) • table2) := by
  intro i
  have hX : Measurable fun μ : ℝ => ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal := by
    fun_prop
  obtain ⟨boundC, hBc⟩ := hc.2.1
  refine ⟨fun m => ?_, ⟨3 * a * (boundC + r), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · have e : ((3 * a) • table2) i m =
        fun μ => 3 * a * (c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b m μ) := by
      funext μ; simp [hTableEq]
    rw [e]
    exact ((hc.1 m).add (hX.mul (hb.1 m))).const_mul _
  · simp only [Pi.smul_apply, smul_eq_mul, hTableEq]
    gcongr
    · exact hBc m μ
    · rcases hb01 m μ with h0 | h1
      · simp [h0]
      · obtain ⟨-, hμ1, hMuLeThreeHalves⟩ := hbs m μ (by rw [h1]; exact one_ne_zero)
        obtain ⟨hx0, hxr⟩ := rho_weight_mem_icc ha hμ1 hMuLeThreeHalves i
        rw [h1, mul_one, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hx0]
        simpa using hxr
  · simp only [Pi.smul_apply, smul_eq_mul, hTableEq]
    gcongr
    · exact hc.2.2.1 m μ
    · exact hb.2.2.1 m μ
  · funext μ
    simp [hTableEq, hc.2.2.2 m hm, hb.2.2.2 m hm]

open Classical in
theorem sum_sq_scaled_weights_eq (hp : 3 < p) {r : ℕ} {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0}
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ admissibleWindow p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (table2 : ProfileFamily r)
    (hTableEq : ∀ i j μ, table2 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b j μ)
    (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), ((ZeroEstimates.Cone.scaledNormalizedWeight
        ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p)))
        (fun _ => a • b) j μ : ℝ) * rho2 r i +
      ∑ v ∈ ({OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} : Finset (OnePoint (ZMod p))),
        (((a • c) j μ : ℝ≥0) + r * ((a • b) j μ : ℝ≥0) / 2 : ℝ)) ^ 2 =
      ∑ i : Fin (r + 1), ((((3 * a) • table2) i j μ : ℝ≥0) : ℝ) ^ 2 := by
  set N : Finset (OnePoint (ZMod p)) :=
    {OnePoint.some (1 : ZMod p), OnePoint.some (2 : ZMod p), OnePoint.some (3 : ZMod p)} with hN
  have hcard : N.card = 3 := card_prime_projective_line hp
  have ha' : (0 : ℝ) < a := ha
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_const, hcard]
  rcases hb01 j μ with h0 | h1
  · have hle := ZeroEstimates.Cone.WindowEstimates2.scaled_aggregate_le_sum (N := N) (fun _ => a • b) j μ
    have hg : (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => a • b) j μ : ℝ) = 0 := by
      refine le_antisymm ?_ (NNReal.coe_nonneg _)
      simpa [h0] using hle
    rw [hg]
    simp [hTableEq, h0]
    ring
  · obtain ⟨-, hμ1, hMuLeThreeHalves⟩ := hbs j μ (by rw [h1]; exact one_ne_zero)
    have hμ0 : 0 < μ := lt_of_lt_of_le ha' hμ1
    have h2' : 5 * μ ≤ 7 * (a : ℝ) := by norm_num at hMuLeThreeHalves; linarith
    have hq : ((a / μ.toNNReal : ℝ≥0) : ℝ) = a / μ := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le]
    have hConstRatioEq : ZeroEstimates.WeightSum.identityScore N (fun _ => a / μ.toNNReal) = 3 * a / μ - 2 := by
      unfold ZeroEstimates.WeightSum.identityScore
      rw [Finset.sum_const, hcard, hq, min_eq_left ((div_le_one hμ0).2 hμ1)]
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      ring
    have hpos : 0 < ZeroEstimates.WeightSum.identityScore N (fun _ => a / μ.toNNReal) := by
      rw [hConstRatioEq, sub_pos, lt_div_iff₀ hμ0]; linarith
    have e : ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => a • b) j μ = μ.toNNReal * limitDensity N (fun _ => a / μ.toNNReal) := by
      simp only [ZeroEstimates.Cone.scaledNormalizedWeight, Pi.smul_apply, smul_eq_mul, h1, mul_one]
    have hg : (ZeroEstimates.Cone.scaledNormalizedWeight N (fun _ => a • b) j μ : ℝ) = 3 * a - 2 * μ := by
      rw [e, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le, (ZeroEstimates.WeightSum.density_slope_of_identityScore_pos N _ hpos).1, hConstRatioEq]
      field_simp
    obtain ⟨hx0, -⟩ := rho_weight_mem_icc ha hμ1 hMuLeThreeHalves i
    rw [hg]
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add, hTableEq, h1, mul_one,
      Real.coe_toNNReal _ hx0, nsmul_eq_mul, Nat.cast_ofNat, NNReal.coe_one, NNReal.coe_ofNat]
    congr 1
    field_simp
    ring

open Classical in
theorem binomial_cone_energy_bound (S : Scheme2 D) {n r : ℕ} (hp : 3 < p) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}
    (hDataZ : Uniform2 Z) {a : ℝ≥0} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : ZeroEstimates.IsDecreasingProfile n b) (hc : ZeroEstimates.IsDecreasingProfile n c)
    (hb01 : ∀ j μ, b j μ = 0 ∨ b j μ = 1)
    (hbs : ∀ j μ, b j μ ≠ 0 → μ ∈ admissibleWindow p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a) (table2 : ProfileFamily r)
    (hTableEq : ∀ i j μ, table2 i j μ = c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b j μ)
    (s : ℤ) :
    ∑ j ∈ Finset.range n, nodeEnergyBound p r {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
        (fun _ => a • b) (fun _ => a • c) j ≤ norm2 (finiteShellPoint S n ((3 * a) • table2) Z s) ^ 2 := by
  have hT : IsDecreasingTable n ((3 * a) • table2) := decreasing_scaled_table ha hb hc hb01 hbs table2 hTableEq
  have hip := gram_nodeShellPoint_same S hT hT hDataZ (some s)
  have hx : pairing2 (nodeShellPoint S n ((3 * a) • table2) Z (some s)) (nodeShellPoint S n ((3 * a) • table2) Z (some s)) =
      norm2 (finiteShellPoint S n ((3 * a) • table2) Z s) ^ 2 := by
    simp [pairing2, nodeShellPoint]
  rw [← hx, hip, tableGram]
  simp only [ZeroEstimates.Cone.blockMinGram, ZeroEstimates.Cone.WindowEstimates2.window_self_pairing_eq_integral_sq]
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [← integral_finset_sum]
  · refine setIntegral_congr_fun ZeroEstimates.Cone.WindowEstimates2.measurableSet_admissibleWindow2 fun μ _ => ?_
    exact sum_sq_scaled_weights_eq hp ha hb01 hbs table2 hTableEq j μ
  · intro i _
    obtain ⟨B, hB⟩ := (hT i).2.1
    refine ZeroEstimates.Cone.WindowEstimates2.integrable_on_of_bound
      (((hT i).1 j).coe_nnreal_real.pow_const 2) ((B : ℝ) ^ 2) fun μ _ => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (NNReal.coe_le_coe.2 (hB j μ)) 2

end ZetaTheory.GridApproximation.ThreePointConeEnergy
