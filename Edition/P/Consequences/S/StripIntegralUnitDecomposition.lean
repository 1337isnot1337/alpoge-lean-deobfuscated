/- Reading edition
Splits the squared-norm integral over a width-M vertical strip into a sum of integrals
over unit-width translates, using disjointness and measurability of the translated pieces.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma re_T_pow_smul (τ : ℍ) (j : ℕ) : (ModularGroup.T ^ j • τ).re = τ.re + j := by
  rw [← zpow_natCast, ModularGroup.re_T_zpow_smul]
  simp

private lemma im_T_pow_smul (τ : ℍ) (j : ℕ) : (ModularGroup.T ^ j • τ).im = τ.im := by
  rw [← zpow_natCast, ModularGroup.im_T_zpow_smul]

private lemma T_pow_image_unitStrip (j : ℕ) (Y : ℝ) :
    (fun τ ↦ (ModularGroup.T ^ j) • τ) '' truncatedVerticalStrip 1 Y =
      {τ : ℍ | (j : ℝ) ≤ τ.re ∧ τ.re < j + 1 ∧ Y ≤ τ.im} := by
  ext τ
  constructor
  · rintro ⟨σ, ⟨h0, h1, h2⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, re_T_pow_smul, im_T_pow_smul]
    exact ⟨by linarith, by linarith, h2⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨ModularGroup.T ^ (-(j : ℤ)) • τ, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [ModularGroup.re_T_zpow_smul]
      push_cast
      linarith
    · rw [ModularGroup.re_T_zpow_smul]
      push_cast
      linarith
    · rwa [ModularGroup.im_T_zpow_smul]
    · simp only [smul_smul, ← zpow_natCast, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]

private lemma strip_eq_iUnion_T_pow_images (M : ℕ) (Y : ℝ) :
    truncatedVerticalStrip M Y = ⋃ j ∈ Finset.range M, (fun τ ↦ (ModularGroup.T ^ j) • τ) '' truncatedVerticalStrip 1 Y := by
  simp only [T_pow_image_unitStrip]
  ext τ
  simp only [truncatedVerticalStrip, Set.mem_iUnion, Finset.mem_range, exists_prop, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨⌊τ.re⌋₊, (Nat.floor_lt h0).2 h1, Nat.floor_le h0, Nat.lt_floor_add_one _, h2⟩
  · rintro ⟨j, hj, h0, h1, h2⟩
    have hM : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    exact ⟨(Nat.cast_nonneg j).trans h0, by linarith, h2⟩

private lemma measurableSet_coe_T_pow_image (j : ℕ) (Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' truncatedVerticalStrip 1 Y)) := by
  have e : ((↑) : ℍ → ℂ) '' {τ : ℍ | (j : ℝ) ≤ τ.re ∧ τ.re < j + 1 ∧ Y ≤ τ.im} =
      {z : ℂ | 0 < z.im ∧ (j : ℝ) ≤ z.re ∧ z.re < j + 1 ∧ Y ≤ z.im} := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨τ.im_pos, hτ⟩
    · rintro ⟨hz, hp⟩
      exact ⟨⟨z, hz⟩, hp, rfl⟩
  rw [T_pow_image_unitStrip, e]
  exact (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

private lemma pairwiseDisjoint_T_pow_images (M : ℕ) (Y : ℝ) :
    Set.PairwiseDisjoint (↑(Finset.range M))
      (fun j : ℕ ↦ ((↑) : ℍ → ℂ) '' ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' truncatedVerticalStrip 1 Y)) := by
  intro i _ j _ hij
  refine (Set.disjoint_image_iff UpperHalfPlane.coe_injective).2 ?_
  rw [T_pow_image_unitStrip, T_pow_image_unitStrip, Set.disjoint_left]
  rintro τ ⟨hiBound3, hi1, -⟩ ⟨hj0, hj1, -⟩
  have a : (i : ℝ) < j + 1 := hiBound3.trans_lt hj1
  have b : (j : ℝ) < i + 1 := hj0.trans_lt hi1
  have a' : i < j + 1 := by exact_mod_cast a
  have b' : j < i + 1 := by exact_mod_cast b
  exact hij (by omega)

theorem squareNormIntegral_strip_eq_sum (g : ℍ → ℂ) (M : ℕ) (Y : ℝ) :
    squareNormIntegral g (truncatedVerticalStrip M Y) =
      ∑ j ∈ Finset.range M, squareNormIntegral g ((fun τ ↦ (ModularGroup.T ^ j) • τ) '' truncatedVerticalStrip 1 Y) := by
  unfold squareNormIntegral
  rw [strip_eq_iUnion_T_pow_images, Set.image_iUnion₂]
  exact lintegral_biUnion_finset (pairwiseDisjoint_T_pow_images M Y)
    (fun j _ ↦ measurableSet_coe_T_pow_image j Y) _

end ArithmeticResults
