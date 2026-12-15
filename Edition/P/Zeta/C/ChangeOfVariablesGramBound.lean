/- Reading edition
Combines trace vanishing with a change-of-variables comparison to bound Gram pairings
between gathered decompositions under identity or special integer matrices by an inverse
power of Z.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.S.StageChainConstructionAndExtensionality
public import P.Zeta.H.HeightApproximationModulusSelection
public import P.Zeta.S.StageChainConstantIndexGramBound
public import P.Zeta.D.DisjointTransformedGramUpperBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem trace_zero_on_real_span (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (f f' : DepthProfile L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.disjointSupports f f' →
      ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, IsAdmissibleExtension E.w E.sc m (q i)) →
      (∀ i, E.AdmissibleModulus m (E.total_layout_size_le f + E.total_layout_size_le f') (q i)) → E.jointlyNondegenerate X →
      pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q X)) (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f') q X)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cP, hP⟩ := StageChainGram.chain_gram_const_stage_le hH (κ + 4) (k + κ + 11)
  obtain ⟨cD, hD⟩ := StageChainGram.liftWithHigh hH κ (k + κ + 11)
  obtain ⟨cQ, hQ⟩ := StageChainGram.exists_P_pow_height_approx_triple (L := L)
  obtain ⟨combinedOffset, hOffset⟩ := StageChainGram.admissible_extension_of_height_approximation (L := L)
  refine ⟨max (max cP cD) (max cQ combinedOffset), fun E hE => ?_⟩
  have hCP : E.withinBounds cP := withinBounds.mono (le_trans (le_max_left cP cD) (le_max_left _ _)) hE
  have hCompatR : E.withinBounds cD := withinBounds.mono (le_trans (le_max_right cP cD) (le_max_left _ _)) hE
  have hCutBox : E.withinBounds cQ := withinBounds.mono (le_trans (le_max_left cQ combinedOffset) (le_max_right _ _)) hE
  have hCombined : E.withinBounds combinedOffset := withinBounds.mono (le_trans (le_max_right cQ combinedOffset) (le_max_right _ _)) hE
  intro ι _ _ m f f' q _ X hcard hm1 hMoment hmn hf hf' hT hCube hAdm hExtra hX
  obtain ⟨F, hF, hFMax⟩ := StageChainGram.exists_maximizing_filtration E m f hf
  obtain ⟨F', hF', hMaximizing⟩ := StageChainGram.exists_maximizing_filtration E m f' hf'
  have hCompat : StageChainGram.ProductCompatibility E m (E.total_layout_size_le f) (E.total_layout_size_le f') F F' :=
    ⟨hm1, hMoment, hmn, hCube, hF, hF', StageChainGram.disjoint_of_eq_on_lt E (fun τ j hj => (hFMax τ j hj).symm)
      (fun τ j hj => (hMaximizing τ j hj).symm) hT⟩
  obtain ⟨e, hs1, hESpec2, hERest⟩ := hQ E hCutBox m (E.total_layout_size_le f + E.total_layout_size_le f') hm1 hMoment hmn (by exact_mod_cast hCube)
  haveI : NeZero (E.P ^ e) := ⟨pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.primeBound))⟩
  have hA1 := hOffset E hCombined m _ _ hm1 hMoment hmn (by exact_mod_cast hCube) hs1
  have hA2 := hOffset E hCombined m _ _ hm1 hMoment hmn (by exact_mod_cast hCube) hESpec2
  have hp : E.gramPairing F F' (fun _ => (E.total_layout_size_le f, E.total_layout_size_le f')) q X =
      pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f) q X)) (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet f') q X)) := by
    show pairing2 (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet (F (E.total_layout_size_le f))) q X))
      (E.S.reduce2 (E.combinedOutput (fun _ => E.weightLevelSet (F' (E.total_layout_size_le f'))) q X)) = _
    rw [StageChainGram.class_eq_of_eventually_eq E hFMax, StageChainGram.class_eq_of_eventually_eq E hMaximizing]
  rw [← hp]
  have hBoxProp : StageChainGram.AdmissibleStageParameters E m (E.total_layout_size_le f) (E.total_layout_size_le f') (fun _ : ι => (E.total_layout_size_le f, E.total_layout_size_le f')) q :=
    ⟨fun _ => ⟨le_rfl, le_rfl⟩, hExtra, hAdm⟩
  have hPQ : StageChainGram.AdmissibleStageParameters E m (E.total_layout_size_le f) (E.total_layout_size_le f') (fun _ : ι => (E.total_layout_size_le f, E.total_layout_size_le f'))
      (fun _ => E.P ^ e) := ⟨fun _ => ⟨le_rfl, le_rfl⟩, fun _ => hs1, fun _ => hA1⟩
  obtain ⟨X', hX', h1⟩ := hD E hCompatR m _ _ F F' _ q (fun _ => E.P ^ e) X hcard hCompat hBoxProp hPQ hX
  have hZGe100 : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hu : 1 ≤ E.Z ^ κ := one_le_pow₀ (by linarith)
  have hw : 1 ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have hSizeSumLe : (E.total_layout_size_le f : ℝ) + E.total_layout_size_le f' ≤ E.Z ^ 3 := by exact_mod_cast hCube
  have hFNonneg : (0 : ℝ) ≤ E.total_layout_size_le f := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ E.total_layout_size_le f' := Nat.cast_nonneg _
  have hK : ((Fintype.card ι + E.total_layout_size_le f' + 1 : ℕ) : ℝ) ≤ E.Z ^ (κ + 4) := by
    have huw : E.Z ^ κ * E.Z ^ 3 * 100 ≤ E.Z ^ (κ + 4) := by
      rw [pow_add, show E.Z ^ 4 = E.Z ^ 3 * E.Z by ring]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ E.Z ^ κ) (by linarith : (0:ℝ) ≤ E.Z ^ 3))
        (sub_nonneg.mpr hZGe100)]
    have hZPowLe : E.Z ^ κ ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_right (by linarith) hw
    have h2' : E.Z ^ 3 ≤ E.Z ^ κ * E.Z ^ 3 := le_mul_of_one_le_left (by linarith) hu
    have hZProdGeOne : 1 ≤ E.Z ^ κ * E.Z ^ 3 := one_le_mul_of_one_le_of_one_le hu hw
    push_cast
    linarith
  have h2 := hP E hCP m _ _ F F' (Fintype.card ι) (E.P ^ e) hCompat ⟨e, rfl⟩ hs1 hESpec2 hERest hA1 hA2 hK X' rfl hX'
  have hInvNonneg : 0 ≤ (E.Z ^ (k + κ + 11))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
  have t1 : ((E.total_layout_size_le f : ℝ) + 1) * ((E.total_layout_size_le f' : ℝ) + 1) ^ 2 ≤ (2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2 := by
    gcongr <;> linarith
  have t2 : (Fintype.card ι : ℝ) * (((E.total_layout_size_le f : ℝ) + 1) * ((E.total_layout_size_le f' : ℝ) + 1) ^ 2) ≤
      E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) := mul_le_mul hcard t1 (by positivity) (by positivity)
  have hCardBound : 12 * ((Fintype.card ι : ℝ) * (((E.total_layout_size_le f : ℝ) + 1) * ((E.total_layout_size_le f' : ℝ) + 1) ^ 2)) + 1 ≤
      E.Z ^ (κ + 11) := by
    have hProdEq : E.Z ^ κ * ((2 * E.Z ^ 3) * (2 * E.Z ^ 3) ^ 2) = 8 * E.Z ^ (κ + 9) := by ring
    have hPowSplit : E.Z ^ (κ + 11) = E.Z ^ (κ + 9) * E.Z ^ 2 := by ring
    have hZPowGeOne : 1 ≤ E.Z ^ (κ + 9) := one_le_pow₀ (by linarith)
    have hZ2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    rw [hPowSplit]
    nlinarith
  have hfin : E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ = (E.Z ^ k)⁻¹ := by
    have hZNeZero : E.Z ≠ 0 := by linarith
    rw [show k + κ + 11 = (κ + 11) + k by ring, pow_add E.Z (κ + 11) k, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hZNeZero), one_mul]
  calc E.gramPairing F F' (fun _ => (E.total_layout_size_le f, E.total_layout_size_le f')) q X
      ≤ E.gramPairing F F' (fun _ => (E.total_layout_size_le f, E.total_layout_size_le f')) (fun _ => E.P ^ e) X' + (E.Z ^ (k + κ + 11))⁻¹ := h1
    _ ≤ 4 * (Fintype.card ι : ℝ) * ((E.total_layout_size_le f : ℝ) + 1) * ((E.total_layout_size_le f' : ℝ) + 1) ^ 2 *
          (3 * (E.Z ^ (k + κ + 11))⁻¹) + (E.Z ^ (k + κ + 11))⁻¹ := by linarith [h2]
    _ = (12 * ((Fintype.card ι : ℝ) * (((E.total_layout_size_le f : ℝ) + 1) * ((E.total_layout_size_le f' : ℝ) + 1) ^ 2)) + 1) *
          (E.Z ^ (k + κ + 11))⁻¹ := by ring
    _ ≤ E.Z ^ (κ + 11) * (E.Z ^ (k + κ + 11))⁻¹ := mul_le_mul_of_nonneg_right hCardBound hInvNonneg
    _ = (E.Z ^ k)⁻¹ := hfin

theorem gram_bound_of_change_of_variables (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {μ : Type} [Fintype μ] [DecidableEq μ] (m : ℕ) (f f' : DepthProfile L) (a c : Option μ → GaloisWeightFamily L)
      (G : Matrix (Option μ) (Option μ) ℤ) (q q' : Option μ → ℕ) [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)]
      (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (W : ∀ i, SampleDomain → ResidueVector E.w.D (q' i)), G = 1 ∨ G = augmentedMatrix6 μ →
      (Fintype.card (Option μ) : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      (∀ τ j, f τ j ≤ m) → (∀ τ j, f' τ j ≤ m) → E.disjointSupports f f' →
      ((E.total_layout_size_le f + E.total_layout_size_le f' : ℕ) : ℝ) ≤ E.Z ^ 3 → (∀ i, E.SizeParams m (a i) (q i)) → (∀ i, E.SizeParams m (c i) (q' i)) →
      (∀ i τ j μ', a i τ j μ' ≤ E.weightLevelSet f τ j μ') → (∀ i τ j μ', c i τ j μ' ≤ E.weightLevelSet f' τ j μ') →
      (∀ i, E.AdmissibleModulus m (E.total_layout_size_le f + E.total_layout_size_le f') (q i)) → (∀ i, E.AdmissibleModulus m (E.total_layout_size_le f + E.total_layout_size_le f') (q' i)) →
      E.jointlyNondegenerate X → E.jointlyNondegenerate W →
      (∀ i, prob (fun ω => E.upper_companion (E.total_layout_size_le f + E.total_layout_size_le f') (W i) ω ≠
        E.matrixCombine G (E.total_layout_size_le f + E.total_layout_size_le f') X i ω) ≤ E.sc.τ / 16) →
      pairing2 (E.S.reduce2 (E.combinedOutput a q X)) (E.S.reduce2 (E.combinedOutput c q' W)) ≤ (E.Z ^ k)⁻¹ :=
  StageChainGram.gram_proj_disjoint_transform_le hH (trace_zero_on_real_span hH)

end ZetaTheory.ZeroDensityData2

end
