/- Reading edition
Derives a scale-error bound and nondegeneracy restriction lemmas, then bounds the
projected distance between a copy frame weighted combination and a matching top-modulus
family.
-/

module
public import P.Zeta.C.ConfigurationDepthProfileBounds
public import P.Zeta.W.WeightedCopyGramBounds
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.F.FinsetBoxSumBasics
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.R.ReductionAndDisjointSupportEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.CopyFrameBounds2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem e_mul_T_sq_le_inv_Z_pow2 (E : ZeroDensityData2 L) (K : ℕ) (hE : E.withinBounds (K + 2)) : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ K)⁻¹ := by
  have he : E.sc.e ≤ (E.sc.T ^ E.depth6)⁻¹ := E.width_params_exist.1.1.1
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hcR : K + 2 ≤ E.depth6 := hE.1
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ hOneLeZ (by omega)) hE.2.1
  have hsplit : E.sc.T ^ E.depth6 = E.sc.T ^ (E.depth6 - 2) * E.sc.T ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have h1 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.depth6)⁻¹ * E.sc.T ^ 2 :=
    mul_le_mul_of_nonneg_right he (by positivity)
  rw [hsplit, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one] at h1
  refine h1.trans ((inv_anti₀ (by positivity) (pow_le_pow_right₀ hT (by omega : K ≤ E.depth6 - 2))).trans ?_)
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hOneLeZ) _) (pow_le_pow_left₀ (by linarith) hZT K)

theorem joint_nondegenerate_some (E : ZeroDensityData2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : Option ν → SampleDomain → ResidueVector E.w.D Q) (h : E.jointlyNondegenerate W) : E.jointlyNondegenerate (fun j : ν => W (some j)) := by
  let f : (Option ν → ResidueVector E.w.D Q) →+ (ν → ResidueVector E.w.D Q) :=
    { toFun := fun x j => x (some j)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y => ⟨fun i => i.elim 0 y, rfl⟩
  exact AuxiliaryTheory.PrimeCoordinates.Uniform2.comp h (f := fun x j => x (some j)) (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem nondegenerate_coordinate3 (E : ZeroDensityData2 L) {ν : Type} [Fintype ν] [DecidableEq ν] {Q : ℕ} [NeZero Q]
    (W : ν → SampleDomain → ResidueVector E.w.D Q) (h : E.jointlyNondegenerate W) (i : ν) : Uniform2 (W i) :=
  AuxiliaryTheory.PrimeCoordinates.Uniform2.comp h (f := fun x => x i)
    (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : ν => ResidueVector E.w.D Q) i) (Function.surjective_eval i))

theorem dist_reduce_weightedCopySum_combinedOutput_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c → ∀ F : E.CopyFrame,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → SampleDomain → ResidueVector E.w.D E.top, E.jointlyNondegenerate W →
    (∀ j, prob (fun ω => E.upper_companion (2 * F.r) (E.addLiftedResidues F.X (F.coords3 j)) ω ≠ E.upper_companion (2 * F.r) (W (some j)) ω) ≤
      E.sc.τ / 8) →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.reduce2 (F.weightedCopySum w))
        (E.S.reduce2 (E.combinedOutput (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c1, h1⟩ := ZetaTheory.ZeroDensityData2.dist_decomp_weighted_le hH κ (k + 2)
  obtain ⟨c2, h2⟩ := ZetaTheory.ZeroDensityData2.dist_mapRefl_gatheredSum_tagged_le (L := L) κ (k + 2)
  obtain ⟨thresholdL, h3⟩ := ZetaTheory.ZeroDensityData2.exists_const_size_conditions (L := L)
  obtain ⟨thresholdH, h4⟩ := ZetaTheory.ZeroDensityData2.approximation_stable_for_profiles hH (k + κ + 2)
  refine ⟨c1 + c2 + thresholdL + thresholdH + k + κ + 4, ?_⟩
  intro E hE F hM W hW hres w hw
  haveI : NeZero F.q := F.hq
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZNeZero : E.Z ≠ 0 := by positivity
  have hOneLeParam : 1 ≤ E.depth6 := by have := hE.1; omega
  obtain ⟨hMemAll, hValid, -, -⟩ := h3 E (hE.mono (by omega)) F
  have hct : E.SizeParams F.m F.c E.top := hMemAll F.c (by simp) E.top (by simp)
  have hWLeOne : ∀ j, w j ≤ 1 := fun j => hw j
  have hSizeSmul : ∀ j, E.SizeParams F.m (w j • F.c) E.top := fun j =>
    ⟨hct.1, hct.2.1, hct.2.2.1, ZetaTheory.ZeroDensityData2.on_smul_of_le_one hct.2.2.2.1 (hWLeOne j), hct.2.2.2.2⟩
  have hSizeZero : E.SizeParams F.m 0 E.top := by
    have h0 : (0 : GaloisWeightFamily L) = (0 : ℝ≥0) • F.c := (zero_smul _ _).symm
    rw [h0]
    exact ⟨hct.1, hct.2.1, hct.2.2.1, ZetaTheory.ZeroDensityData2.on_smul_of_le_one hct.2.2.2.1 zero_le_one, hct.2.2.2.2⟩
  have hSizeImpliesShiftChain : ∀ {a : GaloisWeightFamily L} {q : ℕ}, E.SizeParams F.m a q → ShiftChainCondition E.w E.sc E.depth6 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.width_params_exist, E.hAdmit, h.2.2.2.1⟩
  set a : Option (Fin F.M) → GaloisWeightFamily L := fun i => i.elim 0 fun j => w j • F.c with ha
  have hSizeFamily : ∀ i, E.SizeParams F.m (a i) E.top := by
    intro i
    cases i with
    | none => exact hSizeZero
    | some j => exact hSizeSmul j
  have hWNondegenerate : ∀ i, Uniform2 (W i) := nondegenerate_coordinate3 E W hW
  have hsplit : E.combinedOutput a (fun _ => E.top) W =
      E.combinedOutput (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j)) := by
    have hb := ZetaTheory.RealizationSystem.finset_box_sum_option_of_flat (w := E.w) (X := W) hW (fun i => E.ℛ.evalOrZero (a i) E.top (W i))
      (fun i => E.ℛ.outputNode (W i) (hSizeImpliesShiftChain (hSizeFamily i)) (hSizeFamily i).2.2.2.2 (hWNondegenerate i))
      (fun i => E.ℛ.fix (W i) (hSizeImpliesShiftChain (hSizeFamily i)) (hSizeFamily i).2.2.2.2 (hWNondegenerate i))
    have hz : E.ℛ.evalOrZero (a none) E.top (W none) = 0 := E.ℛ.zero E.top (W none)
    show coneSum Finset.univ (fun i => E.ℛ.evalOrZero (a i) E.top (W i)) = _
    rw [hb, hz, MetricCone.zero_box]
    rfl
  have hR := h2 E (hE.mono (by omega)) F.m (fun j => w j • F.c) (fun _ => E.top) (fun j => W (some j))
    (by simpa using hM) (fun j => hSizeSmul j) (joint_nondegenerate_some E W hW)
  have hG := h1 E (hE.mono (by omega)) F hM w hw
  set δ : ℝ := (E.Z ^ (k + κ + 2))⁻¹ with hδ
  have hETSqLeDelta : E.sc.e * E.sc.T ^ 2 ≤ δ := e_mul_T_sq_le_inv_Z_pow2 E (k + κ + 2) (hE.mono (by omega))
  have hApproximation := (h4 E (hE.mono (by omega)) F).1
  have hWeightedRowsDist : ∀ j, dist (w j • E.S.reduce2 (F.gatheredCopy j)) (E.restrictedGather (w j • F.c) E.top (W (some j))) ≤ δ + δ := by
    intro j
    have hRowsDistLeDelta : dist (E.restrictedGather F.c F.q (E.addLiftedResidues F.X (F.coords3 j))) (E.restrictedGather F.c E.top (W (some j))) ≤ δ :=
      hApproximation F.q E.top (E.addLiftedResidues F.X (F.coords3 j)) (W (some j)) (hValid F.q (by simp)) (hValid E.top (by simp))
        ((ZetaTheory.ZeroDensityData2.nondegenerate_digit_families F).2.2.1 j) (hWNondegenerate (some j)) (hres j)
    have hDecompDist : dist (E.S.reduce2 (E.ℛ.evalOrZero (w j • F.c) E.top (W (some j))))
        (E.S.reduce2 (w j • E.ℛ.evalOrZero F.c E.top (W (some j)))) ≤ E.sc.e * E.sc.T ^ 2 :=
      (ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.dist_reduce_le E.S _ _).trans
        (ZetaTheory.RealizationSystem.dist_smul_profile_le E.ℛ (hWLeOne j) hOneLeParam (hSizeImpliesShiftChain hct) (hSizeImpliesShiftChain (hSizeSmul j)) hct.2.2.2.2 (hWNondegenerate (some j)))
    have hwr : ((w j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hWLeOne j
    calc dist (w j • E.S.reduce2 (F.gatheredCopy j)) (E.restrictedGather (w j • F.c) E.top (W (some j)))
        ≤ dist (w j • E.S.reduce2 (F.gatheredCopy j)) (E.S.reduce2 (w j • E.ℛ.evalOrZero F.c E.top (W (some j)))) +
          dist (E.S.reduce2 (w j • E.ℛ.evalOrZero F.c E.top (W (some j)))) (E.restrictedGather (w j • F.c) E.top (W (some j))) :=
          dist_triangle _ _ _
      _ ≤ δ + δ := by
        refine add_le_add ?_ ?_
        · rw [ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.reduction_smul3, MetricCone.dist_smul_smul2]
          exact (mul_le_of_le_one_left dist_nonneg hwr).trans hRowsDistLeDelta
        · rw [dist_comm]
          exact hDecompDist.trans hETSqLeDelta
  have hmid : dist (coneSum Finset.univ fun j => w j • E.S.reduce2 (F.gatheredCopy j))
      (coneSum Finset.univ fun j => E.restrictedGather (w j • F.c) E.top (W (some j))) ≤ 2 * (E.Z ^ (k + 2))⁻¹ := by
    refine (ZetaTheory.ZeroDensityData2.HasVanishingBaseTail.dist_finset_box_sum_le_sum_dist15 _ _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ => hWeightedRowsDist j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hZPowSplit : E.Z ^ (k + κ + 2) = E.Z ^ (k + 2) * E.Z ^ κ := by ring
    calc (F.M : ℝ) * (δ + δ) ≤ E.Z ^ κ * (δ + δ) := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = 2 * (E.Z ^ (k + 2))⁻¹ := by rw [hδ, hZPowSplit]; field_simp; ring
  have hfin : 4 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hZ2 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hInvZPowSplit : (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (E.Z ^ 2)⁻¹ := by rw [pow_add, mul_inv]
    have hFourInvZSqLeOne : 4 * (E.Z ^ 2)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact hZ2
    have hInvZPowNonneg : 0 ≤ (E.Z ^ k)⁻¹ := by positivity
    calc 4 * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * (4 * (E.Z ^ 2)⁻¹) := by rw [hInvZPowSplit]; ring
      _ ≤ (E.Z ^ k)⁻¹ * 1 := mul_le_mul_of_nonneg_left hFourInvZSqLeOne hInvZPowNonneg
      _ = (E.Z ^ k)⁻¹ := mul_one _
  rw [hsplit]
  calc dist (E.S.reduce2 (F.weightedCopySum w)) (E.S.reduce2 (E.combinedOutput (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j)))
      ≤ dist (E.S.reduce2 (F.weightedCopySum w)) (coneSum Finset.univ fun j => w j • E.S.reduce2 (F.gatheredCopy j)) +
        dist (coneSum Finset.univ fun j => w j • E.S.reduce2 (F.gatheredCopy j))
          (coneSum Finset.univ fun j => E.restrictedGather (w j • F.c) E.top (W (some j))) +
        dist (coneSum Finset.univ fun j => E.restrictedGather (w j • F.c) E.top (W (some j)))
          (E.S.reduce2 (E.combinedOutput (fun j => w j • F.c) (fun _ => E.top) fun j => W (some j))) :=
        dist_triangle4 _ _ _ _
    _ ≤ (E.Z ^ (k + 2))⁻¹ + 2 * (E.Z ^ (k + 2))⁻¹ + (E.Z ^ (k + 2))⁻¹ := by
        refine add_le_add (add_le_add hG hmid) ?_
        rw [dist_comm]; exact hR
    _ = 4 * (E.Z ^ (k + 2))⁻¹ := by ring
    _ ≤ (E.Z ^ k)⁻¹ := hfin

end ZetaTheory.ZeroDensityData2.CopyFrameBounds2

end
