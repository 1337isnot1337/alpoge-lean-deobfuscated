/- Reading edition
Defines rectangle representations that omit the last position of each block. Their
indicator sums realize stage chain weights, and a rectangle refinement chain exists
once the threshold parameter clears the stated lower bound.
-/

module
public import P.Zeta.G.GluedChainSetupStructure
public import P.ZeroEstimates.G.GeometricGridRectangleIntegrals

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.LocalStageChainConstruction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def stageRectangle (E : ZeroDensityData2 L) (F : ℕ → ZeroDensityData2.DepthProfile L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) : RectangleRepresentation E.g where
  φ := fun _ => 1
  f := fun t => if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.index7 then F (min i r) τ (t / E.N₁) else 0
  mono_le := fun _ => le_rfl
  φ_one := fun _ _ => rfl

theorem stageRectangle_f (E : ZeroDensityData2 L) (F : ℕ → ZeroDensityData2.DepthProfile L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (stageRectangle E F r i τ).f t =
      if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.index7 then F (min i r) τ (t / E.N₁) else 0 := rfl

theorem stageRectangle_phi (E : ZeroDensityData2 L) (F : ℕ → ZeroDensityData2.DepthProfile L) (r i : ℕ) (τ : L ≃ₐ[ℚ] L) (t : ℕ) :
    (stageRectangle E F r i τ).φ t = 1 := rfl

theorem mem_block_iff_div_mod {N j t : ℕ} (hN : 0 < N) :
    (j * N ≤ t ∧ t < j * N + (N - 1)) ↔ (t / N = j ∧ t % N < N - 1) := by
  have e := Nat.div_add_mod t N
  have hm := Nat.mod_lt t hN
  have hComm : j * N = N * j := mul_comm _ _
  constructor
  · rintro ⟨h1, h2⟩
    have hd : t / N = j := by
      refine Nat.div_eq_of_lt_le h1 ?_
      have h3 : t < j * N + N := by omega
      simpa [Nat.succ_mul, add_mul] using h3
    refine ⟨hd, ?_⟩
    rw [hd] at e
    omega
  · rintro ⟨hd, h2⟩
    rw [hd] at e
    omega

theorem sum_rectangle_indicators_eq_blocks (E : ZeroDensityData2 L) (f : ZeroDensityData2.DepthProfile L) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (∑ t ∈ Finset.range E.g.K, if k < (if t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.index7 then f τ (t / E.N₁) else 0)
      then (1 : ℝ≥0) * (E.g.schemeTensor t).indicator 1 μ else 0) =
    ∑ j ∈ Finset.range E.index7, if k < f τ j then (E.bandSet j).indicator 1 μ else 0 := by
  have hN : 0 < E.N₁ := by have := E.hFiberCondition; omega
  rw [E.primeField, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range E.index7) (g := fun t => t / E.N₁)
    (fun t ht => by
      rw [Finset.mem_range] at ht ⊢
      exact Nat.div_lt_of_lt_mul ht)]
  beta_reduce
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hIndicatorSum : (E.bandSet j).indicator (1 : ℝ → ℝ≥0) μ = ∑ t ∈ E.gradedFamily j, (E.g.schemeTensor t).indicator 1 μ := by
    unfold ZeroDensityData2.bandSet
    exact Finset.indicator_biUnion_apply _ _ (fun a _ b _ hab => E.g.grid_intervals_disjoint hab) μ
  have hmem : ∀ t, t ∈ E.gradedFamily j ↔ (t / E.N₁ = j ∧ t % E.N₁ < E.N₁ - 1) := fun t => by
    unfold ZeroDensityData2.gradedFamily
    have e1 : (j + 1) * E.N₁ - 1 = j * E.N₁ + (E.N₁ - 1) := by
      rw [add_mul, one_mul]
      omega
    rw [Finset.mem_Ico, e1]
    exact mem_block_iff_div_mod hN
  have hsub : E.gradedFamily j ⊆ (Finset.range (E.N₁ * E.index7)).filter (fun t => t / E.N₁ = j) := by
    intro t ht
    obtain ⟨hd, hm⟩ := (hmem t).1 ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hd⟩
    have e := Nat.div_add_mod t E.N₁
    rw [hd] at e
    have h1 : E.N₁ * (j + 1) ≤ E.N₁ * E.index7 := Nat.mul_le_mul_left _ hj
    have e2 : E.N₁ * (j + 1) = E.N₁ * j + E.N₁ := by ring
    omega
  rw [← Finset.sum_subset hsub ?_]
  · rw [hIndicatorSum]
    split_ifs with hk
    · refine Finset.sum_congr rfl fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.index7 := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_pos hk, one_mul]
    · refine Finset.sum_eq_zero fun t ht => ?_
      obtain ⟨hd, hm⟩ := (hmem t).1 ht
      have hA : t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.index7 := ⟨hm, by rw [hd]; exact hj⟩
      rw [if_pos hA, hd, if_neg hk]
  · intro t ht hnot
    rw [Finset.mem_filter] at ht
    have hm : ¬ t % E.N₁ < E.N₁ - 1 := fun hm => hnot ((hmem t).2 ⟨ht.2, hm⟩)
    rw [if_neg (show ¬ (t % E.N₁ < E.N₁ - 1 ∧ t / E.N₁ < E.index7) from fun h => hm h.1)]
    simp

theorem exists_chain_with_stage_weights (E : ZeroDensityData2 L) {m r : ℕ} {F : ℕ → ZeroDensityData2.DepthProfile L} (hF : E.IsBoundedIncrementSequence m r F) :
    ∃ component2 : ℕ → (L ≃ₐ[ℚ] L), ∀ (n : ℕ) (ϑ : ℝ), n = r → (E.P : ℝ) * (1 - 1 / E.sc.T) ≤ ϑ →
      ∃ C : RectangleRefinementChain E.g m n component2 ϑ, ∀ i ≤ n, C.weight3 i = E.weightLevelSet (F i) := by
  classical
  obtain ⟨hF0, hFs, hFSpec⟩ := hF
  choose! component2 blockIndex hjLe2 hStepDistLe using hFs
  refine ⟨component2, fun n ϑ hn hThetaLower => ?_⟩
  have hN : 0 < E.N₁ := by have := E.hFiberCondition; omega
  have hExpLeTheta : Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ ϑ := by
    have hη := E.g.etaPos
    have h1 : ((E.N₁ - 1 : ℕ) : ℝ) * E.g.η ≤ 1 / 50 := by
      have h0 : ((E.N₁ - 1 : ℕ) : ℝ) ≤ E.N₁ := by exact_mod_cast Nat.sub_le _ _
      nlinarith [E.hFiberEstimate]
    have h2 : Real.exp (1 / 50 : ℝ) ≤ 2 := by
      have h := Real.abs_exp_sub_one_sub_id_le (x := 1 / 50) (by rw [abs_le]; constructor <;> norm_num)
      rw [abs_le] at h
      nlinarith [h.2]
    have hT : (1 : ℝ) / E.sc.T ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by linarith [E.sc.hundred_le_T]) (by norm_num)]
      linarith [E.sc.hundred_le_T]
    have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.primeBound
    calc Real.exp (((E.N₁ - 1 : ℕ) : ℝ) * E.g.η) ≤ Real.exp (1 / 50) := Real.exp_le_exp.2 h1
      _ ≤ 2 := h2
      _ ≤ (E.P : ℝ) * (1 - 1 / E.sc.T) := by nlinarith
      _ ≤ ϑ := hThetaLower
  refine ⟨{
      S := fun i τ => stageRectangle E F r i τ
      l := fun i => blockIndex i * E.N₁
      Lw := fun _ => E.N₁ - 1
      hPointwiseEq3 := fun _ _ _ => rfl
      stage_identity := ?_
      hGaugeCondition2 := ?_
      parameter_bounds := fun _ _ => hExpLeTheta
      hStepCondition2 := ?_
      hStepControl := ?_ }, ?_⟩
  · intro i τ t
    simp only [stageRectangle_f]
    split_ifs
    · exact hFSpec _ (min_le_right _ _) _ _
    · exact Nat.zero_le _
  · intro τ t
    simp only [stageRectangle_f, Nat.zero_min, hF0]
    simp
  · intro i hi t
    have hir : i < r := by omega
    have hjk := hjLe2 i hir
    have hw : (blockIndex i * E.N₁ ≤ t ∧ t < blockIndex i * E.N₁ + (E.N₁ - 1)) ↔ (t / E.N₁ = blockIndex i ∧ t % E.N₁ < E.N₁ - 1) :=
      mem_block_iff_div_mod hN
    simp only [stageRectangle_f, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, hStepDistLe i hir,
      Function.update_self, Function.update_apply, hw]
    clear hStepDistLe hFSpec hw
    split_ifs <;> simp_all <;> omega
  · intro i hi τ' hτ'
    have hir : i < r := by omega
    funext t
    simp only [stageRectangle_f, min_eq_left (show i + 1 ≤ r by omega), min_eq_left hir.le, hStepDistLe i hir,
      Function.update_apply, if_neg hτ']
  · intro i hi
    funext τ k μ
    simp only [RectangleRefinementChain.weight3, RectangleRepresentation.toBoundedStep, ZeroDensityData2.weightLevelSet, stageRectangle_f, stageRectangle_phi,
      min_eq_left (show i ≤ r by omega)]
    exact sum_rectangle_indicators_eq_blocks E (F i) τ k μ

end ZetaTheory.LocalStageChainConstruction

end
