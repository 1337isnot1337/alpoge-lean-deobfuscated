/- Reading edition
Uses band approximants and normalized truncation to construct graded data approximating
scaled opposite cells with a common radius and prescribed shifts.
-/

module

public import P.Zeta.E.ExactLevelEnergyBound
public import P.Zeta.O.OppositeCellStability

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.OppositeCellTruncation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.IsAdmissibleZeta

theorem supported_in_smul_of_mul_le {L : Type*} [CompleteValuedLattice L] {y : Filtration2 L} {r R : ℝ} (hy : IsBoundedBy y r) (t : ℝ≥0)
    (hR : (t : ℝ) * r ≤ R) : (t • y).SupportedIn R := by
  have hw : y.SupportedIn r := by
    refine ⟨fun a ha => ?_, hy.2⟩
    exact top_unique (hy.1 ▸ y.anti ha)
  have hs := hw.smul t
  refine ⟨fun a ha => hs.low a (le_trans ha (neg_le_neg hR)), fun a ha => hs.high a (lt_of_le_of_lt hR ha)⟩

theorem dist_normalize_trunc_le_of_supported {K : Type} [Field K] {M : FiniteRankModel.{0} K} (hM : mass2 (M.Sub Unit) = 1)
    {x v : M.F} {R : ℕ} (hWitness : v.SupportedIn (R : ℝ)) {ε : ℝ} (hxv : dist x v ≤ ε) :
    dist (LocalModels.normalizeTrunc R x) x ≤ 1 + 2 * ε := by
  have hc : Filtration2.truncate2 (R : ℝ≥0) v = v := Filtration2.SupportedIn.truncate_eq_self (R := (R : ℝ≥0)) (by simpa using hWitness)
  have hlip : dist (Filtration2.truncate2 (R : ℝ≥0) x) v ≤ dist x v := by
    have := (Filtration2.lipschitz_truncate (L := M.Sub Unit) (R : ℝ≥0)).dist_le_mul x v
    rw [hc, NNReal.coe_one, one_mul] at this
    exact this
  have hTruncNormalizeDistLeOne : dist (Filtration2.truncate2 (R : ℝ≥0) x) (LocalModels.normalizeTrunc R x) ≤ 1 := by
    have := Filtration2.dist_discretize_le (L := M.Sub Unit) (θ := 0) one_pos (Filtration2.truncate2 (R : ℝ≥0) x)
    rw [hM, Real.sqrt_one, mul_one] at this
    simpa [LocalModels.normalizeTrunc] using this
  calc dist (LocalModels.normalizeTrunc R x) x ≤ dist (LocalModels.normalizeTrunc R x) (Filtration2.truncate2 (R : ℝ≥0) x) + dist (Filtration2.truncate2 (R : ℝ≥0) x) x :=
        dist_triangle _ _ _
    _ ≤ 1 + (dist (Filtration2.truncate2 (R : ℝ≥0) x) v + dist v x) := by
        rw [dist_comm]; exact add_le_add hTruncNormalizeDistLeOne (dist_triangle _ _ _)
    _ ≤ 1 + 2 * ε := by rw [dist_comm v x]; linarith

theorem two_mul_inv_cube_le_div_sq {T s : ℝ} (hT : 100 ≤ T) (hs : 0 ≤ s) : 2 * (s * (T ^ 3)⁻¹) ≤ s / T ^ 2 := by
  have hTPos : 0 < T := by linarith
  rw [div_eq_mul_inv, ← mul_assoc, mul_comm 2 s, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs
  rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, ← mul_assoc]
  have h2 : 0 < (T ^ 2)⁻¹ := by positivity
  have h1 : 2 * T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hTPos]; linarith
  nlinarith

theorem exists_opposite_cell_data_pow_error (hS : BandApproximantExists) (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z →
      ∃ D : LocalModels.Data2 w.A.M k, (∀ u, D.g u = shear6 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤
          1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
  obtain ⟨c₀, hc₀⟩ := oppositeCell_stable_under_modulus_change hS c₁
  refine ⟨c₀, fun c hc w sc g hR hG Pl Rest σ _ _ _ _ _ e st m l L q₀ N Q _ _ H hSetEq8 J k ν hν hH σ' _ R hR₁ _ Z hDataZ => ?_⟩
  have hz : ∀ u, dist (LocalModels.normalizeTrunc R (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z))
      (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ 1 + 2 * ((σ' : ℝ) * (sc.T ^ c₁)⁻¹) := by
    intro u
    obtain ⟨y, hy, hdy⟩ := (hc₀ c hc w sc g hR hG e st m l L q₀ N Q H hSetEq8 J (ν u) (hH u)).2.2.2.1 Z hDataZ
    refine dist_normalize_trunc_le_of_supported w.A.mass (v := σ' • y) (supported_in_smul_of_mul_le hy.range σ' ?_) ?_
    · have : (0 : ℝ) ≤ 2 := by norm_num
      linarith
    · rw [MetricCone.dist_smul_smul, dist_comm]
      exact mul_le_mul_of_nonneg_left hdy σ'.coe_nonneg
  refine ⟨{ g := fun u => shear6 (ν u)
            det := fun u => by simp [shear6, Matrix.det_fin_two]
            pairwise_first_rows_independent := fun u v huv => by
              have : (ν u : ℚ) ≠ ν v := by exact_mod_cast hν.ne huv
              simpa [shear6, eq_comm] using this
            z := fun u => LocalModels.normalizeTrunc R (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z)
            R := fun _ => R
            int := fun u => LocalModels.boundedBy_rounded_truncation R _ }, fun _ => rfl, fun _ => rfl, hz⟩

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2.OppositeCellTruncation

namespace ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.IsAdmissibleZeta

theorem exists_opposite_cell_data (hS : BandApproximantExists) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint),
    ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (Z : SampleDomain → Box N), Uniform2 Z →
      ∃ D : LocalModels.Data2 w.A.M k, (∀ u, D.g u = shear6 (ν u)) ∧ (∀ u, D.R u = R) ∧
        ∀ u, dist (D.z u) (σ' • (gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y Z) ≤ 2 + σ' / sc.T ^ 2 := by
  obtain ⟨c₀, hc₀⟩ := OppositeCellTruncation.exists_opposite_cell_data_pow_error hS 3
  refine ⟨c₀, fun c hc w sc g hR hG Pl Rest σ _ _ _ _ _ e st m l L q₀ N Q _ _ H hSetEq8 J k ν hν hH σ' h1 R hR₁ hR₂ Z hDataZ
    => ?_⟩
  obtain ⟨D, hg, hDSpec, hd⟩ := hc₀ c hc w sc g hR hG e st m l L q₀ N Q H hSetEq8 J ν hν hH σ' h1 R hR₁ hR₂ Z hDataZ
  have hSigmaEstimate := OppositeCellTruncation.two_mul_inv_cube_le_div_sq sc.hundred_le_T σ'.coe_nonneg
  exact ⟨D, hg, hDSpec, fun u => (hd u).trans (by linarith)⟩

end ZetaTheory.WeightedStepFiberCompatibility.ApproximationBounds2
