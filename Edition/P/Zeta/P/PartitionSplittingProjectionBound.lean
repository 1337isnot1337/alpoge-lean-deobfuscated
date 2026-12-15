/- Reading edition
Shows norms are invariant under the renaming action, splits a partition element along a
refined key into a pair part plus a remainder, and bounds a projected distance by inner
products.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.PartitionSplitting

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem normFromZero_group_smul (g : RenamingGroup) (x : W.M.F) : norm2 (g • x) = norm2 x := by
  unfold norm2
  conv_lhs => rw [← action_zero (X := W.M.F) g]
  exact dist_smul g x 0

theorem partitionElement_pair_decomp {A : SampleDomain → Γ} {A₀ : SampleDomain → Δ} (hu : Uniform2 (pair2 A A₀)) :
    ∃ N : W.M.F, partitionValue W A = partitionValue W (pair2 A A₀) ⊞₂ N ∧ norm2 N = norm2 (partitionValue W A₀) := by
  obtain ⟨B, hB⟩ := Uniform2.exists_signed_digit_expansion2 hu
  obtain ⟨B₁, B₂, hS, h1, h2⟩ := SignedDigitExpansion.exists_splitting_of_ker_le_range hB hu
  obtain ⟨g, I₁, I₂, hd, v1, _c1, v2, c2, v, _c⟩ := hS
  have e1 : partitionValue W A = g • partitionValue W (restrictTo I₁) := by
    rw [← h1.top, ← SignedDigitExpansion.decomposition_eq (W := W) (⟨g, I₁⟩ : SignedDigitExpansion)]
    unfold SignedDigitExpansion.top; rw [v1]
  have e2 : partitionValue W A₀ = g • partitionValue W (restrictTo I₂) := by
    rw [← h2.top, ← SignedDigitExpansion.decomposition_eq (W := W) (⟨g, I₂⟩ : SignedDigitExpansion)]
    unfold SignedDigitExpansion.top; rw [v2]
  have e : partitionValue W (pair2 A A₀) = g • partitionValue W (restrictTo (I₁ ∪ I₂)) := by
    rw [← hB.top, ← SignedDigitExpansion.decomposition_eq (W := W) (⟨g, I₁ ∪ I₂⟩ : SignedDigitExpansion)]
    unfold SignedDigitExpansion.top; rw [v]
  refine ⟨g • indexElement W I₂, ?_, ?_⟩
  · rw [e1, e, ← smul_box2, ← decomposition_eq hd]
  · rw [normFromZero_group_smul, e2, normFromZero_group_smul]
    have h1 := (indexElement_moments_and_norm_sq (W := W) I₂).2
    have h2 := normFromZero_partitionElement_sq (W := W) (loc_restrict I₂)
    exact (sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _)).1 (h1.trans h2.symm)

theorem dist_proj_sq_le_gram {A : SampleDomain → Γ} {A₀ : SampleDomain → Δ} (hu : Uniform2 (pair2 A A₀)) (G : W.M.F) {ρ : ℝ≥0}
    (hρ : 0 < ρ) :
    dist (stabilizerProj A (G ⊞₂ ρ • partitionValue W A₀)) (partitionValue W A) ^ 2 ≤
      norm2 G ^ 2 + norm2 (partitionValue W A) ^ 2 - 2 * (pairing2 G (partitionValue W (pair2 A A₀)) - pairing2 G (partitionValue W A₀)) + norm2 G ^ 2 / ρ := by
  obtain ⟨hA, hA₀, hi⟩ := nondegenerate_pair_iff.1 hu
  have hl : Loc A := hA.1
  have hl₀ : Loc A₀ := hA₀.1
  obtain ⟨N, hN, hNSpec⟩ := partitionElement_pair_decomp (W := W) hu
  obtain ⟨hP, hP0⟩ := partitionElement_pair_of_indep (W := W) hi
  set F₀ := partitionValue W A₀ with hF₀
  set z := G ⊞₂ ρ • F₀ with hz
  have hc := stabilizer_fixed_closed_subcone (X := W.M.F) A
  have hcc := IsBoxCone.closed_convex_nonempty hc.1 hc.2
  have hpr : ∀ u, stabilizerProj A u = proj {y : W.M.F | Invariant2 A y} u := fun u => rfl
  have hfix : Invariant2 A₀ (ρ • F₀) := fun g hg => by
    rw [smul_nnreal_comm, partitionElement_fixedByStabilizer hl₀ g hg]
  have h0 : stabilizerProj A (0 ⊞₂ ρ • F₀) = 0 := by
    rw [zero_box, stabilizer_proj_eq_fixed_of_indep hi hfix]
    exact (fixed_polar_iff_fixed_proj_eq_zero _).1 (InFixedPolar.smul (polar_partitionElement hl₀) ρ)
  have hy : norm2 (stabilizerProj A z) ≤ norm2 G := by
    have h1 := (lipschitz_proj hcc).dist_le_mul z (0 ⊞₂ ρ • F₀)
    rw [← hpr, ← hpr, h0] at h1
    have h2 := dist_box_eq_of_compatible G (ρ • F₀) 0 (ρ • F₀)
    rw [dist_self, add_zero] at h2
    unfold norm2
    simp only [NNReal.coe_one, one_mul] at h1
    exact h1.trans h2
  have hGramPairEqNormSq : pairing2 (partitionValue W (pair2 A A₀)) F₀ = norm2 F₀ ^ 2 := by
    have h3 : pairing2 F₀ (partitionValue W A) = 0 := by rw [inner_comm]; exact hP0
    rw [hP, inner_comm, box_comm, show pairing2 F₀ (F₀ ⊞₂ partitionValue W A) = (norm2 F₀ ^ 2 + norm2 (F₀ ⊞₂ partitionValue W A) ^ 2 -
      dist F₀ (F₀ ⊞₂ partitionValue W A) ^ 2) / 2 from rfl, normOf_box_sq, h3, dist_self_box]
    ring
  have hGramPairLower : pairing2 G (partitionValue W (pair2 A A₀)) + ρ * norm2 F₀ ^ 2 ≤ pairing2 z (partitionValue W (pair2 A A₀)) := by
    have h := inner_box_left_of_compatible (partitionValue W (pair2 A A₀)) G (ρ • F₀)
    rw [inner_smul_right2, hGramPairEqNormSq] at h
    rw [inner_comm z, inner_comm G]; exact h
  set g := norm2 G with hg
  set s := norm2 F₀ with hs
  set i := pairing2 G F₀ with hi'
  have hg0 : 0 ≤ g := normOf_nonneg _
  have hs0 : 0 ≤ s := normOf_nonneg _
  have hRhoPos : (0 : ℝ) < ρ := hρ
  have hig : |i| ≤ g * s := abs_inner_le_norm_mul_norm _ _
  have hz2 : norm2 z ^ 2 = g ^ 2 + ρ ^ 2 * s ^ 2 + 2 * ρ * i := by
    rw [hz, normOf_box_sq, normOf_smul, inner_smul_right2]; ring
  set t := g ^ 2 / (2 * ρ) with ht
  have hTMulTwoRhoEqGSq : t * (2 * ρ) = g ^ 2 := by rw [ht]; field_simp
  have hTNonneg : 0 ≤ t := by positivity
  have hQuadraticNonneg : 0 ≤ ρ * s ^ 2 + i + t := by
    have hNegGSLeI : -(g * s) ≤ i := (abs_le.1 hig).1
    nlinarith [sq_nonneg ((ρ : ℝ) * s - g), mul_pos hRhoPos hRhoPos]
  have hzs : norm2 z * s ≤ ρ * s ^ 2 + i + t := by
    have hsq : (norm2 z * s) ^ 2 ≤ (ρ * s ^ 2 + i + t) ^ 2 := by
      have : (ρ * s ^ 2 + i + t) ^ 2 - (norm2 z * s) ^ 2 = (i + t) ^ 2 := by
        rw [mul_pow, hz2]; nlinarith [hTMulTwoRhoEqGSq]
      nlinarith [sq_nonneg (i + t)]
    nlinarith [normOf_nonneg z, sq_nonneg (norm2 z * s - (ρ * s ^ 2 + i + t)), mul_nonneg (normOf_nonneg z) hs0]
  have hGramZNLower : -(ρ * s ^ 2 + i + t) ≤ pairing2 z N := by
    have h := abs_inner_le_norm_mul_norm z N
    rw [hNSpec] at h
    linarith [(abs_le.1 h).1]
  have hGramZPartitionLower : pairing2 G (partitionValue W (pair2 A A₀)) - i - t ≤ pairing2 z (partitionValue W A) := by
    have h := inner_box_left_of_compatible z (partitionValue W (pair2 A A₀)) N
    rw [← hN] at h
    linarith
  have hpc := (subcone_projection_estimates hc.1 hc.2 z).2.2.2.2 (partitionValue W A) (partitionElement_fixedByStabilizer hl)
  rw [← hpr, dist_comm] at hpc
  have hy2 : norm2 (stabilizerProj A z) ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) hy 2
  have hGSqDivRhoEqTwoT : g ^ 2 / ρ = 2 * t := by rw [ht]; field_simp
  rw [hGSqDivRhoEqTwoT]
  nlinarith [hpc, hy2, hGramZPartitionLower]

end ZetaTheory.Filter.PartitionSplitting
