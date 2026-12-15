/- Reading edition
Defines exact and ε-approximate fibre laws for families over the projective line, showing
approximations for every ε give exact laws, and that laws persist under perturbation,
restriction and power rescaling.
-/

module

public import P.PrimeCoordinates.P.PrimeProjectiveTripleConditions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreLawApproximation
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

structure FibreLaws (L : OnePoint K → TriBits M) (Y : Set (TriBits M)) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → TriBits M), (∀ v ∈ C, y (embed2 p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (embed2 p v) = ω v) → ∀ s,
      supportFiberLimit p (C.map (embed2 p)) (fun v => w v • L v ⊞₂ y v) (embed2 p s) =
        limitDensity C ω • L (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s)
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → Orthogonal2 (L (embed2 p s)) (L (embed2 p s')) y

structure PathApproximation (L : OnePoint K → TriBits M) (Y : Set (TriBits M)) (ε : ℝ) : Prop where
  fibre : ∀ (C : Finset (OnePoint (ZMod p))) (y : OnePoint K → TriBits M), (∀ v ∈ C, y (embed2 p v) ∈ Y) →
    ∀ (ω : OnePoint (ZMod p) → ℝ≥0) (w : OnePoint K → ℝ≥0), (∀ v ∈ C, w (embed2 p v) = ω v) → ∀ s,
      dist (supportFiberLimit p (C.map (embed2 p)) (fun v => w v • L v ⊞₂ y v) (embed2 p s))
        (limitDensity C ω • L (embed2 p (limitSlopeMap C ω s)) ⊞₂ supportFiberLimit p (C.map (embed2 p)) y (embed2 p s)) ≤
        (∑ v ∈ C, (ω v : ℝ) + limitDensity C ω) * ε
  par : ∀ y ∈ Y, ∀ s s', s ≠ s' → |pairing2 y (L (embed2 p s)) + pairing2 y (L (embed2 p s'))| ≤ 2 * norm2 y * ε

private theorem le_zero_of_le_mul_glb {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 := by
  have lim : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)

variable {p}
theorem FibreLaws.of_double_exp_approx {L : OnePoint K → TriBits M} {Y : Set (TriBits M)} (h : ∀ ε > 0, PathApproximation p L Y ε) : FibreLaws p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (le_zero_of_le_mul_glb fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' ne => abs_nonpos_iff.1 (le_zero_of_le_mul_glb fun ε hε => (h ε hε).par y hy s s' ne)⟩

theorem FibreLaws.approx {L L' : OnePoint K → TriBits M} {Y : Set (TriBits M)} {ε : ℝ} (h : FibreLaws p L' Y)
    (controlled_approx_of_same_point : ∀ s, dist (L' (embed2 p s)) (L (embed2 p s)) ≤ ε) : PathApproximation p L Y ε where
  fibre C y hy ω w hw s := by
    have box : ∀ (a : ℝ≥0) v z, dist (a • L' (embed2 p v) ⊞₂ z) (a • L (embed2 p v) ⊞₂ z) ≤ a * ε := fun a v z =>
      (dist_box_eq_of_compatible _ _ _ _).trans (by rw [dist_self, add_zero, MetricCone.dist_smul_smul]; gcongr; exact controlled_approx_of_same_point v)
    have profile_le_add_abs := dist_supportFiberLimit_le p (C.map (embed2 p)) (fun v => w v • L' v ⊞₂ y v) (fun v => w v • L v ⊞₂ y v) (embed2 p s)
    rw [Finset.sum_map, h.fibre C y hy ω w hw s] at profile_le_add_abs
    refine (dist_triangle_left _ _ _).trans (add_le_add (profile_le_add_abs.trans ?_) (box _ _ _) |>.trans_eq (add_mul _ _ _).symm)
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun v hWitness => hw v hWitness ▸ box _ _ _
  par y hy s s' ne := by
    have profile_le_add_abs : ∀ v, |pairing2 y (L' (embed2 p v)) - pairing2 y (L (embed2 p v))| ≤ norm2 y * ε := fun v =>
      (abs_inner_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul_of_nonneg_left (controlled_approx_of_same_point v) (normOf_nonneg y))
    have zero : pairing2 y (L' (embed2 p s)) + pairing2 y (L' (embed2 p s')) = 0 := h.par y hy s s' ne
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (profile_le_add_abs s), abs_le.1 (profile_le_add_abs s')]

theorem PathApproximation.map_hom {M' : FiniteRankModel.{0} K} {φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel}
    {hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A} {L : OnePoint K → TriBits M} {Y : Set (TriBits M)}
    {ε : ℝ} (h : PathApproximation p (fun v => FiniteRankModel.mapFiltration φ hφ (L v)) (FiniteRankModel.mapFiltration φ hφ '' Y) ε) : PathApproximation p L Y ε where
  fibre C y hy ω w hw s := by
    rw [← (FiniteRankModel.isometry_isoTransfer φ hφ).dist_eq]
    simp only [← supportFiberLimit_map, FiniteRankModel.isoTransfer_add, FiniteRankModel.isoTransfer_smul]
    exact h.fibre C _ (fun v hWitness => ⟨_, hy v hWitness, rfl⟩) ω w hw s
  par y hy s s' ne := by
    have := h.par _ ⟨y, hy, rfl⟩ s s' ne
    rwa [FiniteRankModel.inner_isoTransfer, FiniteRankModel.inner_isoTransfer, norm2, ← FiniteRankModel.isoTransfer_zero φ hφ, (FiniteRankModel.isometry_isoTransfer φ hφ).dist_eq] at this

theorem FibreLaws.mono {L : OnePoint K → TriBits M} {Y Y' : Set (TriBits M)} (h : FibreLaws p L Y) (le : Y' ⊆ Y) : FibreLaws p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v hWitness => le (hy v hWitness), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem totalWeight_scale_pow (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    limitDensity C (fun v => p ^ j * ω v) = p ^ j * limitDensity C ω ∧
      (0 < limitDensity C ω → limitSlopeMap C (fun v => p ^ j * ω v) = limitSlopeMap C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨importedHeightGapProof, line⟩ := limitDensity_mul_prime C fun v => p ^ j * ω v
    simp only [pow_succ', mul_assoc]
    refine ⟨by rw [importedHeightGapProof, ih.1], fun pos => (line ?_).trans (ih.2 pos)⟩
    rw [ih.1]
    exact mul_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) j) pos

theorem FibreLaws.scale_inv_pow {L : OnePoint K → TriBits M} {Y : Set (TriBits M)} (h : FibreLaws p L Y) (j : ℕ) :
    FibreLaws p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y where
  fibre C y hy ω w hw s := by
    have ne : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    obtain ⟨importedHeightGapProof, line⟩ := totalWeight_scale_pow C (fun v => ω v * ((p : ℝ≥0) ^ j)⁻¹) j
    simp only [mul_comm (ω _), mul_inv_cancel_left₀ ne] at importedHeightGapProof line
    simp only [smul_smul, mul_comm (w _)]
    rw [h.fibre C y hy (fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) _ (fun v hWitness => by rw [hw v hWitness]) s, importedHeightGapProof, mul_comm (_ ^ j),
      mul_inv_cancel_right₀ ne]
    rcases eq_zero_or_pos (limitDensity C fun v => ((p : ℝ≥0) ^ j)⁻¹ * ω v) with zero | pos
    · rw [zero, MetricCone.zero_smul2, MetricCone.zero_smul2]
    · rw [line pos]
  par y hy s s' ne := (h.par y hy s s' ne).smul_left2 _
end AuxiliaryTheory.PrimeCoordinates.FibreLawApproximation
