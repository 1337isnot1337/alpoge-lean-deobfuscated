/- Reading edition
Defines exact fibre laws and ε-approximate fibre laws for families indexed by the
projective line, and shows they pass to limits, persist under perturbation, shrink in
domain, and survive rescaling by p⁻ʲ.
-/

module
public import P.PrimeCoordinates.P.ProjectiveTripleCompatibilityDefs

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FibreSystem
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

variable {p}

private theorem nonpos_of_le_mul_all_pos {x c : ℝ} (h : ∀ ε > 0, x ≤ c * ε) : x ≤ 0 :=
  ge_of_tendsto (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) fun ε hε => h ε hε)

theorem FibreLaws.of_approx_forall_pos {L : OnePoint K → TriBits M} {Y : Set (TriBits M)} (h : ∀ ε > 0, PathApproximation p L Y ε) : FibreLaws p L Y :=
  ⟨fun C y hy ω w hw s => dist_le_zero.1 (nonpos_of_le_mul_all_pos fun ε hε => (h ε hε).fibre C y hy ω w hw s),
    fun y hy s s' hs => abs_nonpos_iff.1 (nonpos_of_le_mul_all_pos fun ε hε => (h ε hε).par y hy s s' hs)⟩

theorem FibreLaws.approx {L L' : OnePoint K → TriBits M} {Y : Set (TriBits M)} {ε : ℝ} (h : FibreLaws p L' Y)
    (controlled_approx_of_same_point : ∀ s, dist (L' (embed2 p s)) (L (embed2 p s)) ≤ ε) : PathApproximation p L Y ε := by
  have step (a : ℝ≥0) z t : dist (a • L' (embed2 p t) ⊞₂ z) (a • L (embed2 p t) ⊞₂ z) ≤ a * ε := by
    refine (MetricCone.dist_box_eq_of_compatible _ z _ z).trans ?_
    rw [dist_self, add_zero, MetricCone.dist_smul_smul]
    gcongr
    exact controlled_approx_of_same_point t
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · rw [add_mul]
    refine (dist_triangle_left _ _ (supportFiberLimit p (C.map (embed2 p)) (fun v => w v • L' v ⊞₂ y v) (embed2 p s))).trans
      (add_le_add ((dist_supportFiberLimit_le p _ _ _ _).trans ?_) ?_)
    · rw [Finset.sum_map, Finset.sum_mul]
      gcongr with v hWitness
      simpa [hw v hWitness] using step _ _ v
    · rw [h.fibre C y hy ω w hw s]
      exact step _ _ _
  · have a t : |pairing2 y (L' (embed2 p t)) - pairing2 y (L (embed2 p t))| ≤ norm2 y * ε :=
      (abs_inner_sub_le_norm_mul_dist _ _ _).trans (mul_le_mul_of_nonneg_left (controlled_approx_of_same_point t) (normOf_nonneg y))
    have e : _ + _ = (0 : ℝ) := h.par y hy s s' hs
    rw [abs_le]
    constructor <;> linarith [abs_le.1 (a s), abs_le.1 (a s')]

theorem PathApproximation.map_hom {M' : FiniteRankModel.{0} K} {φ : M.toSubmoduleModel.Hom M'.toSubmoduleModel}
    {hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := M') (φ.app Unit A) = FiniteRankModel.size2 A} {L : OnePoint K → TriBits M} {Y : Set (TriBits M)}
    {ε : ℝ} (h : PathApproximation p (fun v => FiniteRankModel.mapFiltration φ hφ (L v)) (FiniteRankModel.mapFiltration φ hφ '' Y) ε) : PathApproximation p L Y ε := by
  have iso := FiniteRankModel.isometry_isoTransfer φ hφ
  have hn y : norm2 (FiniteRankModel.mapFiltration φ hφ y) = norm2 y := by
    simpa [norm2, FiniteRankModel.isoTransfer_zero] using iso.dist_eq y 0
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => ?_⟩
  · simpa only [← FiniteRankModel.isoTransfer_smul, ← FiniteRankModel.isoTransfer_add, supportFiberLimit_map, iso.dist_eq] using
      h.fibre C (fun v => FiniteRankModel.mapFiltration φ hφ (y v)) (fun v hWitness => ⟨_, hy v hWitness, rfl⟩) ω w hw s
  · simpa only [FiniteRankModel.inner_isoTransfer, hn] using h.par _ ⟨y, hy, rfl⟩ s s' hs

theorem FibreLaws.mono {L : OnePoint K → TriBits M} {Y Y' : Set (TriBits M)} (h : FibreLaws p L Y) (le : Y' ⊆ Y) : FibreLaws p L Y' :=
  ⟨fun C y hy => h.fibre C y fun v hWitness => le (hy v hWitness), fun y hy => h.par y (le hy)⟩

omit [Algebra (ZMod p) K] [CharP K p] [IsAlgClosed K] in
theorem totalWeight_scale_pow (C : Finset (OnePoint (ZMod p))) (ω : OnePoint (ZMod p) → ℝ≥0) (j : ℕ) :
    limitDensity C (fun v => p ^ j * ω v) = p ^ j * limitDensity C ω ∧
      (0 < limitDensity C ω → limitSlopeMap C (fun v => p ^ j * ω v) = limitSlopeMap C ω) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := (Fact.out : p.Prime).pos
    simp only [pow_succ', mul_assoc]
    obtain ⟨m₁, m₂⟩ := limitDensity_mul_prime (p := p) C fun v => (p : ℝ≥0) ^ j * ω v
    refine ⟨by rw [m₁, ih.1], fun pos => ?_⟩
    rw [m₂ (ih.1 ▸ by positivity), ih.2 pos]

theorem FibreLaws.smul_inv_prime_pow {L : OnePoint K → TriBits M} {Y : Set (TriBits M)} (h : FibreLaws p L Y) (j : ℕ) :
    FibreLaws p (fun v => ((p : ℝ≥0) ^ j)⁻¹ • L v) Y := by
  set c : ℝ≥0 := ((p : ℝ≥0) ^ j)⁻¹
  have hp : (p : ℝ≥0) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  refine ⟨fun C y hy ω w hw s => ?_, fun y hy s s' hs => (h.par y hy s s' hs).smul_left2 c⟩
  obtain ⟨d, f⟩ := totalWeight_scale_pow (p := p) C (fun v => c * ω v) j
  rw [show (fun v => (p : ℝ≥0) ^ j * (c * ω v)) = ω from funext fun v => mul_inv_cancel_left₀ hp _] at d f
  simp only [smul_smul]
  rw [h.fibre C y hy (fun v => c * ω v) (fun v => w v * c) (fun v hWitness => by rw [hw v hWitness, mul_comm]) s]
  rcases eq_zero_or_pos (limitDensity C fun v => c * ω v) with z | pos
  · simp [z, d]
  · rw [d, f pos, mul_right_comm, mul_inv_cancel₀ hp, one_mul]
end AuxiliaryTheory.PrimeCoordinates.FibreSystem
