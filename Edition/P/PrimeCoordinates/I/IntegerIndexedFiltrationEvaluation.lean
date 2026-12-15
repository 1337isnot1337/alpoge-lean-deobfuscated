/- Reading edition
Relates evaluation at integer labels to projective evaluation and derives distance bounds,
equivariance, stabilizer invariance, and formulas for adding common filtration terms.
-/

module

public import P.PrimeCoordinates.T.TowerInterpolationConstants
import P.PrimeCoordinates.S.SupportFiberLimitAdditivity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

section FurtherProperties
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def threeBranchMatrices (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def to_classWord (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem eval_int_eq_eval_lift (z : Fin k → M.F) (s : ℤ) :
    hDataZ p c z s = supportFiberLimit p (threeBranchMatrices K c) (to_classWord c z) ((s : K) : OnePoint K) := rfl
omit [Infinite K] in
private theorem mem_int_image_iff {v : OnePoint K} : v ∈ threeBranchMatrices K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [threeBranchMatrices]

variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem lift_at_int_label (z : Fin k → M.F) (i : Fin k) : to_classWord c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [to_classWord, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]
omit [Infinite K] in
private theorem sum_image_univ_of_injective {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ threeBranchMatrices K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)
private theorem eval_int_eq_of_agree {z : Fin k → M.F} {w : OnePoint K → M.F} (h : ∀ i, w ((c i : K) : OnePoint K) = z i)
    (s : ℤ) : hDataZ p c z s = supportFiberLimit p (threeBranchMatrices K c) w ((s : K) : OnePoint K) := by
  refine supportFiberLimit_congr p _ _ _ _ fun v hWitness => ?_
  obtain ⟨i, rfl⟩ := mem_int_image_iff.1 hWitness
  exact (lift_at_int_label hc z i).trans (h i).symm

theorem dist_eval_int_le_sum (z z' : Fin k → M.F) (s : ℤ) : dist (hDataZ p c z s) (hDataZ p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  refine (dist_supportFiberLimit_le p (threeBranchMatrices K c) (to_classWord c z) (to_classWord c z') _).trans_eq ?_
  simp only [sum_image_univ_of_injective hc, lift_at_int_label hc]
theorem norm_eval_int_le_sum (z : Fin k → M.F) (s : ℤ) : norm2 (hDataZ p c z s) ≤ ∑ v, norm2 (z v) := by
  refine (norm_supportFiberLimit_le p (threeBranchMatrices K c) (to_classWord c z) _).trans_eq ?_
  simp only [sum_image_univ_of_injective hc, lift_at_int_label hc]
theorem eval_int_map {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ S : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit S) = FiniteRankModel.size2 S) (z : Fin k → M.F) (s : ℤ) :
    hDataZ p c (fun v => FiniteRankModel.mapFiltration φ hφ (z v)) s = FiniteRankModel.mapFiltration φ hφ (hDataZ p c z s) := by
  rw [eval_int_eq_of_agree p hc (w := fun v => FiniteRankModel.mapFiltration φ hφ (to_classWord c z v)) fun i => by rw [lift_at_int_label hc]]
  exact supportFiberLimit_map p _ _ _ φ hφ
theorem eval_int_eq_generic_fiber (hM : M.mass2 = 1) (D : LocalModels.Data2 M k) (hg : ∀ v, D.g v = LocalModels.chartMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    hDataZ p c D.z s = (D.h hM).eval2 ((s : K), 1) :=
  supportFiberLimit_eq_filtration p (threeBranchMatrices K c) (to_classWord c D.z) _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_int_image_iff)
    (fun v => by simp [LocalModels.Data2.ratio_scalar_descends, hg, LocalModels.chartMatrix, LocalModels.point2]) fun v => (lift_at_int_label hc _ v).symm
theorem eval_int_add_common_opposite {a a' : M.F} (h : Filtration2.IsOpposite a a') {y : Fin k → M.F} (hy : ∀ v, Filtration2.CancelsOnSteps a a' (y v)) (α : ℝ≥0)
    (s : ℤ) : hDataZ p c (fun v => y v ⊞₂ α • a) s = hDataZ p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  rw [eval_int_eq_of_agree p hc (w := fun v => to_classWord c y v ⊞₂ α • a) fun i => by rw [lift_at_int_label hc],
    support_fiber_add_smul p _ _ _ h (fun v hWitness => ?_) fun _ => α, sum_image_univ_of_injective hc, eval_int_eq_eval_lift]
  · simp
  · obtain ⟨i, rfl⟩ := mem_int_image_iff.1 hWitness
    rw [lift_at_int_label hc]
    exact hy i
end FurtherProperties

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ Δ : Type}
theorem smul_eval_int {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    (g : RenamingGroup) (z : Fin k → W.M.F) (s : ℤ) : g • hDataZ p c z s = hDataZ p c (fun v => g • z v) s :=
  (eval_int_map p hc (W.act.hom g) (W.hActDim g Unit) z s).symm
theorem fixed_by_stabilizer_eval_int {k : ℕ} {c : Fin k → ℤ} (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p)))
    {Z : SampleDomain → Γ} {z : Fin k → W.M.F} (hz : ∀ v, Invariant2 Z (z v)) (s : ℤ) : Invariant2 Z (hDataZ p c z s) := fun g hg => by
  rw [smul_eval_int hc]
  exact congrArg (hDataZ p c · s) (funext fun v => hz v g hg)
theorem injective_cast_zero_two_three (hp : 7 ≤ p) : Function.Injective fun i => ((sampleDegrees i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i i' h
  have lt : ∀ i, sampleDegrees i ∈ Set.Iio p := fun i => by
    have : sampleDegrees i ≤ 3 := by revert i; decide
    exact Set.mem_Iio.2 (by omega)
  have inj : Function.Injective sampleDegrees := by decide
  simp only [Int.cast_natCast] at h
  exact inj (CharP.natCast_injOn_Iio (AlgebraicClosure (ZMod p)) p (lt i) (lt i') h)
variable [W.IsDense]
theorem eval_int_add_indep_partition [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E)
    (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (α : ℝ≥0) (s : ℤ) :
    hDataZ p c (fun v => α • partitionValue W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • partitionValue W E ⊞₂ hDataZ p c y s := by
  obtain ⟨B, hB, hZ'⟩ := hE.exists_representative_of_blocks hi
  simp only [← hB.top, box_comm (_ • B.top W)]
  exact eval_int_add_common_opposite p hc B.of_equiv2 (fun v => SignedDigitExpansion.cancelsOnSteps_of_adapted ((hy v).agreeOff hZ')) α s

end AuxiliaryTheory.PrimeCoordinates
