/- Reading edition
Rewrites fibre interpolation at integer labels as support fibre limits over embedded
projective points. Derives distance and norm bounds, equivariance under renamings, and
linearity in opposite directions for injective labels.
-/

module

public import P.PrimeCoordinates.S.SteppedTowerConstantsAndGeodesicMixingPart2
import P.PrimeCoordinates.S.SupportFiberLimitReparametrization

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

section CharPSection
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def integerPoints (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def extendByPoints (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem eval_int_eq_eval_lift (z : Fin k → M.F) (s : ℤ) :
    hDataZ p c z s = supportFiberLimit p (integerPoints K c) (extendByPoints c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem mem_int_image_iff {v : OnePoint K} :
    v ∈ integerPoints K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [integerPoints]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem lift_at_int_label (z : Fin k → M.F) (i : Fin k) :
    extendByPoints c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [extendByPoints, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem sum_integerPoints {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ integerPoints K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem eval_int_eq_of_agree {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    hDataZ p c z s = supportFiberLimit p (integerPoints K c) w ((s : K) : OnePoint K) :=
  (eval_int_eq_eval_lift p z s).trans <| supportFiberLimit_congr p _ _ _ _ fun v hWitness => by
    obtain ⟨i, rfl⟩ := mem_int_image_iff.1 hWitness
    rw [lift_at_int_label hc, h]

theorem dist_eval_int_le_sum (z z' : Fin k → M.F) (s : ℤ) :
    dist (hDataZ p c z s) (hDataZ p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [eval_int_eq_eval_lift p z s, eval_int_eq_eval_lift p z' s]
  exact (dist_supportFiberLimit_le p _ _ _ _).trans_eq (by simp only [sum_integerPoints hc, lift_at_int_label hc])

theorem norm_eval_int_le_sum (z : Fin k → M.F) (s : ℤ) : norm2 (hDataZ p c z s) ≤ ∑ v, norm2 (z v) := by
  rw [eval_int_eq_eval_lift p z s]
  exact (norm_supportFiberLimit_le p _ _ _).trans_eq (by simp only [sum_integerPoints hc, lift_at_int_label hc])

theorem eval_int_map {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ S : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit S) = FiniteRankModel.size2 S) (z : Fin k → M.F)
    (s : ℤ) : hDataZ p c (fun v => FiniteRankModel.mapFiltration φ hφ (z v)) s = FiniteRankModel.mapFiltration φ hφ (hDataZ p c z s) := by
  rw [eval_int_eq_eval_lift p z s, ← supportFiberLimit_map]
  exact eval_int_eq_of_agree p hc (fun i => congrArg (FiniteRankModel.mapFiltration φ hφ) (lift_at_int_label hc z i)) s

theorem eval_int_eq_generic_fiber (hM : M.mass2 = 1) (D : LocalModels.Data2 M k)
    (hg : ∀ v, D.g v = LocalModels.chartMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    hDataZ p c D.z s = (D.h hM).eval2 ((s : K), 1) :=
  supportFiberLimit_eq_filtration p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_int_image_iff)
    (fun v => by simp [LocalModels.Data2.ratio_scalar_descends, hg v, LocalModels.chartMatrix, LocalModels.point2]) fun v => (lift_at_int_label hc _ v).symm

theorem eval_int_add_common_opposite {a a' : M.F} (h : Filtration2.IsOpposite a a') {y : Fin k → M.F} (hy : ∀ v, Filtration2.CancelsOnSteps a a' (y v))
    (α : ℝ≥0) (s : ℤ) :
    hDataZ p c (fun v => y v ⊞₂ α • a) s = hDataZ p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  have hk : ∀ v ∈ integerPoints K c, Filtration2.CancelsOnSteps a a' (extendByPoints c y v) := fun v hWitness => by
    obtain ⟨i, rfl⟩ := mem_int_image_iff.1 hWitness
    rw [lift_at_int_label hc]; exact hy i
  refine (eval_int_eq_of_agree p hc (w := fun v => extendByPoints c y v ⊞₂ α • a) (fun i => by rw [lift_at_int_label hc])
    s).trans ((support_fiber_add_smul p _ _ _ h hk fun _ => α).trans ?_)
  rw [sum_integerPoints hc, ← eval_int_eq_eval_lift]; simp

end CharPSection

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ Δ : Type}
theorem smul_eval_int {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) (g : RenamingGroup)
    (z : Fin k → W.M.F) (s : ℤ) : g • hDataZ p c z s = hDataZ p c (fun v => g • z v) s :=
  (eval_int_map p hc (W.act.hom g) (W.hActDim g Unit) z s).symm

theorem fixed_by_stabilizer_eval_int {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {Z : SampleDomain → Γ}
    {z : Fin k → W.M.F} (hz : ∀ v, Invariant2 Z (z v)) (s : ℤ) : Invariant2 Z (hDataZ p c z s) :=
  fun g hg => (smul_eval_int hc g z s).trans (congrArg (hDataZ p c · s) (funext fun v => hz v g hg))

theorem injective_cast_zero_two_three (hp : 7 ≤ p) :
    Function.Injective fun i => ((sampleDegrees i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [sampleDegrees] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

variable [W.IsDense]
theorem eval_int_add_indep_partition [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : SampleDomain → Γ} {Z : SampleDomain → Δ}
    (hE : Uniform2 E) (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (α : ℝ≥0) (s : ℤ) :
    hDataZ p c (fun v => α • partitionValue W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • partitionValue W E ⊞₂ hDataZ p c y s := by
  obtain ⟨B, hB, hBound⟩ := Uniform2.exists_representative_of_blocks hE hi
  have hk : ∀ v, Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) (y v) := fun v => SignedDigitExpansion.cancelsOnSteps_of_adapted ((hy v).agreeOff hBound)
  have hswap : (fun v => α • partitionValue W E ⊞₂ y v) = fun v => y v ⊞₂ α • B.top W :=
    funext fun v => by rw [hB.top, box_comm]
  rw [hswap, box_comm _ (hDataZ p c y s), ← hB.top]; exact eval_int_add_common_opposite p hc B.of_equiv2 hk α s

end AuxiliaryTheory.PrimeCoordinates
