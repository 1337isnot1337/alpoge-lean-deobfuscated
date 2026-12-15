/- Reading edition
Expresses interpolation at integer points through a one-point-compactified field, then
proves Lipschitz and norm bounds, group equivariance, stabilizer invariance and
additivity, plus injectivity of the sample degrees 0, 2, 3 when p ≥ 7.
-/

module

public import P.AuxiliaryBounds.T.TowerConstantsAndTransferSites
import P.PrimeCoordinates.S.SupportFiberLimitReparametrization

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
export _root_.AuxiliaryTheory.PrimeCoordinates.Uniform2 (exists_representative_of_blocks)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (supportFiberLimit_eq_filtration norm_supportFiberLimit_le)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

section CharPSection
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p] {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def integerNodes (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)
open Classical in
private def extendNodeValues (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0
private theorem fibre_interp_int_eq_support_fiber_limit (z : Fin k → M.F) (s : ℤ) :
    hDataZ p c z s = supportFiberLimit p (integerNodes K c) (extendNodeValues c z) ((s : K) : OnePoint K) := rfl

omit [Infinite K] in
private theorem mem_integer_nodes_iff {v : OnePoint K} :
    v ∈ integerNodes K c ↔ ∃ i, ((c i : K) : OnePoint K) = v := by simp [integerNodes]
variable (hc : Function.Injective fun i => (c i : K))
include hc
omit [Infinite K] in
private theorem extend_node_values_at_node (z : Fin k → M.F) (i : Fin k) :
    extendNodeValues c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [extendNodeValues, dite_eq_left_of_eq_true (eq_true h)]
  exact congrArg z (hc (OnePoint.coe_injective h.choose_spec))
omit [Infinite K] in
open Classical in
private theorem sum_integer_nodes {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ integerNodes K c, f v = ∑ i, f ((c i : K) : OnePoint K) :=
  Finset.sum_image fun _ _ _ _ h => hc (OnePoint.coe_injective h)
private theorem fibre_interp_int_eq_limit_of_agree {z : Fin k → M.F} {w : OnePoint K → M.F}
    (h : ∀ i, w ((c i : K) : OnePoint K) = z i) (s : ℤ) :
    hDataZ p c z s = supportFiberLimit p (integerNodes K c) w ((s : K) : OnePoint K) :=
  (fibre_interp_int_eq_support_fiber_limit p z s).trans <| supportFiberLimit_congr p _ _ _ _ fun v hWitness => by
    obtain ⟨i, rfl⟩ := mem_integer_nodes_iff.1 hWitness
    rw [extend_node_values_at_node hc, h]

theorem dist_fibre_interp_int_le_sum (z z' : Fin k → M.F) (s : ℤ) :
    dist (hDataZ p c z s) (hDataZ p c z' s) ≤ ∑ v, dist (z v) (z' v) := by
  rw [fibre_interp_int_eq_support_fiber_limit p z s, fibre_interp_int_eq_support_fiber_limit p z' s]
  exact (dist_supportFiberLimit_le p _ _ _ _).trans_eq (by simp only [sum_integer_nodes hc, extend_node_values_at_node hc])

theorem norm_fibre_interp_int_le_sum (z : Fin k → M.F) (s : ℤ) : norm2 (hDataZ p c z s) ≤ ∑ v, norm2 (z v) := by
  rw [fibre_interp_int_eq_support_fiber_limit p z s]
  exact (norm_supportFiberLimit_le p _ _ _).trans_eq (by simp only [sum_integer_nodes hc, extend_node_values_at_node hc])

theorem map_filtration_of_dim_preserving {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ S : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit S) = FiniteRankModel.size2 S) (z : Fin k → M.F)
    (s : ℤ) : hDataZ p c (fun v => FiniteRankModel.mapFiltration φ hφ (z v)) s = FiniteRankModel.mapFiltration φ hφ (hDataZ p c z s) := by
  rw [fibre_interp_int_eq_support_fiber_limit p z s, ← supportFiberLimit_map]
  exact fibre_interp_int_eq_limit_of_agree p hc (fun i => congrArg (FiniteRankModel.mapFiltration φ hφ) (extend_node_values_at_node hc z i)) s

theorem fibre_interp_int_eq_generic_fiber (hM : M.mass2 = 1) (D : LocalModels.Data2 M k)
    (hg : ∀ v, D.g v = LocalModels.chartMatrix ((c v : K) : OnePoint K)) (s : ℤ) :
    hDataZ p c D.z s = (D.h hM).eval2 ((s : K), 1) :=
  supportFiberLimit_eq_filtration p _ _ _ D (fun i => ((c i : K) : OnePoint K)) (fun _ => mem_integer_nodes_iff)
    (fun v => by simp [LocalModels.Data2.ratio_scalar_descends, hg v, LocalModels.chartMatrix, LocalModels.point2]) fun v => (extend_node_values_at_node hc _ v).symm

theorem fibre_interp_int_add_smul_of_cancels {a a' : M.F} (h : Filtration2.IsOpposite a a') {y : Fin k → M.F} (hy : ∀ v, Filtration2.CancelsOnSteps a a' (y v))
    (α : ℝ≥0) (s : ℤ) :
    hDataZ p c (fun v => y v ⊞₂ α • a) s = hDataZ p c y s ⊞₂ ((k : ℝ≥0) * α) • a := by
  have hk : ∀ v ∈ integerNodes K c, Filtration2.CancelsOnSteps a a' (extendNodeValues c y v) := fun v hWitness => by
    obtain ⟨i, rfl⟩ := mem_integer_nodes_iff.1 hWitness
    rw [extend_node_values_at_node hc]; exact hy i
  refine (fibre_interp_int_eq_limit_of_agree p hc (w := fun v => extendNodeValues c y v ⊞₂ α • a) (fun i => by rw [extend_node_values_at_node hc])
    s).trans ((support_fiber_add_smul p _ _ _ h hk fun _ => α).trans ?_)
  rw [sum_integer_nodes hc, ← fibre_interp_int_eq_support_fiber_limit]; simp

end CharPSection

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ Δ : Type}
theorem smul_fibre_interp_int {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) (g : RenamingGroup)
    (z : Fin k → W.M.F) (s : ℤ) : g • hDataZ p c z s = hDataZ p c (fun v => g • z v) s :=
  (map_filtration_of_dim_preserving p hc (W.act.hom g) (W.hActDim g Unit) z s).symm

theorem fixed_by_stabilizer_fibre_interp_int {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {Z : SampleDomain → Γ}
    {z : Fin k → W.M.F} (hz : ∀ v, Invariant2 Z (z v)) (s : ℤ) : Invariant2 Z (hDataZ p c z s) :=
  fun g hg => (smul_fibre_interp_int hc g z s).trans (congrArg (hDataZ p c · s) (funext fun v => hz v g hg))

theorem injective_cast_interpolation_nodes (hp : 7 ≤ p) :
    Function.Injective fun i => ((interpolationNodes i : ℤ) : AlgebraicClosure (ZMod p)) := by
  intro i j h
  have hd := Int.natAbs_dvd_natAbs.2 ((CharP.intCast_eq_intCast _ p).1 h).dvd
  fin_cases i <;> fin_cases j <;> simp [interpolationNodes] at hd ⊢ <;>
    (try have := Nat.le_of_dvd (by omega) hd) <;> omega

variable [W.IsDense]
theorem fibre_interp_int_smul_partition_add [Fintype Γ] {k : ℕ} {c : Fin k → ℤ}
    (hc : Function.Injective fun i => (c i : AlgebraicClosure (ZMod p))) {E : SampleDomain → Γ} {Z : SampleDomain → Δ}
    (hE : Uniform2 E) (hi : Indep E Z) {y : Fin k → W.M.F} (hy : ∀ v, Invariant2 Z (y v)) (α : ℝ≥0) (s : ℤ) :
    hDataZ p c (fun v => α • partitionValue W E ⊞₂ y v) s = ((k : ℝ≥0) * α) • partitionValue W E ⊞₂ hDataZ p c y s := by
  obtain ⟨B, hB, hBound⟩ := Uniform2.exists_representative_of_blocks hE hi
  have hk : ∀ v, Filtration2.CancelsOnSteps (B.top W) (B.neg2 W) (y v) := fun v => SignedDigitExpansion.cancelsOnSteps_of_adapted ((hy v).agreeOff hBound)
  have hswap : (fun v => α • partitionValue W E ⊞₂ y v) = fun v => y v ⊞₂ α • B.top W :=
    funext fun v => by rw [hB.top, box_comm]
  rw [hswap, box_comm _ (hDataZ p c y s), ← hB.top]; exact fibre_interp_int_add_smul_of_cancels p hc B.of_equiv2 hk α s

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
