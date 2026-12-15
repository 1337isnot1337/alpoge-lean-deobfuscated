/- Reading edition
Proves norm inequalities for interpolated filtrations at points of the projective line,
with symmetry of the three-point combination. In characteristic two a four-point
inequality bounds summed squared norms by a combined triple.
-/

module

public import P.PrimeCoordinates.P.ProjectiveTripleSupportFibreSplitting
public import P.PrimeCoordinates.P.PlaneHeightFirstMomentBounds
public import P.Auxiliary.E.EquivariantModelPermutationAction
import P.PrimeCoordinates.P.ProjectiveLineFirstMomentsPart2
import P.PrimeCoordinates.Z.ZeroOneInfinityFibreLimits

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

section FiniteFields
open AuxiliaryTheory.PrimeCoordinates MetricCone
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem gram_lower_bound_of_disjoint (hM : M.mass2 = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N')
    (h3 : 3 ≤ N'.card) (a r q : OnePoint K → TriBits M)
    (h0 : ∀ v, (a v).mean2 = 0 ∧ (r v).mean2 = 0 ∧ (q v).mean2 = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (MetricCone.norm2 (supportFiberLimit p N' q s) ^ 2 / ξ -
        dist (a v) (ξ⁻¹ • supportFiberLimit p N' q v) * MetricCone.norm2 (supportFiberLimit p N' q s) +
        ∑ t ∈ N', MetricCone.pairing2 (q t) (r v)) -
      MetricCone.norm2 (supportFiberLimit p N' q s) * (∑ t ∈ N', MetricCone.norm2 (q t) - MetricCone.norm2 (supportFiberLimit p N' q s)) ≤
    MetricCone.pairing2 (supportFiberLimit p N (fun v => a v ⊞₂ r v) s) (supportFiberLimit p N' q s) := by
  have hg := projective_limit_condition p N' q
  have hXiNeZero : ξ ≠ 0 := by
    rintro rfl
    rw [NNReal.coe_zero] at hξ
    linarith [show (3 : ℝ) ≤ N'.card by exact_mod_cast h3]
  have node : ∀ v ∈ N, norm2 (projectiveLimit p N' q) ^ 2 / ξ -
      dist (a v) (ξ⁻¹ • supportFiberLimit p N' q v) * norm2 (projectiveLimit p N' q) + ∑ t ∈ N', pairing2 (q t) (r v) ≤
      LocalModels.ProjectiveFiltration.localPairing v (a v ⊞₂ r v) (projectiveLimit p N' q) := by
    intro v hVMem
    have c1 := gram_div_le_local_pairing p N' q (by omega) (Finset.disjoint_left.1 hd hVMem) ξ hξ hXiNeZero (projectiveLimit p N' q)
    have hFiltrationLe := hg.le (LocalModels.ProjectiveFiltration.constantLift _ (r v)) (by simp [LocalModels.ProjectiveFiltration.HasFiniteDegree2, LocalModels.ProjectiveFiltration.extendedDegree_constantLift])
    rw [inner_self] at c1
    rw [LocalModels.ProjectiveFiltration.filtrationScore_constantLift] at hFiltrationLe
    rw [dist_comm (a v)]
    linarith [LocalModels.ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (projectiveLimit p N' q) v (ξ⁻¹ • supportFiberLimit p N' q v) (a v),
      LocalModels.ProjectiveFiltration.local_pairing_add_limit_le (projectiveLimit p N' q) v (a v) (r v)]
  have e := hg.eq
  rw [LocalModels.ProjectiveFiltration.filtrationScore] at e
  have dg : ∑ t ∈ N', LocalModels.ProjectiveFiltration.localPairing t (q t) (projectiveLimit p N' q) ≤ ∑ t ∈ N', norm2 (q t) * norm2 (projectiveLimit p N' q) :=
    Finset.sum_le_sum fun t _ => (LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram _ t _).trans
      ((le_abs_self _).trans (by simpa [LocalModels.ProjectiveFiltration.normFromZero_genericFiber] using abs_inner_le_norm_mul_norm (q t) (LocalModels.ProjectiveFiltration.eval2 _ t)))
  have deg := (projective_limit_condition p N fun v => a v ⊞₂ r v).le _ hg.fin
  have fib := LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber (projectiveLimit p N' q) (projectiveLimit p N fun v => a v ⊞₂ r v) s
  rw [LocalModels.ProjectiveFiltration.filtrationScore] at deg
  rw [generic_fiber_projective_limit, generic_fiber_projective_limit] at fib
  rw [← Finset.sum_mul] at dg
  rw [← norm_projective_limit_eq_fiber p N' q s]
  nlinarith [Finset.sum_le_sum node, inner_comm (supportFiberLimit p N (fun v => a v ⊞₂ r v) s) (supportFiberLimit p N' q s)]
open Classical in
theorem three_point_norm_sq_le_gram_sum (hM : M.mass2 = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsu : s ≠ u)
    (htu : t ≠ u) (z : OnePoint K → TriBits M) : MetricCone.norm2 (supportFiberLimit p {s, t, u} z s) ^ 2 ≤
      MetricCone.pairing2 (z s) (supportFiberLimit p {s, t, u} z s) + MetricCone.pairing2 (z t ⊞₂ z u) (supportFiberLimit p {s, t, u} z s) := by
  have H := projective_limit_condition p {s, t, u} z
  have e := H.eq
  have h3 := LocalModels.ProjectiveFiltration.gram_le_gram_genericFiber (projectiveLimit p {s, t, u} z) (LocalModels.ProjectiveFiltration.constantLift _ (z t ⊞₂ z u)) s
  rw [LocalModels.ProjectiveFiltration.filtrationScore, Finset.sum_insert (by simp [hst, hsu]), Finset.sum_pair htu] at e
  rw [LocalModels.ProjectiveFiltration.genericFiber_constantLift, generic_fiber_projective_limit] at h3
  rw [← norm_projective_limit_eq_fiber p {s, t, u} z s, ← e]
  linarith [local_pairing_pair_sub_degree_le_gram p htu (z t) (z u) H.fin, inner_comm (z t ⊞₂ z u) (supportFiberLimit p {s, t, u} z s),
    generic_fiber_projective_limit p {s, t, u} z s ▸ LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (projectiveLimit p {s, t, u} z) s (z s)]
open Classical in
noncomputable def degree_blockSum_ge (x y z : TriBits M) : TriBits M :=
  supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem triple_norm_swap_first_two (x y z : TriBits M) : MetricCone.norm2 (degree_blockSum_ge p x y z) = MetricCone.norm2 (degree_blockSum_ge p y x z) := by
  exact GradedEstimates2.fiber_norm_swap_zero_one (by simp) (by simp) (by simp) _
theorem triple_norm_swap_last_two (x y z : TriBits M) : MetricCone.norm2 (degree_blockSum_ge p x y z) = MetricCone.norm2 (degree_blockSum_ge p x z y) := by
  exact GradedEstimates2.fiber_norm_swap_one_infty (by simp) (by simp) (by simp) _
end FiniteFields

open AuxiliaryTheory.PrimeCoordinates MetricCone in
theorem four_vertex_triple_norm_inequality {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    {M : FiniteRankModel.{0} K} (hM : M.mass2 = 1) (z : Fin 4 → Fin 4 → TriBits M) (hz : ∀ i j, z i j = z j i) :
    MetricCone.norm2 (degree_blockSum_ge 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + MetricCone.norm2 (degree_blockSum_ge 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      MetricCone.norm2 (degree_blockSum_ge 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 +
      MetricCone.norm2 (degree_blockSum_ge 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (MetricCone.norm2 (z 0 1 ⊞₂ z 2 3) ^ 2 + MetricCone.norm2 (z 0 2 ⊞₂ z 1 3) ^ 2 +
        MetricCone.norm2 (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (MetricCone.norm2 (z 0 1) ^ 2 + MetricCone.norm2 (z 0 2) ^ 2 + MetricCone.norm2 (z 0 3) ^ 2 +
        MetricCone.norm2 (z 1 2) ^ 2 + MetricCone.norm2 (z 1 3) ^ 2 + MetricCone.norm2 (z 2 3) ^ 2) ≤
    MetricCone.norm2 (degree_blockSum_ge 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  letI := ZMod.algebra K 2
  classical
  have key := GradedEstimates2.binary_triple_norm_sq_inequality (K := K) (M := M) (degree_blockSum_ge 2) (fun x y u =>
    ⟨_, by simp, by simp, by simp, rfl⟩) fun j b =>
      if j = OnePoint.infty then (if b = 0 then z 0 3 else z 1 2)
      else if j = ((0 : ZMod 2) : OnePoint (ZMod 2)) then (if b = 0 then z 0 1 else z 2 3)
      else (if b = 0 then z 0 2 else z 1 3)
  have s2 : ∀ g : ZMod 2 → ℝ, ∑ b, g b = g 0 + g 1 := fun g => Fin.sum_univ_two g
  simp only [GradedEstimates2.sum_projectiveLine_eq, s2, zero_add, add_zero,
    show (1 : ZMod 2) + 1 = 0 by decide] at key
  simp [show (1 : ZMod 2) ≠ 0 by decide] at key
  rw [triple_norm_swap_last_two 2 (z 0 1) (z 1 3), triple_norm_swap_first_two 2 (z 2 3) (z 1 3),
    triple_norm_swap_last_two 2 (z 1 3) (z 2 3), triple_norm_swap_first_two 2 (z 1 3) (z 0 3),
    triple_norm_swap_first_two 2 (z 2 3) (z 0 2), triple_norm_swap_last_two 2 (z 0 2) (z 2 3)] at key
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2]
  linarith
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
