/- Reading edition
Over infinite perfect char-p fields, bounds supportFiberLimit pairings on disjoint
sets and triples, proves triple norm symmetry, and gives a char-2 4-vertex inequality.
-/

module

public import P.PrimeCoordinates.W.WeightedSupportFiberDecomposition
public import P.PrimeCoordinates.P.PlaneFiltrationMomentCounting
public import P.Auxiliary.E.EquivariantFiltrationModelErgodicity
import P.PrimeCoordinates.P.ProjectiveLineFirstMoments
import P.PrimeCoordinates.B.BinaryProjectiveTripleNormInequality

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels

section FiniteFields
open AuxiliaryTheory.PrimeCoordinates MetricCone
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem gram_lower_bound_of_disjoint (hM : M.mass2 = 1) (N N' : Finset (OnePoint K)) (hd : Disjoint N N') (h3 : 3 ≤ N'.card)
    (a r q : OnePoint K → UnitFiltration M) (h0 : ∀ v, (a v).firstMoment = 0 ∧ (r v).firstMoment = 0 ∧ (q v).firstMoment = 0) (ξ : ℝ≥0)
    (hξ : (N'.card : ℝ) - 2 ≤ ξ) (s : OnePoint K) :
    ∑ v ∈ N, (MetricCone.norm2 (supportFiberLimit p N' q s) ^ 2 / ξ - dist (a v) (ξ⁻¹ • supportFiberLimit p N' q v) * MetricCone.norm2 (supportFiberLimit p N' q s) +
        ∑ t ∈ N', MetricCone.pairing2 (q t) (r v)) -
      MetricCone.norm2 (supportFiberLimit p N' q s) * (∑ t ∈ N', MetricCone.norm2 (q t) - MetricCone.norm2 (supportFiberLimit p N' q s)) ≤
    MetricCone.pairing2 (supportFiberLimit p N (fun v => a v ⊞₂ r v) s) (supportFiberLimit p N' q s) := by
  have hg := projective_limit_condition p N' q
  have hh := projective_limit_condition p N fun v => a v ⊞₂ r v
  have hThreeLeCard : (3 : ℝ) ≤ N'.card := by exact_mod_cast h3
  have hXiNeZero : ξ ≠ 0 := by rintro rfl; simp at hξ; linarith
  have h₁ := hh.le _ hg.fin
  have h₂ := LocalModels.ProjectiveFiltration.gram_le_gram_eval (projectiveLimit p N' q) (projectiveLimit p N fun v => a v ⊞₂ r v) s
  rw [generic_fiber_projective_limit, generic_fiber_projective_limit] at h₂
  have comm : ∀ {X : Type} [MetricSpace X] [MetricCone X] (x y : X), MetricCone.pairing2 x y = MetricCone.pairing2 y x := fun x y => by
    unfold MetricCone.pairing2; rw [dist_comm]; ring
  have self : ∀ x : FrobeniusProjectiveFiltration p M, MetricCone.pairing2 x x = MetricCone.norm2 x ^ 2 := fun x => by unfold MetricCone.pairing2; simp
  rw [← norm_projective_limit_eq_fiber]
  have hLimitDegreeLe : (projectiveLimit p N' q).degree4 ≤ MetricCone.norm2 (projectiveLimit p N' q) * (∑ t ∈ N', MetricCone.norm2 (q t) - MetricCone.norm2 (projectiveLimit p N' q)) := by
    have e := hg.eq
    have : ∑ t ∈ N', LocalModels.ProjectiveFiltration.localPairing t (q t) (projectiveLimit p N' q) ≤ ∑ t ∈ N', MetricCone.norm2 (projectiveLimit p N' q) * MetricCone.norm2 (q t) :=
      Finset.sum_le_sum fun t _ => by
        have := LocalModels.ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (projectiveLimit p N' q) t (q t) 0
        rw [LocalModels.ProjectiveFiltration.local_pairing_zero_left] at this
        unfold MetricCone.norm2 at *
        linarith
    unfold LocalModels.ProjectiveFiltration.filtrationScore at e
    rw [← Finset.mul_sum] at this
    nlinarith
  have hLocalPairingLower : ∀ v ∈ N, MetricCone.norm2 (projectiveLimit p N' q) ^ 2 / ξ - dist (a v) (ξ⁻¹ • supportFiberLimit p N' q v) * MetricCone.norm2 (projectiveLimit p N' q) +
      ∑ t ∈ N', MetricCone.pairing2 (q t) (r v) ≤ LocalModels.ProjectiveFiltration.localPairing v (a v ⊞₂ r v) (projectiveLimit p N' q) := fun v hvMem => by
    have c₁ := gram_div_le_local_pairing p N' q (by omega) (Finset.disjoint_left.1 hd hvMem) ξ hξ hXiNeZero (projectiveLimit p N' q)
    have c₂ := LocalModels.ProjectiveFiltration.local_pairing_sub_le_dist_mul_norm (projectiveLimit p N' q) v (ξ⁻¹ • supportFiberLimit p N' q v) (a v)
    have c₃ := LocalModels.ProjectiveFiltration.local_pairing_add_limit_le (projectiveLimit p N' q) v (a v) (r v)
    have c₄ := hg.le (LocalModels.ProjectiveFiltration.constantLift _ (r v)) (by unfold LocalModels.ProjectiveFiltration.HasFiniteDegree2; rw [LocalModels.ProjectiveFiltration.extendedDegree_constantLift]; simp)
    rw [LocalModels.ProjectiveFiltration.filtrationScore_constantLift] at c₄
    rw [self] at c₁
    rw [dist_comm] at c₂
    linarith
  have hs := Finset.sum_le_sum hLocalPairingLower
  unfold LocalModels.ProjectiveFiltration.filtrationScore at h₁
  rw [comm (supportFiberLimit p N _ s)]
  linarith

open Classical in
theorem three_point_norm_sq_le_gram_sum (hM : M.mass2 = 1) (s t u : OnePoint K) (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (z : OnePoint K → UnitFiltration M) : MetricCone.norm2 (supportFiberLimit p {s, t, u} z s) ^ 2 ≤
      MetricCone.pairing2 (z s) (supportFiberLimit p {s, t, u} z s) + MetricCone.pairing2 (z t ⊞₂ z u) (supportFiberLimit p {s, t, u} z s) := by
  have hh := projective_limit_condition p {s, t, u} z
  have e := hh.eq
  unfold LocalModels.ProjectiveFiltration.filtrationScore at e
  rw [Finset.sum_insert (by simp [hst, hsu]), Finset.sum_pair htu] at e
  have h₁ := LocalModels.ProjectiveFiltration.local_pairing_le_fiber_gram (projectiveLimit p {s, t, u} z) s (z s)
  have h₂ := local_pairing_pair_sub_degree_le_gram p htu (z t) (z u) hh.fin
  have h₃ := LocalModels.ProjectiveFiltration.gram_le_gram_eval (projectiveLimit p {s, t, u} z) (LocalModels.ProjectiveFiltration.constantLift _ (z t ⊞₂ z u)) s
  rw [LocalModels.ProjectiveFiltration.eval_constantLift, generic_fiber_projective_limit] at h₃
  rw [generic_fiber_projective_limit] at h₁
  have comm : MetricCone.pairing2 (supportFiberLimit p {s, t, u} z s) (z t ⊞₂ z u) = MetricCone.pairing2 (z t ⊞₂ z u) (supportFiberLimit p {s, t, u} z s) := by
    unfold MetricCone.pairing2; rw [dist_comm]; ring
  rw [← norm_projective_limit_eq_fiber]
  linarith

open Classical in
noncomputable def tripleFiberLimit (x y z : UnitFiltration M) : UnitFiltration M :=
  supportFiberLimit p {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), OnePoint.infty}
    (fun v => if v = (0 : K) then x else if v = (1 : K) then y else z) OnePoint.infty

theorem triple_norm_swap_first_two (x y z : UnitFiltration M) : MetricCone.norm2 (tripleFiberLimit p x y z) = MetricCone.norm2 (tripleFiberLimit p y x z) :=
  BinaryProjectiveTriple.fiber_norm_swap_zero_one (by simp) (by simp) (by simp) _
theorem triple_norm_swap_last_two (x y z : UnitFiltration M) : MetricCone.norm2 (tripleFiberLimit p x y z) = MetricCone.norm2 (tripleFiberLimit p x z y) :=
  BinaryProjectiveTriple.fiber_norm_swap_one_infty (by simp) (by simp) (by simp) _
end FiniteFields

open AuxiliaryTheory.PrimeCoordinates MetricCone in
theorem four_vertex_triple_norm_inequality {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] {M : FiniteRankModel.{0} K} (hM : M.mass2 = 1)
    (z : Fin 4 → Fin 4 → UnitFiltration M) (hz : ∀ i j, z i j = z j i) :
    MetricCone.norm2 (tripleFiberLimit 2 (z 0 1) (z 0 2) (z 0 3)) ^ 2 + MetricCone.norm2 (tripleFiberLimit 2 (z 1 0) (z 1 2) (z 1 3)) ^ 2 +
      MetricCone.norm2 (tripleFiberLimit 2 (z 2 0) (z 2 1) (z 2 3)) ^ 2 + MetricCone.norm2 (tripleFiberLimit 2 (z 3 0) (z 3 1) (z 3 2)) ^ 2 +
      (MetricCone.norm2 (z 0 1 ⊞₂ z 2 3) ^ 2 + MetricCone.norm2 (z 0 2 ⊞₂ z 1 3) ^ 2 + MetricCone.norm2 (z 0 3 ⊞₂ z 1 2) ^ 2) -
      2 * (MetricCone.norm2 (z 0 1) ^ 2 + MetricCone.norm2 (z 0 2) ^ 2 + MetricCone.norm2 (z 0 3) ^ 2 + MetricCone.norm2 (z 1 2) ^ 2 +
        MetricCone.norm2 (z 1 3) ^ 2 + MetricCone.norm2 (z 2 3) ^ 2) ≤
    MetricCone.norm2 (tripleFiberLimit 2 (z 0 1 ⊞₂ z 2 3) (z 0 2 ⊞₂ z 1 3) (z 0 3 ⊞₂ z 1 2)) ^ 2 := by
  let _ : Algebra (ZMod 2) K := ZMod.algebra K 2
  let ℓ : OnePoint (ZMod 2) → ZMod 2 → UnitFiltration M := fun j a => j.elim (if a = 0 then z 0 3 else z 1 2) fun s =>
    if s = 0 then (if a = 0 then z 0 1 else z 2 3) else if a = 0 then z 0 2 else z 1 3
  have count := BinaryProjectiveTriple.binary_triple_norm_sq_inequality (tripleFiberLimit 2) (fun x y u => ⟨_, by simp, by simp, by simp, rfl⟩) ℓ
  have sum : ∀ g : ZMod 2 → ℝ, ∑ a, g a = g 0 + g 1 := Fin.sum_univ_two
  have two : (1 + 1 : ZMod 2) = 0 := rfl
  simp only [BinaryProjectiveTriple.sum_projectiveLine_eq, sum, ℓ, OnePoint.elim_infty, OnePoint.elim_some, two, add_zero, zero_add, one_ne_zero,
    ↓reduceIte] at count
  rw [hz 1 0, hz 2 0, hz 2 1, hz 3 0, hz 3 1, hz 3 2, triple_norm_swap_last_two 2 (z 0 1) (z 1 2), triple_norm_swap_last_two 2 (z 0 2),
    triple_norm_swap_first_two 2 (z 0 2) (z 2 3), triple_norm_swap_first_two 2 (z 0 3), triple_norm_swap_last_two 2 (z 1 3), triple_norm_swap_first_two 2 (z 1 3)]
  linarith

end AuxiliaryTheory.GrowthScaleModels
