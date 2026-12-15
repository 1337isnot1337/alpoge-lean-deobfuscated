/- Reading edition
Builds a constant saturated filtration from a finite-range filtration, identifies its
generic fibers and jets, and bounds Gram pairings of generic fibers by the square root of
the self-intersection pairing.
-/

module

public import P.Auxiliary.I.IntegratedIntersectionPairings
public import P.Auxiliary.L.LocalPairingsFromShiftedJets

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem SecantLimit.exists_left_const_of_finite_range {L : Type*} [CompleteValuedLattice L] {x : Filtration2 L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  have fin : ((val '' Set.range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  obtain ⟨l, hl, controlled_approx_of_same_point⟩ := (nhdsLT_basis a).eventually_iff.1
    ((x.tendsto_val_step_left a).eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl))
  refine ⟨a - l, sub_pos.2 hl, fun s hs => ?_⟩
  rcases hs.2.eq_or_lt with rfl | lt
  · rfl
  have e : val (x.step s) = val (x.step a) := by
    by_contra ne
    exact controlled_approx_of_same_point ⟨by simpa using hs.1, lt⟩ ⟨Set.mem_image_of_mem _ (Set.mem_range_self s), ne⟩
  exact (ValuedLattice.eq_of_le_of_val_le (x.anti lt.le) e.le).symm

private theorem le_of_forall_pos_le_add_mul {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  have lim : Tendsto (fun δ : ℝ => b + C * δ) (𝓝[>] 0) (𝓝 (b + C * 0)) :=
    ((tendsto_id.const_mul C).const_add b).mono_left nhdsWithin_le_nhds
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono h)

namespace SaturatedFiltration

def constOfFiniteRange (y : M.F) (hy : (Set.range y.step).Finite) : SaturatedFiltration M where
  step a := SaturatedFamily.const (y.step a)
  fin := (hy.image SaturatedFamily.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SaturatedFamily.const_finiteDegree_and_degree_zero _).1
  anti _ _ h _ := sigmaTensor_mono fun _ => y.anti h
  left a := (SecantLimit.exists_left_const_of_finite_range hy a).imp fun _ h => ⟨h.1, fun s hs => congrArg _ (h.2 s hs)⟩
  low := (Filtration2.boundedStep_of_finite_range hy).low.imp fun _ => congrArg _
  high := (Filtration2.boundedStep_of_finite_range hy).high.imp fun _ => congrArg _

theorem genericFiber_constOfFiniteRange (y : M.F) (hy) (p : K × K) : (constOfFiniteRange y hy).eval2 p = y :=
  Filtration2.ext (funext fun _ => SaturatedFamily.eval_const2 _ p)

theorem jets_constOfFiniteRange (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (constOfFiniteRange y hy).jets g hg q = coordinateFiltration fun _ => y :=
  Filtration2.ext (funext fun _ => SaturatedFamily.jet_const _ hg q)

variable (c : SaturatedFiltration M)

theorem norm_genericFiber_eq_sqrt_pairing {p : K × K} (hp : p ≠ 0) : norm2 (c.eval2 p) = √(c.intersectionPairing c) := by
  rw [← one_mul (c.intersectionPairing c), (eval_rankScalingMap hp).scaled_self_pairing_eq_norm_sq (x := c.eval2 p) fun _ => rfl, Real.sqrt_sq (normOf_nonneg _)]

theorem gram_sub_le_sqrt_pairing_mul_dist (z z' : M.F) (s : OnePoint K) :
    pairing2 z (c.eval2 (point2 s)) - pairing2 z' (c.eval2 (point2 s)) ≤ √(c.intersectionPairing c) * dist z z' := by
  rw [inner_comm z, inner_comm z', ← c.norm_genericFiber_eq_sqrt_pairing (pointToModel_ne_zero s)]
  exact inner_sub_le_norm_mul_dist _ z z'

variable [Infinite K]

theorem tendsto_gram_genericFiber_const (y : M.F) (hy) : Tendsto (fun s : OnePoint K => pairing2 y (c.eval2 (point2 s))) cofinite
    (𝓝 ((constOfFiniteRange y hy).intersectionPairing c)) := by
  simpa only [genericFiber_constOfFiniteRange] using (constOfFiniteRange y hy).tendsto_inner_eval_cofinite c

theorem exists_tendsto_gram_genericFiber (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => pairing2 z (c.eval2 (point2 s))) cofinite (𝓝 r) := by
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩)
  obtain ⟨y, hy, -, controlled_approx_of_same_point⟩ := z.exists_finite_step_approx (ε := ε / 4 / (√(c.intersectionPairing c) + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at controlled_approx_of_same_point
  refine ⟨Metric.ball ((constOfFiniteRange y hy).intersectionPairing c) (ε / 2), ?_, fun u hu v hvMem =>
    (dist_triangle_right u v _).trans_lt ((add_lt_add hu hvMem).trans_eq (add_halves ε))⟩
  rw [mem_map]
  filter_upwards [Metric.tendsto_nhds.1 (c.tendsto_gram_genericFiber_const y hy) (ε / 4) (by positivity)] with s hs
  have h₁ := c.gram_sub_le_sqrt_pairing_mul_dist z y s
  have h₂ := c.gram_sub_le_sqrt_pairing_mul_dist y z s
  rw [dist_comm] at h₂
  rw [Real.dist_eq, abs_lt] at hs
  rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [dist_nonneg (x := z) (y := y)]

theorem mul_limit_le_gram_jets {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => pairing2 z (c.eval2 (point2 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ pairing2 (c.jets g hg q) (coordinateFiltration fun _ => z) := by
  refine le_of_forall_pos_le_add_mul (C := q * √(c.intersectionPairing c) + norm2 (c.jets g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, hy, -, controlled_approx_of_same_point⟩ := z.exists_finite_step_approx hδ
  have h₁ : r - (constOfFiniteRange y hy).intersectionPairing c ≤ √(c.intersectionPairing c) * δ :=
    le_of_tendsto' (hr.sub (c.tendsto_gram_genericFiber_const y hy)) fun s =>
      (c.gram_sub_le_sqrt_pairing_mul_dist z y s).trans (mul_le_mul_of_nonneg_left controlled_approx_of_same_point.le (Real.sqrt_nonneg _))
  have h₂ := (jet_rankScalingMap hg q).scaled_intersectionPairing_le_inner (c := constOfFiniteRange y hy) (c' := c) (x := (constOfFiniteRange y hy).jets g hg q)
    (y := c.jets g hg q) (fun _ => rfl) fun _ => rfl
  rw [jets_constOfFiniteRange, inner_comm] at h₂
  have sum : dist (coordinateFiltration fun _ : Fin q => y) (coordinateFiltration fun _ => z) ≤ √q * δ := by
    rw [← Real.sqrt_sq dist_nonneg, dist_coordinateFiltration_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg, dist_comm]
    exact mul_le_mul_of_nonneg_left controlled_approx_of_same_point.le (Real.sqrt_nonneg _)
  have h₃ := (inner_sub_le_norm_mul_dist (c.jets g hg q) _ _).trans (mul_le_mul_of_nonneg_left sum (normOf_nonneg _))
  have h₄ := mul_le_mul_of_nonneg_left h₁ (q.cast_nonneg (α := ℝ))
  linarith

end SaturatedFiltration
end LocalModels
end AuxiliaryTheory
