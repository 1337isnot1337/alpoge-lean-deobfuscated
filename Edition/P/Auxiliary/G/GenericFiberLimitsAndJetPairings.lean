/- Reading edition
Constructs constant saturated filtrations from finite-range filtrations and bounds
cofinite limits of generic fiber pairings using jet pairings.
-/

module
public import P.Auxiliary.S.SaturatedFiltrationStepIntegrals
public import P.Auxiliary.S.SaturatedFamilyJetPairingLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem RealScaling.exists_left_const_of_finite_range {L : Type*} [CompleteValuedLattice L] {x : Filtration2 L} (hx : (Set.range x.step).Finite) (a : ℝ) :
    ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, x.step s = x.step a := by
  obtain ⟨b, hb, hba⟩ := Filtration2.exists_lt_step_eq hx a
  refine ⟨a - b, sub_pos.2 hb, fun s hs => le_antisymm ?_ (x.anti hs.2)⟩
  rw [← hba]
  exact x.anti (by linarith [hs.1])

private theorem le_of_forall_pos_le_add_mul {a b C : ℝ} (h : ∀ δ > 0, a ≤ b + C * δ) : a ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (h (ε / (|C| + 1)) (by positivity)).trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self C]

omit [Field K] in
private theorem cofinite_onePoint_neBot [Infinite K] : (cofinite : Filter (OnePoint K)).NeBot := by
  have : Infinite (OnePoint K) := Infinite.of_injective _ (OnePoint.coe_injective (X := K))
  infer_instance

namespace SaturatedFiltration

def ofFiniteRange (y : M.F) (hy : (Set.range y.step).Finite) : SaturatedFiltration M where
  step a := SaturatedFamily.const (y.step a)
  fin := (hy.image SaturatedFamily.const).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  deg _ := (SaturatedFamily.const_finiteDegree_and_degree_zero _).1
  anti _ _ h _ := sigmaTensor_mono fun _ => y.anti h
  left a := (RealScaling.exists_left_const_of_finite_range hy a).imp fun _ h => h.imp_right fun h s hs => by rw [h s hs]
  low := (Filtration2.exists_bound_of_finite_range hy).elim fun R hR => ⟨-(R : ℝ), by rw [hR.low _ le_rfl]⟩
  high := (Filtration2.exists_bound_of_finite_range hy).elim fun R hR => ⟨(R : ℝ) + 1, by rw [hR.high _ (by linarith)]⟩

theorem genericFiber_constOfFiniteRange (y : M.F) (hy) (p : K × K) : (ofFiniteRange y hy).eval2 p = y :=
  Filtration2.ext <| funext fun a => (IsFiltration.toFiltration_step _ a).trans (SaturatedFamily.eval_const2 _ _)

theorem jets_constOfFiniteRange (y : M.F) (hy) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    (ofFiniteRange y hy).jets g hg q = coordinateFiltration fun _ => y :=
  Filtration2.ext <| funext fun a =>
    (IsFiltration.toFiltration_step _ a).trans ((SaturatedFamily.jet_const _ hg q).trans (IsFiltration.toFiltration_step (isFiltration_sigmaTensor_steps _) a).symm)

variable (c : SaturatedFiltration M)

theorem norm_genericFiber_eq_sqrt_pairing {p : K × K} (hp : p ≠ 0) : norm2 (c.eval2 p) = √(c.intersectionPairing c) := by
  have h := (evaluation_bound_of_ne_zero (M := M) hp).scaled_self_pairing_eq_norm_sq (c := c) (x := c.eval2 p) fun a => by
    rw [SaturatedFiltration.eval2, IsFiltration.toFiltration_step]
  rw [← one_mul (c.intersectionPairing c), h, Real.sqrt_sq (normOf_nonneg _)]

theorem gram_sub_le_sqrt_pairing_mul_dist (z z' : M.F) (s : OnePoint K) :
    pairing2 z (c.eval2 (point2 s)) - pairing2 z' (c.eval2 (point2 s)) ≤ √(c.intersectionPairing c) * dist z z' := by
  rw [inner_comm z, inner_comm z', ← c.norm_genericFiber_eq_sqrt_pairing (pointToModel_ne_zero s)]
  exact inner_sub_le_norm_mul_dist _ _ _

variable [Infinite K]

theorem tendsto_gram_genericFiber_const (y : M.F) (hy) : Tendsto (fun s : OnePoint K => pairing2 y (c.eval2 (point2 s))) cofinite
    (𝓝 ((ofFiniteRange y hy).intersectionPairing c)) :=
  (SaturatedFiltration.tendsto_inner_eval_cofinite (ofFiniteRange y hy) c).congr fun s => by rw [genericFiber_constOfFiniteRange]

theorem exists_tendsto_gram_genericFiber (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => pairing2 z (c.eval2 (point2 s))) cofinite (𝓝 r) := by
  have := cofinite_onePoint_neBot (K := K)
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩)
  have hC : 0 < √(c.intersectionPairing c) + 1 := by positivity
  obtain ⟨y, -, hy, -, d⟩ := Filtration2.exists_finite_step_approx2 z (div_pos (div_pos hε four_pos) hC)
  rw [lt_div_iff₀ hC] at d
  have close : ∀ s, |pairing2 z (c.eval2 (point2 s)) - pairing2 y (c.eval2 (point2 s))| < ε / 4 := fun s =>
    (abs_sub_le_iff.2 ⟨c.gram_sub_le_sqrt_pairing_mul_dist z y s, dist_comm z y ▸ c.gram_sub_le_sqrt_pairing_mul_dist y z s⟩).trans_lt
      (by nlinarith [dist_nonneg (x := z) (y := y), Real.sqrt_nonneg (c.intersectionPairing c)])
  refine ⟨_, image_mem_map ((c.tendsto_gram_genericFiber_const y hy).eventually
    (Metric.ball_mem_nhds _ (div_pos hε four_pos))), ?_⟩
  rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
  simp only [Set.mem_ofPred_eq, Real.dist_eq] at hs hs'
  have h₁ := close s
  have h₂ := close s'
  show |pairing2 z (c.eval2 (point2 s)) - pairing2 z (c.eval2 (point2 s'))| < ε
  rw [abs_lt] at h₁ h₂ hs hs' ⊢
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, hs.1, hs.2, hs'.1, hs'.2]

theorem mul_limit_le_gram_jets {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => pairing2 z (c.eval2 (point2 s))) cofinite (𝓝 r)) (q : ℕ) :
    q * r ≤ pairing2 (c.jets g hg q) (coordinateFiltration fun _ => z) := by
  have := cofinite_onePoint_neBot (K := K)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hC : 0 ≤ (q : ℝ) * √(c.intersectionPairing c) + norm2 (c.jets g hg q) * √q :=
    add_nonneg (mul_nonneg hq (Real.sqrt_nonneg _)) (mul_nonneg (normOf_nonneg _) (Real.sqrt_nonneg _))
  refine le_of_forall_pos_le_add_mul (C := (q : ℝ) * √(c.intersectionPairing c) + norm2 (c.jets g hg q) * √q) fun δ hδ => ?_
  obtain ⟨y, -, hy, -, d⟩ := Filtration2.exists_finite_step_approx2 z hδ
  have e₀ := (matrix_action_bound_of_det_ne_zero hg q).scaled_intersectionPairing_le_inner (c := ofFiniteRange y hy) (c' := c)
    (x := coordinateFiltration fun _ : Fin q => y) (y := c.jets g hg q) (fun a => by rw [← jets_constOfFiniteRange y hy hg q, SaturatedFiltration.jets, IsFiltration.toFiltration_step])
    (fun a => by rw [SaturatedFiltration.jets, IsFiltration.toFiltration_step])
  rw [inner_comm] at e₀
  have e₁ := mul_le_mul_of_nonneg_left
    (le_of_tendsto' (hr.sub (c.tendsto_gram_genericFiber_const y hy)) fun s => c.gram_sub_le_sqrt_pairing_mul_dist z y s) hq
  have hConstFiltrationDist : dist (coordinateFiltration fun _ : Fin q => y) (coordinateFiltration fun _ => z) = √q * dist z y := by
    rw [← Real.sqrt_sq dist_nonneg, dist_coordinateFiltration_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul hq, Real.sqrt_sq dist_nonneg, dist_comm]
  have e₂ := inner_sub_le_norm_mul_dist (c.jets g hg q) (coordinateFiltration fun _ : Fin q => y) (coordinateFiltration fun _ => z)
  rw [hConstFiltrationDist] at e₂
  have e₃ := mul_le_mul_of_nonneg_left d.le hC
  nlinarith

end SaturatedFiltration
end LocalModels
end AuxiliaryTheory
