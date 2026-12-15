import RationalAbc.LocalEstimate.FiltrationIndicators

/-!
# Removing the first moment and pairing on a finite grid

Readings of Alpöge–Anonymous–Claude, project 11.
For a lattice of total value 1, translating each filtration by minus its
first moment removes the constant component. In P.M88122 the squared
distance then loses exactly the squared difference of first moments.
The midpoint estimate uses the CN inequality for Hadamard spaces before subtracting
the constant term.

P.M09622 needs the two predicates from P.M47483:13–16. The first
bounds the range by R. The second also makes the step constant on each
interval of width δ, including the right endpoint. The pairing with a
filtration on this grid becomes a finite sum of indicator pairings plus
the contribution from the constant lower endpoint.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry
open RationalAbcReading.Lifts

-- Project 11 · P.M47483
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
namespace LinearSystems.FiniteLevels
open MetricCone

def InRange {L : Type*} [CompleteValuedLattice L] (z : LatticeFiltration L) (R : ℝ) : Prop := z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def OnGrid {L : Type*} [CompleteValuedLattice L] (z : LatticeFiltration L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ InRange z R

end LinearSystems.FiniteLevels
end

-- Project 11 · P.M88122
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
namespace LinearSystems
namespace LatticeFiltration
open MetricCone HadamardSpace
variable {L : Type*} [CompleteValuedLattice L] (hm : totalValue L = 1)
include hm

theorem firstMoment_subtractFirstMoment (x : LatticeFiltration L) : x.subtractFirstMoment.firstMoment = 0 := by rw [subtractFirstMoment, firstMoment_translate, hm]; ring

theorem subtractFirstMoment_translate (x : LatticeFiltration L) (c : ℝ) : (x.translate c).subtractFirstMoment = x.subtractFirstMoment := by
  rw [subtractFirstMoment, subtractFirstMoment, translate_translate, firstMoment_translate, hm]; congr 1; ring

theorem subtractFirstMoment_idempotent (x : LatticeFiltration L) : x.subtractFirstMoment.subtractFirstMoment = x.subtractFirstMoment := subtractFirstMoment_translate hm x _

theorem subtractFirstMoment_const (c : ℝ) : (const c : LatticeFiltration L).subtractFirstMoment = 0 := by
  rw [← zero_translate_eq_const, subtractFirstMoment_translate hm, subtractFirstMoment, firstMoment_zero, neg_zero, translate_zero]

theorem coneInner_centered (x y : LatticeFiltration L) : coneInner x.subtractFirstMoment y.subtractFirstMoment = coneInner x y - x.firstMoment * y.firstMoment := by
  rw [show y.subtractFirstMoment = y.translate (-y.firstMoment) from rfl, coneInner_translate_right, firstMoment_subtractFirstMoment hm, subtractFirstMoment, coneInner_translate_left]; ring

theorem coneNorm_centered_sq (x : LatticeFiltration L) : coneNorm x.subtractFirstMoment ^ 2 = coneNorm x ^ 2 - x.firstMoment ^ 2 := by
  rw [← coneInner_self, ← coneInner_self, coneInner_centered hm, sq]

-- The square of the distance splits into a centered term and a scalar term.
theorem dist_sq_centered_add (x y : LatticeFiltration L) : dist x y ^ 2 = dist x.subtractFirstMoment y.subtractFirstMoment ^ 2 + (x.firstMoment - y.firstMoment) ^ 2 := by
  rw [dist_sq_eq, dist_sq_eq, coneNorm_centered_sq hm, coneNorm_centered_sq hm, coneInner_centered hm]; ring

theorem dist_centered_le (x y : LatticeFiltration L) : dist x.subtractFirstMoment y.subtractFirstMoment ≤ dist x y :=
  (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [dist_sq_centered_add hm x y]; exact le_add_of_nonneg_right (sq_nonneg _))

theorem coneNorm_centered_le_dist_const (x : LatticeFiltration L) (c : ℝ) : coneNorm x.subtractFirstMoment ≤ dist x (const c) := by
  have := dist_centered_le hm x (const c)
  rwa [subtractFirstMoment_const hm] at this

theorem coneNorm_centered_le (x : LatticeFiltration L) : coneNorm x.subtractFirstMoment ≤ coneNorm x := coneNorm_centered_le_dist_const hm x 0

theorem dist_const_sq_centered (x : LatticeFiltration L) (c : ℝ) : dist x (const c) ^ 2 = coneNorm x.subtractFirstMoment ^ 2 + (x.firstMoment - c) ^ 2 := by
  rw [dist_sq_centered_add hm, subtractFirstMoment_const hm, firstMoment_const, hm, mul_one, coneNorm]

theorem coneNorm_centered_mid_sq_le (x y : LatticeFiltration L) :
    coneNorm (mid x y).subtractFirstMoment ^ 2 ≤ (coneNorm x.subtractFirstMoment ^ 2 + coneNorm y.subtractFirstMoment ^ 2) / 2 - dist x.subtractFirstMoment y.subtractFirstMoment ^ 2 / 4 := by
  have cn := cn_inequality x y (const ((x.firstMoment + y.firstMoment) / 2)) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
  rw [dist_comm _ x, dist_comm _ y, dist_comm, dist_const_sq_centered hm, dist_const_sq_centered hm, dist_const_sq_centered hm,
    dist_sq_centered_add hm x y] at cn
  rw [mid]
  nlinarith [sq_nonneg ((geodesic x y (1 / 2)).firstMoment - (x.firstMoment + y.firstMoment) / 2)]

end LatticeFiltration
end LinearSystems
end

-- Project 11 · P.M09622
section
open MeasureTheory
open scoped NNReal BigOperators
namespace LinearSystems.FiniteLevels.Pairings
open MetricCone

variable {L : Type*} [CompleteValuedLattice L] {x z : LatticeFiltration L} {R ϑ : ℝ} {r : ℕ}

theorem inRange_zero (hR : 0 ≤ R) : InRange (0 : LatticeFiltration L) R :=
  ⟨LatticeFiltration.step_const_of_le (neg_nonpos.2 hR), fun _ ha => LatticeFiltration.step_const_of_lt (hR.trans_lt ha)⟩

theorem coneNorm_le_of_inRange (hL : totalValue L = 1) (hR : 0 ≤ R) (hx : InRange x R) : coneNorm x ≤ R := by
  have := LatticeFiltration.coneNorm_sq_le_of_steps hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem coneNorm_indicator_le_one (hL : totalValue L = 1) (S : L) : coneNorm (LatticeFiltration.indicatorFiltration S) ≤ 1 := by
  have := LatticeFiltration.val_le_total S
  rw [hL, ← LatticeFiltration.coneNorm_indicator_sq, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem abs_coneInner_indicator_le (hL : totalValue L = 1) (S : L) (x : LatticeFiltration L) : |coneInner (LatticeFiltration.indicatorFiltration S) x| ≤ coneNorm x :=
  (abs_coneInner_le _ _).trans (mul_le_of_le_one_left (coneNorm_nonneg x) (coneNorm_indicator_le_one hL S))

theorem abs_moment_le_norm (hL : totalValue L = 1) (x : LatticeFiltration L) : |x.firstMoment| ≤ coneNorm x := by
  simpa [LatticeFiltration.indicator_top, LatticeFiltration.coneInner_const] using abs_coneInner_indicator_le hL ⊤ x

-- Each interval contributes its width times the pairing at its right endpoint.
theorem coneInner_grid_sum (hMesh : 0 < ϑ) (hz : OnGrid z ϑ (r * ϑ)) (u : LatticeFiltration L) :
    coneInner z u = -(r * ϑ) * u.firstMoment + ϑ * ∑ v : Fin (2 * r), coneInner (LatticeFiltration.indicatorFiltration (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have partition := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => LatticeFiltration.intervalIntegrable_indicator_step z u _ _
  have one_interval : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, coneInner (LatticeFiltration.indicatorFiltration (z.step a)) u =
      ϑ * coneInner (LatticeFiltration.indicatorFiltration (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => coneInner (LatticeFiltration.indicatorFiltration (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hMesh, div_le_iff₀ hMesh]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [LatticeFiltration.coneInner_eq_intervalIntegral_of_steps (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * coneInner (LatticeFiltration.indicatorFiltration (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => one_interval k, partition]
  congr 2 <;> push_cast <;> ring

theorem onGrid_discretize (hMesh : 0 < ϑ) (hz : InRange z R) (hr : R ≤ r * ϑ) : OnGrid (z.discretize ϑ 0 hMesh) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ hMesh.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [LatticeFiltration.step_discretize, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ hMesh] at this
    rw [sub_zero]
    linarith

end LinearSystems.FiniteLevels.Pairings
end

end RationalAbcReading.LocalGeometry
end
