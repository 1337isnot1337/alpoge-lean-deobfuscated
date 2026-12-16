/- Reading edition
Proves rel contraction and limit preservation for monotone maps contracting
valuation increments, bounds for comparable, bounded, or truncated filtrations,
and step-indicator pairing rigidity via centered integrals and left-continuity.
-/

module

public import P.Auxiliary.C.ClosedSublatticesOfFiltrationSteps
public import P.Auxiliary.F.FiltrationInnerProductLayerCake
public import P.Auxiliary.F.FiltrationDistributionRigidity
public import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

theorem rel_map_le2 {f : L → L'} (hf : Monotone f)
    (hValDiffLe : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  have h₁ := hValDiffLe a (a ⊓ b) inf_le_left
  have h₂ := val_mono (hf.map_inf_le a b)
  rw [rel, rel]
  linarith

theorem map_step_le_of_tendsto {f : L → L'} (hf : Monotone f)
    (hValDiffLe : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α} [l.NeBot]
    {x : α → Filtration2 L} {y : α → Filtration2 L'} {x₀ : Filtration2 L} {y₀ : Filtration2 L'} (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le_of_rel_nonpos ?_
  obtain ⟨r, hr, rfl⟩ : ∃ r > 0, b = a - r - r := ⟨(a - b) / 2, by linarith [mem_Iio.1 hb], by ring⟩
  have bound : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤ dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2 := by
    intro n
    have h₁ := rel_triangle (f (x₀.step a)) (f ((x n).step (a - r))) (y₀.step (a - r - r))
    have h₂ := rel_map_le2 hf hValDiffLe (x₀.step a) ((x n).step (a - r))
    have h₃ := rel_mono_left (h n (a - r)) (y₀.step (a - r - r))
    have h₄ := mul_le_mul_of_nonneg_left (h₁.trans (add_le_add h₂ h₃)) (sq_nonneg r)
    linarith [sq_mul_rel_le_dist_sq x₀ (x n) a hr, sq_mul_rel_le_dist_sq (y n) y₀ (a - r) hr]
  have lim : Tendsto (fun n => dist x₀ (x n) ^ 2 + dist (y n) y₀ ^ 2) l (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := x₀)).dist hx).pow 2).add ((hy.dist (tendsto_const_nhds (x := y₀))).pow 2)
  have := ge_of_tendsto' lim bound
  exact nonpos_of_mul_nonpos_right this (by positivity)

theorem dist_sq_le_of_step_le {x y : Filtration2 L} {R : ℝ} (hx : SupportedIn x R) (hy : SupportedIn y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.firstMoment - x.firstMoment) := by
  have e : ∫ p, |p.1 - p.2| ∂jointMeasure x y = y.firstMoment - x.firstMoment := by
    rw [firstMoment_eq_integral_fst x y, firstMoment_eq_integral_snd x y, ← integral_sub (integrable_snd x y) (integrable_fst x y)]
    refine integral_congr_ae ((ae_fst_le_snd h).mono fun p hp => ?_)
    simp only [abs_sub_comm p.1, abs_of_nonneg (sub_nonneg.2 hp)]
  exact e ▸ (dist_sq_and_norm_sq_sub_le hx hy).1

theorem dist_truncate_le_two_mul {x y : Filtration2 L} {R : ℝ≥0} (hy : SupportedIn y R) : dist x (x.truncate2 R) ≤ 2 * dist x y := by
  have h₁ := (lipschitz_truncate (L := L) R).dist_le_mul y x
  rw [hy.truncate_eq_self, NNReal.coe_one, one_mul, dist_comm y x] at h₁
  linarith [dist_triangle x y (x.truncate2 R)]

theorem dist_truncate_mono (x : Filtration2 L) {A B : ℝ≥0} (h : A ≤ B) : dist x (x.truncate2 B) ≤ 2 * dist x (x.truncate2 A) :=
  dist_truncate_le_two_mul ((truncate_supportedIn x A).mono h)

theorem bounded_iff_const_le {x : Filtration2 L} {R : ℝ} : SupportedIn x R ↔
    (∀ a, (const (-R) : Filtration2 L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : Filtration2 L).step a := by
  constructor
  · refine fun h => ⟨fun a => ?_, fun a => ?_⟩ <;> rw [step_const] <;> split_ifs with ha
    exacts [(h.low a ha).ge, bot_le, le_top, (h.high a (not_le.1 ha)).le]
  · exact fun h => ⟨fun a ha => top_unique ((step_const_of_le ha).ge.trans (h.1 a)),
      fun a ha => bot_unique ((h.2 a).trans (step_const_of_lt ha).le)⟩

theorem SupportedIn.normFromZero_le_mul_sqrt_mass {x : Filtration2 L} {R : ℝ} (h : SupportedIn x R) (hR : 0 ≤ R) : norm2 x ≤ R * √(mass2 L) := by
  refine (pow_le_pow_iff_left₀ (normOf_nonneg x) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt CompleteValuedLattice.total_nonneg]
  exact norm_sq_le_of_step_bounds (h.low _ le_rfl) h.high

theorem gram_indicator_le_sum {J : Type*} (s : Finset J) {V y : Filtration2 L} {z : J → Filtration2 L}
    (pos : ∀ a, ∑ j ∈ s, pairing2 (indicator2 (V.step a)) (z j) ≤ pairing2 (indicator2 (V.step a)) y) (hm : y.firstMoment = ∑ j ∈ s, (z j).firstMoment)
    (h : pairing2 V y ≤ ∑ j ∈ s, pairing2 V (z j)) (a : ℝ) : pairing2 (indicator2 (V.step a)) y ≤ ∑ j ∈ s, pairing2 (indicator2 (V.step a)) (z j) := by
  obtain ⟨centeredPairing, hCenteredPairing⟩ : ∃ centeredPairing : Filtration2 L → ℝ → ℝ,
      ∀ w b, centeredPairing w b = pairing2 (indicator2 (V.step b)) w - if b ≤ 0 then w.firstMoment else 0 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ → ℝ, ∀ b, ε b = pairing2 (indicator2 (V.step b)) y - ∑ j ∈ s, pairing2 (indicator2 (V.step b)) (z j) :=
    ⟨_, fun _ => rfl⟩
  have int : ∀ w, Integrable (centeredPairing w) := fun w => funext (hCenteredPairing w) ▸ integrable_centered_inner_step V w
  have eq : ∀ w, ∫ b, centeredPairing w b = pairing2 V w := fun w => by simp only [hCenteredPairing, ← inner_eq_integral_centered_step]
  have split : ε = fun b => centeredPairing y b - ∑ j ∈ s, centeredPairing (z j) b := funext fun b => by
    simp only [hε, hCenteredPairing, hm, Finset.sum_sub_distrib]
    split_ifs <;> simp
  have hSumIntegrable : Integrable fun b => ∑ j ∈ s, centeredPairing (z j) b := integrable_finsetSum s fun j _ => int _
  have hEpsIntegrable : Integrable ε := split ▸ (int y).sub hSumIntegrable
  have nonneg : 0 ≤ ε := fun b => hε b ▸ sub_nonneg.2 (pos b)
  have zero : ∫ b, ε b = 0 := by
    refine le_antisymm ?_ (integral_nonneg nonneg)
    rw [split, integral_sub (int _) hSumIntegrable, integral_finsetSum s fun j _ => int _]
    simpa only [eq, sub_nonpos] using h
  have ae := (integral_eq_zero_iff_of_nonneg nonneg hEpsIntegrable).1 zero
  have cont : ∀ w : Filtration2 L, Tendsto (fun b => pairing2 (indicator2 (V.step b)) w) (𝓝[<] a) (𝓝 (pairing2 (indicator2 (V.step a)) w)) :=
    fun w => ((continuous_inner2.comp (Continuous.prodMk_left w)).tendsto _).comp (tendsto_indicator_step_left V a)
  have hEpsLeft : Tendsto ε (𝓝[<] a) (𝓝 (ε a)) := by
    rw [funext hε]
    exact (cont y).sub (tendsto_finsetSum s fun j _ => cont _)
  have : ε a = 0 := by
    refine tendsto_nhds_unique_of_frequently_eq hEpsLeft tendsto_const_nhds
      ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
    by_contra! hNonzero
    have := measure_mono_null (s := Ioo l a) (fun b hb => hNonzero b hb) ae
    simp [hl.not_ge] at this
  exact (sub_eq_zero.1 (hε a ▸ this)).le

end Filtration2
end AuxiliaryTheory
