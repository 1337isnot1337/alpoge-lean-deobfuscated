/- Reading edition
Shows that suitable monotone lattice maps preserve step inequalities under filtration
limits and derives distance and norm estimates for bounded and truncated filtrations.
-/

module

public import P.Auxiliary.C.ClosedBoundedSublattices
public import P.Auxiliary.G.GramPairingLayerCakeFormula
public import P.Auxiliary.O.OrderedFiltrationsAndSumDistributions
public import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace Filtration2
open MetricCone ValuedLattice
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L']

theorem rel_map_le2 {f : L → L'} (hf : Monotone f)
    (distBound2 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    rel (f a) (f b) ≤ rel a b := by
  have := val_mono (le_inf (hf (inf_le_left : a ⊓ b ≤ a)) (hf inf_le_right))
  unfold ValuedLattice.rel
  linarith [distBound2 a (a ⊓ b) inf_le_left]

theorem map_step_le_of_tendsto {f : L → L'} (hf : Monotone f)
    (distBound2 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) {α : Type*} {l : Filter α}
    [l.NeBot] {x : α → Filtration2 L} {y : α → Filtration2 L'} {x₀ : Filtration2 L} {y₀ : Filtration2 L'}
    (hx : Tendsto x l (𝓝 x₀)) (hy : Tendsto y l (𝓝 y₀))
    (h : ∀ n a, f ((x n).step a) ≤ (y n).step a) (a : ℝ) : f (x₀.step a) ≤ y₀.step a := by
  rw [y₀.left a]
  refine le_iInf₂ fun b hb => le_of_rel_nonpos ?_
  have hr : 0 < (a - b) / 2 := by linarith [mem_Iio.1 hb]
  rw [show b = a - (a - b) / 2 - (a - b) / 2 by ring]
  generalize (a - b) / 2 = r at hr ⊢
  have key : ∀ n, r ^ 2 * rel (f (x₀.step a)) (y₀.step (a - r - r)) ≤
      dist (x n) x₀ ^ 2 + dist (y n) y₀ ^ 2 := fun n => by
    have e₁ := sq_mul_rel_le_dist_sq x₀ (x n) a hr
    rw [dist_comm] at e₁
    have := (rel_triangle (f (x₀.step a)) _ (y₀.step (a - r - r))).trans <| add_le_add
      ((rel_anti_right _ (h n (a - r))).trans (rel_map_le2 hf distBound2 _ _)) le_rfl
    linarith [mul_le_mul_of_nonneg_left this (sq_nonneg r), sq_mul_rel_le_dist_sq (y n) y₀ (a - r) hr]
  have lim := ((tendsto_iff_dist_tendsto_zero.1 hx).pow 2).add
    ((tendsto_iff_dist_tendsto_zero.1 hy).pow 2)
  nlinarith [ge_of_tendsto' (by simpa using lim) key, pow_pos hr 2]

theorem dist_sq_le_of_step_le {x y : Filtration2 L} {R : ℝ} (hx : SupportedIn x R) (hy : SupportedIn y R)
    (h : ∀ a, x.step a ≤ y.step a) : dist x y ^ 2 ≤ 2 * R * (y.mean2 - x.mean2) := by
  refine (dist_sq_and_norm_sq_sub_le hx hy).1.trans_eq ?_
  rw [degree_eq_integral_snd x y, degree_eq_integral_fst x y, ← integral_sub (integrable_snd x y) (integrable_fst x y)]
  exact congrArg _ (integral_congr_ae ((ae_fst_le_snd h).mono fun p hp =>
    (abs_of_nonpos (sub_nonpos.2 hp)).trans (neg_sub _ _)))

theorem dist_truncate_le_two_mul {x y : Filtration2 L} {R : ℝ≥0} (hy : SupportedIn y R) :
    dist x (x.truncate2 R) ≤ 2 * dist x y := by
  have hl : dist (y.truncate2 R) (x.truncate2 R) ≤ dist y x := by simpa using (lipschitz_truncate R).dist_le_mul y x
  rw [hy.truncate_eq_self] at hl
  linarith [dist_triangle x y (x.truncate2 R), dist_comm x y]

theorem dist_truncate_mono (x : Filtration2 L) {A B : ℝ≥0} (h : A ≤ B) :
    dist x (x.truncate2 B) ≤ 2 * dist x (x.truncate2 A) :=
  dist_truncate_le_two_mul ((truncate_supportedIn x A).mono (by exact_mod_cast h))

theorem bounded_iff_const_le {x : Filtration2 L} {R : ℝ} : SupportedIn x R ↔
    (∀ a, (const (-R) : Filtration2 L).step a ≤ x.step a) ∧ ∀ a, x.step a ≤ (const R : Filtration2 L).step a := by
  constructor
  · intro hx
    refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [step_const] <;> split_ifs with ha <;>
      simp_all [hx.low a, hx.high a]
  · exact fun ⟨h₁, h₂⟩ => ⟨fun a ha => by simpa [step_const_of_le ha] using h₁ a,
      fun a ha => by simpa [step_const_of_lt ha] using h₂ a⟩

theorem SupportedIn.normFromZero_le_mul_sqrt_mass {x : Filtration2 L} {R : ℝ} (h : SupportedIn x R) (hR : 0 ≤ R) :
    norm2 x ≤ R * √(mass2 L) := by
  rw [← Real.sqrt_sq hR, ← Real.sqrt_mul (sq_nonneg R)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (norm_sq_le_of_step_bounds (h.low (-R) le_rfl) h.high))

theorem gram_indicator_le_sum {J : Type*} (s : Finset J) {V y : Filtration2 L} {z : J → Filtration2 L}
    (pos : ∀ a, ∑ j ∈ s, pairing2 (indicator2 (V.step a)) (z j) ≤ pairing2 (indicator2 (V.step a)) y)
    (hm : y.mean2 = ∑ j ∈ s, (z j).mean2) (h : pairing2 V y ≤ ∑ j ∈ s, pairing2 V (z j)) (a : ℝ) :
    pairing2 (indicator2 (V.step a)) y ≤ ∑ j ∈ s, pairing2 (indicator2 (V.step a)) (z j) := by
  have hint := fun w : Filtration2 L => integrable_centered_inner_step V w
  have hsum := integrable_finsetSum s fun j _ => hint (z j)
  let g : ℝ → ℝ := fun c => pairing2 (indicator2 (V.step c)) y - ∑ j ∈ s, pairing2 (indicator2 (V.step c)) (z j)
  have hg : g = fun c => (pairing2 (indicator2 (V.step c)) y - if c ≤ 0 then y.mean2 else 0) -
      ∑ j ∈ s, (pairing2 (indicator2 (V.step c)) (z j) - if c ≤ 0 then (z j).mean2 else 0) := by
    funext c
    by_cases hc : c ≤ 0 <;> simp [g, hc, hm, Finset.sum_sub_distrib]
  have g_nonneg : 0 ≤ g := fun c => sub_nonneg.2 (pos c)
  have hGAeZero : g =ᵐ[volume] 0 := by
    refine (integral_eq_zero_iff_of_nonneg g_nonneg (by rw [hg]; exact (hint y).sub hsum)).1
      (le_antisymm ?_ (integral_nonneg g_nonneg))
    rw [hg, integral_sub (hint y) hsum, integral_finsetSum s fun j _ => hint (z j)]
    simp only [← inner_eq_integral_centered_step]
    linarith
  have hcont : Continuous fun u : Filtration2 L => pairing2 u y - ∑ j ∈ s, pairing2 u (z j) := by
    unfold pairing2 norm2
    fun_prop
  by_contra hNonzero
  obtain ⟨c, hc, hcU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 <|
    ((hcont.tendsto _).comp (tendsto_indicator_step_left V a)).eventually_ne
      (sub_pos.2 (not_le.1 hNonzero)).ne'
  have := measure_mono_null hcU (ae_iff.1 hGAeZero)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
  linarith [mem_Iio.1 hc]

end Filtration2
end AuxiliaryTheory
