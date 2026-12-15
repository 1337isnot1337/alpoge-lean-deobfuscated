/- Reading edition
Defines jet pairings for saturated families via shifted jet filtrations, proves integral
formulas and eventual linear growth, and shows normalized pairings converge to a limit
that is √(growth rate)-Lipschitz in the filtration.
-/

module
public import P.Auxiliary.J.JetIntersectionDimensionRecursion
public import P.Auxiliary.G.GramPairingLayerCakeFormula
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.F.FiltrationDiscretizationEstimates

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

private theorem integral_shift_above_cutoff {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := by
    funext a
    rcases le_or_gt a R with h | h
    · simp [h, h.not_gt, low a h]
    · simp [h, h.not_ge, high a h]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self (fun a => (Set.Ioi (R - 1)).indicator f a), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn]
  ring

private theorem tendsto_div_of_eventual_increment {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N + (q - N) * m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).const_add m
  refine (add_zero m ▸ lim).congr' ((eventually_gt_atTop N).mono fun q hq => ?_)
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [lin q hq.le]
  field_simp
  ring

private theorem exists_limit_of_uniform_approx {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, hm, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hm.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.1 (hc n)
  have h2 := abs_le.1 (hc N)
  have h3 := abs_lt.1 (Real.dist_eq _ _ ▸ hN n hn)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

section
variable {J : Type} [Fintype J]
theorem dist_coordinateFiltration_sq (x y : J → M.F) : dist (coordinateFiltration x) (coordinateFiltration y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_eq_norm_sq_sub_inner, ← inner_self, inner_coordinateFiltration]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem boolIndicator_sigmaTensor (S : J → M.Sub Unit) : Filtration2.indicator2 (productSub S) = coordinateFiltration fun j => Filtration2.indicator2 (S j) := by
  ext1; funext a
  show _ = productSub fun j => (Filtration2.indicator2 (S j)).step a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [Filtration2.step_indicator, h0, h1, sigmaTensor_top, sigmaTensor_bot]
end

theorem shiftedJetFiltration_step (z : M.F) (q : ℕ) (a : ℝ) : (shiftedJetFiltration z q).step a = productSub fun i : Fin q => z.step (a - (i : ℕ)) := by
  simp only [shiftedJetFiltration, ← Filtration2.step_translate]
  rfl

theorem dist_shiftedJetFiltration (z z' : M.F) (q : ℕ) : dist (shiftedJetFiltration z q) (shiftedJetFiltration z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, shiftedJetFiltration, shiftedJetFiltration, dist_coordinateFiltration_sq]
  simp only [Filtration2.dist_translate_translate, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]

theorem supported_in_of_is_integer_step {z : M.F} {R : ℕ} (h : IsIntegerStep z R) : z.SupportedIn R := by
  refine ⟨fun a ha => eq_top_iff.2 (h.2.1 ▸ z.anti ha), fun a ha => ?_⟩
  have c : (R : ℝ) + 1 ≤ ⌈a⌉ := by
    exact_mod_cast (Int.add_one_le_iff.2 (Int.lt_ceil.2 (by exact_mod_cast ha)) : (R : ℤ) + 1 ≤ ⌈a⌉)
  rw [h.1 a]
  exact eq_bot_iff.2 (h.2.2 ▸ z.anti c)

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K}

def jetPairing (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  pairing2 (shiftedJetFiltration z q) (Filtration2.indicator2 (𝔟.jets g q)) - pairing2 (shiftedJetFiltration (0 : M.F) q) (Filtration2.indicator2 (𝔟.jets g q))

def jetProfile (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.jetIntersectionDim g q fun i => z.step (a - i)

private theorem val_jets_inf_shifted_step_eq_profile (q : ℕ) (z : M.F) (a : ℝ) :
    ValuedLattice.val (𝔟.jets g q ⊓ (shiftedJetFiltration z q).step a) = 𝔟.jetProfile g q z a := by
  rw [shiftedJetFiltration_step]
  rfl

theorem integrable_jetProfile_sub (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.jetProfile g q z a - 𝔟.jetProfile g q z' a := by
  refine ((Filtration2.integrable_centered_val_inf_step (𝔟.jets g q) (shiftedJetFiltration z q)).sub
    (Filtration2.integrable_centered_val_inf_step (𝔟.jets g q) (shiftedJetFiltration z' q))).congr (.of_forall fun a => ?_)
  simp only [Pi.sub_apply, val_jets_inf_shifted_step_eq_profile, sub_sub_sub_cancel_right]

theorem jetPairing_sub_eq_integral (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.jetPairing g z q - 𝔟.jetPairing g z' q = ∫ a, (𝔟.jetProfile g q z a - 𝔟.jetProfile g q z' a) := by
  rw [jetPairing, jetPairing, sub_sub_sub_cancel_right, inner_comm, inner_comm (shiftedJetFiltration z' q), Filtration2.inner_indicator_eq_integral,
    Filtration2.inner_indicator_eq_integral, ← integral_sub (Filtration2.integrable_centered_val_inf_step _ _) (Filtration2.integrable_centered_val_inf_step _ _)]
  simp only [val_jets_inf_shifted_step_eq_profile, sub_sub_sub_cancel_right]

theorem jetPairing_zero (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.jetPairing g 0 q = 0 := sub_self _

theorem jetPairing_eq_integral (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.jetPairing g z q = ∫ a, (𝔟.jetProfile g q z a - 𝔟.jetProfile g q 0 a) := by
  rw [← jetPairing_sub_eq_integral, jetPairing_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem jetProfile_add_of_le {z : M.F} {R : ℝ} (hz : z.SupportedIn R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.jetProfile g (q + n) z a = 𝔟.jetProfile g q z a + n * 𝔟.growthRate :=
  𝔟.jet_intersection_dim_add_of_top_tail hg (fun i hi => hz.low _ (by have : (q : ℝ) ≤ i := (by exact_mod_cast hi); linarith)) n

theorem jetProfile_succ_of_gt {z : M.F} {R : ℝ} (hz : z.SupportedIn R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.jetProfile g (q + 1) z a = 𝔟.jetProfile g q z (a - 1) := by
  rw [jetProfile, 𝔟.jet_intersection_dim_succ_of_bot hg (X := fun i : ℕ => z.step (a - i)) (by simpa using hz.high a h)]
  simp [jetProfile, sub_add_eq_sub_sub_swap]

theorem jetProfile_zero_on_unit_interval {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.jetProfile g (2 * R) 0 a = R * 𝔟.growthRate := by
  have top : ∀ i ≥ R, (0 : M.F).step (a - i) = ⊤ := fun i hi => by
    rw [Filtration2.zero_step, ite_eq_left (by linarith [h.2, show (R : ℝ) ≤ i by exact_mod_cast hi])]
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    rw [Filtration2.zero_step, ite_eq_right (not_le.2 (by linarith [h.1, show (i : ℝ) + 1 ≤ R by exact_mod_cast hi]))]
  rw [jetProfile, two_mul, 𝔟.jet_intersection_dim_add_of_bot_prefix hg R (X := fun i : ℕ => (0 : M.F).step (a - i)) bot]
  simpa [𝔟.jet_intersection_dim_zero] using 𝔟.jet_intersection_dim_add_of_top_tail hg (q := 0)
    (X := fun i : ℕ => (0 : M.F).step (a - ↑(i + R))) (fun i _ => top _ (by omega)) R

theorem jetPairing_succ_of_bounded {z : M.F} {R : ℕ} (hz : z.SupportedIn R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.jetPairing g z (q + 1) =
    𝔟.jetPairing g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.jetProfile g (2 * R) z a - R * 𝔟.growthRate) := by
  have h0 : (0 : M.F).SupportedIn R := Filtration2.zero_bounded.mono (Nat.cast_nonneg R)
  have hq' : (R : ℝ) ≤ q - R := by linarith [show (2 * R : ℝ) ≤ q by exact_mod_cast hq]
  rw [jetPairing_eq_integral, jetPairing_eq_integral]
  refine (integral_shift_above_cutoff (𝔟.integrable_jetProfile_sub g q z 0) R (fun a ha => ?_) (fun a ha => ?_)).trans
    (congrArg _ (intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)))
  · rw [𝔟.jetProfile_add_of_le hg hz (ha.trans hq') 1, 𝔟.jetProfile_add_of_le hg h0 (ha.trans hq') 1]
    ring
  · rw [𝔟.jetProfile_succ_of_gt hg hz q ha, 𝔟.jetProfile_succ_of_gt hg h0 q ha]
  rw [Set.uIoc_of_le (by linarith)] at ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have le : a ≤ ((2 * R : ℕ) : ℝ) - R := by push_cast; linarith [ha.2]
  rw [𝔟.jetProfile_add_of_le hg hz le, 𝔟.jetProfile_add_of_le hg h0 le, 𝔟.jetProfile_zero_on_unit_interval hg ha]
  ring

theorem normalized_jetPairing_sub_le (z z' : M.F) (q : ℕ) :
    |𝔟.jetPairing g z q / q - 𝔟.jetPairing g z' q / q| ≤ √𝔟.growthRate * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : norm2 (Filtration2.indicator2 (𝔟.jets g q)) = √q * √𝔟.growthRate := by
    rw [← Real.sqrt_mul hq'.le, ← 𝔟.val_jet (g := g) hg q, ← Real.sqrt_sq (normOf_nonneg (Filtration2.indicator2 (𝔟.jets g q))),
      Filtration2.norm_indicator_sq]
    rfl
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀ hq', jetPairing, jetPairing, sub_sub_sub_cancel_right,
    inner_comm (shiftedJetFiltration z q), inner_comm (shiftedJetFiltration z' q)]
  refine (abs_inner_sub_le_norm_mul_dist _ _ _).trans (le_of_eq ?_)
  rw [hn, dist_shiftedJetFiltration]
  linear_combination (√𝔟.growthRate * dist z z') * Real.mul_self_sqrt hq'.le

theorem tendsto_jetPairing_div_of_bounded {z : M.F} {R : ℕ} (hz : z.SupportedIn R) : Tendsto (fun q : ℕ => 𝔟.jetPairing g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.jetProfile g (2 * R) z a - R * 𝔟.growthRate))) :=
  tendsto_div_of_eventual_increment fun _ hq => 𝔟.jetPairing_succ_of_bounded hg hz hq

theorem tendsto_jetPairing_div (z : M.F) : Tendsto (fun q : ℕ => 𝔟.jetPairing g z q / q) atTop (𝓝 (𝔟.localPairing g z)) := by
  refine tendsto_nhds_limUnder (exists_limit_of_uniform_approx fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (((Filtration2.tendsto_truncate z).comp tendsto_natCast_atTop_atTop).eventually
    (Metric.ball_mem_nhds z (by positivity : 0 < ε / (√𝔟.growthRate + 1)))).exists
  refine ⟨_, _, 𝔟.tendsto_jetPairing_div_of_bounded hg (R := n) (by simpa using Filtration2.truncate_supportedIn z n), fun q => ?_⟩
  refine (𝔟.normalized_jetPairing_sub_le hg z _ q).trans
    ((mul_le_mul_of_nonneg_left (Metric.mem_ball'.1 hn).le (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

theorem localPairing_eq_integral_of_bounded {z : M.F} {R : ℕ} (hz : z.SupportedIn R) :
    𝔟.localPairing g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.jetProfile g (2 * R) z a - R * 𝔟.growthRate) :=
  tendsto_nhds_unique (𝔟.tendsto_jetPairing_div hg z) (𝔟.tendsto_jetPairing_div_of_bounded hg hz)

theorem localPairing_sub_le (z z' : M.F) : |𝔟.localPairing g z - 𝔟.localPairing g z'| ≤ √𝔟.growthRate * dist z z' :=
  le_of_tendsto ((𝔟.tendsto_jetPairing_div hg z).sub (𝔟.tendsto_jetPairing_div hg z')).abs
    (.of_forall fun q => 𝔟.normalized_jetPairing_sub_le hg z z' q)

end SaturatedFamily
end LocalModels
end AuxiliaryTheory
