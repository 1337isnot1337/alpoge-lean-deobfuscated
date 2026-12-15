/- Reading edition
Collects Gram identities for cones, weight cut-off and log-measure integrals, existence of
nondegenerate approximations, scale bounds, and square-difference estimates used in later
approximation arguments.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.AuxiliaryBounds.N.NondegenerateModApproxBasics
public import P.AuxiliaryBounds.L.LayeredDigitSumGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem Setup2.gram_cone_eq_blockMinGram (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (hb : IsDecreasingProfile n b) {E : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) :
    pairing2 (w.cone2 P n a E) (w.cone2 P n b E) = Cone.blockMinGram P n a b := by
  unfold Setup2.cone2
  rw [dif_pos h7, dif_pos h7, ((w.core P).pushforward_gram_and_norm_from_zero _ _).1]
  exact Cone.gram_layered_digit_sum (w.sys P h7) ha hb hE

theorem cutOutInWeight_eq_self {p : ℕ} (hW : StandardWindowConventions) {lo : ℝ} (hlo : lo ≤ p) {γ : ℝ → ℝ≥0}
    (hγ : ∀ μ, γ μ ≠ 0 → 1 < μ ∧ μ < lo) : cut2 p γ = γ := by
  funext μ
  unfold cut2
  rw [hW.1 p]
  by_cases h : γ μ = 0
  · simp [h]
  · obtain ⟨h1, h2⟩ := hγ μ h
    exact Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) p from ⟨h1, lt_of_lt_of_le h2 hlo⟩) γ

theorem integral_logMeasure_eq {p : ℕ} [Fact p.Prime] {f : ℝ → ℝ} (hf : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < p) :
    ∫ μ, f μ ∂logMeasure p = ∫ μ in Set.Ioi (0 : ℝ), f μ / μ := by
  unfold logMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have h1 : ∫ μ in Set.Ico (1 : ℝ) p, (ENNReal.ofReal μ⁻¹).toReal • f μ =
      ∫ μ in Set.Ioo (1 : ℝ) p, f μ / μ := by
    rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ico Set.Ioo_subset_Ico_self]
    · refine setIntegral_congr_fun measurableSet_Ioo fun μ hμ => ?_
      rw [ENNReal.toReal_ofReal (inv_nonneg.2 (by linarith [hμ.1])), smul_eq_mul, div_eq_inv_mul]
    · intro μ hμ
      by_cases h : f μ = 0
      · simp [h]
      · exact absurd ⟨(hf μ h).1, (hf μ h).2⟩ hμ.2
  rw [h1, ← setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    (fun μ (hμ : μ ∈ Set.Ioo (1 : ℝ) p) => (show (0 : ℝ) < μ by linarith [hμ.1]))]
  intro μ hμ
  by_cases h : f μ = 0
  · simp [h]
  · exact absurd (hf μ h) hμ.2

theorem Setup2.VanishingWeights.exists_nondegenerate_approx2 {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) {X : SampleDomain → ZMod q}
    (hX : Uniform2 X) (P : Nat.Primes) (hP : P ∈ sc.ω.S) :
    ∃ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n), IsApproximateReduction (sc.τ / 10) E (lift2 X) := by
  obtain ⟨E, hE⟩ := exists_nondegenerate_mod_approx2 (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hP).2
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hPPowLeYPow : (P : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
  have hb := J.hat
  push_cast
  rw [div_le_iff₀ hq]
  linarith

theorem InfiniteDepthScaling.e_lt_one (sc : InfiniteDepthScaling) : sc.e < 1 :=
  sc.power_bound.trans_lt (by rw [div_lt_one (by linarith [sc.hundred_le_T])]; linarith [sc.hundred_le_T])

theorem abs_sq_sub_sq_le {x c e T : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hLeT5 : c ≤ √T) (he : 0 < e)
    (he1 : e ≤ 1) (hT : 100 ≤ T) : |x ^ 2 - c ^ 2| ≤ 100 * e * T := by
  have hs1 : 1 ≤ √T := Real.one_le_sqrt.mpr (by linarith)
  have hSqrtTLeT : √T ≤ T := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ T by linarith)]
  have hxLe : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * T + T) := by
        apply mul_le_mul_of_nonneg_left _ he.le
        linarith
    _ ≤ 100 * e * T := by nlinarith

theorem InfiniteDepthScaling.e_le_one_hundredth (sc : InfiniteDepthScaling) : sc.e ≤ 1 / 100 :=
  sc.power_bound.trans (one_div_le_one_div_of_le (by norm_num) sc.hundred_le_T)

theorem IsApproximateReduction.mono_of_prob_ne {m : ℕ} [NeZero m] {τ τ' : ℝ} {E : SampleDomain → ZMod m} {V V' : SampleDomain → ℤ} (h : IsApproximateReduction τ E V)
    (h' : prob (fun ω => V ω ≠ V' ω) ≤ τ') : IsApproximateReduction (τ + τ') E V' := by
  refine ⟨h.1, ?_⟩
  have hsub : {ω | E ω ≠ project2 m V' ω} ⊆ {ω | E ω ≠ project2 m V ω} ∪ {ω | V ω ≠ V' ω} := by
    intro ω hA
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hA (by rw [hc.1]; simp [project2, hc.2])
  have h2 : prob (fun ω => E ω ≠ project2 m V' ω) ≤ prob (fun ω => E ω ≠ project2 m V ω) + prob (fun ω => V ω ≠ V' ω) := by
    unfold prob
    exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
  linarith [h.2]

theorem InfiniteDepthScaling.error_ratio_le_quarter (sc : InfiniteDepthScaling) :
    (sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e)) / (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) ≤ 1 / 4 := by
  have he := sc.tPowInvPos
  have hG : 100 ≤ sc.G := sc.hundred_le_T.trans sc.threshold_le_half
  have hGPos : 0 < sc.G := by linarith
  have hLambdaPos := sc.ω.lambda_pos2
  have he1 := sc.e_le_one_hundredth
  have hr : 10 ^ 4 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left he1 (show (0 : ℝ) ≤ 10 ^ 4 by norm_num)
    linarith
  have hRatioPowLower : (3456192 : ℝ) ≤ (sc.G / sc.e) ^ 17 := by
    calc (3456192 : ℝ) ≤ (10 ^ 4) ^ 2 := by norm_num
      _ ≤ (sc.G / sc.e) ^ 2 := pow_le_pow_left₀ (by norm_num) hr _
      _ ≤ (sc.G / sc.e) ^ 17 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hGCubeBound : 3456192 * sc.G ^ 3 ≤ sc.e ^ 3 * sc.ω.Λ := by
    calc 3456192 * sc.G ^ 3 ≤ (sc.G / sc.e) ^ 17 * sc.G ^ 3 := by gcongr
      _ = sc.e ^ 3 * (sc.G / sc.e) ^ 20 := by field_simp
      _ ≤ sc.e ^ 3 * sc.ω.Λ := by gcongr; exact sc.card_le2
  rw [div_le_iff₀ (by positivity)]
  have h1 : sc.G + sc.G + 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) ≤ 36002 * sc.G ^ 2 / sc.e := by
    rw [le_div_iff₀ he]
    have hGProductEq : 2000 * (3 * sc.G) * (2 * (3 * sc.G) / sc.e) * sc.e = 36000 * sc.G ^ 2 := by
      field_simp
      ring
    nlinarith
  have h2 : 36002 * sc.G ^ 2 / sc.e ≤ 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) := by
    rw [div_le_iff₀ he]
    have hLambdaProductEq : 1 / 4 * (sc.e ^ 2 / (24 * sc.G) * sc.ω.Λ) * sc.e = sc.e ^ 3 * sc.ω.Λ / (96 * sc.G) := by
      field_simp
      ring
    rw [hLambdaProductEq, le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem Setup2.dist_le_of_mostPrimes_close (sc : InfiniteDepthScaling) {x x' : w.A.M.F} (hx : w.PathApproximation x sc.G sc.G sc.e)
    (hx' : w.PathApproximation x' sc.G sc.G sc.e) {ε η : ℝ} (hε : ε ≤ 1 / 2)
    (h : sc.ω.ForMostGoodPrimes ε fun P => dist (w.A.restrictValue P x) (w.A.restrictValue P x') ≤ η) : dist x x' ≤ η + 13 * sc.e := by
  have he := sc.tPowInvPos
  have he1 := sc.e_le_one_hundredth
  have hG : 100 ≤ sc.G := sc.hundred_le_T.trans sc.threshold_le_half
  have hS : sc.G + 2 * sc.e ≤ 3 * sc.G := by linarith
  have hK0 : 0 < sc.e ^ 2 / (24 * sc.G) := by positivity
  have key := w.dist_le_of_reductions_close hx hx' he hS hS hK0 sc.ω h (by linarith [sc.error_ratio_le_quarter])
  have hSqrtEqE : √(8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G))) = sc.e := by
    rw [show 8 * (3 * sc.G) * (sc.e ^ 2 / (24 * sc.G)) = sc.e ^ 2 by field_simp; ring]
    exact Real.sqrt_sq he.le
  rw [hSqrtEqE] at key
  linarith

theorem abs_sq_sub_sq_le_general {x c e s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hxc : |x - c| ≤ e) (hcs : c ≤ s)
    (he1 : e ≤ 1) : |x ^ 2 - c ^ 2| ≤ e * (2 * s + 1) := by
  have he : 0 ≤ e := (abs_nonneg _).trans hxc
  have hxLe : x ≤ c + e := by linarith [le_abs_self (x - c)]
  rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (add_nonneg hx hc)]
  calc |x - c| * (x + c) ≤ e * (x + c) := mul_le_mul_of_nonneg_right hxc (add_nonneg hx hc)
    _ ≤ e * (2 * s + 1) := mul_le_mul_of_nonneg_left (by linarith) he

end ZeroEstimates
