/- Reading edition
Collects elementary and eventually-true inequalities along the scale filter, comparing the
logarithmic ratio with η, prime sizes with J², budget growth, and powers of inverse scale
parameters.
-/

module
public import P.AuxiliaryBounds.T.TowerShiftBoundStructures

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (PowerOfTwoConstraints HasBoundedFibers scaleFilter eventually_size_and_log_bounds eventually_mul_lambda_pow_le_J eventually_le_J)
export _root_.AuxiliaryTheory.PrimeCoordinates (eventually_mul_log_pow_le_lambda eventually_le_lambda eventually_scale_pos eventually_le_log)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (logSizeBound base_proof invLogPow t invLambdaPow)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

theorem dyadic_scale_le_eta {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : logWindowWidth η ≤ η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) hd
  refine (Real.log_le_sub_one_of_pos hq).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

theorem eventually_dyadic_and_upper_scale_bounds :
    ∀ᶠ s : Sc in scaleFilter, logWindowWidth s.etaOfScale ≤ 1 / 100 ∧ (hiNNReal s.etaOfScale s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [eventually_le_log 100, eventually_scale_pos] with s ht hp
  have hu : s.t⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1 : s.etaOfScale ≤ 1 / 100 := by
    change s.t⁻¹ ^ 2 ≤ _; nlinarith [inv_nonneg.2 (by linarith : 0 ≤ s.t)]
  refine ⟨(dyadic_scale_le_eta (by change 0 ≤ s.t⁻¹ ^ 2; positivity) (by linarith)).trans h1, ?_⟩
  rw [hiNNReal, Real.coe_toNNReal', hi2]
  exact max_le (by nlinarith [hp.1, hp.2.1]) (by linarith [hp.1, hp.2.1])

theorem sq_le_of_power_of_two_constraints {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (hIndexJ : 1 ≤ J) (p : PowerOfTwoConstraints C₀ J) :
    J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ hIndexJ (by omega)).trans p.2.1

open Classical in
theorem card_cast_succ_index_fiber_le (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => succCast K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p)
    (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))) ?_
  intro i hi j hj (hq : ((i : ℕ) + 1) / p = ((j : ℕ) + 1) / p)
  have hm : ((i : ℕ) + 1) % p = ((j : ℕ) + 1) % p := (CharP.natCast_eq_natCast K p).1
    ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have e1 := Nat.div_add_mod ((i : ℕ) + 1) p
  have e2 := Nat.div_add_mod ((j : ℕ) + 1) p
  rw [hq, hm] at e1
  exact Fin.ext (by omega)

theorem eventually_cast_succ_index_has_bounded_fibers {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J,
    HasBoundedFibers (succCast (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.floorJPowTriple C₀)) s.J⁻¹ := by
  filter_upwards [eventually_le_J 2] with s hIndexJ p c
  have : Fact (p.1 : ℕ).Prime := ⟨p.1.2⟩
  have hc := card_cast_succ_index_fiber_le (AlgebraicClosure (ZMod (p.1 : ℕ))) (p.1 : ℕ) (s.floorJPowTriple C₀) c
  set N := s.floorJPowTriple C₀ + 1
  have hN : s.J ^ 2 ≤ (N : ℝ) := by
    simp only [N, Sc.floorJPowTriple]; push_cast; linarith [Nat.lt_floor_add_one (s.J ^ (3 * C₀)),
      pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by omega : 2 ≤ 3 * C₀)]
  have hP : 2 * s.J ≤ ((p.1 : ℕ) : ℝ) := by nlinarith [sq_le_of_power_of_two_constraints h₀ (by linarith) p]
  have h1 : 1 ≤ (N : ℝ) / (2 * s.J) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (Nat.cast_le.2 hc).trans ?_
  calc ((N / (p.1 : ℕ) + 1 : ℕ) : ℝ) ≤ N / (2 * s.J) + N / (2 * s.J) := by
        push_cast; linarith [(Nat.cast_div_le : ((N / (p.1 : ℕ) : ℕ) : ℝ) ≤ _),
          div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ N) (by positivity) hP]
    _ = s.J⁻¹ * Fintype.card (Fin (s.floorJPowTriple C₀ + 1)) := by
        rw [Fintype.card_fin]; field_simp; ring

theorem eventually_log_budget_le_cube (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ) :
    ∀ᶠ s : Sc in scaleFilter, ∀ k' ≤ k, 100 * Real.log (s.basePowAddTwo n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [eventually_size_and_log_bounds n (by omega : 1 ≤ C₀), eventually_le_J 3, eventually_scale_pos,
    eventually_le_log (100 * (k + 1) * ((n + 4) * C₀ + 21))] with s hD hIndexJ hp ht k' hk
  have hb : 3 ≤ s.base_proof n C₀ := by
    have := Nat.le_ceil (s.J ^ ((n + 4) * C₀ + 20))
    have := le_self_pow₀ (show 1 ≤ s.J by linarith) (show (n + 4) * C₀ + 20 ≠ 0 by omega)
    exact_mod_cast (show (3 : ℝ) ≤ s.base_proof n C₀ by rw [Sc.base_proof]; linarith)
  have hle : s.basePowAddTwo n C₀ k' ≤ s.base_proof n C₀ ^ (k + 1) := by
    have := Nat.pow_le_pow_right (by omega : 0 < s.base_proof n C₀) hk
    have := Nat.one_le_pow k' _ (by omega : 0 < s.base_proof n C₀)
    rw [Sc.basePowAddTwo, pow_succ]; nlinarith
  have hLogTermUpper : Real.log (s.basePowAddTwo n C₀ k') ≤ ((k + 1 : ℕ) : ℝ) * s.logSizeBound n C₀ := by
    rw [Sc.logSizeBound, ← Real.log_pow]
    exact Real.log_le_log (by have := s.two_le_base_pow_add_two n C₀ k'; positivity) (by exact_mod_cast hle)
  push_cast at hLogTermUpper
  have h1 := mul_le_mul_of_nonneg_left hD.2.1 (show (0 : ℝ) ≤ k + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ s.t by linarith [hp.1])
  nlinarith [hp.1]

theorem eventually_log_pow_le_J (n C₀ : ℕ) :
    ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [eventually_mul_log_pow_le_lambda (n * (1 + C₀)) 1, eventually_scale_pos] with s hl hp p
  have hIndexJ : 0 < s.J := by linarith [hp.1, hp.2.1, hp.2.2]
  have hLogPrimeUpper : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + C₀ * s.t := by
    refine (Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.t]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast; rw [Real.log_pow]
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n), (C₀.cast_nonneg : (0 : ℝ) ≤ C₀), hp.2.2]

theorem eventually_scaled_budget_ratio_le (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ k,
    ((s.floorJPowTriple C₀ + 1 : ℕ) * (s.basePowAddTwo n C₀ k : ℝ)) / s.basePowAddTwo n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [eventually_le_J 6] with s hIndexJ k
  have hY : s.J ^ (3 * C₀) * s.J ^ 4 * 6 ≤ (s.base_proof n C₀ : ℝ) := by
    rw [Sc.base_proof, ← pow_add]
    nlinarith [Nat.le_ceil (s.J ^ ((n + 4) * C₀ + 20)), pow_succ s.J (3 * C₀ + 4),
      pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by nlinarith : 3 * C₀ + 4 + 1 ≤ (n + 4) * C₀ + 20),
      (by positivity : 0 ≤ s.J ^ (3 * C₀ + 4))]
  have hSuccLeTwoJPow : (s.floorJPowTriple C₀ : ℝ) + 1 ≤ 2 * s.J ^ (3 * C₀) := by
    rw [Sc.floorJPowTriple]; linarith [Nat.floor_le (by positivity : 0 ≤ s.J ^ (3 * C₀)),
      (one_le_pow₀ (by linarith) : 1 ≤ s.J ^ (3 * C₀))]
  have hB1 : 1 ≤ (s.base_proof n C₀ : ℝ) ^ k :=
    one_le_pow₀ (by exact_mod_cast Nat.ceil_pos.2 (pow_pos (by linarith) _))
  rw [Sc.basePowAddTwo, Sc.basePowAddTwo, div_le_iff₀ (by positivity), inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  push_cast; rw [pow_succ (s.base_proof n C₀ : ℝ) k]
  nlinarith [mul_le_mul_of_nonneg_right hSuccLeTwoJPow
      (by positivity : 0 ≤ ((s.base_proof n C₀ : ℝ) ^ k + 2) * s.J ^ 4),
    mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (s.base_proof n C₀ : ℝ) ^ k),
    (by positivity : 0 ≤ s.J ^ (3 * C₀) * s.J ^ 4)]

theorem eventually_exception_rate_and_rank_bounds : ∀ᶠ s : Sc in scaleFilter, (s.invLambdaPowNN 16 : ℝ) = s.invLambdaPow 16 ∧ s.invLambdaPow 16 * s.lam ^ 4 ≤ 1 ∧
    s.invLambdaPow 16 ≤ 1 ∧ s.invLambdaPow 17 ≤ 1 / 2 ∧ ∀ r : ℕ, r * s.invLambdaPow 16 ≤ s.lam ^ 4 →
      80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.invLambdaPow 16 ≤ 1 / 2 := by
  filter_upwards [eventually_le_lambda 2, eventually_mul_lambda_pow_le_J 80 60] with s hl hIndexJ
  have hu0 : 0 < s.lam⁻¹ := inv_pos.2 (by linarith)
  have hu2 : s.lam⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hInvPowCancel : ∀ a b : ℕ, s.lam⁻¹ ^ (a + b) * s.lam ^ b = s.lam⁻¹ ^ a := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, mul_one]
  have h1 : ∀ a : ℕ, s.lam⁻¹ ^ a ≤ 1 := fun a => pow_le_one₀ hu0.le (by linarith)
  simp only [Sc.invLambdaPow, Sc.invLambdaPowNN]
  refine ⟨Real.coe_toNNReal _ (by positivity), (hInvPowCancel 12 4).le.trans (h1 12), h1 16,
    (pow_le_of_le_one hu0.le (by linarith) (by norm_num)).trans hu2, fun r hr => ?_⟩
  have hRLeLamPowTwenty : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (show 0 ≤ s.lam ^ 16 by positivity)
    rwa [mul_assoc, (hInvPowCancel 0 16 : s.lam⁻¹ ^ 16 * s.lam ^ 16 = _), pow_zero, mul_one,
      ← pow_add] at this
  constructor
  · rw [← div_eq_mul_inv, div_le_one
      ((mul_pos (by norm_num) (pow_pos (by linarith) 60)).trans_le hIndexJ)]
    nlinarith [(by simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) hRLeLamPowTwenty 3 :
      (r : ℝ) ^ 3 ≤ s.lam ^ 60)]
  · have hs : √(r : ℝ) ≤ s.lam ^ 10 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by linarith [show (s.lam ^ 10) ^ 2 = s.lam ^ 20 by ring]⟩
    calc 9 * √(r : ℝ) * s.lam⁻¹ ^ 16 ≤ 9 * s.lam ^ 10 * s.lam⁻¹ ^ 16 := by gcongr
      _ = 9 * s.lam⁻¹ ^ 6 := by rw [← hInvPowCancel 6 10]; ring
      _ ≤ 1 / 2 := by linarith [pow_le_pow_left₀ hu0.le hu2 6]

theorem eventually_sqrt_bound_le_inv_log_pow_mul (a : ℕ) :
    ∀ᶠ s : Sc in scaleFilter, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.invLogPow a * s.lam := by
  filter_upwards [eventually_mul_log_pow_le_lambda (43 ^ 2) (2 * a + 2), eventually_scale_pos] with s hl hp
  have hq := Real.sq_sqrt (show 0 ≤ s.lam by linarith)
  have hScaledTPowLeSqrtLam : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le
    (by linarith [show (43 * s.t ^ (a + 1)) ^ 2 = 43 ^ 2 * s.t ^ (2 * a + 2) by ring])
  have hsq : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * s.t * √s.lam :=
    Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith [hp.1]) (Real.sqrt_nonneg _),
      by rw [mul_pow, hq]; nlinarith [hp.1, hp.2.1]⟩
  have h := mul_le_mul_of_nonneg_right hScaledTPowLeSqrtLam (Real.sqrt_nonneg s.lam)
  have h1 : (1 : ℝ) ≤ s.t ^ (a + 1) := one_le_pow₀ (by linarith [hp.1])
  have hDiffProdNonneg : 0 ≤ (s.t - 2) * (√s.lam - 43) := mul_nonneg (by linarith [hp.1]) (by linarith)
  rw [pow_succ] at h
  rw [Sc.invLogPow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (by linarith [hp.1]) a)]
  calc (3 + 20 * √(2 * s.t ^ 2 * s.lam + 1)) * s.t ^ a ≤ (43 * s.t * √s.lam) * s.t ^ a :=
        mul_le_mul_of_nonneg_right (by nlinarith [hp.1]) (pow_pos (by linarith [hp.1]) a).le
    _ ≤ s.lam := by nlinarith

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
