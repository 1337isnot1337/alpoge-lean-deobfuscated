/- Reading edition
Bounds the weighted span of a simple Witt vector root using coefficient bounds and
Teichmüller lifts of its initial coordinate and inverse derivative.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.S.SimpleWittRootWeightBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial ArithmeticCore.V.PeriodRepresentation

namespace henselRootWeightStep

theorem weightedSpanBound_hensel_root (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S) (N c n : ℕ)
    (hN : g.natDegree ≤ N) (hg : ∀ k, WittWeightBound p K n x c (g.coeff k)) (hRoot5 : g.eval θ = 0)
    (hu : u * ((derivative g).eval θ).coeff 0 = 1) (hθ : WittWeightBound p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : WittWeightBound p K n x c (WittVector.teichmuller p u)) : WittWeightBound p K n x (coefficientBound4 N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hMatrixProduct, -, int, growth5, mulI, -⟩ := weighted_span_laws p K n η S x
  have hBoundMono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → WittWeightBound p K n x a z → WittWeightBound p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have hBoundZero : ∀ a : ℕ, WittWeightBound p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hBoundPow : ∀ {a : ℕ} {z : WittVector p S}, WittWeightBound p K n x a z → ∀ m : ℕ,
      WittWeightBound p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have hFiltrationPow : ∀ {a : ℝ} {y : S}, y ∈ evalSpace p K n x a → ∀ m : ℕ, y ^ m ∈ evalSpace p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hMatrixProduct _ _ _ _ ih hy
  have hBoundSum : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, WittWeightBound p K n x C (f k)) →
      WittWeightBound p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (WittWeightBound p K n x C) (fun a b ha hb => (growth5 C a b ha hb).1) (hBoundZero C) hf
  have hPowMem16 : ∀ j < n, u ^ p ^ j ∈ evalSpace p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := hFiltrationPow h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ evalSpace p K n x (coefficientBound4 N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show coefficientBound4 N c 0 = c from rfl]
      exact h1
    | succ i =>
      have hLow4 : WittWeightBound p K n x (coefficientBound4 N c i) (wittPrefix θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [wittPrefix, WittVector.coeff_mk, hli, ite_true]
          exact mono (by gcongr; exact_mod_cast coefficient_bound_monotone N c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [wittPrefix, WittVector.coeff_mk, hli, ite_false]
          exact Submodule.zero_mem _
      have hVal2 : WittWeightBound p K n x (c + N * coefficientBound4 N c i : ℕ) (g.eval (wittPrefix θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine hBoundSum _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hBoundMono (by gcongr) (mulI _ _ _ _ (hg k) (hBoundPow hLow4 k))
      have hCoeffEq := eval_coeff_eq_prefix_add_derivative2 (j := i + 1) g θ (by omega)
      rw [hRoot5] at hCoeffEq
      simp only [WittVector.zero_coeff] at hCoeffEq
      have hunit : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hcomp : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (wittPrefix θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hCoeffEq.symm - θ.coeff (i + 1) * hunit
      rw [hcomp]
      refine Submodule.neg_mem _ ?_
      have hProdBound := hMatrixProduct _ _ _ _ (hPowMem16 (i + 1) hj) (hVal2 (i + 1) hj)
      refine mono ?_ hProdBound
      have hb : c + (c + N * coefficientBound4 N c i) ≤ coefficientBound4 N c (i + 1) := by
        show _ ≤ 2 * c + (N + 1) * coefficientBound4 N c i
        nlinarith [Nat.zero_le (coefficientBound4 N c i)]
      calc _ = ((c + (c + N * coefficientBound4 N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast coefficient_bound_monotone N c hj.le) (main j hj)

theorem simple_root_weight_add_le_pow (N c j : ℕ) : coefficientBound4 N c j + c ≤ 2 * (N + c + 3) ^ (j + 1) := by
  induction j with
  | zero => show c + c ≤ 2 * (N + c + 3) ^ (0 + 1); rw [zero_add, pow_one]; omega
  | succ j ih =>
    show 2 * c + (N + 1) * coefficientBound4 N c j + c ≤ 2 * (N + c + 3) ^ (j + 1 + 1)
    rw [pow_succ]
    nlinarith [Nat.zero_le (coefficientBound4 N c j)]

theorem simpleRootWeightBound_le_apply {G : ℕ → ℕ} (hG : Good G) (N c n : ℕ) : coefficientBound4 N c n ≤ G (N + c + n + 1) := by
  have h1 := simple_root_weight_add_le_pow N c n
  have hbase : N + c + 3 ≤ N + c + n + 1 + 2 := by omega
  have h2 : (N + c + 3) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (n + 1) := Nat.pow_le_pow_left hbase _
  have h3 : 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (N + c + n + 1 + 2) := by
    calc 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) * (N + c + n + 1 + 2) ^ (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (N + c + n + 1 + 2) ^ (n + 2) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := hG.2 (N + c + n + 1)
  omega

theorem lt_apply4 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem monotone_iterate_apply2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact (lt_apply4 hG _).le

theorem apply_succ_le_jump {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : G (b + 1) ≤ jump2 G b := by
  have hk : ∀ k, b + k ≤ G^[k] b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; have := lt_apply4 hG (G^[k] b); omega
  have h2 : G (b + 1) ≤ G^[2] b := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (lt_apply4 hG b)
  exact h2.trans (monotone_iterate_apply2 hG b (by have := hk 99; omega))

end henselRootWeightStep

open henselRootWeightStep in
theorem hensel_root_step_holds : henselRootWeightStep := by
  intro G G' hIndexJ N c n
  refine ⟨coefficientBound4 N c n, ?_, ?_⟩
  · calc coefficientBound4 N c n ≤ G (N + c + n + 1) := simpleRootWeightBound_le_apply hIndexJ.1 N c n
      _ ≤ jump2 G (N + c + n) := apply_succ_le_jump hIndexJ.1 _
      _ ≤ G' (N + c + n) := by simpa using hIndexJ.2 (N + c + n)
  · intro p _ K _ _ η S _ _ x g θ u hN hg hRoot5 hu hθ hu'
    exact weightedSpanBound_hensel_root p K η S x g θ u N c n hN hg hRoot5 hu hθ hu'

end ArithmeticCore.V.Vojta.TransferCertificate
