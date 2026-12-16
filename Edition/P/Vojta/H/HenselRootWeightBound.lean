/- Reading edition
Proves a weighted Hensel bound, a root of a bounded-coefficient polynomial with unit
derivative has weight bounded by a recursive constant, which is then bounded by a
self-power tower.
Warning: `hIdLe3` carries two meanings here, the coefficient identity for the prefix
polynomial and the bound `id ≤ G`. The name with a prime mark is the weight bound for
the inverse derivative unit.
-/

module
public import P.Vojta.T.TransferCertificateStepStatements
public import P.Vojta.S.SimpleWittRootWeightBounds

@[expose] public section

namespace ArithmeticCore.V.Vojta.TransferCertificate
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.PeriodRepresentation Polynomial

private theorem hensel_root_weight_bound_aux (N c n : ℕ) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]
    (η S : Type) [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X])
    (θ : WittVector p S) (u : S) (hN : g.natDegree ≤ N) (hg : ∀ k, WittWeightBound p K n x c (g.coeff k))
    (hRoot5 : g.eval θ = 0) (hu : u * ((derivative g).eval θ).coeff 0 = 1)
    (hθ : WittWeightBound p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : WittWeightBound p K n x c (WittVector.teichmuller p u)) :
    WittWeightBound p K n x (coefficientBound4 N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hAddLaw, -, int, hNegLaw, mulI, -⟩ := weighted_span_laws p K n η S x
  have hSpanBoundMono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → WittWeightBound p K n x a z →
      WittWeightBound p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have hBoundZero : ∀ a : ℕ, WittWeightBound p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have hBoundPow : ∀ {a : ℕ} {z : WittVector p S}, WittWeightBound p K n x a z → ∀ m : ℕ,
      WittWeightBound p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih =>
      rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have hMemPowBound : ∀ {a : ℝ} {y : S}, y ∈ evalSpace p K n x a → ∀ m : ℕ,
      y ^ m ∈ evalSpace p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact hAddLaw _ _ _ _ ih hy
  have hSumSpanBound : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S),
      (∀ k ∈ s, WittWeightBound p K n x C (f k)) → WittWeightBound p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (WittWeightBound p K n x C) (fun a b ha hb => (hNegLaw C a b ha hb).1)
      (hBoundZero C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ evalSpace p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    convert hMemPowBound h1 (p ^ j) using 2
    push_cast; ring
  have main : ∀ j < n,
      θ.coeff j ∈ evalSpace p K n x (coefficientBound4 N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rwa [WittVector.teichmuller_coeff_zero] at h1
    | succ i =>
      have hInitSpan : WittWeightBound p K n x (coefficientBound4 N c i) (wittPrefix θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [wittPrefix, WittVector.coeff_mk, hli, ↓reduceIte]
          exact mono (by gcongr; exact_mod_cast coefficient_bound_monotone N c (show l ≤ i by omega))
            (ih l hli hl)
        · simp only [wittPrefix, WittVector.coeff_mk, hli, ↓reduceIte]
          exact Submodule.zero_mem _
      have hEvalSpan : WittWeightBound p K n x (c + N * coefficientBound4 N c i : ℕ) (g.eval (wittPrefix θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine hSumSpanBound _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hSpanBoundMono (by gcongr) (mulI _ _ _ _ (hg k) (hBoundPow hInitSpan k))
      have hIdLe3 := eval_coeff_eq_prefix_add_derivative2 (j := i + 1) g θ (by omega)
      rw [hRoot5] at hIdLe3
      simp only [WittVector.zero_coeff] at hIdLe3
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hThetaCoeffSucc : θ.coeff (i + 1) =
          -(u ^ p ^ (i + 1) * (g.eval (wittPrefix θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hIdLe3.symm - θ.coeff (i + 1) * hD
      rw [hThetaCoeffSucc]
      refine Submodule.neg_mem _ (mono ?_ (hAddLaw _ _ _ _ (hu0 (i + 1) hj) (hEvalSpan (i + 1) hj)))
      have hb : c + (c + N * coefficientBound4 N c i) ≤ coefficientBound4 N c (i + 1) := by
        change _ ≤ 2 * c + (N + 1) * coefficientBound4 N c i
        nlinarith [Nat.zero_le (coefficientBound4 N c i)]
      calc _ = ((c + (c + N * coefficientBound4 N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by
            push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast coefficient_bound_monotone N c hj.le) (main j hj)

private theorem simple_root_bound_le_pow (N c : ℕ) : ∀ j, coefficientBound4 N c j ≤ (N + 3) ^ j * c
  | 0 => by simp [coefficientBound4]
  | j + 1 => by
    have ih := simple_root_bound_le_pow N c j
    have h1 : 1 ≤ (N + 3) ^ j := Nat.one_le_pow _ _ (by omega)
    change 2 * c + (N + 1) * coefficientBound4 N c j ≤ _
    rw [pow_succ]
    nlinarith [Nat.zero_le c, Nat.zero_le ((N + 1) * coefficientBound4 N c j)]

private theorem simple_root_bound_le_tower (N c n : ℕ) :
    coefficientBound4 N c n ≤ (N + c + n + 2) ^ (N + c + n + 2) := by
  refine (simple_root_bound_le_pow N c n).trans ?_
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  calc (N + 3) ^ n * c ≤ (N + c + n + 2) ^ n * (N + c + n + 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by omega)
    _ = (N + c + n + 2) ^ (n + 1) := (pow_succ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem hensel_root_step_holds : henselRootWeightStep := by
  rintro G G' ⟨⟨-, hG⟩, hGPrimeBound⟩ N c n
  have hIdLe3 : id ≤ G := fun b =>
    (by omega : b ≤ b + 2).trans ((Nat.lt_pow_self (by omega : 1 < b + 2)).le.trans (hG b))
  refine ⟨coefficientBound4 N c n, ?_, fun p _ K _ _ η S _ _ x g θ u =>
    hensel_root_weight_bound_aux N c n p K η S x g θ u⟩
  set b := N + c + n
  have h1 : 1 ≤ G^[99] b :=
    (Nat.one_le_pow _ _ (by omega)).trans ((hG b).trans
      (Function.monotone_iterate_of_id_le hIdLe3 (by omega : 1 ≤ 99) b))
  calc coefficientBound4 N c n ≤ G b := (simple_root_bound_le_tower N c n).trans (hG b)
    _ = G^[1] b := rfl
    _ ≤ jump2 G b := Function.monotone_iterate_of_id_le hIdLe3 h1 b
    _ = jump2^[1] G b := rfl
    _ ≤ G' b := hGPrimeBound b

end ArithmeticCore.V.Vojta.TransferCertificate
