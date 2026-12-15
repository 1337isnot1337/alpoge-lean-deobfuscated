/- Reading edition
Derives a recursive weight bound for simple Witt roots from the filtration laws by
expressing each positive coordinate of polynomial evaluation through earlier coordinates
and the derivative.
-/

module
public import P.Vojta.E.EvaluatedWittFiltrationLawsPart2
public import Mathlib

@[expose] public section

namespace ArithmeticCore.V.PeriodRepresentation
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials Polynomial

section Witt
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem coeff_iterate_verschiebung_of_lt (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem coeff_iterate_verschiebung_self (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem mul_iterate_verschiebung (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply (⇑WittVector.verschiebung) j d, ih,
      Function.iterate_succ_apply' (⇑WittVector.frobenius), Function.iterate_succ_apply (⇑WittVector.verschiebung)]
    congr 1
    rw [mul_comm _ d, WittVector.verschiebung_mul_frobenius, mul_comm]

theorem coeff_zero_iterate_frobenius4 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def wittPrefix (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def wittTail2 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem witt_prefix_add_tail (a : WittVector p S) (j : ℕ) : wittPrefix a j + wittTail2 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [wittPrefix, wittTail2, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [wittPrefix, wittTail2, WittVector.coeff_mk]; split_ifs <;> simp

theorem tail_eq_iterate_verschiebung_shift (a : WittVector p S) (j : ℕ) :
    wittTail2 a j = (⇑WittVector.verschiebung)^[j] ((wittTail2 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [wittTail2, WittVector.coeff_mk, hi]

theorem coeff_add_iterate_verschiebung3 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      wittPrefix y j + (⇑WittVector.verschiebung)^[j] ((wittTail2 y j).shift j + e) := by
    rw [iterate_map_add, ← tail_eq_iterate_verschiebung_shift, ← add_assoc, witt_prefix_add_tail]
  rw [hsum, WittVector.coeff_add_of_disjoint, coeff_iterate_verschiebung_self, WittVector.add_coeff_zero,
    WittVector.shift_coeff]
  · simp [wittPrefix, wittTail2, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (coeff_iterate_verschiebung_of_lt _ hi)
    · exact Or.inl (by simp [wittPrefix, WittVector.coeff_mk, hi])

theorem eval_coeff_zero_congr (f : (WittVector p S)[X]) {a b : WittVector p S} (h : a.coeff 0 = b.coeff 0) :
    (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  have hp : ∀ m : ℕ, (a ^ m).coeff 0 = (b ^ m).coeff 0 := by
    intro m
    induction m with
    | zero => rw [pow_zero, pow_zero]
    | succ m ih => rw [pow_succ, pow_succ, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, ih, h]
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [eval_add, eval_add, WittVector.add_coeff_zero, WittVector.add_coeff_zero, hf, hg]
  | monomial m r => rw [eval_monomial, eval_monomial, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, hp]

theorem eval_coeff_eq_prefix_add_derivative2 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ} (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (wittPrefix θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  have hRemainingCoeffZero : (wittTail2 θ j).coeff 0 = 0 := by simp [wittTail2, WittVector.coeff_mk, hj]
  have hd : ((wittTail2 θ j).shift j).coeff 0 = θ.coeff j := by
    simp [WittVector.shift_coeff, wittTail2, WittVector.coeff_mk]
  obtain ⟨k, hk⟩ := binomExpansion g (wittPrefix θ j) (wittTail2 θ j)
  have key : g.eval θ = g.eval (wittPrefix θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (wittPrefix θ j) + k * wittTail2 θ j) *
        (wittTail2 θ j).shift j) := by
    rw [← mul_iterate_verschiebung, ← tail_eq_iterate_verschiebung_shift]
    conv_lhs => rw [← witt_prefix_add_tail θ j]
    rw [hk]; ring
  have hw : ((derivative g).eval (wittPrefix θ j) + k * wittTail2 θ j).coeff 0 = ((derivative g).eval θ).coeff 0 := by
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, hRemainingCoeffZero, mul_zero, add_zero]
    exact eval_coeff_zero_congr _ (by simp [wittPrefix, WittVector.coeff_mk, hj])
  rw [key, coeff_add_iterate_verschiebung3, WittVector.mul_coeff_zero, coeff_zero_iterate_frobenius4, hd, hw]

end Witt

def coefficientBound4 (G c : ℕ) : ℕ → ℕ
  | 0 => c
  | j + 1 => 2 * c + (G + 1) * coefficientBound4 G c j

theorem coefficient_bound_monotone (G c : ℕ) : Monotone (coefficientBound4 G c) :=
  monotone_nat_of_le_succ fun j => by
    show coefficientBound4 G c j ≤ 2 * c + (G + 1) * coefficientBound4 G c j
    nlinarith [Nat.zero_le (coefficientBound4 G c j), Nat.zero_le G]

theorem simple_root_weight_of_span_laws (hs : weightedSpanLawsStatement) : simpleRootWeightStatement := by
  intro G c n
  refine ⟨coefficientBound4 G c n, ?_⟩
  intro p _ K _ _ η S _ _ x g θ u hG hg hGCoeff hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, hAddMem, -, int, hScalarMem, mulI, -⟩ := hs p K n η S x
  have hBoundMono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → WittWeightBound p K n x a z → WittWeightBound p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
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
      exact hAddMem _ _ _ _ ih hy
  have hBoundSum : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, WittWeightBound p K n x C (f k)) →
      WittWeightBound p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (WittWeightBound p K n x C) (fun a b ha hb => (hScalarMem C a b ha hb).1) (hBoundZero C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ evalSpace p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := hFiltrationPow h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ evalSpace p K n x (coefficientBound4 G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show coefficientBound4 G c 0 = c from rfl]
      exact h1
    | succ i =>
      have hInitialPartBound : WittWeightBound p K n x (coefficientBound4 G c i) (wittPrefix θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [wittPrefix, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast coefficient_bound_monotone G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [wittPrefix, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have hEvalInitialBound : WittWeightBound p K n x (c + G * coefficientBound4 G c i : ℕ) (g.eval (wittPrefix θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine hBoundSum _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact hBoundMono (by gcongr) (mulI _ _ _ _ (hg k) (hBoundPow hInitialPartBound k))
      have hCoeffEq := eval_coeff_eq_prefix_add_derivative2 (j := i + 1) g θ (by omega)
      rw [hGCoeff] at hCoeffEq
      simp only [WittVector.zero_coeff] at hCoeffEq
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hThetaCoeffSucc : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (wittPrefix θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * hCoeffEq.symm - θ.coeff (i + 1) * hD
      rw [hThetaCoeffSucc]
      refine Submodule.neg_mem _ ?_
      have hm := hAddMem _ _ _ _ (hu0 (i + 1) hj) (hEvalInitialBound (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * coefficientBound4 G c i) ≤ coefficientBound4 G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * coefficientBound4 G c i
        nlinarith [Nat.zero_le (coefficientBound4 G c i)]
      calc _ = ((c + (c + G * coefficientBound4 G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast coefficient_bound_monotone G c hj.le) (main j hj)

theorem simple_root_weight : simpleRootWeightStatement := simple_root_weight_of_span_laws weighted_span_laws

end ArithmeticCore.V.PeriodRepresentation
