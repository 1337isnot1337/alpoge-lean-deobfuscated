/- Reading edition
Proves the chart reaches all matrices with loosely reduced Gram data and that the period
point map has no nonzero direction with vanishing derivative along a line, giving an
immersion property.
-/

import Mathlib
import P.AdditionalResults.A.AnalyticCalculusAndBlockMatrices

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace GrowthBounds.GraphParametrization
open Finset PfaffianCounting PfaffianCounting.A Real
variable {g : ℕ}

theorem exists_param_of_gram_approx_loose {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : IsSplitGadget g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (hOffDiag8 : ∀ i j, i < j → |ν i j| ≤ 3 / 4) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i)
    (hη : ∀ i, 16 * η ≤ d i) (h : ∀ i j, i ≤ j → |ldlEntry Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, leftParameter p t = X p) ∧ (∀ i, inverseDiagonal i t = ldlEntry Y i i) ∧ ∀ i j, i ≤ j → gramEntry i j t = Y i j := by
  have w : ∀ i, d i - η ≤ ldlEntry Y i i ∧ ldlEntry Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have hDiagPos : ∀ i, 0 < ldlEntry Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then ldlEntry Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = ldlEntry Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * ldlEntry Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨hDiagPos _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : KernelTestBounds g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / ldlEntry Y p.1.1 p.1.1 / 2 - 1 else ldlEntry Y p.1.1 p.1.2 / ldlEntry Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, diagonalFactor i t = D i / ldlEntry Y i i := fun i => by
    have a := div_pos (D2 i).1 (hDiagPos i)
    have b := (div_lt_iff₀ (hDiagPos i)).2 (D2 i).2
    rw [diagonalFactor, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [scaledArctan_tan (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, hIdem4 k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [cumProd_succ, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, inverseDiagonal i t = ldlEntry Y i i := fun i => by rw [inverseDiagonal, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → nu2 i j t = ldlEntry Y i j / ldlEntry Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (hDiagPos i).ne']; exact (wittVariables t).one i
    · rw [nu2, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine scaledArctan_tan ?_
      have a := abs_sub_abs_le_abs_sub (ldlEntry Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (hDiagPos i), div_lt_one (hDiagPos i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (hOffDiag8 i j l) (d0 i).le]
  refine ⟨t, fun p => scaledArctan_tan (hX p), e1, fun i j hij => ?_⟩
  rw [gramEntry, gramForm_eq_diag_add_sum (wittVariables t), e1, e2 i j hij, mul_div_cancel₀ _ (hDiagPos i).ne', routed_value_eq_sub_sum, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (hDiagPos k).ne', mul_div_assoc]

theorem eq_zero_of_scaledArctan_line_deriv_zero {a b : ℝ} (h : HasDerivAt (fun s : ℝ => exceptionRateNNReal (a + s * b)) 0 0) : b = 0 := by
  have k := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).arctan.const_mul (2 / π)).unique h
  have p : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.1 (by linarith : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) * b = 0)).resolve_left p

def lowPair (t ξ : KernelTestBounds g → ℝ) (f : hasGraphSizeBound (KernelTestBounds g)) : Prop := HasDerivAt (fun s : ℝ => f (t + s • ξ)) 0 0

theorem eq_zero_of_periodPoint_line_deriv_zero {t ξ : KernelTestBounds g → ℝ} (h : ∀ p, HasDerivAt (fun s : ℝ => signMatrix (t + s • ξ) p) 0 0) : ξ = 0 := by
  have mul : ∀ {f f'}, lowPair t ξ f → lowPair t ξ f' → lowPair t ξ fun x => f x * f' x := fun a b => (HasDerivAt.mul a b).congr_deriv (by simp)
  have inv : ∀ {f}, lowPair t ξ f → (∀ x, f x ≠ 0) → lowPair t ξ fun x => (f x)⁻¹ := fun a b => (HasDerivAt.inv a (b _)).congr_deriv (by simp)
  have y : ∀ i j, i ≤ j → lowPair t ξ (gramEntry i j) := fun i j l => by
    simpa [lowPair, signMatrix, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h ⟨(i, j), l⟩)
  have k : ∀ i, lowPair t ξ (inverseDiagonal i) ∧ ∀ j, i ≤ j → lowPair t ξ (nu2 i j) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
    have a : ∀ j, i ≤ j → lowPair t ξ fun x => inverseDiagonal i x * nu2 i j x := fun j l => by
      have e : (fun x => inverseDiagonal i x * nu2 i j x) = fun x => gramEntry i j x - ∑ k ∈ Iio i, inverseDiagonal k x * nu2 k i x * nu2 k j x :=
        funext fun x => by rw [gramEntry, gramForm_eq_diag_add_sum (wittVariables x), add_sub_cancel_right]
      rw [e]
      have m : ∀ k ∈ Iio i, lowPair t ξ fun x => inverseDiagonal k x * nu2 k i x * nu2 k j x := fun k hk =>
        have hk := mem_Iio.1 hk
        mul (mul (ih k hk).1 ((ih k hk).2 i hk.le)) ((ih k hk).2 j (hk.le.trans l))
      exact (HasDerivAt.fun_sub (y i j l) (HasDerivAt.fun_sum m)).congr_deriv (by simp)
    have b : lowPair t ξ (inverseDiagonal i) := by simpa only [(wittVariables _).one, mul_one] using a i le_rfl
    exact ⟨b, fun j l => by
      simpa only [inv_mul_cancel_left₀ ((inverse_diagonal_bounds _).pos i).ne'] using mul (inv b fun x => ((inverse_diagonal_bounds x).pos i).ne') (a j l)⟩
  have e : ∀ n ≤ g, lowPair t ξ (hIdem4 n) := fun n hn => by
    cases n with
    | zero => exact hasDerivAt_const _ (1 : ℝ)
    | succ n => simpa only [inverseDiagonal, inv_inv] using inv (k ⟨n, hn⟩).1 fun x => ((inverse_diagonal_bounds x).pos _).ne'
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact eq_zero_of_scaledArctan_line_deriv_zero (a := t (.inl p)) (by
      simpa [signMatrix, leftParameter, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h p))
  rcases hij.eq_or_lt with q | l
  · obtain rfl : i = j := q
    have r := mul (inv (e i i.2.le) fun x => (cumProd_pos _ x).ne') (e (i + 1) i.2)
    simp only [cumProd_succ, inv_mul_cancel_left₀ (cumProd_pos _ _).ne', diagonalFactor, dif_pos i.2] at r
    exact eq_zero_of_scaledArctan_line_deriv_zero (a := t (.inr ⟨(i, i), hij⟩)) (by simpa using (HasDerivAt.sub_const 2 r).const_mul (1 / 2 : ℝ))
  · have r := (k i).2 j hij
    rw [nu2, dif_pos (show i < j from l)] at r
    exact eq_zero_of_scaledArctan_line_deriv_zero r

end GrowthBounds.GraphParametrization
