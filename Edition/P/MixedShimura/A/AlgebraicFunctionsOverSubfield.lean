/- Reading edition
Defines functions given by polynomials with coefficients in a subfield of ℂ and proves
closure under arithmetic, sums, products, determinants and ultralimits, plus countability
and derivative rules for such polynomials.
-/

import P.MixedShimura.U.UltralimitRealizationOfModelPoints
import P.MixedShimura.E.ExponentialMonomialAndEmbeddingLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def IsPolynomialOver {ι : Type} (K : Subfield ℂ) (f : (ι → ℂ) → ℂ) : Prop := ∃ P, Over K P ∧ ∀ x, f x = eval x P
namespace IsPolynomialOver
variable {ι : Type} {K : Subfield ℂ} {f f' : (ι → ℂ) → ℂ}
theorem coord3 (i : ι) : IsPolynomialOver K fun x => x i := ⟨X i, over_X K i, fun _ => (eval_X _).symm⟩
theorem const {c : ℂ} (h : c ∈ K) : IsPolynomialOver K fun _ : ι → ℂ => c := ⟨C c, over_C h, fun _ => (eval_C _).symm⟩
theorem mul (h : IsPolynomialOver K f) (h' : IsPolynomialOver K f') : IsPolynomialOver K fun x => f x * f' x :=
  let ⟨P, a, b⟩ := h
  let ⟨Q, c, d⟩ := h'
  ⟨P * Q, a.mul c, fun x => by rw [map_mul, ← b, ← d]⟩
theorem add (h : IsPolynomialOver K f) (h' : IsPolynomialOver K f') : IsPolynomialOver K fun x => f x + f' x :=
  let ⟨P, a, b⟩ := h
  let ⟨Q, c, d⟩ := h'
  ⟨P + Q, fun m => by simpa using add_mem (a m) (c m), fun x => by rw [map_add, ← b, ← d]⟩
theorem sub2 (h : IsPolynomialOver K f) (h' : IsPolynomialOver K f') : IsPolynomialOver K fun x => f x - f' x := by
  simpa [sub_eq_add_neg] using h.add ((const (neg_mem K.one_mem)).mul h')
theorem sum2 {α : Type} (s : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ a, IsPolynomialOver K (f a)) : IsPolynomialOver K fun x => ∑ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K.zero_mem
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih
theorem abelianProd {α : Type} (s : Finset α) {f : α → (ι → ℂ) → ℂ} (h : ∀ a, IsPolynomialOver K (f a)) : IsPolynomialOver K fun x => ∏ a ∈ s, f a x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const K.one_mem
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using (h a).mul ih
theorem det {n : Type} [Fintype n] [DecidableEq n] {A : (ι → ℂ) → Matrix n n ℂ} (h : ∀ i j, IsPolynomialOver K fun x => A x i j) :
    IsPolynomialOver K fun x => (A x).det := by
  simp only [det_apply']
  exact sum2 _ fun σ => (const (intCast_mem K _)).mul (abelianProd _ fun i => h _ _)
theorem ev {σ : Type} {P : MvPolynomial σ ℂ} (hP : Over K P) {e : (ι → ℂ) → σ → ℂ} (h : ∀ k, IsPolynomialOver K fun x => e x k) :
    IsPolynomialOver K fun x => eval (e x) P := by
  choose Q h1 h2 using h
  exact ⟨bind₁ Q P, over_bind hP Q h1, fun x => by rw [eval_bind]; simp only [← h2]⟩
theorem eq_zero_iff_eventually_eq_zero (h : IsPolynomialOver K f) {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : IsAlgebraicUltralimit K 𝒰 x ξ) :
    f ξ = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) = 0 := by
  obtain ⟨P, b, c⟩ := h
  simp only [c]; exact a P b
theorem eq (h : IsPolynomialOver K f) (h' : IsPolynomialOver K f') {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : IsAlgebraicUltralimit K 𝒰 x ξ) :
    f ξ = f' ξ ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) = f' (x m) := by
  simpa only [sub_eq_zero] using (h.sub2 h').eq_zero_iff_eventually_eq_zero a
theorem discriminant_ne_zero_of_adjoint (h : IsPolynomialOver K f) {𝒰 : Ultrafilter ℕ} {x : ℕ → ι → ℂ} {ξ : ι → ℂ} (a : IsAlgebraicUltralimit K 𝒰 x ξ) :
    f ξ ≠ 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (x m) ≠ 0 := by
  rw [Ne, h.eq_zero_iff_eventually_eq_zero a]; exact Ultrafilter.eventually_not.symm
end IsPolynomialOver
theorem Over.mono {σ : Type} {K K' : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (e : K ≤ K') : Over K' P :=
  fun m => e (h m)
theorem Over.pderiv2 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (k : σ) : Over K (pderiv k P) := by
  obtain ⟨Q, rfl⟩ := over_iff_exists_map.1 h
  exact over_iff_exists_map.2 ⟨MvPolynomial.pderiv k Q, pderiv_map.symm⟩
theorem countable_polynomials_over (σ : Type) [Fintype σ] (K : Subfield ℂ) [Countable K] : {P : MvPolynomial σ ℂ | Over K P}.Countable := by
  have : Countable (MvPolynomial σ K) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    exact MvPolynomial.cardinalMk_le_max.trans (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)
  exact (Set.countable_range (MvPolynomial.map K.subtype)).mono fun P h => over_iff_exists_map.1 h
theorem has_deriv_at_mv_polynomial_eval2 {σ : Type} [Fintype σ] {x : ℂ → σ → ℂ} {x' : σ → ℂ} {t : ℂ}
    (h : ∀ k, HasDerivAt (fun s => x s k) (x' k) t) (P : MvPolynomial σ ℂ) :
    HasDerivAt (fun s => eval (x s) P) (∑ k, eval (x t) (pderiv k P) * x' k) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq => simpa [add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    convert hp.fun_mul (h i) using 1
    have : ∀ k, eval (x t) (pderiv k (p * X i)) * x' k =
        eval (x t) (pderiv k p) * x' k * x t i + if k = i then eval (x t) p * x' k else 0 := fun k => by
      rw [pderiv_mul, map_add, map_mul, map_mul, eval_X]
      by_cases e : k = i
      · rw [e, pderiv_X_self, if_pos rfl, map_one]; ring
      · rw [pderiv_X_of_ne (Ne.symm e), if_neg e, map_zero]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul]
theorem analytic_at_mv_polynomial_eval {σ E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E → σ → ℂ} {w : E}
    (h : ∀ k, AnalyticAt ℂ (fun s => x s k) w) (P : MvPolynomial σ ℂ) : AnalyticAt ℂ (fun s => eval (x s) P) w := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq => simpa using hp.fun_add hq
  | mul_X p i hp => simpa using hp.fun_mul (h i)
end MixedShimura2
