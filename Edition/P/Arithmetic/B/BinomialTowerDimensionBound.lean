/- Reading edition
Shows sums of binomial monomials in two sections times vanishing-controlled elements are
injective, giving the lower bound (n+1)·dim W for the dimension of the product space.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair

open Module

namespace BinomialIndependence

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem regular_pow2 (hL : FunctionFieldInputs) (P : Place5 k F) {a : F} (ha : P.OrderAtLeast3 0 a) (m : ℕ) :
    P.OrderAtLeast3 0 (a ^ m) := by
  induction m with
  | zero => exact Or.inr (by rw [pow_zero, P.order_one13 hL.existence3])
  | succ m ih => simpa [pow_succ] using P.bounded_mul67 hL.existence3 ih ha

theorem first_coeff_zero_of_binomial_relation (hL : FunctionFieldInputs) {s s' : F} {Γ : Finset (Place5 k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.order3 s = 1 ∧ P.order3 s' = 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.OrderAtLeast3 0 w) ∧ ((∀ P ∈ Γ, P.OrderAtLeast3 1 w) → w = 0))
    (n : ℕ) (w : Fin (n + 1) → F) (hw : ∀ i, w i ∈ W)
    (h : ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0) : w 0 = 0 := by
  have hM := hL.existence3
  refine (hW _ (hw 0)).2 fun P hP => ?_
  obtain ⟨h1, h0⟩ := hΓ P hP
  have hs1 : P.OrderAtLeast3 1 s := Or.inr h1.ge
  have hs0 : P.OrderAtLeast3 0 s := P.bounded_mono232 (by norm_num) hs1
  have hTailZero : P.OrderAtLeast3 0 s' := Or.inr h0.ge
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero, Fin.val_succ] at h
  have hTail31 : P.OrderAtLeast3 1 (∑ i : Fin n, s ^ ((i : ℕ) + 1) * s' ^ (n - ((i : ℕ) + 1)) * w i.succ) := by
    refine P.bounded_sum27 hL.dualSpan _ 1 _ fun i _ => ?_
    have hp : P.OrderAtLeast3 (0 + 1) (s ^ (i : ℕ) * s) := P.bounded_mul67 hM (regular_pow2 hL P hs0 _) hs1
    rw [← pow_succ] at hp
    have := P.bounded_mul67 hM (P.bounded_mul67 hM hp (regular_pow2 hL P hTailZero (n - ((i : ℕ) + 1))))
      ((hW _ (hw i.succ)).1 P hP)
    exact P.bounded_mono232 (by norm_num) this
  have hhead : P.OrderAtLeast3 1 (s' ^ n * w 0) := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact P.bounded_neg7 hM hTail31
  by_cases hw0 : w 0 = 0
  · exact Or.inl hw0
  rcases hhead with hz | hz
  · exact absurd hz (mul_ne_zero (pow_ne_zero _ hs') hw0)
  refine Or.inr ?_
  rw [hM k F P _ _ (pow_ne_zero _ hs') hw0, P.order_pow18 hM hs', h0, mul_zero, zero_add] at hz
  exact hz

theorem binomial_combination_injective (hL : FunctionFieldInputs) {s s' : F} {Γ : Finset (Place5 k F)} {W : Submodule k F}
    (hΓ : ∀ P ∈ Γ, P.order3 s = 1 ∧ P.order3 s' = 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hW : ∀ w ∈ W, (∀ P ∈ Γ, P.OrderAtLeast3 0 w) ∧ ((∀ P ∈ Γ, P.OrderAtLeast3 1 w) → w = 0)) (n : ℕ) :
    ∀ w : Fin (n + 1) → F, (∀ i, w i ∈ W) →
      ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i = 0 → ∀ i, w i = 0 := by
  induction n with
  | zero =>
    intro w hw h i
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact first_coeff_zero_of_binomial_relation hL hΓ hs' hW 0 w hw h
  | succ n ih =>
    intro w hw h
    have h0 := first_coeff_zero_of_binomial_relation hL hΓ hs' hW (n + 1) w hw h
    rw [Fin.sum_univ_succ, h0, mul_zero, zero_add] at h
    have hsum : s * ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * w i.succ = 0 := by
      rw [Finset.mul_sum, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.val_succ, Nat.add_sub_add_right, pow_succ]
      ring
    have hTail31 := ih (fun i => w i.succ) (fun i => hw _) ((mul_eq_zero.mp hsum).resolve_left hs)
    intro i
    exact Fin.cases h0 hTail31 i

def pencilPowerLinearMap (s s' : F) (W : Submodule k F) (n : ℕ) : (Fin (n + 1) → W) →ₗ[k] F where
  toFun w := ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F)
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum]

end BinomialIndependence

open BinomialIndependence in
theorem tower_dimension_bound_holds : PencilPowerRankBoundOfCurveFacts := by
  intro hL k F _ _ _ _ s s' Γ W n hs hs' hΓ hN hW
  have hinj : Function.Injective (pencilPowerLinearMap s s' W n) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) = 0 at hw
    have h0 := binomial_combination_injective hL hΓ hs hs' hW n (fun i => (w i : F)) (fun i => (w i).2) hw
    funext i
    exact Subtype.ext (h0 i)
  have hmem : ∀ x ∈ ({s, s'} : Set F), x ∈ Submodule.span k {s, s'} := fun x hx =>
    Submodule.subset_span hx
  have hrange : LinearMap.range (pencilPowerLinearMap s s' W n) ≤
      (Submodule.span k {s, s'} ^ n * W : Submodule k F) := by
    rintro _ ⟨w, rfl⟩
    change ∑ i : Fin (n + 1), s ^ (i : ℕ) * s' ^ (n - i) * (w i : F) ∈ _
    refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ (w i).2
    have hp := Submodule.mul_mem_mul
      (Submodule.pow_mem_pow _ (hmem s (by simp)) (i : ℕ))
      (Submodule.pow_mem_pow _ (hmem s' (by simp)) (n - i))
    rwa [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp i.2)] at hp
  have : Module.Finite k (Submodule.span k {s, s'} ^ n * W : Submodule k F) :=
    Module.Finite.iff_fg.mpr ((Submodule.FG.pow (Submodule.fg_span (Set.toFinite _)) n).mul
      (Module.Finite.iff_fg.mp hN))
  calc (n + 1) * finrank k W = finrank k (Fin (n + 1) → W) := by
        simp [Module.finrank_pi_fintype]
    _ = finrank k (LinearMap.range (pencilPowerLinearMap s s' W n)) :=
        (LinearMap.finrank_range_of_inj hinj).symm
    _ ≤ _ := Submodule.finrank_mono hrange

end ArithmeticCore.ValuedFunctionFields.Pair
