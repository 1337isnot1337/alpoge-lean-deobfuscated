/- Reading edition
Bounds tensor power entries by powers of a uniform bound, controls product cardinalities
through logarithmic sums, and carries controlled rational approximations through
tensoring, regrouping powers and signed dyadic expansions.
-/

module

public import P.Auxiliary.C.ControlledApproximationOfTensors

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {P V : Type} {X Y U : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]
  [∀ v, Fintype (U v)]

namespace TensorPow

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] in
theorem abs_tensorPow_le {x : (∀ v, X v) → ℚ} {M : ℝ} (hM : ∀ z, |(x z : ℝ)| ≤ M) (n : ℕ)
    (z : ∀ v, Fin n → X v) :
    |(scale2 n x z : ℝ)| ≤ M ^ n := by
  simp only [scale2, Rat.cast_prod, abs_prod]
  exact (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => hM _).trans_eq (by simp)

theorem exists_exp_entry_bound (x : (∀ v, X v) → ℚ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z, |(x z : ℝ)| ≤ Real.exp A := by
  refine ⟨∑ z, |(x z : ℝ)|, by positivity, fun z => ?_⟩
  linarith [Real.add_one_le_exp (∑ z, |(x z : ℝ)|),
    single_le_sum (f := fun z => |(x z : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ z)]

omit [DecidableEq V] in
theorem prod_card_le_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B) :
    ∏ v, (Fintype.card (X v) : ℝ) ≤ Real.exp B := by
  exact (prod_le_prod₀ (fun _ _ => by positivity) fun _ _ => Real.le_exp_log _).trans
    ((Real.exp_sum _ _).symm.trans_le (Real.exp_le_exp.2 hX))

theorem card_paired_power_le_exp {B : ℝ} (hX : ∑ v, Real.log (Fintype.card (X v)) ≤ B)
    (hY : ∑ v, Real.log (Fintype.card (Y v)) ≤ B) (l : ℕ) :
    (Fintype.card (∀ v, Fin l → X v × Y v) : ℝ) ≤ Real.exp (2 * B * l) := by
  simp only [Fintype.card_pi, Fintype.card_prod, prod_const, card_univ, Fintype.card_fin]
  push_cast
  rw [prod_pow, prod_mul_distrib, show 2 * B * l = l * (B + B) by ring, Real.exp_nat_mul,
    Real.exp_add]
  gcongr
  exacts [prod_card_le_exp hX, prod_card_le_exp hY]

omit [DecidableEq V] in
theorem sum_log_card_power_le {N : ℝ} (hN : ∑ v, Real.log (Fintype.card (X v)) ≤ N) (l : ℕ) :
    ∑ v, Real.log (Fintype.card (Fin l → X v)) ≤ N * l := by
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow, ← mul_sum]
  rw [mul_comm]
  gcongr

end TensorPow

namespace TensorValuation.ControlledApprox

variable {F : TensorValuation P} {x : (∀ v, X v) → ℚ} {y : V → P} {θ δ h s : ℝ}

theorem tensorPow_tensor {l : ℕ} (H : F.ControlledApprox (scale2 l x) y θ δ h s) {b : (∀ v, Y v) → ℚ} (hb : Integral b)
    {β : ℝ}
    (hβ : ∀ z, |(b z : ℝ)| ≤ β) :
    F.ControlledApprox (scale2 l (AuxiliaryTheory.tensor2 x b)) y θ (δ * β ^ l) (h * β ^ l) (s + l * F.val (mkLabeled b y)) := by
  have := (H.tensor2 (hb.scale2 l) (TensorPow.abs_tensorPow_le hβ l)).sub2 (S := scale2 l (AuxiliaryTheory.tensor2 x b))
    (fun v w => (Prod.fst ∘ w, Prod.snd ∘ w)) fun z => by
      simp [scale2, AuxiliaryTheory.tensor2, prod_mul_distrib]
  rwa [F.pow] at this

theorem tensorPow_regroup {m r l ϱ : ℕ} (H : F.ControlledApprox (scale2 m x) y θ δ h s) (hx : Integral x) {M : ℝ}
    (hM : ∀ z, |(x z : ℝ)| ≤ M)
    (hm : m + r = l * ϱ) :
    F.ControlledApprox (scale2 l (scale2 ϱ x)) y θ (δ * M ^ r) (h * M ^ r) (s + r * F.val (mkLabeled x y)) := by
  have e := (finSumFinEquiv.trans (finCongr hm)).trans finProdFinEquiv.symm
  have := (H.tensor2 (hx.scale2 r) (TensorPow.abs_tensorPow_le hM r)).sub2 (S := scale2 l (scale2 ϱ x))
    (fun v w => (Function.uncurry w ∘ e ∘ .inl, Function.uncurry w ∘ e ∘ .inr)) fun z => by
      simp only [scale2, AuxiliaryTheory.tensor2, Function.comp_apply, Function.uncurry_def]
      rw [← Fintype.prod_prod_type', ← e.prod_comp, Fintype.prod_sum_type]
  rwa [F.pow] at this

theorem of_signedDyadicApprox {S : (∀ v, U v) → ℚ} {acc : ℝ} {J : ℕ} (hS : SignedDyadicApprox θ acc J S x)
    (H : ∀ θ', F.ControlledApprox x y θ' δ h s) :
    F.ControlledApprox S y θ (acc + J * (Fintype.card (∀ v, X v) * δ))
      (J * (Fintype.card (∀ v, X v) * h)) (s + F.g y * Real.log J) := by
  obtain ⟨A, k, Z, hDecomposition⟩ := hS
  simpa only [Fintype.card_fin] using ControlledApprox.sum2 (x := S) (fun j => (H (2 ^ k j)⁻¹).signedLocalApply (A j))
    (H θ).nonneg2 fun z => by simpa only [inv_mul_eq_div] using hDecomposition z

end TensorValuation.ControlledApprox

end AuxiliaryTheory
