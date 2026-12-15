/- Reading edition
Proves that the sum over residues mod p of the norms of the unary theta component is
bounded by a shifted Gaussian lattice sum, using termwise norm computation and Gaussian
summability.
-/

module
public import P.Arithmetic.U.UnaryThetaConcentrationStatements

@[expose] public section

namespace ArithmeticCore.ExtendedVars.RationalPlaces

open Real UpperHalfPlane ArithmeticResults
open scoped Classical

namespace UnaryThetaL1Bound

lemma norm_exp_theta_term (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      exp (-(2 * π * τ.im / (48 * p)) * (m : ℝ) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h : 2 * π * Complex.I * τ * m ^ 2 / (48 * p) =
      ((2 * π * (m : ℝ) ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul]
  simp [UpperHalfPlane.coe_im]
  ring

lemma summable_int_gaussian2 {β : ℝ} (hβ : 0 < β) :
    Summable fun m : ℤ => exp (-β * (m : ℝ) ^ 2) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 (T := β / π) (div_pos hβ pi_pos) 0
  refine h.congr fun n => ?_
  simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  congr 1
  field_simp

end UnaryThetaL1Bound

open UnaryThetaL1Bound in
theorem unary_theta_l1_bound : UnaryThetaL1Bound := by
  intro p _ c τ
  set β : ℝ := 2 * π * τ.im / (48 * p) with hBetaDef
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hβ : 0 < β := by
    rw [hBetaDef]; exact div_pos (by have := τ.im_pos; positivity) (by positivity)
  set g : ℤ → ℝ := fun m => exp (-β * (m : ℝ) ^ 2) with hg
  have hgs : Summable g := summable_int_gaussian2 hβ
  set F : ZMod p → ℤ → ℝ := fun x m =>
    if (m : ZMod 48) = c ∧ (m : ZMod p) = x then g m else 0 with hF
  have hFs : ∀ x, Summable (F x) := fun x =>
    Summable.of_nonneg_of_le (fun m => by simp only [hF]; split_ifs <;> positivity)
      (fun m => by simp only [hF]; split_ifs <;> simp [hg, (exp_pos _).le]) hgs
  have pathRayCut : ∀ x : ZMod p, ‖unaryThetaComponent c τ x‖ ≤ ∑' m, F x m := by
    intro x
    unfold unaryThetaComponent
    have hn : (fun m : ℤ => ‖if (m : ZMod 48) = c ∧ (m : ZMod p) = x then
        Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0‖) = F x := by
      funext m; simp only [hF, hg, hBetaDef]; split_ifs <;> simp [norm_exp_theta_term]
    rw [← hn]
    exact norm_tsum_le_tsum_norm (hn ▸ hFs x)
  have hEstimate21 : ∑ x : ZMod p, ∑' m, F x m = ∑' m : ℤ, if (m : ZMod 48) = c then g m else 0 := by
    rw [← Summable.tsum_finsetSum (fun x _ => hFs x)]
    congr 1; funext m
    simp only [hF]
    split_ifs with h
    · simp [h]
    · simp [h]
  have step3 : (∑' m : ℤ, if (m : ZMod 48) = c then g m else 0) = shiftedGaussianSum c β := by
    unfold shiftedGaussianSum
    have hinj : Function.Injective fun k : ℤ => (c.val : ℤ) + 48 * k := by
      intro a b h; simpa using h
    rw [← hinj.tsum_eq]
    · congr 1; funext k
      have : (((c.val : ℤ) + 48 * k : ℤ) : ZMod 48) = c := by
        push_cast
        rw [show (48 : ZMod 48) = 0 by decide, zero_mul, add_zero, ZMod.natCast_zmod_val]
      simp only [this, ite_true, hg]; push_cast; ring_nf
    · intro m hm
      have aut_preserves_and_inverse : (m : ZMod 48) = c := by
        by_contra h; exact hm (by simp [h])
      have hd : ((48 : ℕ) : ℤ) ∣ m - c.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [aut_preserves_and_inverse, ZMod.natCast_zmod_val, sub_self]
      obtain ⟨k, hk⟩ := hd
      exact ⟨k, by simp only; omega⟩
  calc ∑ x : ZMod p, ‖unaryThetaComponent c τ x‖ ≤ ∑ x : ZMod p, ∑' m, F x m :=
        Finset.sum_le_sum fun x _ => pathRayCut x
    _ = shiftedGaussianSum c β := by rw [hEstimate21, step3]

end ArithmeticCore.ExtendedVars.RationalPlaces
