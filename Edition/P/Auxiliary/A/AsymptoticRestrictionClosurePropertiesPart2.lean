/- Reading edition
Proves that asymptotic restriction follows from ordinary restriction and is preserved by
transitivity, scalar multiples, products, pushforwards and tensor powers, and that
asymptotically monotone valuations respect it.
-/

module

public import P.Auxiliary.T.TensorPowerCoefficientBounds

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open AuxiliaryResults10

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

variable {O : GrowthClass} [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

theorem AsympRestricts.of_ratRestricts (hT : Integral T) (h : RatRestricts S T) : AsympRestricts O S T := by
  obtain ⟨H, hH⟩ := h.exists_height
  have := hH.one_le_height
  refine AsympRestricts.of_exp_approx hT (H + coeffAbsSum2 S) fun η hη =>
    (GrowthClass.holdsAbove_const_le O 0).mono fun C _ n hn θ => ?_
  have := coeffAbsSum_nonneg S
  refine (((hH.scale2 n).mono ((pow_le_exp_mul (by linarith) n).trans
    (Real.exp_le_exp.2 (by nlinarith)))).to_boundedExpansion (fun x => ?_) θ).mono (Real.exp_pos _).le
    (Real.one_le_exp (mul_nonneg hη.le hn)) le_rfl
  exact (abs_coeff_le_coeffAbsSum _ x).trans ((coeffAbsSum_tensorPow_le_exp n S).trans (Real.exp_le_exp.2 (by nlinarith)))

protected theorem AsympRestricts.trans (hU : Integral U) (h : AsympRestricts O S T) (h' : AsympRestricts O T U) : AsympRestricts O S U := by
  obtain ⟨r, -, h'⟩ := h'.approx
  set b := (Fintype.card (∀ v, Y v) : ℝ)
  have hb : 0 ≤ b := Nat.cast_nonneg _
  refine AsympRestricts.of_exp_approx hU (b + r) fun η hη => ?_
  set K := 2 + η + b with hPairwise
  have hK : (1 : ℝ) ≤ K := by linarith
  refine ((GrowthClass.HoldsAbove.scale_same_index (h _ (half_pos hη)) hK).conj2
    (GrowthClass.HoldsAbove.scale_same_index (h' _ (half_pos hη)) hK)).mono fun C hC n ⟨⟨hNLower5, hA⟩, _, hB⟩ θ => ?_
  obtain ⟨J, hIndexJ, A, e, W, hW⟩ := hA θ
  have hn : (1 : ℝ) ≤ n := by nlinarith
  have key := BoundedExpansion.compose_sum (θ := θ) (S := scale2 n S) (c := fun j => ((2 : ℝ) ^ e j)⁻¹)
    (S' := fun j => signedLocalApply (A j) (scale2 n T)) (W := W)
    (fun x => by simpa only [div_eq_inv_mul] using hW x) fun j =>
    (hB (2 ^ e j)⁻¹).signedLocalApply (A j) (Real.one_le_exp (mul_nonneg hb n.cast_nonneg))
      (by rw [card_pi_fin_arrow, Nat.cast_pow]; exact pow_le_exp_mul hb n) (Real.exp_pos _).le
  rw [Fintype.card_fin] at key
  refine key.mono ?_ ((mul_le_mul_of_nonneg_right hIndexJ (Real.exp_pos _).le).trans_eq ?_)
    (by rw [← Real.exp_add, add_mul])
  · have hScaledNLe : (η + b) * n ≤ (η + b) * (C * n) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hC) (by linarith)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hIndexJ (by positivity))).trans ?_
    simp only [← Real.exp_add, neg_mul]
    convert exp_neg_add_exp_neg_le (a := K * C * n) (a' := K * C * n - η / 2 * n - b * n) (b := C * n)
      (by nlinarith) (by nlinarith) using 3
    ring
  · rw [← Real.exp_add]; congr 1; ring

theorem AsympRestricts.smul_left2 (h : AsympRestricts O S T) (c : ℚ) : AsympRestricts O (c • S) T := by
  intro η hη
  obtain ⟨n₀, hn₀, h⟩ := h η hη
  refine ⟨n₀, hn₀, fun C hC n hn θ => ?_⟩
  obtain ⟨J, hIndexJ, A, e, W, hW⟩ := h C hC n hn (θ * c ^ n)
  refine ⟨J, hIndexJ, A, e, W, fun x => ?_⟩
  have hx : (scale2 n (c • S) x : ℝ) = (c : ℝ) ^ n * scale2 n S x := by
    simp [scale2, Finset.prod_mul_distrib]
  rw [hx, ← mul_assoc]
  exact hW x

theorem AsympRestricts.ratRestricts_trans (hU : Integral U) (h : RatRestricts S T) (h' : AsympRestricts O T U) : AsympRestricts O S U := by
  obtain ⟨q, hq, hSmulSpec⟩ := exists_integral_scaling T
  have hT := RatRestricts.smul ((q : ℚ)⁻¹) ((q : ℚ) • T)
  rw [inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')] at hT
  exact (AsympRestricts.of_ratRestricts hSmulSpec (h.trans hT)).trans hU (h'.smul_left2 q)

theorem AsympRestricts.trans_ratRestricts (hU : Integral U) (h : AsympRestricts O S T) (h' : RatRestricts T U) : AsympRestricts O S U := by
  exact h.trans hU (AsympRestricts.of_ratRestricts hU h')

protected theorem AsympRestricts.tensor2 (U : (∀ v, Z v) → ℚ) (hU : Integral U) (h : AsympRestricts O S T) :
    AsympRestricts O (tensor2 S U) (tensor2 T U) := by
  intro η hη
  refine (GrowthClass.HoldsAbove.scale_same_index (h η hη) (le_add_of_nonneg_right (coeffAbsSum_nonneg U))).mono
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, hIndexJ, hA⟩ := hA θ
  refine ⟨J, hIndexJ, ((hA.tensor2 (hU.scale2 n) fun z => (abs_coeff_le_coeffAbsSum _ z).trans (coeffAbsSum_tensorPow_le_exp n U)).rename
    (fun _ => Equiv.arrowProdEquivProdArrow _ _ _) (fun _ => Equiv.arrowProdEquivProdArrow _ _ _)
    (tensorPow_tensor2 n S U) (tensorPow_tensor2 n T U)).mono ?_⟩
  rw [← Real.exp_add]
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left n.cast_nonneg hC) (coeffAbsSum_nonneg U)
  exact Real.exp_le_exp.2 (by nlinarith)

protected theorem AsympRestricts.push [Fintype V'] [DecidableEq V'] (f : V → V') (h : AsympRestricts O S T) :
    AsympRestricts O (push f S) (push f T) := by
  intro η hη
  refine GrowthClass.HoldsAbove.mono (h η hη) fun C _ n hA θ => ?_
  obtain ⟨J, hIndexJ, hA⟩ := hA θ
  exact ⟨J, hIndexJ, (hA.push f).rename (fun _ => Equiv.piComm fun (_ : Fin n) v => X v)
    (fun _ => Equiv.piComm fun (_ : Fin n) v => Y v) (fun _ => rfl) fun _ => rfl⟩

protected theorem AsympRestricts.scale2 (h : AsympRestricts O S T) (k : ℕ) : AsympRestricts O (scale2 k S) (scale2 k T) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact AsympRestricts.of_ratRestricts (fun x => ⟨1, by simp [scale2]⟩) ⟨fun _ _ _ => 1, fun x => by simp [localApply, scale2]⟩
  intro η hη
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine GrowthClass.HoldsAbove.mono (GrowthClass.HoldsAbove.scale_transfer_props (h (η / k) (div_pos hη (by linarith))) le_rfl)
    fun C hC n ⟨_, hA⟩ θ => ?_
  obtain ⟨J, hIndexJ, hA⟩ := hA (n * k) (by push_cast; nlinarith) θ
  refine ⟨J, hIndexJ.trans_eq (by rw [Nat.cast_mul]; congr 1; field_simp), (hA.rename
    (fun _ => flattenFinEquiv n k _) (fun _ => flattenFinEquiv n k _) (tensorPow_tensorPow n k S)
    (tensorPow_tensorPow n k T)).mono ?_⟩
  refine Real.exp_le_exp.2 ?_
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left hOneLeK (mul_nonneg (zero_le_one.trans hC) n.cast_nonneg)]

private theorem approx_of_nested_power {l m r : ℕ} {acc J H : ℝ} {T : (∀ v, Y v) → ℚ}
    (h : ∀ θ, BoundedExpansion θ acc J H (scale2 l (scale2 m S)) T) (θ : ℝ) :
    BoundedExpansion θ ((Fintype.card (∀ v, X v) : ℝ) ^ r * acc) ((Fintype.card (∀ v, X v) : ℝ) ^ r * J) H
      (scale2 (l * m + r) S) T := by
  classical
  obtain ⟨g₀, g₁, hg⟩ := exists_tensorPow_mul_add_split l m r S
  refine (BoundedExpansion.compose_sum (W := 0) (acc := 0)
    (c := fun k : ∀ v, Fin r → X v => θ * scale2 r S k)
    (S' := fun k x => (∏ v, ((if k v = g₀ v (x v) then 1 else 0 : SignType) : ℚ)) *
      scale2 l (scale2 m S) fun v => g₁ v (x v))
    (fun x => by
      rw [hg x, Fintype.sum_eq_single (fun v => g₀ v (x v))]
      · simp [mul_assoc]
      · intro k hk
        have : ¬ ∀ v, k v = g₀ v (x v) := fun h => hk (funext h)
        simp [apply_ite (fun s : SignType => (s : ℚ)), Fintype.prod_boole, this])
    fun k => (h (θ * scale2 r S k)).sub2 (fun v y => if k v = g₀ v y then 1 else 0) g₁ fun _ => rfl).mono
    (by rw [card_pi_fin_arrow, Nat.cast_pow, zero_add]) (by rw [card_pi_fin_arrow, Nat.cast_pow]) le_rfl

theorem AsympRestricts.of_amortized_power_diagonal (hT : Integral T) (h0 : T ≠ 0)
    (h : ∀ η : ℝ, 0 < η → ∃ m J : ℕ, 0 < m ∧ (J : ℝ) ≤ Real.exp (η * m) ∧
      AsympRestricts O (scale2 m S) (tensor2 (diagonalIndicator (A := Fin J) univ) (scale2 m T))) : AsympRestricts O S T := by
  have hOneLeSize : 1 ≤ coeffAbsSum2 T := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    obtain ⟨k, hk⟩ := hT y
    refine (abs_coeff_le_coeffAbsSum T y).trans' ?_
    rw [hk] at hy ⊢
    exact_mod_cast Int.one_le_abs (by rintro rfl; simp at hy)
  refine AsympRestricts.of_exp_approx hT (coeffAbsSum2 T) fun η hη => ?_
  have hEtaThirdPos : 0 < η / 3 := by linarith
  obtain ⟨m, J₀, hm, hJ₀, hle⟩ := h _ hEtaThirdPos
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set c := (Fintype.card (∀ v, X v) : ℝ)
  refine (((GrowthClass.HoldsAbove.scale_transfer_props (hle _ hEtaThirdPos) (by linarith : (1 : ℝ) ≤ 4 * m)).conj2
    (GrowthClass.holdsAbove_const_le O ((c + 1) ^ m))).conj2 (GrowthClass.holdsAbove_const_le O ((c + 1) ^ m / (η / 3)))).mono
    fun C hC n ⟨⟨⟨hNLower5, hA⟩, hN1⟩, hN2⟩ θ => ?_
  obtain ⟨l, r, hn, hr⟩ : ∃ l r, l * m + r = n ∧ r < m :=
    ⟨_, _, Nat.div_add_mod' n m, Nat.mod_lt n hm⟩
  have hnn : (n : ℝ) = l * m + r := by rw [← hn]; push_cast; ring
  rw [hnn] at hNLower5 hN1 hN2
  have hrR : (r : ℝ) + 1 ≤ m := by exact_mod_cast hr
  have hl : (1 : ℝ) ≤ l := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp at hNLower5; nlinarith
    · exact_mod_cast hl
  have hlm : (l : ℝ) * m + r ≤ 2 * l * m := by nlinarith
  have hlmNonneg : (0 : ℝ) ≤ l * m := by positivity
  have hThetaExp : ∀ θ, BoundedExpansion θ (Real.exp (-(4 * m * C) * l))
      (Real.exp (η / 3 * n) * Real.exp (η / 3 * n)) (Real.exp (coeffAbsSum2 T * n)) (scale2 l (scale2 m S))
      (scale2 n T) := fun θ => by
    obtain ⟨J₁, hJ₁, hB⟩ := hA l (by rw [hnn]; nlinarith) θ
    have hB' := hB.rename (T' := tensor2 (scale2 l (diagonalIndicator (A := Fin J₀) univ)) (scale2 l (scale2 m T)))
      (fun _ => id)
      (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
      fun y => by simp only [tensorPow_tensor2, Equiv.apply_symm_apply]
    rw [tensorPow_diagonalIndicator] at hB'
    have hH : 1 ≤ coeffAbsSum2 (scale2 l (scale2 m T)) := by
      rw [coeffAbsSum_tensorPow, coeffAbsSum_tensorPow]; exact one_le_pow₀ (one_le_pow₀ hOneLeSize)
    refine ((hB'.transfer_tensor_factor hH le_rfl).right ((tensorPow_mul T l m).2.trans_height_restriction
      (HeightRestricts.power_le_power hT h0 (abs_coeff_le_coeffAbsSum T) (Nat.le.intro hn)))).mono le_rfl ?_ ?_
    · simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      refine mul_le_mul (hJ₁.trans (Real.exp_le_exp.2 (by
        rw [hnn]; exact mul_le_mul_of_nonneg_left (by nlinarith) hEtaThirdPos.le)))
        ((pow_le_pow_left₀ J₀.cast_nonneg hJ₀ l).trans ?_) (by positivity) (by positivity)
      rw [← Real.exp_nat_mul, hnn]
      exact Real.exp_le_exp.2 (by nlinarith)
    · rw [coeffAbsSum_tensorPow, coeffAbsSum_tensorPow, ← pow_mul, ← pow_add, mul_comm m l, Nat.add_sub_of_le (Nat.le.intro hn)]
      exact pow_le_exp_mul (coeffAbsSum_nonneg T) n
  subst hn
  have hPowLeSuccPow : c ^ r ≤ (c + 1) ^ m :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) r).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hr.le)
  have hN : (c + 1) ^ m ≤ η / 3 * ((l * m + r : ℕ) : ℝ) :=
    ((div_le_iff₀ hEtaThirdPos).1 hN2).trans_eq (by rw [hnn]; ring)
  refine (approx_of_nested_power hThetaExp θ).mono ?_ ((mul_le_mul_of_nonneg_right (hPowLeSuccPow.trans
    (hN.trans (self_le_exp _))) (by positivity)).trans_eq ?_) le_rfl
  · refine (mul_le_mul_of_nonneg_right (hPowLeSuccPow.trans (hN1.trans (self_le_exp _)))
      (Real.exp_pos _).le).trans ?_
    have := mul_le_mul_of_nonneg_left hlm (by linarith : (0 : ℝ) ≤ 1 + C)
    rw [← Real.exp_add, hnn]
    exact Real.exp_le_exp.2 (by nlinarith [le_mul_of_one_le_left hlmNonneg hC])
  · rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem TensorValuation.AsympMonotone.le {P : Type} {F : TensorValuation P} (hF : F.AsympMonotone O) (hT : Integral T) (h0 : T ≠ 0)
    (h : AsympRestricts O S T) (hS : Integral S) (hS0 : S ≠ 0) (y : V → P) :
    F.val (mkLabeled S y) ≤ F.val (mkLabeled T y) := by
  exact hF S T y hS hT hS0 h0 h

end AuxiliaryTheory
