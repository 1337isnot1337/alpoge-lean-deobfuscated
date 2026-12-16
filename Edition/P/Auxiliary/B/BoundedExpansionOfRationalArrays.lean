/- Reading edition
Defines bounded expansions approximating a scaled rational array by few height-restricted
arrays, proves monotonicity and composition, bounds signed sign-matrix transforms by ℓ¹
norms, and derives expansions from signed dyadic approximations.
-/

module

public import P.Auxiliary.H.HeightBoundedIntegerRestriction

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)]

def BoundedExpansion (θ acc J H : ℝ) (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (R : ι → (∀ v, X v) → ℚ) (c : ι → ℝ) (Z : (∀ v, X v) → ℤ),
    (Fintype.card ι : ℝ) ≤ J ∧ (∀ i, HeightRestricts H (R i) T ∧ ∀ x, |(R i x : ℝ)| ≤ H) ∧
    ∀ x, |θ * S x - ∑ i, c i * R i x - Z x| ≤ acc

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}
  {H H' θ acc acc' J J' : ℝ}

theorem BoundedExpansion.mono (h : BoundedExpansion θ acc J H S T) (ha : acc ≤ acc') (hIndexJ : J ≤ J') (hH : H ≤ H') :
    BoundedExpansion θ acc' J' H' S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι.trans hIndexJ, fun i => ⟨(hR i).1.mono hH, fun x => ((hR i).2 x).trans hH⟩,
    fun x => (hx x).trans ha⟩

theorem BoundedExpansion.right (h : BoundedExpansion θ acc J H S T) (h' : HeightRestricts H' T U) :
    BoundedExpansion θ acc J (H * H') S U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  exact ⟨ι, _, R, c, W, hι, fun i => ⟨(hR i).1.trans h', fun x => ((hR i).2 x).trans
    (le_mul_of_one_le_right (zero_le_one.trans (hR i).1.one_le_height) h'.one_le_height)⟩, hx⟩

theorem HeightRestricts.to_boundedExpansion (h : HeightRestricts H S T) (hS : ∀ x, |(S x : ℝ)| ≤ H) (θ : ℝ) :
    BoundedExpansion θ 0 1 H S T :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => θ, 0, by simp, fun _ => ⟨h, hS⟩, fun x => by simp⟩

theorem BoundedExpansion.compose_sum {κ : Type} [Fintype κ] {S' : κ → (∀ v, X v) → ℚ} {c : κ → ℝ}
    {W : (∀ v, X v) → ℤ} (h : ∀ x, |θ * S x - ∑ k, c k * S' k x - W x| ≤ acc)
    (h' : ∀ k, BoundedExpansion (c k) acc' J H (S' k) T) :
    BoundedExpansion θ (acc + Fintype.card κ * acc') (Fintype.card κ * J) H S T := by
  choose ι _ R d Z hι hR hx using h'
  refine ⟨Σ k, ι k, inferInstance, fun p => R p.1 p.2, fun p => d p.1 p.2,
    fun x => W x + ∑ k, Z k x, ?_, fun p => hR p.1 p.2, fun x => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum]
    simpa using sum_le_sum fun k (_ : k ∈ univ) => hι k
  · convert (abs_add_le _ _).trans (add_le_add (h x) ((abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun k (_ : k ∈ univ) => hx k x))) using 2
    · simp only [Fintype.sum_sigma, sum_sub_distrib]
      push_cast
      ring
    · simp

@[simp, norm_cast] theorem sign_ratCast_real (s : SignType) : ((s : ℚ) : ℝ) = s := by
  cases s <;> simp

theorem abs_prod_sign_le_one (s : V → SignType) : |∏ v, (s v : ℝ)| ≤ 1 := by
  rw [abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun v _ => by rcases s v with _ | _ | _ <;> simp

theorem coe_signed_transform_eq (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x) :
    (signedLocalApply A T x : ℝ) = ∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * T y := by
  simp [signedLocalApply, localApply]

theorem signed_transform_int_restriction (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) :
    IntRestricts (signedLocalApply A T) T :=
  ⟨fun v a b => A v a b, fun x => by simp only [signedLocalApply, SignType.intCast_cast]⟩

theorem abs_signed_sum_le_sum_abs (A : ∀ v, X v → Y v → SignType) (f : (∀ v, Y v) → ℝ) (x : ∀ v, X v) :
    |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ ∑ y, |f y| :=
  (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun y _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_prod_sign_le_one _)

theorem abs_signed_transform_le_sum_abs (A : ∀ v, X v → Y v → SignType) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    |(signedLocalApply A T x : ℝ)| ≤ ∑ y, |(T y : ℝ)| := by
  rw [coe_signed_transform_eq]
  exact abs_signed_sum_le_sum_abs A _ x

theorem SignedDyadicApprox.to_boundedExpansion {J : ℕ} (h : SignedDyadicApprox θ acc J S T) (hH : 1 ≤ H)
    (hT : ∑ y, |(T y : ℝ)| ≤ H) : BoundedExpansion θ acc J H S T := by
  obtain ⟨A, e, W, hx⟩ := h
  exact ⟨Fin J, inferInstance, fun j => signedLocalApply (A j) T, fun j => (2 ^ e j)⁻¹, W, by simp,
    fun j => ⟨(signed_transform_int_restriction _ _).toHeightRestricts2 hH, fun x => (abs_signed_transform_le_sum_abs _ _ x).trans hT⟩,
    fun x => by simpa only [div_eq_inv_mul] using hx x⟩

theorem BoundedExpansion.signedLocalApply {N : ℝ} (h : BoundedExpansion θ acc J H T U) (A : ∀ v, X v → Y v → SignType)
    (hN : 1 ≤ N) (hc : (Fintype.card (∀ v, Y v) : ℝ) ≤ N) (ha : 0 ≤ acc) :
    BoundedExpansion θ (N * acc) J (N * H) (signedLocalApply A T) U := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have key : ∀ (f : (∀ v, Y v) → ℝ) (b : ℝ), 0 ≤ b → (∀ y, |f y| ≤ b) → ∀ x : ∀ v, X v,
      |∑ y : ∀ v, Y v, (∏ v, (A v (x v) (y v) : ℝ)) * f y| ≤ N * b := fun f b hb hf x =>
    (abs_signed_sum_le_sum_abs A f x).trans <| (sum_le_sum fun y _ => hf y).trans <| by
      rw [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc hb
  have hH i : 0 ≤ H := zero_le_one.trans (hR i).1.one_le_height
  refine ⟨ι, _, fun i => AuxiliaryTheory.signedLocalApply A (R i), c,
    fun x => ∑ y, (∏ v, (A v (x v) (y v) : ℤ)) * W y, hι, fun i => ⟨((signed_transform_int_restriction A _).trans_height_restriction
      (hR i).1).mono (le_mul_of_one_le_left (hH i) hN), fun x => ?_⟩, fun x => ?_⟩
  · rw [coe_signed_transform_eq]
    exact key _ _ (hH i) (hR i).2 x
  · convert key _ _ ha hx x using 2
    simp only [coe_signed_transform_eq, mul_sum]
    rw [sum_comm]
    push_cast [SignType.intCast_cast]
    rw [← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_sub, mul_sub, mul_sum]
    ring_nf

theorem BoundedExpansion.sub2 {X' : V → Type} [∀ v, Fintype (X' v)] {S' : (∀ v, X' v) → ℚ}
    (h : BoundedExpansion θ acc J H S' T) (a : ∀ v, X v → SignType) (g : ∀ v, X v → X' v)
    (hS : ∀ x, S x = (∏ v, (a v (x v) : ℚ)) * S' fun v => g v (x v)) : BoundedExpansion θ acc J H S T := by
  obtain ⟨ι, _, R, c, W, hι, hR, hx⟩ := h
  have hp (x : ∀ v, X v) : |∏ v, (a v (x v) : ℝ)| ≤ 1 := abs_prod_sign_le_one _
  refine ⟨ι, _, fun i x => (∏ v, (a v (x v) : ℚ)) * R i fun v => g v (x v), c,
    fun x => (∏ v, (a v (x v) : ℤ)) * W fun v => g v (x v), hι, fun i => ⟨(IntRestricts.sub2
      (fun v y => a v y) g fun x => by simp [SignType.intCast_cast]).trans_height_restriction (hR i).1,
      fun x => ?_⟩, fun x => ?_⟩
  · push_cast [sign_ratCast_real]
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans ((hR i).2 _)
  · convert mul_le_of_le_one_left (abs_nonneg _) (hp x) |>.trans (hx fun v => g v (x v)) using 1
    rw [hS, ← abs_mul]
    push_cast [SignType.intCast_cast, sign_ratCast_real]
    simp only [mul_sub, mul_sum]
    ring_nf

end AuxiliaryTheory
