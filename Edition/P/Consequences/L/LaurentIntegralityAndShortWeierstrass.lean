/- Reading edition
Develops predicates for Laurent series being power series with given constant term or
having order at least n, with algebraic closure rules, plus simplified affine addition
formulas for Weierstrass curves with a1 = a2 = a3 = 0.
-/

module

public import P.Consequences.S.SpecialJTorsionInvariantExpansion

@[expose] public section

namespace ArithmeticResults.LaurentOrderLemmas

open PowerSeries WeierstrassCurve

section Reduction

variable {K : Type} [Field K]

def IsPowerSeriesConst (a : LaurentSeries K) (c : K) : Prop :=
  ∃ F : K⟦X⟧, HahnSeries.ofPowerSeries ℤ K F = a ∧ constantCoeff F = c

lemma isPowerSeriesConst_zero : IsPowerSeriesConst (0 : LaurentSeries K) 0 :=
  ⟨0, map_zero _, map_zero _⟩

lemma isPowerSeriesConst_natCast (n : ℕ) : IsPowerSeriesConst (n : LaurentSeries K) (n : K) :=
  ⟨n, map_natCast _ n, map_natCast _ n⟩

lemma IsPowerSeriesConst.add {a b : LaurentSeries K} {c d : K} (ha : IsPowerSeriesConst a c)
    (hb : IsPowerSeriesConst b d) : IsPowerSeriesConst (a + b) (c + d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F + G, map_add _ _ _, map_add _ _ _⟩

lemma IsPowerSeriesConst.neg2 {a : LaurentSeries K} {c : K} (ha : IsPowerSeriesConst a c) :
    IsPowerSeriesConst (-a) (-c) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨-F, map_neg _ _, map_neg _ _⟩

lemma IsPowerSeriesConst.sub2 {a b : LaurentSeries K} {c d : K} (ha : IsPowerSeriesConst a c)
    (hb : IsPowerSeriesConst b d) : IsPowerSeriesConst (a - b) (c - d) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact ha.add hb.neg2

lemma IsPowerSeriesConst.mul {a b : LaurentSeries K} {c d : K} (ha : IsPowerSeriesConst a c)
    (hb : IsPowerSeriesConst b d) : IsPowerSeriesConst (a * b) (c * d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  exact ⟨F * G, map_mul _ _ _, map_mul _ _ _⟩

lemma IsPowerSeriesConst.pow {a : LaurentSeries K} {c : K} (ha : IsPowerSeriesConst a c) (n : ℕ) :
    IsPowerSeriesConst (a ^ n) (c ^ n) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  exact ⟨F ^ n, map_pow _ _ _, map_pow _ _ _⟩

lemma IsPowerSeriesConst.div4 {a b : LaurentSeries K} {c d : K} (ha : IsPowerSeriesConst a c)
    (hb : IsPowerSeriesConst b d) (hd : d ≠ 0) : IsPowerSeriesConst (a / b) (c / d) := by
  obtain ⟨F, rfl, rfl⟩ := ha
  obtain ⟨G, rfl, rfl⟩ := hb
  refine ⟨F * G⁻¹, ?_, by rw [map_mul, constantCoeff_inv, div_eq_mul_inv]⟩
  have h1 : HahnSeries.ofPowerSeries ℤ K G * HahnSeries.ofPowerSeries ℤ K G⁻¹ = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel G hd, map_one]
  rw [map_mul, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]

lemma IsPowerSeriesConst.unique2 {a : LaurentSeries K} {c d : K} (hc : IsPowerSeriesConst a c)
    (hd : IsPowerSeriesConst a d) : c = d := by
  obtain ⟨F, rfl, rfl⟩ := hc
  obtain ⟨G, hG, rfl⟩ := hd
  rw [HahnSeries.ofPowerSeries_injective hG]

lemma IsPowerSeriesConst.ne_zero4 {a : LaurentSeries K} {c : K} (h : IsPowerSeriesConst a c)
    (hc : c ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact hc (isPowerSeriesConst_zero.unique2 h).symm

def OrderAtLeast2 (n : ℤ) (a : LaurentSeries K) : Prop :=
  (n : WithTop ℤ) ≤ a.orderTop

lemma OrderAtLeast2.add {n : ℤ} {a b : LaurentSeries K} (ha : OrderAtLeast2 n a)
    (hb : OrderAtLeast2 n b) : OrderAtLeast2 n (a + b) :=
  (le_min ha hb).trans HahnSeries.min_orderTop_le_orderTop_add

lemma OrderAtLeast2.neg2 {n : ℤ} {a : LaurentSeries K} (ha : OrderAtLeast2 n a) :
    OrderAtLeast2 n (-a) := by
  unfold OrderAtLeast2
  rwa [HahnSeries.orderTop_neg]

lemma OrderAtLeast2.sub2 {n : ℤ} {a b : LaurentSeries K} (ha : OrderAtLeast2 n a)
    (hb : OrderAtLeast2 n b) : OrderAtLeast2 n (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg2

lemma OrderAtLeast2.mul {n m : ℤ} {a b : LaurentSeries K} (ha : OrderAtLeast2 n a)
    (hb : OrderAtLeast2 m b) : OrderAtLeast2 (n + m) (a * b) := by
  unfold OrderAtLeast2
  rw [HahnSeries.orderTop_mul, WithTop.coe_add]
  exact add_le_add ha hb

lemma OrderAtLeast2.mono {n m : ℤ} {a : LaurentSeries K} (ha : OrderAtLeast2 n a)
    (h : m ≤ n) : OrderAtLeast2 m a :=
  (WithTop.coe_le_coe.2 h).trans ha

lemma OrderAtLeast2.coeff_eq_zero_of_lt {n m : ℤ} {a : LaurentSeries K}
    (ha : OrderAtLeast2 n a) (h : m < n) : a.coeff m = 0 :=
  HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 h).trans_le ha)

lemma not_orderAtLeast_of_coeff_ne_zero {n m : ℤ} {a : LaurentSeries K} (h : a.coeff m ≠ 0)
    (hm : m < n) : ¬ OrderAtLeast2 n a :=
  fun ha => h (ha.coeff_eq_zero_of_lt hm)

lemma orderTop_eq_of_orderAtLeast {n : ℤ} {a : LaurentSeries K} (ha : OrderAtLeast2 n a)
    (h : a.coeff n ≠ 0) : a.orderTop = n :=
  le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero h) ha

lemma exists_orderTop_eq {a : LaurentSeries K} (ha : a ≠ 0) :
    ∃ o : ℤ, a.orderTop = o :=
  ⟨a.order, (HahnSeries.order_eq_orderTop_of_ne_zero ha).symm⟩

lemma orderTop_inv {a : LaurentSeries K} {o : ℤ} (h : a.orderTop = o) :
    a⁻¹.orderTop = ((-o : ℤ) : WithTop ℤ) := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h
  obtain ⟨s, hs⟩ := exists_orderTop_eq (inv_ne_zero ha)
  have hm := HahnSeries.orderTop_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, HahnSeries.orderTop_one, h, hs, ← WithTop.coe_add] at hm
  have hs' : o + s = 0 := by exact_mod_cast hm.symm
  rw [hs, WithTop.coe_inj]
  omega

lemma IsPowerSeriesConst.orderAtLeast_zero2 {a : LaurentSeries K} {c : K} (h : IsPowerSeriesConst a c) :
    OrderAtLeast2 0 a := by
  obtain ⟨F, rfl, -⟩ := h
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  simp [PowerSeries.coeff_coe, WithTop.coe_lt_coe.1 hj]

lemma isPowerSeriesConst_of_orderAtLeast_zero {a : LaurentSeries K} (h : OrderAtLeast2 0 a) :
    IsPowerSeriesConst a (a.coeff 0) := by
  have hWitness : Valued.v a ≤ WithZero.exp (-(0 : ℤ)) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 fun n hn => h.coeff_eq_zero_of_lt hn
  rw [neg_zero, WithZero.exp_zero] at hWitness
  obtain ⟨F, hF⟩ := (LaurentSeries.val_le_one_iff_eq_coe K a).1 hWitness
  refine ⟨F, hF, ?_⟩
  rw [← hF, PowerSeries.coeff_coe]
  simp

lemma IsPowerSeriesConst.coeff {a : LaurentSeries K} {c : K} (h : IsPowerSeriesConst a c) :
    a.coeff 0 = c :=
  (isPowerSeriesConst_of_orderAtLeast_zero h.orderAtLeast_zero2).unique2 h

lemma isPowerSeriesConst_zero_of_orderAtLeast_one {a : LaurentSeries K}
    (h : OrderAtLeast2 1 a) : IsPowerSeriesConst a 0 := by
  have h0 := isPowerSeriesConst_of_orderAtLeast_zero (h.mono zero_le_one)
  rwa [h.coeff_eq_zero_of_lt zero_lt_one] at h0

lemma IsPowerSeriesConst.orderAtLeast_one {a : LaurentSeries K} (h : IsPowerSeriesConst a 0) :
    OrderAtLeast2 1 a := by
  refine HahnSeries.le_orderTop_iff_forall.2 fun j hj => ?_
  have hj' : j < 1 := WithTop.coe_lt_coe.1 hj
  rcases lt_or_eq_of_le (show j ≤ 0 by omega) with hj0 | rfl
  · exact h.orderAtLeast_zero2.coeff_eq_zero_of_lt hj0
  · exact h.coeff

lemma not_integral_sq_quot_sub {n d s : LaurentSeries K} {c e : K}
    (unmatchedRankBits : IsPowerSeriesConst n c) (hc : c ≠ 0) (gatherAt : IsPowerSeriesConst d 0) (hd : d ≠ 0)
    (project2 : IsPowerSeriesConst s e) : ¬ OrderAtLeast2 0 ((n / d) ^ 2 - s) := by
  obtain ⟨o, ho⟩ := exists_orderTop_eq hd
  have hoLeOne : 1 ≤ o := by
    have := gatherAt.orderAtLeast_one
    unfold OrderAtLeast2 at this
    rw [ho] at this
    exact_mod_cast this
  have hn : n.orderTop = ((0 : ℤ) : WithTop ℤ) :=
    orderTop_eq_of_orderAtLeast unmatchedRankBits.orderAtLeast_zero2 (by rw [unmatchedRankBits.coeff]; exact hc)
  have hq : ((n / d) ^ 2).orderTop = ((-(2 * o) : ℤ) : WithTop ℤ) := by
    rw [sq, div_eq_mul_inv, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, hn,
      orderTop_inv ho, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
    ring
  have hcoeff : ((n / d) ^ 2 - s).coeff (-(2 * o)) ≠ 0 := by
    rw [HahnSeries.coeff_sub, project2.orderAtLeast_zero2.coeff_eq_zero_of_lt (by omega), sub_zero]
    exact HahnSeries.coeff_orderTop_ne hq
  exact not_orderAtLeast_of_coeff_ne_zero hcoeff (by omega)

end Reduction

section LocalReduction2

lemma negY_of_short {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x y : R) : V.toAffine.negY x y = -y := by
  obtain ⟨h1, -, h3⟩ := h
  simp only [Affine.negY, h1, h3]
  ring

lemma addX_of_short {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ ℓ : R) :
    V.toAffine.addX x₁ x₂ ℓ = ℓ ^ 2 - x₁ - x₂ := by
  obtain ⟨h1, h2, -⟩ := h
  simp only [Affine.addX, h1, h2]
  ring

lemma addY_of_short {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) (x₁ x₂ y₁ ℓ : R) :
    V.toAffine.addY x₁ x₂ y₁ ℓ = -(ℓ * (ℓ ^ 2 - x₁ - x₂ - x₁) + y₁) := by
  obtain ⟨h1, h2, h3⟩ := h
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, h1, h2, h3]
  ring

lemma slope_of_short_doubling {F : Type} [Field F] [DecidableEq F] {V : WeierstrassCurve F}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x₁ x₂ y₁ y₂ : F} (hx : x₁ = x₂) (hy : y₁ ≠ -y₂) :
    V.toAffine.slope x₁ x₂ y₁ y₂ = (3 * x₁ ^ 2 + V.a₄) / (2 * y₁) := by
  have hy' : y₁ ≠ V.toAffine.negY x₂ y₂ := by rwa [negY_of_short h]
  obtain ⟨h1, h2, h3⟩ := h
  rw [Affine.slope_of_Y_ne hx hy']
  simp only [Affine.negY, h1, h2, h3]
  congr 1 <;> ring

end LocalReduction2

end ArithmeticResults.LaurentOrderLemmas
