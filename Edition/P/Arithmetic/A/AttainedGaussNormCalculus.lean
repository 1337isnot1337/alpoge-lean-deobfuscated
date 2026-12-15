/- Reading edition
Defines a real norm on F realized by constants of K through compatible valuations centered
at t, and proves its ultrametric, multiplicative, scaling and power rules plus the
associated unit ball subring and small ideals.
-/

import P.Arithmetic.L.LocalRealizabilityConditions

noncomputable section
namespace ArithmeticCore.GaussNorm
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth

variable (K : Type) {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

class HasAttainedConstantBound (t : F) : Prop where
  ex : ∀ g, ∃ c : K, (∀ w ∈ gaussValuations K t, w g ≤ w (ι c)) ∧ ∃ w ∈ gaussValuations K t, w g = w (ι c)

variable {K} in
theorem Frame.residue_structure {D : Derivation K F F} {t : F} (Φ : Frame D t) : HasAttainedConstantBound K t := ⟨fun g => by
  haveI := Φ.finite
  haveI : Nonempty Φ.V := ⟨Φ.root⟩
  choose c hc using fun x => (Φ.S x).scale g
  obtain ⟨x, hx⟩ := Finite.exists_max fun x => ‖c x‖
  refine ⟨c x, fun w hw => ?_, _, Φ.coneMetricMatrix x, hc x⟩
  obtain ⟨y, hy⟩ := Φ.jet_block_map_eq_top w hw
  exact (hy _ _).1 ((hc y).le.trans (((Φ.coneMetricMatrix y).1 _ _).2 (hx y)))⟩

variable (t : F) [h : HasAttainedConstantBound K t]
def nu2 (g : F) : ℝ := ‖(h.ex g).choose‖
variable {K t}
theorem nu_eq_norm_const (g : F) : ∃ c : K, nu2 K t g = ‖c‖ := ⟨_, rfl⟩
theorem nu_nonneg (g : F) : 0 ≤ nu2 K t g := norm_nonneg _
theorem nu_le_norm_iff {g : F} {c : K} : nu2 K t g ≤ ‖c‖ ↔ ∀ w ∈ gaussValuations K t, w g ≤ w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  exact ⟨fun a v hWitness => (h1 v hWitness).trans ((hWitness.1 _ _).2 a), fun a => (hw.1 _ _).1 (e ▸ a w hw)⟩
theorem nu_lt_norm_iff {g : F} {c : K} : nu2 K t g < ‖c‖ ↔ ∀ w ∈ gaussValuations K t, w g < w (ι c) := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex g).choose_spec
  refine ⟨fun a v hWitness => (h1 v hWitness).trans_lt (lt_of_not_ge fun b => a.not_ge ((hWitness.1 _ _).1 b)), fun a => ?_⟩
  exact lt_of_not_ge fun b => (a w hw).not_ge (e ▸ (hw.1 _ _).2 b)
theorem nu_le_one_iff {g : F} : nu2 K t g ≤ 1 ↔ ∀ w ∈ gaussValuations K t, w g ≤ 1 := by simpa using nu_le_norm_iff (g := g) (c := (1 : K))
theorem nu_lt_one_iff {g : F} : nu2 K t g < 1 ↔ ∀ w ∈ gaussValuations K t, w g < 1 := by simpa using nu_lt_norm_iff (g := g) (c := (1 : K))
theorem nu_algebra_map (c : K) : nu2 K t (ι c) = ‖c‖ := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  exact le_antisymm (nu_le_norm_iff.2 fun _ _ => le_rfl) (le_of_not_gt fun a => (nu_lt_norm_iff.1 a w hw).false)
theorem nu_zero : nu2 K t 0 = 0 := by simpa using nu_algebra_map (t := t) (0 : K)
theorem nu_one2 : nu2 K t 1 = 1 := by simpa using nu_algebra_map (t := t) (1 : K)
theorem nu_two : nu2 K t 2 = ‖(2 : K)‖ := by simpa [map_ofNat] using nu_algebra_map (t := t) (2 : K)
theorem eq_zero_of_nu_le_zero {g : F} (e : nu2 K t g ≤ 0) : g = 0 := by
  obtain ⟨-, w, hw, -⟩ := (h.ex 0).choose_spec
  simpa using nu_le_norm_iff (c := (0 : K)).1 (by simpa using e) w hw
theorem nu_neg (g : F) : nu2 K t (-g) = nu2 K t g := by
  obtain ⟨c, e⟩ := nu_eq_norm_const (K := K) (t := t) g
  obtain ⟨c', e'⟩ := nu_eq_norm_const (K := K) (t := t) (-g)
  exact le_antisymm (e ▸ nu_le_norm_iff.2 fun w hw => by simpa using nu_le_norm_iff.1 e.le w hw)
    (e' ▸ nu_le_norm_iff.2 fun w hw => by simpa using nu_le_norm_iff.1 e'.le w hw)
theorem nu_add_le_max2 (f g : F) : nu2 K t (f + g) ≤ max (nu2 K t f) (nu2 K t g) := by
  obtain ⟨c, e⟩ : ∃ c : K, max (nu2 K t f) (nu2 K t g) = ‖c‖ := by
    rcases max_choice (nu2 K t f) (nu2 K t g) with a | a <;> rw [a] <;> exact nu_eq_norm_const _
  rw [e]
  exact nu_le_norm_iff.2 fun w hw => w.map_add_le (nu_le_norm_iff.1 (e ▸ le_max_left _ _) w hw) (nu_le_norm_iff.1 (e ▸ le_max_right _ _) w hw)
theorem nu_mul_le (f g : F) : nu2 K t (f * g) ≤ nu2 K t f * nu2 K t g := by
  obtain ⟨c, e⟩ := nu_eq_norm_const (K := K) (t := t) f
  obtain ⟨c', e'⟩ := nu_eq_norm_const (K := K) (t := t) g
  rw [e, e', ← norm_mul]
  exact nu_le_norm_iff.2 fun w hw => by
    rw [map_mul, map_mul, map_mul]; exact mul_le_mul' (nu_le_norm_iff.1 e.le w hw) (nu_le_norm_iff.1 e'.le w hw)
theorem nu_pow (f : F) (n : ℕ) : nu2 K t (f ^ n) = nu2 K t f ^ n := by
  obtain ⟨h1, w, hw, e⟩ := (h.ex f).choose_spec
  show _ = ‖_‖ ^ n
  rw [← norm_pow]
  refine le_antisymm (nu_le_norm_iff.2 fun v hWitness => ?_) (le_of_not_gt fun a => ?_)
  · rw [map_pow, map_pow, map_pow]; exact pow_le_pow_left' (h1 v hWitness) n
  · have := nu_lt_norm_iff.1 a w hw
    rw [map_pow, map_pow, map_pow, ← e] at this; exact this.false
theorem nu_algebra_map_mul (c : K) (g : F) : nu2 K t (ι c * g) = ‖c‖ * nu2 K t g := by
  refine le_antisymm (by simpa [nu_algebra_map] using nu_mul_le (K := K) (t := t) (ι c) g) ?_
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using nu_nonneg _
  · have := nu_mul_le (K := K) (t := t) (ι c⁻¹) (ι c * g)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, nu_algebra_map, norm_inv] at this
    rwa [← le_inv_mul_iff₀ (norm_pos_iff.2 hc)]
theorem nu_div_const (c : K) (g : F) : nu2 K t (g / ι c) = nu2 K t g / ‖c‖ := by
  rw [div_eq_inv_mul, ← map_inv₀, nu_algebra_map_mul, norm_inv, div_eq_inv_mul]
theorem nu_t_le_one : nu2 K t t ≤ 1 := nu_le_one_iff.2 fun w hw => by
  have := hw.2 Polynomial.X
  simp at this; exact this.le
theorem le_of_nu_le {g : F} {r : ℝ} (a : nu2 K t g ≤ r) : Le K t g r := fun w hw _ hc => nu_le_norm_iff.1 (a.trans hc) w hw
theorem strict_le_of_nu_lt {g : F} {r : ℝ} (a : nu2 K t g < r) : StrictLe K t g r := ⟨_, a, le_of_nu_le le_rfl⟩
theorem Le.nu2 {g : F} {c : K} (a : Le K t g ‖c‖) : nu2 K t g ≤ ‖c‖ := nu_le_norm_iff.2 fun w hw => a w hw c le_rfl
theorem Le.chartBound5 {g : F} (a : Le K t g 1) : GaussNorm.nu2 K t g ≤ 1 := by simpa using Le.nu2 (c := (1 : K)) (by simpa using a)

omit h in
theorem exists_norm_ge_lt_one [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {x : ℝ} (hx : x < 1) : ∃ u : K, x ≤ ‖u‖ ∧ ‖u‖ < 1 := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hx
  have n0 : n ≠ 0 := by rintro rfl; norm_num at hn
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (Nat.pos_of_ne_zero n0)
  have e : ‖u‖ ^ n = 1 / 2 := by rw [← norm_pow, hu, h2]
  exact ⟨u, (lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (e ▸ hn)).le,
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) n0).1 (by rw [e]; norm_num)⟩
theorem Le.nu_le_max_of_le [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (a : Le K t g r) :
    GaussNorm.nu2 K t g ≤ max r 0 := by
  by_contra b
  obtain ⟨c, e⟩ := nu_eq_norm_const (K := K) (t := t) g
  rw [e, not_le, max_lt_iff] at b
  obtain ⟨u, u1, hLeMul3⟩ := exists_norm_ge_lt_one h2 ((div_lt_one b.2).2 b.1)
  have := nu_le_norm_iff.2 fun w hw => a w hw (u * c) (by rw [norm_mul]; exact (div_le_iff₀ b.2).1 u1)
  rw [e, norm_mul] at this; nlinarith [b.2]
theorem StrictLe.nu2 [IsAlgClosed K] (h2 : ‖(2 : K)‖ = 1 / 2) {g : F} {r : ℝ} (hr : 0 < r) (a : StrictLe K t g r) :
    GaussNorm.nu2 K t g < r := by
  obtain ⟨r', h1, h3⟩ := a
  exact (h3.nu_le_max_of_le h2).trans_lt (max_lt h1 hr)
omit h in
theorem grading_eq_norm_root_pow (h2 : ‖(2 : K)‖ = 1 / 2) {c : K} (hc : c ^ 16 = 2) (m : ℕ) (q : ℝ) (hq : q = m / 16) :
    twoPowNeg q = ‖c ^ m‖ := by
  have e : ‖c‖ = (2 : ℝ) ^ (-(1 / 16 : ℝ)) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : 16 ≠ 0)).1 ?_
    rw [← norm_pow, hc, h2, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [norm_pow, e, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), twoPowNeg, hq]; congr 1; ring

theorem ad {f g : F} {r : ℝ} (a : nu2 K t f ≤ r) (b : nu2 K t g ≤ r) : nu2 K t (f + g) ≤ r := (nu_add_le_max2 f g).trans (max_le a b)
theorem nu_add_lt_of_lt {f g : F} {r : ℝ} (a : nu2 K t f < r) (b : nu2 K t g < r) : nu2 K t (f + g) < r :=
  (nu_add_le_max2 f g).trans_lt (max_lt a b)
theorem nu_sub_le_of_le {f g : F} {r : ℝ} (a : nu2 K t f ≤ r) (b : nu2 K t g ≤ r) : nu2 K t (f - g) ≤ r := by
  rw [sub_eq_add_neg]; exact ad a (by rwa [nu_neg])
theorem nu_sub_lt {f g : F} {r : ℝ} (a : nu2 K t f < r) (b : nu2 K t g < r) : nu2 K t (f - g) < r := by
  rw [sub_eq_add_neg]; exact nu_add_lt_of_lt a (by rwa [nu_neg])
theorem nu_mul_le_of_le {f g : F} {r s : ℝ} (a : nu2 K t f ≤ r) (b : nu2 K t g ≤ s) : nu2 K t (f * g) ≤ r * s :=
  (nu_mul_le f g).trans (mul_le_mul a b (nu_nonneg _) ((nu_nonneg _).trans a))
theorem scale2 {f : F} {r : ℝ} (a : nu2 K t f ≤ r) (n : ℕ) : nu2 K t (f ^ n) ≤ r ^ n := by
  rw [nu_pow]; exact pow_le_pow_left₀ (nu_nonneg _) a n

variable (K t)
def nuUnitBall : Subring F where
  carrier := {g | nu2 K t g ≤ 1}
  mul_mem' a b := by simpa using nu_mul_le_of_le a b
  one_mem' := nu_one2.le
  add_mem' a b := ad a b
  zero_mem' := nu_zero.le.trans zero_le_one
  neg_mem' a := (nu_neg _).le.trans a
def nuOpenBallIdeal (r : ℝ) (hr : 0 < r) : Ideal (nuUnitBall K t) where
  carrier := {g | nu2 K t g < r}
  add_mem' a b := nu_add_lt_of_lt a b
  zero_mem' := nu_zero.le.trans_lt hr
  smul_mem' c x a := lt_of_le_of_lt (by simpa using nu_mul_le_of_le c.2 (le_refl (nu2 K t (x : F)))) a
variable {K t}
theorem mem_small_ideal_iff {r : ℝ} {hr : 0 < r} {g : nuUnitBall K t} : g ∈ nuOpenBallIdeal K t r hr ↔ nu2 K t g < r := Iff.rfl

omit h
theorem degreeBounded.c (c : K) : ι c ∈ degreeBounded K t 0 := fun u hu => by
  rcases eq_or_ne (u (ι c)) 0 with e | e
  · simp [e]
  · have a := hu.1 (ι c); have b := hu.2 c
    obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 e
    rw [← hx] at a b ⊢
    simp [size2, secondaryOrder] at a b
    have : x = 1 := by
      apply Multiplicative.toAdd.injective; apply ofLex.injective; ext <;> simp [a, b]
    simp [this]
theorem degreeBounded.mono {g : F} {j k : ℕ} (a : g ∈ degreeBounded K t j) (e : j ≤ k) : g ∈ degreeBounded K t k :=
  fun u hu => (a u hu).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem degreeBounded.encoding_of_combined_input : t ∈ degreeBounded K t 1 := fun u _ => by simp
theorem degreeBounded.one2 : (1 : F) ∈ degreeBounded K t 0 := fun u _ => by simp
theorem degreeBounded.mul {f g : F} {j k : ℕ} (a : f ∈ degreeBounded K t j) (b : g ∈ degreeBounded K t k) : f * g ∈ degreeBounded K t (j + k) :=
  fun u hu => by rw [map_mul, pow_add]; exact mul_le_mul' (a u hu) (b u hu)
theorem degreeBounded.pow {f : F} {j : ℕ} (a : f ∈ degreeBounded K t j) (n : ℕ) : f ^ n ∈ degreeBounded K t (j * n) :=
  fun u hu => by rw [map_pow, pow_mul]; exact pow_le_pow_left' (a u hu) n
theorem degreeBounded.add {f g : F} {j k : ℕ} (a : f ∈ degreeBounded K t j) (b : g ∈ degreeBounded K t k) : f + g ∈ degreeBounded K t (max j k) :=
  fun u hu => u.map_add_le (degreeBounded.mono a (le_max_left _ _) u hu) (degreeBounded.mono b (le_max_right _ _) u hu)
theorem degreeBounded.sub2 {f g : F} {j k : ℕ} (a : f ∈ degreeBounded K t j) (b : g ∈ degreeBounded K t k) : f - g ∈ degreeBounded K t (max j k) :=
  fun u hu => u.map_sub_le (degreeBounded.mono a (le_max_left _ _) u hu) (degreeBounded.mono b (le_max_right _ _) u hu)
theorem degreeBounded.neg_mem2 {f : F} {j : ℕ} (a : f ∈ degreeBounded K t j) : -f ∈ degreeBounded K t j := fun u hu => by simpa using a u hu
theorem degreeBounded.div_const2 {f : F} {j : ℕ} (a : f ∈ degreeBounded K t j) (c : K) : f / ι c ∈ degreeBounded K t j := by
  rw [div_eq_mul_inv, ← map_inv₀]; exact degreeBounded.mul a (degreeBounded.c _)
theorem degreeBounded.ofNat_mem2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : F) ∈ degreeBounded K t 0 := by
  simpa [map_ofNat] using degreeBounded.c (t := t) (OfNat.ofNat n : K)

macro "prove_function_space_membership" : tactic => `(tactic| ((with_reducible apply degreeBounded.mono); (focus (repeat' with_reducible first | assumption | exact degreeBounded.encoding_of_combined_input | exact degreeBounded.c _ | exact degreeBounded.one2 | apply degreeBounded.add | apply degreeBounded.sub2 | apply degreeBounded.neg_mem2 | apply degreeBounded.div_const2 | apply degreeBounded.mul | apply degreeBounded.pow | exact degreeBounded.ofNat_mem2 _)); decide))

example (s : F) (c : K) (hs : s ∈ degreeBounded K t 1) : ι c ^ 2 * s * t ^ 2 + 3 * (s - 1) / ι c ∈ degreeBounded K t 3 := by prove_function_space_membership

end ArithmeticCore.GaussNorm
