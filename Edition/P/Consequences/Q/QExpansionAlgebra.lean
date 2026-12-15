/- Reading edition
Defines when a function on ℍ has a given q-expansion of period h, proves uniqueness and
closure under sums, products, powers and monomials, and studies coefficient dilation of
power series and Galois action on roots of unity.
-/

module
public import P.Consequences.M.ModularLevelAndPeriodBoundReductions

@[expose] public section

namespace ArithmeticResults.QExpansions

open UpperHalfPlane CongruenceSubgroup ModularForm Function
open scoped MatrixGroups ModularForm

def HasQExpansion (h : ℝ) (f : ℍ → ℂ) (c : PowerSeries ℂ) : Prop :=
  ∀ τ : ℍ, HasSum (fun m : ℕ => c.coeff m * Periodic.qParam h τ ^ m) (f τ)

lemma HasQExpansion.eq_zero_of_zero {h : ℝ} (hh : 0 < h) {c : PowerSeries ℂ}
    (hc : HasQExpansion h (fun _ => 0) c) : c = 0 := by
  have hc' : ∀ τ : ℍ, HasSum (fun m : ℕ => c.coeff m • Periodic.qParam h τ ^ m)
      ((fun _ : ℍ => (0 : ℂ)) τ) :=
    fun τ => by simpa only [smul_eq_mul] using hc τ
  have han : AnalyticAt ℂ (cuspFunction h (fun _ : ℍ => (0 : ℂ))) 0 :=
    analyticAt_cuspFunction_zero hh (fun _ => by simp only [Function.comp_apply])
      (fun _ => mdifferentiableAt_const)
      (isBoundedAtImInfty_of_hasSum_qExpansion hh hc')
  have h1 := (hasFPowerSeriesOnBall_cuspFunction hh han hc').hasFPowerSeriesAt
  have h2 := (hasFPowerSeriesOnBall_cuspFunction (c := fun _ => 0) hh han
    (fun τ => by simp)).hasFPowerSeriesAt
  refine PowerSeries.ext fun m => ?_
  have := congrArg (FormalMultilinearSeries.coeff · m) (h1.eq_formalMultilinearSeries h2)
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

lemma HasQExpansion.add {h : ℝ} {f g : ℍ → ℂ} {c d : PowerSeries ℂ} (hf : HasQExpansion h f c)
    (hg : HasQExpansion h g d) : HasQExpansion h (fun τ => f τ + g τ) (c + d) := by
  intro τ
  simpa [add_mul] using (hf τ).add (hg τ)

lemma HasQExpansion.sub2 {h : ℝ} {f g : ℍ → ℂ} {c d : PowerSeries ℂ} (hf : HasQExpansion h f c)
    (hg : HasQExpansion h g d) : HasQExpansion h (fun τ => f τ - g τ) (c - d) := by
  intro τ
  simpa [sub_mul] using (hf τ).sub (hg τ)

lemma HasQExpansion.const_mul2 {h : ℝ} {f : ℍ → ℂ} {c : PowerSeries ℂ} (hf : HasQExpansion h f c)
    (a : ℂ) : HasQExpansion h (fun τ => a * f τ) (PowerSeries.C a * c) := by
  intro τ
  simpa [mul_assoc] using (hf τ).mul_left a

lemma HasQExpansion.summable_norm_coeff_mul_q_param_pow {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {c : PowerSeries ℂ}
    (hf : HasQExpansion h f c) (τ : ℍ) :
    Summable fun m : ℕ => ‖c.coeff m * Periodic.qParam h τ ^ m‖ := by
  let τ' : ℍ := ⟨(τ : ℂ) / 2, by simpa using τ.im_pos⟩
  set r := ‖Periodic.qParam h τ'‖ with hr
  have hr1 : r < 1 := Periodic.norm_qParam_lt_one hh τ'.im_pos
  have hsq : ‖Periodic.qParam h τ‖ = r ^ 2 := by
    rw [hr, Periodic.norm_qParam, Periodic.norm_qParam, ← Real.exp_nat_mul]
    congr 1
    simp [τ']
    ring
  have hEventuallyLt : ∀ᶠ m in Filter.atTop, ‖c.coeff m * Periodic.qParam h τ' ^ m‖ < 1 := by
    have := (hf τ').summable.tendsto_atTop_zero.norm
    simpa using this.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))
  refine Summable.of_norm_bounded_eventually_nat (g := fun m : ℕ => r ^ m)
    (summable_geometric_of_lt_one (norm_nonneg _) hr1) ?_
  filter_upwards [hEventuallyLt] with m hm
  have e : ‖c.coeff m * Periodic.qParam h τ ^ m‖ =
      ‖c.coeff m * Periodic.qParam h τ' ^ m‖ * r ^ m := by
    simp only [norm_mul, norm_pow, hsq, ← hr]
    ring
  rw [norm_norm, e]
  exact mul_le_of_le_one_left (by positivity) hm.le

lemma HasQExpansion.mul {h : ℝ} (hh : 0 < h) {f g : ℍ → ℂ} {c d : PowerSeries ℂ}
    (hf : HasQExpansion h f c) (hg : HasQExpansion h g d) : HasQExpansion h (fun τ => f τ * g τ) (c * d) := by
  intro τ
  have h1 := hf.summable_norm_coeff_mul_q_param_pow hh τ
  have h2 := hg.summable_norm_coeff_mul_q_param_pow hh τ
  have hs := (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2
  rw [(hf τ).tsum_eq, (hg τ).tsum_eq] at ht
  show HasSum _ (f τ * g τ)
  rw [ht]
  convert hs.hasSum using 1
  funext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hCeil => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hCeil
  rw [← hCeil, pow_add]
  ring

lemma hasQExpansion_one2 (h : ℝ) : HasQExpansion h (fun _ => 1) 1 := by
  intro τ
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext m
  rcases eq_or_ne m 0 with rfl | hm <;> simp [PowerSeries.coeff_one, *]

lemma hasQExpansion_zero (h : ℝ) : HasQExpansion h (fun _ => 0) 0 := by
  intro τ
  simp

lemma HasQExpansion.pow {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {c : PowerSeries ℂ}
    (hf : HasQExpansion h f c) (n : ℕ) : HasQExpansion h (fun τ => f τ ^ n) (c ^ n) := by
  induction n with
  | zero => simpa using hasQExpansion_one2 h
  | succ n ih => simpa [pow_succ] using ih.mul hh hf

lemma hasQExpansion_prod {h : ℝ} (hh : 0 < h) {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (c : ι → PowerSeries ℂ) (hf : ∀ i ∈ s, HasQExpansion h (f i) (c i)) :
    HasQExpansion h (fun τ => ∏ i ∈ s, f i τ) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasQExpansion_one2 h
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (by simp)).mul hh (ih fun i hi => hf i (by simp [hi]))

lemma hasQExpansion_sum {h : ℝ} {ι : Type*} (s : Finset ι) (f : ι → ℍ → ℂ)
    (c : ι → PowerSeries ℂ) (hf : ∀ i ∈ s, HasQExpansion h (f i) (c i)) :
    HasQExpansion h (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasQExpansion_zero h
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi => hf i (by simp [hi]))

lemma HasQExpansion.unique2 {h : ℝ} (hh : 0 < h) {f : ℍ → ℂ} {c d : PowerSeries ℂ}
    (hc : HasQExpansion h f c) (hd : HasQExpansion h f d) : c = d :=
  sub_eq_zero.mp <| HasQExpansion.eq_zero_of_zero hh <| by simpa using hc.sub2 hd

noncomputable def expand2 {R : Type*} [Semiring R] (n : ℕ) (c : PowerSeries R) :
    PowerSeries R :=
  PowerSeries.mk fun m => if n ∣ m then c.coeff (m / n) else 0

lemma map_dilate {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (n : ℕ)
    (c : PowerSeries R) : PowerSeries.map φ (expand2 n c) = expand2 n (PowerSeries.map φ c) := by
  ext m
  simp only [expand2, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  split_ifs <;> simp

lemma coeff_dilate_mul {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n) (c : PowerSeries R)
    (m : ℕ) : (expand2 n c).coeff (n * m) = c.coeff m := by
  simp [expand2, Nat.mul_div_cancel_left m hn]

lemma coeff_dilate_of_not_dvd {R : Type*} [Semiring R] {n m : ℕ} (hm : ¬ n ∣ m)
    (c : PowerSeries R) : (expand2 n c).coeff m = 0 := by
  simp [expand2, hm]

lemma dilate_ne_zero {R : Type*} [Semiring R] {n : ℕ} (hn : 0 < n) {c : PowerSeries R}
    (hc : c ≠ 0) : expand2 n c ≠ 0 := by
  intro H
  apply hc
  ext m
  have := congrArg (fun p : PowerSeries R => p.coeff (n * m)) H
  simpa [expand2, hn.ne', Nat.mul_div_cancel_left m hn] using this

lemma HasQExpansion.expand2 {n : ℕ} (hn : 0 < n) {f : ℍ → ℂ} {c : PowerSeries ℂ}
    (hf : HasQExpansion 1 f c) : HasQExpansion n f (expand2 n c) := by
  intro τ
  have hq : Periodic.qParam 1 τ = Periodic.qParam n τ ^ n := by
    simp only [Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast
    field_simp
  have hinj : Function.Injective fun m : ℕ => n * m := mul_right_injective₀ hn.ne'
  rw [← hinj.hasSum_iff]
  · convert hf τ using 1
    funext m
    simp only [Function.comp_apply]
    rw [coeff_dilate_mul hn, hq, pow_mul]
  · intro m hm
    have : ¬ n ∣ m := by
      rintro ⟨k, rfl⟩
      exact hm ⟨k, rfl⟩
    simp [coeff_dilate_of_not_dvd this]

noncomputable def mono {R : Type*} [CommSemiring R] (α : Fin 3 →₀ ℕ) (x : Fin 3 → R) : R :=
  ∏ i, x i ^ α i

lemma map_mono2 {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (α : Fin 3 →₀ ℕ) (x : Fin 3 → R) : φ (mono α x) = mono α (fun i => φ (x i)) := by
  simp [mono, map_prod, map_pow]

lemma mono_weighted_scale {R : Type*} [CommSemiring R] (α : Fin 3 →₀ ℕ) (j : R) (x : Fin 3 → R) :
    mono α ![j ^ 4 * x 0, j ^ 6 * x 1, j ^ 4 * x 2] =
      j ^ (4 * α 0 + 6 * α 1 + 4 * α 2) * mono α x := by
  simp only [mono, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, pow_add, pow_add]
  ring

lemma HasQExpansion.mono {h : ℝ} (hh : 0 < h) {F : Fin 3 → ℍ → ℂ} {c : Fin 3 → PowerSeries ℂ}
    (hF : ∀ i, HasQExpansion h (F i) (c i)) (α : Fin 3 →₀ ℕ) :
    HasQExpansion h (fun τ => mono α (fun i => F i τ)) (mono α c) := by
  simpa [QExpansions.mono] using hasQExpansion_prod hh Finset.univ (fun i τ => F i τ ^ α i)
    (fun i => c i ^ α i) fun i _ => (hF i).pow hh (α i)

lemma HasQExpansion.congr {h : ℝ} {f g : ℍ → ℂ} {c : PowerSeries ℂ} (hf : HasQExpansion h f c)
    (hfg : ∀ τ, f τ = g τ) : HasQExpansion h g c := fun τ => hfg τ ▸ hf τ

lemma HasQExpansion.ne_zero_of_apply_ne_zero {h : ℝ} {f : ℍ → ℂ} {c : PowerSeries ℂ} (hf : HasQExpansion h f c)
    {τ : ℍ} (hτ : f τ ≠ 0) : c ≠ 0 := by
  rintro rfl
  exact hτ ((hf τ).unique (by simp))

lemma sum_std_add_char_pow_eq_sum_inv_mul {h : ℕ} [NeZero h] (c : ZMod h → ℚ) (w : (ZMod h)ˣ) :
    ∑ d : ZMod h, (c d : ℂ) * ZMod.stdAddChar (w : ZMod h) ^ d.val =
      ∑ d : ZMod h, (c ((((w⁻¹ : (ZMod h)ˣ) : ZMod h).val : ℕ) * d) : ℂ) * ZMod.stdAddChar d := by
  refine Fintype.sum_equiv (Units.mulLeft w) _ _ fun e => ?_
  rw [Units.mulLeft_apply, ZMod.natCast_zmod_val, ← mul_assoc, Units.inv_mul, one_mul,
    ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
  beta_reduce
  rw [mul_comm e, mul_comm]

lemma hasQExpansion_const2 (h : ℝ) (a : ℂ) : HasQExpansion h (fun _ => a) (PowerSeries.C a) := by
  intro τ
  convert hasSum_single (f := fun m : ℕ => (PowerSeries.C a).coeff m * Periodic.qParam h τ ^ m) 0
    (fun m hm => by simp [PowerSeries.coeff_C, hm]) using 1
  simp

lemma aeval_root_of_unity_galois {h : ℕ} [NeZero h] {P : Polynomial ℚ}
    (hP : Polynomial.aeval (ZMod.stdAddChar (1 : ZMod h)) P = 0) (w : (ZMod h)ˣ) :
    Polynomial.aeval (ZMod.stdAddChar (w : ZMod h)) P = 0 := by
  have hpos : 0 < h := NeZero.pos h
  have hζ : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod h)) h := by
    have := ZMod.stdAddChar_coe (N := h) 1
    simp only [Int.cast_one, mul_one] at this
    rw [this]
    exact Complex.isPrimitiveRoot_exp h hpos.ne'
  have hw : ZMod.stdAddChar (w : ZMod h) = ZMod.stdAddChar (1 : ZMod h) ^ (w : ZMod h).val := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  have hw' : IsPrimitiveRoot (ZMod.stdAddChar (w : ZMod h)) h := by
    rw [hw]; exact hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime w)
  obtain ⟨Q, hQ⟩ := minpoly.dvd ℚ _ hP
  rw [hQ, map_mul, ← Polynomial.cyclotomic_eq_minpoly_rat hζ hpos,
    Polynomial.cyclotomic_eq_minpoly_rat hw' hpos, minpoly.aeval, zero_mul]

end ArithmeticResults.QExpansions
