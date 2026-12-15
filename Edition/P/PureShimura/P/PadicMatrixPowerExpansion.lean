/- Reading edition
Bounds binomial expansions of powers of matrices near the identity over p-adic algebras
and deduces logarithm-type approximations for Uᵏ together with density of powers of z.
-/

import P.PureShimura.E.EntrywiseMatrixNormBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.MainAssembly2.X
open Matrix Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {Λ : Type} [NormedCommRing Λ] [NormedAlgebra ℚ_[p] Λ] {κ κ' : Type} {r s : ℝ}
theorem entriesBounded_smul {c : ℚ_[p]} {M : Matrix κ' κ Λ} (hc : ‖c‖ ≤ s) (h : EntriesBoundedBy2 r M) : EntriesBoundedBy2 (s * r) (c • M) := fun i j =>
  (norm_smul_le c (M i j)).trans (mul_le_mul hc (h i j) (norm_nonneg _) ((norm_nonneg _).trans hc))
theorem norm_natCast_le_one6 (k : ℕ) : ‖(k : ℚ_[p])‖ ≤ 1 := by simpa using Padic.norm_int_le_one (p := p) (k : ℤ)
theorem norm_natCast_eq_one_of_not_dvd5 {m : ℕ} (h : ¬ p ∣ m) : ‖(m : ℚ_[p])‖ = 1 := le_antisymm (norm_natCast_le_one6 m) (not_lt.1 fun l => h (by
  have := (Padic.norm_intCast_lt_one_iff (p := p) (k := (m : ℤ))).1 (by simpa using l)
  exact_mod_cast this))
theorem inv_prime_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hp.out.pos)
theorem inv_prime_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
theorem additional_joint_input_proof {x : ℚ_[p]} (h : ‖x‖ < 1) : ‖x‖ ≤ (p : ℝ)⁻¹ := by
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd (⟨x, h.le⟩ : ℤ_[p])).1 h
  have e : ‖x‖ = ‖(p : ℤ_[p]) * c‖ := by rw [← hc]; rfl
  rw [e, norm_mul, PadicInt.norm_p]
  exact mul_le_of_le_one_right inv_prime_pos.le c.2
variable [IsUltrametricDist Λ] [NormOneClass Λ] [Fintype κ] [DecidableEq κ]
theorem scale2 {X : Matrix κ κ Λ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (h : EntriesBoundedBy2 δ X) (k : ℕ) :
    EntriesBoundedBy2 (δ * δ * δ) ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X - (k.choose 2 : ℚ_[p]) • (X * X)) := by
  induction k with
  | zero => simpa using entriesBounded_zero (by positivity)
  | succ k ih =>
    have c : (((k + 1).choose 2 : ℕ) : ℚ_[p]) = k + (k.choose 2 : ℕ) := by
      rw [show (k + 1).choose 2 = k.choose 1 + k.choose 2 from Nat.choose_succ_succ k 1]; simp
    have e : (1 + X) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℚ_[p]) • X - (((k + 1).choose 2 : ℕ) : ℚ_[p]) • (X * X) =
        ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X - (k.choose 2 : ℚ_[p]) • (X * X)) * (1 + X) + (k.choose 2 : ℚ_[p]) • (X * X * X) := by
      rw [c, pow_succ, Nat.cast_succ]
      simp only [add_smul, one_smul, mul_add, sub_mul, mul_one, one_mul, smul_mul_assoc]
      abel
    rw [e]
    refine add (bound_mul_one (by positivity) ih (add entriesBounded_one (mono h h1))) ?_
    simpa using entriesBounded_smul (norm_natCast_le_one6 (p := p) (k.choose 2)) (mul (by positivity) h0 (mul h0 h0 h h) h)
theorem one_add_pow_sub_linear_bound {X : Matrix κ κ Λ} {δ t : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ t) (h2 : t ≤ 1) (h : EntriesBoundedBy2 δ X) (k : ℕ)
    (hk : ‖(k.choose 2 : ℚ_[p])‖ ≤ t) : EntriesBoundedBy2 (t * (δ * δ)) ((1 + X) ^ k - 1 - (k : ℚ_[p]) • X) := by
  have := add (mono (scale2 (p := p) h0 (h1.trans h2) h k) (s := t * (δ * δ))
    (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_left h1 (by positivity))) (entriesBounded_smul hk (mul h0 h0 h h))
  simpa using this
theorem size2 [CompleteSpace Λ] (h2 : 2 < p) {U : Matrix κ κ Λ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ (p : ℝ)⁻¹) (h : EntriesBoundedBy2 δ (U - 1)) :
    ∃ L : Matrix κ κ Λ, EntriesBoundedBy2 δ L ∧ ∀ k : ℕ, EntriesBoundedBy2 ((δ * ‖(k : ℚ_[p])‖) ^ 2) (U ^ k - 1 - (k : ℚ_[p]) • L) := by
  have q0 := inv_prime_pos (p := p)
  have hNormP := inv_prime_lt_one (p := p)
  have hNormP2 : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  generalize (p : ℝ)⁻¹ = q at *
  have p0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have ch : ‖(p.choose 2 : ℚ_[p])‖ ≤ q := by
    obtain ⟨m, hm⟩ := hp.out.dvd_choose_self (k := 2) two_ne_zero h2
    have : (p.choose 2 : ℚ_[p]) = p * m := by exact_mod_cast hm
    rw [this, norm_mul, hNormP2]; exact mul_le_of_le_one_right q0.le (norm_natCast_le_one6 m)
  have le : ∀ i : ℕ, δ * q ^ i ≤ q := fun i => (mul_le_of_le_one_right h0 (pow_le_one₀ q0.le hNormP.le)).trans h1
  let X : ℕ → Matrix κ κ Λ := fun i => U ^ p ^ i - 1
  have hs : ∀ i m, (1 + X i) ^ m = U ^ (p ^ i * m) := fun i m => by simp [X, pow_mul]
  have hE : ∀ i, EntriesBoundedBy2 (δ * q ^ i) (X i) → EntriesBoundedBy2 (q * (δ * q ^ i * (δ * q ^ i))) (X (i + 1) - (p : ℚ_[p]) • X i) := fun i x => by
    have := one_add_pow_sub_linear_bound (p := p) (by positivity) (le i) hNormP.le x p ch
    rwa [hs, ← pow_succ] at this
  have hX : ∀ i, EntriesBoundedBy2 (δ * q ^ i) (X i) := fun i => by
    induction i with
    | zero => simpa [X] using h
    | succ i ih =>
      have := add (mono (hE i ih) (s := q * (δ * q ^ i)) (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) ((le i).trans hNormP.le)) q0.le)) (entriesBounded_smul hNormP2.le ih)
      rw [sub_add_cancel] at this
      exact mono this (le_of_eq (by ring))
  let L : ℕ → Matrix κ κ Λ := fun i => ((p : ℚ_[p]) ^ i)⁻¹ • X i
  have hL : ∀ i, EntriesBoundedBy2 (δ * δ * q ^ i) (L (i + 1) - L i) := fun i => by
    have e : L (i + 1) - L i = ((p : ℚ_[p]) ^ (i + 1))⁻¹ • (X (i + 1) - (p : ℚ_[p]) • X i) := by
      rw [smul_sub, smul_smul, show ((p : ℚ_[p]) ^ (i + 1))⁻¹ * p = ((p : ℚ_[p]) ^ i)⁻¹ by field_simp; ring]
    rw [e]
    refine mono (entriesBounded_smul (s := (q ^ (i + 1))⁻¹) (by rw [norm_inv, norm_pow, hNormP2]) (hE i (hX i))) (le_of_eq ?_)
    field_simp
    ring
  obtain ⟨L', t⟩ := ultralimitFiltration L hNormP hL
  have hLErrorControl : ∀ i, EntriesBoundedBy2 (δ * δ * q ^ i) (L' - L i) := fun i => by
    have : ∀ n, EntriesBoundedBy2 (δ * δ * q ^ i) (L (n + i) - L i) := fun n => by
      induction n with
      | zero => simpa using entriesBounded_zero (by positivity)
      | succ n ih =>
        have := add (mono (hL (n + i)) (s := δ * δ * q ^ i) (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one q0.le hNormP.le (Nat.le_add_left _ _)) (by positivity))) ih
        rw [sub_add_sub_cancel] at this
        rwa [Nat.add_right_comm]
    exact bound_of_tendsto (((tendsto_add_atTop_iff_nat i).2 t).sub_const (L i)) tendsto_const_nhds (.of_forall this)
  refine ⟨L', ?_, fun k => ?_⟩
  · have := add (mono (hLErrorControl 0) (s := δ) (by simpa using mul_le_of_le_one_right h0 (h1.trans hNormP.le)))
      (show EntriesBoundedBy2 δ (L 0) by simpa [L, X] using h)
    simpa using this
  · rcases eq_or_ne k 0 with rfl | hK6
    · simpa using entriesBounded_zero (le_refl (0 : ℝ))
    obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hK6 p hp.out.ne_one
    have hPadicNormPowMul : ‖((p ^ i * m : ℕ) : ℚ_[p])‖ = q ^ i := by push_cast; rw [norm_mul, norm_pow, hNormP2, norm_natCast_eq_one_of_not_dvd5 hm, mul_one]
    have e : U ^ (p ^ i * m) - 1 - ((p ^ i * m : ℕ) : ℚ_[p]) • L' =
        ((1 + X i) ^ m - 1 - (m : ℚ_[p]) • X i) - ((p ^ i * m : ℕ) : ℚ_[p]) • (L' - L i) := by
      rw [hs, smul_sub ((p ^ i * m : ℕ) : ℚ_[p]), smul_smul, show ((p ^ i * m : ℕ) : ℚ_[p]) * ((p : ℚ_[p]) ^ i)⁻¹ = m by push_cast; field_simp]
      abel
    rw [e, hPadicNormPowMul]
    exact sub2 (mono (one_add_pow_sub_linear_bound (p := p) (by positivity) ((le i).trans hNormP.le) le_rfl (hX i) m (norm_natCast_le_one6 _)) (le_of_eq (by ring)))
      (mono (entriesBounded_smul hPadicNormPowMul.le (hLErrorControl i)) (le_of_eq (by ring)))
theorem exists_log_approx_pow (h2 : 2 < p) {z : ℚ_[p]} (h : ‖z - 1‖ < 1) (h1 : z ≠ 1) : ∃ l : ℚ_[p], ‖l‖ = ‖z - 1‖ ∧ ∀ k : ℕ,
    ‖z ^ k - 1 - k * l‖ ≤ (‖z - 1‖ * ‖(k : ℚ_[p])‖) ^ 2 ∧ ‖z ^ k - 1‖ = ‖z - 1‖ * ‖(k : ℚ_[p])‖ := by
  obtain ⟨L, -, hL⟩ := size2 (Λ := ℚ_[p]) (U := Matrix.scalar Unit z) h2 (norm_nonneg (z - 1)) (additional_joint_input_proof h) fun i j => by
    simp [Matrix.one_apply, Matrix.diagonal_apply]
  have d0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have a : ∀ k : ℕ, ‖z ^ k - 1 - k * L () ()‖ ≤ (‖z - 1‖ * ‖(k : ℚ_[p])‖) ^ 2 := fun k => by
    have := hL k () ()
    rw [← map_pow] at this
    simpa using this
  have u : ∀ x y : ℚ_[p], ‖x - y‖ < ‖y‖ → ‖x‖ = ‖y‖ := fun x y e => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm e.ne
    rwa [sub_add_cancel, max_eq_right e.le] at this
  have hNormEq25 : ‖L () ()‖ = ‖z - 1‖ := u _ _ (by
    have := a 1
    simp only [pow_one, Nat.cast_one, one_mul, norm_one, mul_one] at this
    rw [norm_sub_rev]; nlinarith)
  refine ⟨L () (), hNormEq25, fun k => ⟨a k, ?_⟩⟩
  rcases eq_or_ne k 0 with rfl | hK6
  · simp
  have hPadicNormKPos : 0 < ‖(k : ℚ_[p])‖ := norm_pos_iff.2 (by exact_mod_cast hK6)
  have e : ‖(k : ℚ_[p]) * L () ()‖ = ‖z - 1‖ * ‖(k : ℚ_[p])‖ := by rw [norm_mul, hNormEq25, mul_comm]
  rw [← e]
  refine u _ _ ((a k).trans_lt ?_)
  have := mul_pos d0 hPadicNormKPos
  have : ‖z - 1‖ * ‖(k : ℚ_[p])‖ < 1 := by nlinarith [norm_natCast_le_one6 (p := p) k]
  rw [e]; nlinarith
theorem matrix_power_log_approximation : MatrixPowerLogApproximation := by
  intro p _ S κ _ _ U z _ h2 hU hz h1
  have q0 := inv_prime_pos (p := p)
  have hNormP := inv_prime_lt_one (p := p)
  obtain ⟨L, hLCondition, hL⟩ := size2 h2 q0.le le_rfl hU
  obtain ⟨l, hNormEq25, hl⟩ := exists_log_approx_pow h2 hz h1
  have dq := additional_joint_input_proof hz
  have d0 : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have hEllNeZero : l ≠ 0 := norm_pos_iff.1 (hNormEq25 ▸ d0)
  have hNormP2 : ‖(p : ℚ_[p])‖ = (p : ℝ)⁻¹ := Padic.norm_p
  have hNormZPow : ∀ k : ℕ, ‖z ^ k‖ = 1 := fun k => by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := z - 1) (y := 1) (by simpa using hz.ne)
    rw [sub_add_cancel, norm_one, max_eq_right hz.le] at this
    rw [norm_pow, this, one_pow]
  generalize (p : ℝ)⁻¹ = q at *
  generalize hδ : ‖z - 1‖ = δ at *
  refine ⟨⟨l⁻¹ • L, ?_, fun k => ?_⟩, fun w ε hw he => ?_⟩
  · exact mono (entriesBounded_smul (s := δ⁻¹) (by rw [norm_inv, hNormEq25]) hLCondition) (mul_le_of_le_one_right (by positivity) hNormP.le)
  · have e : U ^ k - 1 - (z ^ k - 1) • l⁻¹ • L = (U ^ k - 1 - (k : ℚ_[p]) • L) - ((z ^ k - 1 - k * l) * l⁻¹) • L := by
      rw [smul_smul, sub_sub (U ^ k - 1), ← add_smul]; congr 2; field_simp; ring
    have hK6 := norm_nonneg (k : ℚ_[p])
    rw [e, (hl k).2, show (δ * ‖(k : ℚ_[p])‖) ^ 2 / δ ^ 2 = ‖(k : ℚ_[p])‖ ^ 2 by field_simp]
    refine sub2 (mono (hL k) ?_) (mono (entriesBounded_smul (s := δ * ‖(k : ℚ_[p])‖ ^ 2) ?_ hLCondition) ?_)
    · exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hK6 hNormP.le) 2
    · rw [norm_mul, norm_inv, hNormEq25, ← div_eq_mul_inv, div_le_iff₀ d0]
      exact (hl k).1.trans (le_of_eq (by ring))
    · have : δ * q ≤ 1 := by nlinarith
      nlinarith [sq_nonneg ‖(k : ℚ_[p])‖]
  · have key : ∀ i : ℕ, ∃ k : ℕ, ‖z ^ k - w‖ ≤ δ * q ^ i := fun i => by
      induction i with
      | zero =>
        exact ⟨0, by rw [norm_sub_rev]; simpa using hw⟩
      | succ i ih =>
        obtain ⟨k, hk⟩ := ih
        have nd : ‖z ^ k * (p : ℚ_[p]) ^ i * l‖ = δ * q ^ i := by rw [norm_mul, norm_mul, hNormZPow, norm_pow, hNormP2, hNormEq25]; ring
        have dp : 0 < δ * q ^ i := by positivity
        have n0 : z ^ k * (p : ℚ_[p]) ^ i * l ≠ 0 := norm_pos_iff.1 (nd ▸ dp)
        have t1 : ‖(w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l)‖ ≤ 1 := by
          rw [norm_div, nd, norm_sub_rev]; exact (div_le_one dp).2 hk
        obtain ⟨m, hm⟩ := (PadicInt.denseRange_natCast (p := p)).exists_dist_lt ⟨_, t1⟩ q0
        have hm' : ‖(w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l) - m‖ < q := by
          have h' : dist ((w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l)) (((m : ℤ_[p]) : ℚ_[p])) < q := hm
          rwa [dist_eq_norm, PadicInt.coe_natCast] at h'
        refine ⟨k + p ^ i * m, ?_⟩
        have e : z ^ (k + p ^ i * m) - w = z ^ k * (z ^ (p ^ i * m) - 1 - ((p ^ i * m : ℕ) : ℚ_[p]) * l) +
            -(z ^ k * (p : ℚ_[p]) ^ i * l * ((w - z ^ k) / (z ^ k * (p : ℚ_[p]) ^ i * l) - m)) := by
          rw [mul_sub (z ^ k * (p : ℚ_[p]) ^ i * l), mul_div_cancel₀ _ n0, pow_add]; push_cast; ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [norm_mul, hNormZPow, one_mul]
          have a : ‖((p ^ i * m : ℕ) : ℚ_[p])‖ ≤ q ^ i := by
            push_cast; rw [norm_mul, norm_pow, hNormP2]; exact mul_le_of_le_one_right (by positivity) (norm_natCast_le_one6 m)
          have b : δ * q ^ i ≤ q := (mul_le_of_le_one_right d0.le (pow_le_one₀ q0.le hNormP.le)).trans dq
          refine (hl _).1.trans ((pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left a d0.le) 2).trans ?_)
          rw [sq, pow_succ, ← mul_assoc δ (q ^ i) q]; exact mul_le_mul_of_nonneg_left b dp.le
        · rw [norm_neg, norm_mul, nd, pow_succ, ← mul_assoc]; exact mul_le_mul_of_nonneg_left hm'.le dp.le
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one he hNormP
    obtain ⟨k, hk⟩ := key i
    exact ⟨k, hk.trans ((mul_le_of_le_one_left (by positivity) hz.le).trans hi.le)⟩
end PureShimura2.MainAssembly2.X
