/- Reading edition
Combines weighted counting identities, the mean and pole estimates, and harmonic balance
to derive a strict comparison between the relevant weighted sums.
-/

import P.AuxiliaryPolynomials.W.WeightedExponentCountingEstimates

open scoped ENNReal

namespace ArithmeticCore.AuxiliaryPolynomials

private theorem tsum_constant_below_cutoff (r : ℕ → Prop) [DecidablePred r] (n : ℕ)
    (a : ℝ≥0∞) (hr : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private theorem tsum_subtype_eq_tsum_ite {γ : Type*} (r : γ → Prop) [DecidablePred r]
    (F : γ → ℝ≥0∞) : ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private theorem mul_tsum_eq_tsum_product {β γ : Type*} (f : β → ℝ≥0∞) (g : γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' exists_fourth_roots : β × γ, f exists_fourth_roots.1 * g exists_fourth_roots.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private theorem tsum_restricted_triple_factor {ι β : Type*} (r : ι × β → Prop)
    [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [tsum_subtype_eq_tsum_ite (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2,
    mul_tsum_eq_tsum_product,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

private theorem tsum_below_shift_eq_tsum_tsub {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) =
      ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_constant_below_cutoff _ (X - u a) (w a) fun c => by
    dsimp only; omega

private theorem tsum_bounded_triple_eq_pair_sum {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' exists_fourth_roots : β × β, ((X + 1 - (u exists_fourth_roots.1 + u exists_fourth_roots.2) : ℕ) : ℝ≥0∞) * (w exists_fourth_roots.1 * w exists_fourth_roots.2) := by
  rw [tsum_subtype_eq_tsum_ite (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun exists_fourth_roots =>
    tsum_constant_below_cutoff _ (X + 1 - (u exists_fourth_roots.1 + u exists_fourth_roots.2)) (w exists_fourth_roots.1 * w exists_fourth_roots.2) fun c => by
      dsimp only; omega

private theorem pole_sum_split_first_term {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a =>
      tsum_constant_below_cutoff _ (u a - (Y + V)) (w a) fun s => by dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private theorem truncated_sum_moment_pole_le {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞)
    (X Y V : ℕ) (hX : Y + V = X) (R : ℝ≥0∞)
    (hUpperEstimate : ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) ≤
      (X + R) * ∑' a, w a := by
  subst hX
  have hSum5 : ∑' a, ((Y + V - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a =
      ((Y + V : ℕ) : ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y + V - u a + u a = Y + V + (u a - (Y + V)) by omega)
  rw [hSum5, add_assoc, add_mul, ← pole_sum_split_first_term]
  gcongr

private theorem pair_mass_le_truncated_add_moments {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (M : ℕ) :
    ((M + 1 : ℕ) : ℝ≥0∞) * ((∑' a, w a) * ∑' a, w a) ≤
      ∑' exists_fourth_roots : β × β, ((M + 1 - (u exists_fourth_roots.1 + u exists_fourth_roots.2) : ℕ) : ℝ≥0∞) * (w exists_fourth_roots.1 * w exists_fourth_roots.2) +
        ((∑' a, (u a : ℝ≥0∞) * w a) * ∑' a, w a + (∑' a, w a) * ∑' a, (u a : ℝ≥0∞) * w a) := by
  rw [mul_tsum_eq_tsum_product w w, mul_tsum_eq_tsum_product, mul_tsum_eq_tsum_product,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun exists_fourth_roots => ?_
  have hCount : ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ((M + 1 - (u exists_fourth_roots.1 + u exists_fourth_roots.2) : ℕ) : ℝ≥0∞) + u exists_fourth_roots.1 + u exists_fourth_roots.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M + 1 - (u exists_fourth_roots.1 + u exists_fourth_roots.2) : ℕ) : ℝ≥0∞) + u exists_fourth_roots.1 + u exists_fourth_roots.2) * (w exists_fourth_roots.1 * w exists_fourth_roots.2) := by
        gcongr
    _ = _ := by ring

private theorem exponential_tail_nonneg (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ exponentialTail m D i T := by
  unfold exponentialTail
  have hExp : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hlog : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hneg : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))

private theorem scaled_harmonic_balance_of_mean {q p m D i N : ℕ} {T μ : ℝ} (hq : 2 ≤ q) (hT : 0 < T) (hμ0 : 0 ≤ μ)
    (hμ : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ) (hApply : HarmonicDegreeBound q m D i N T) :
    (q : ℝ≥0∞) * (((D + i) * p ^ m : ℕ) + ENNReal.ofReal ((p : ℝ) ^ m * exponentialTail m D i T)) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
  unfold HarmonicDegreeBound at hApply
  have hpc := exponential_tail_nonneg m D i hT
  have hNormProd : (q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * exponentialTail m D i T) ≤
      ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
    have hTwoLe7 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right hApply (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr hTwoLe7)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * exponentialTail m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) :=
        ENNReal.ofReal_le_ofReal hNormProd
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

private theorem strict_count_of_mass_bounds {q M : ℕ} {A B K k X R U Z : ℝ≥0∞} (hq : 2 ≤ q) (hZPos : Z ≠ 0)
    (hComapTop : Z ≠ ⊤) (hk : k ≠ ⊤) (hK : K = k * Z) (hCompare : A + K + B ≤ (X + R) * Z)
    (hApply : q * (X + R) ≤ M + ((q - 2 : ℕ) : ℝ≥0∞) * k)
    (hU : ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤ U + (K * Z + Z * K)) :
    q * (A * Z + B * Z) < U := by
  have hK3 : K * Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk hComapTop) hComapTop
  have hle : q * (A * Z + B * Z) + q * (K * Z) ≤
      (M : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + B * Z) + q * (K * Z) = q * ((A + K + B) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ ((M : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * k) * (Z * Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have hQSplit : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have hMul5 : q * (A * Z + B * Z) + 2 * (K * Z) ≤ (M : ℝ≥0∞) * (Z * Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q - 2)) hK3)).mp ?_
    calc _ = q * (A * Z + B * Z) + q * (K * Z) := by rw [hQSplit]; ring
      _ ≤ _ := hle
  have hMBound4 : (M : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hComapTop hComapTop)
  refine lt_of_add_lt_add_right (a := 2 * (K * Z)) ?_
  calc _ ≤ (M : ℝ≥0∞) * (Z * Z) := hMul5
    _ < (M : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right hMBound4 (mul_ne_zero hZPos hZPos)
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring

theorem weightedDimensionCount : countingReduction := by
  intro hIntegralZero hUpperEstimate q p m D i N T hq hp hT hm hi hApply
  obtain ⟨hZPos, hComapTop, μ, hμ0, hμ, hK⟩ := hIntegralZero p m T hp hT
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => ratio_const_of_sq_eq p m T ^ residueRatio p a
  have hSetAux : ∑' x : ActiveKeysBounded p m D i, ratio_const_of_sq_eq p m T ^ (residueRatio p x.1.2.1 + residueRatio p x.1.2.2) =
      (∑' a, (((D + i) * p ^ m - model_integral_le_pow p a : ℕ) : ℝ≥0∞) * w a) * total_layout_size_le p m T := by
    simp only [pow_add]
    exact (tsum_restricted_triple_factor
      (fun z : ℕ × (Fin m → ℕ) => z.1 + model_integral_le_pow p z.2 < (D + i) * p ^ m) w).trans
      (by rw [tsum_below_shift_eq_tsum_tsub]; rfl)
  have hSum2 : ∑' x : ChartExponents p m D i, ratio_const_of_sq_eq p m T ^ (residueRatio p x.1.2.1 + residueRatio p x.1.2.2) =
      (∑' z : (ℕ × ℕ) × (Fin m → ℕ), if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) <
        model_integral_le_pow p z.2 then w z.2 else 0) * total_layout_size_le p m T := by
    simp only [pow_add]
    exact tsum_restricted_triple_factor (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < model_integral_le_pow p z.2) w
  have hPointSum : ∑' x : PointIndex p m N, ratio_const_of_sq_eq p m T ^ (residueRatio p x.1.2.1 + residueRatio p x.1.2.2) =
      ∑' exists_fourth_roots : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (model_integral_le_pow p exists_fourth_roots.1 + model_integral_le_pow p exists_fourth_roots.2) : ℕ) : ℝ≥0∞) * (w exists_fourth_roots.1 * w exists_fourth_roots.2) := by
    simp only [pow_add]
    exact tsum_bounded_triple_eq_pair_sum (model_integral_le_pow p) w (N * p ^ m)
  rw [hSetAux, hSum2]
  refine strict_count_of_mass_bounds hq hZPos hComapTop ENNReal.ofReal_ne_top hK
    (truncated_sum_moment_pole_le (model_integral_le_pow p) w ((D + i) * p ^ m) (D * p ^ m) (i * p ^ m)
      (add_mul D i (p ^ m)).symm _ (hUpperEstimate p m D i T hp hT hm hi))
    (scaled_harmonic_balance_of_mean hq hT hμ0 hμ hApply) ?_
  rw [hPointSum]
  exact pair_mass_le_truncated_add_moments (model_integral_le_pow p) w (N * p ^ m)

end ArithmeticCore.AuxiliaryPolynomials
