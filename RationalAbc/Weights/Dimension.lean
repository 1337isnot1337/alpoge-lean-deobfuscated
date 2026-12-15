import RationalAbc.Weights.Basic

/-!
# Why the weighted dimension inequality is strict

Write u for the degree, w for the mass of an exponent vector, Z = ∑ w
and K = ∑ u w = μ Z. Set M = N pᵐ, X = (D+i) pᵐ, R = pᵐ exponentialTail.
There are two independent exponent vectors. In each constraint only
the first vector is restricted, so the second contributes a factor Z.

After that factor is removed, let A and B be the low-degree and excess
counts. The first estimate gives A + K + B ≤ (X + R) Z. The available
monomials have mass U with (M + 1) Z² ≤ U + 2 K Z. Harmonic balance
gives q (X + R) ≤ M + (q − 2) μ. Combining them yields

    q (A + B) Z + 2 K Z ≤ M Z² < (M + 1) Z² ≤ U + 2 K Z.

The extra Z² comes from including the degree endpoint M. Finiteness
and positivity of Z justify cancellation and the strict step.
-/

open scoped ENNReal

namespace RationalAbcReading.WeightedCount

-- Project 11 · P.M74503 · lines 7–33
-- First replace a count of admissible natural numbers by its length.
private theorem tsum_initial_segment (r : ℕ → Prop) [DecidablePred r] (n : ℕ)
    (a : ℝ≥0∞) (hr : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  simp only [hr]
  rw [tsum_eq_sum (s := Finset.range n) fun c hc => by simp_all,
    Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private theorem tsum_subtype_indicator {γ : Type*} (r : γ → Prop) [DecidablePred r]
    (F : γ → ℝ≥0∞) : ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private theorem mul_tsum_eq_tsum_pairs {β γ : Type*} (f : β → ℝ≥0∞) (g : γ → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' pair : β × γ, f pair.1 * g pair.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

-- A constraint on (index, first vector) leaves the second vector free.
private theorem factor_free_coordinate {ι β : Type*} (r : ι × β → Prop)
    [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [tsum_subtype_indicator (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2,
    mul_tsum_eq_tsum_pairs,
    ← (Equiv.prodAssoc ι β β).symm.tsum_eq]
  refine tsum_congr fun x => ?_
  simp only [Equiv.prodAssoc_symm_apply]
  split_ifs <;> simp

-- Project 11 · P.M74503 · lines 35–63
-- Below X there are (X − u) choices, with subtraction in ℕ.
private theorem low_degree_count {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) =
      ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => tsum_initial_segment _ (X - u a) (w a) fun c => by
    dsimp only; omega

-- The degree cap here is inclusive, giving X + 1 before subtraction.
private theorem available_monomial_count {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' pair : β × β, ((X + 1 - (u pair.1 + u pair.2) : ℕ) : ℝ≥0∞) * (w pair.1 * w pair.2) := by
  rw [tsum_subtype_indicator (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun pair =>
    tsum_initial_segment _ (X + 1 - (u pair.1 + u pair.2)) (w pair.1 * w pair.2) fun c => by
      dsimp only; omega

-- The first multiplier gives exactly the correction for truncated subtraction.
-- The remaining multipliers start at 2, as in ExcessIndex.
private theorem split_first_multiplier {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a =>
      tsum_initial_segment _ (u a - (Y + V)) (w a) fun s => by dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

-- Project 11 · P.M74503 · lines 65–81
-- Bound the constraints together with one copy of the first moment.
private theorem constraint_mass_bound {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞)
    (X Y V : ℕ) (hX : Y + V = X) (R : ℝ≥0∞)
    (hExcess : ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) ≤
      R * ∑' a, w a) :
    ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) ≤
      (X + R) * ∑' a, w a := by
  subst hX
  -- For u > X the right side needs the extra u − X. This is the term at multiplier 1.
  have hTruncation : ∑' a, ((Y + V - u a : ℕ) : ℝ≥0∞) * w a + ∑' a, (u a : ℝ≥0∞) * w a =
      ((Y + V : ℕ) : ℝ≥0∞) * ∑' a, w a + ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun a => ?_
    rw [← add_mul, ← add_mul]
    congr 1
    exact_mod_cast (show Y + V - u a + u a = Y + V + (u a - (Y + V)) by omega)
  rw [hTruncation, add_assoc, add_mul, ← split_first_multiplier]
  gcongr

-- Project 11 · P.M74503 · lines 83–106
-- Restoring both degrees always gives at least M + 1 slots per pair.
private theorem available_mass_bound {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (M : ℕ) :
    ((M + 1 : ℕ) : ℝ≥0∞) * ((∑' a, w a) * ∑' a, w a) ≤
      ∑' pair : β × β, ((M + 1 - (u pair.1 + u pair.2) : ℕ) : ℝ≥0∞) * (w pair.1 * w pair.2) +
        ((∑' a, (u a : ℝ≥0∞) * w a) * ∑' a, w a + (∑' a, w a) * ∑' a, (u a : ℝ≥0∞) * w a) := by
  rw [mul_tsum_eq_tsum_pairs w w, mul_tsum_eq_tsum_pairs, mul_tsum_eq_tsum_pairs,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun pair => ?_
  have hSlots : ((M + 1 : ℕ) : ℝ≥0∞) ≤
      ((M + 1 - (u pair.1 + u pair.2) : ℕ) : ℝ≥0∞) + u pair.1 + u pair.2 := by
    exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
  calc _ ≤ (((M + 1 - (u pair.1 + u pair.2) : ℕ) : ℝ≥0∞) + u pair.1 + u pair.2) * (w pair.1 * w pair.2) := by
        gcongr
    _ = _ := by ring

-- Nonnegativity lets us transfer the real inequality to ℝ≥0∞.
private theorem exponentialTail_nonneg (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ exponentialTail m D i T := by
  unfold exponentialTail
  have hExp : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hLog : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have hneg : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hLog
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg hneg (by positivity))

-- Project 11 · P.M74503 · lines 108–131
-- Multiply harmonic balance by pᵐ and use the lower bound for μ.
-- The coefficient q − 2 is nonnegative.
private theorem scaled_harmonic_balance {q p m D i N : ℕ} {T μ : ℝ} (hq : 2 ≤ q) (hT : 0 < T) (hμ0 : 0 ≤ μ)
    (hμ : (p : ℝ) ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ) (hBalance : HarmonicBalance q m D i N T) :
    (q : ℝ≥0∞) * (((D + i) * p ^ m : ℕ) + ENNReal.ofReal ((p : ℝ) ^ m * exponentialTail m D i T)) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
  unfold HarmonicBalance at hBalance
  have hpc := exponentialTail_nonneg m D i hT
  have hReal : (q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * exponentialTail m D i T) ≤
      ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
    have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have h1 := mul_le_mul_of_nonneg_right hBalance (pow_nonneg (Nat.cast_nonneg p) m)
    have h2 := mul_le_mul_of_nonneg_left hμ (sub_nonneg.mpr hqReal)
    rw [Nat.cast_sub hq]
    push_cast
    linarith
  calc _ = ENNReal.ofReal
        ((q : ℝ) * ((((D + i) * p ^ m : ℕ) : ℝ) + (p : ℝ) ^ m * exponentialTail m D i T)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg q),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) :=
        ENNReal.ofReal_le_ofReal hReal
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

-- Project 11 · P.M74503 · lines 133–160
-- Cancel the finite term (q − 2) K Z, retaining the two moments needed for U.
private theorem strict_dimension_comparison {q M : ℕ} {A B K k X R U Z : ℝ≥0∞} (hq : 2 ≤ q) (hZne : Z ≠ 0)
    (hZFinite : Z ≠ ⊤) (hk : k ≠ ⊤) (hK : K = k * Z) (hConstraints : A + K + B ≤ (X + R) * Z)
    (hBalance : q * (X + R) ≤ M + ((q - 2 : ℕ) : ℝ≥0∞) * k)
    (hU : ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤ U + (K * Z + Z * K)) :
    q * (A * Z + B * Z) < U := by
  have hKZFinite : K * Z ≠ ⊤ := hK ▸ ENNReal.mul_ne_top (ENNReal.mul_ne_top hk hZFinite) hZFinite
  have hle : q * (A * Z + B * Z) + q * (K * Z) ≤
      (M : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + B * Z) + q * (K * Z) = q * ((A + K + B) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ ((M : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * k) * (Z * Z) := by gcongr
      _ = _ := by rw [hK]; ring
  have hqSplit : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have hTwoMoments : q * (A * Z + B * Z) + 2 * (K * Z) ≤ (M : ℝ≥0∞) * (Z * Z) := by
    refine (ENNReal.add_le_add_iff_right
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top (q - 2)) hKZFinite)).mp ?_
    calc _ = q * (A * Z + B * Z) + q * (K * Z) := by rw [hqSplit]; ring
      _ ≤ _ := hle
  -- The strict step costs one endpoint and uses Z ≠ 0.
  have hFinite : (M : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hZFinite hZFinite)
  refine lt_of_add_lt_add_right (a := 2 * (K * Z)) ?_
  calc _ ≤ (M : ℝ≥0∞) * (Z * Z) := hTwoMoments
    _ < (M : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right hFinite (mul_ne_zero hZne hZne)
    _ = ((M + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
    _ ≤ _ := hU
    _ = _ := by ring

-- Project 11 · P.M74503 · lines 162–189
-- Evaluate the three sums in the definition, then apply the comparison.
theorem dimension_of_mean_and_excess : DimensionFromMeanAndExcess := by
  intro mean excess q p m D i N T hq hp hT hm hi hBalance
  obtain ⟨hZne, hZFinite, μ, hμ0, hμ, hK⟩ := mean p m T hp hT
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => weightBase p m T ^ levelWeight p a
  have hLowCount : ∑' x : LowDegreeIndex p m D i, weightBase p m T ^ (levelWeight p x.1.2.1 + levelWeight p x.1.2.2) =
      (∑' a, (((D + i) * p ^ m - pDegree p a : ℕ) : ℝ≥0∞) * w a) * partitionSum p m T := by
    simp only [pow_add]
    exact (factor_free_coordinate
      (fun z : ℕ × (Fin m → ℕ) => z.1 + pDegree p z.2 < (D + i) * p ^ m) w).trans
      (by rw [low_degree_count]; rfl)
  -- Here the second vector is again free.
  have hExcessCount : ∑' x : ExcessIndex p m D i, weightBase p m T ^ (levelWeight p x.1.2.1 + levelWeight p x.1.2.2) =
      (∑' z : (ℕ × ℕ) × (Fin m → ℕ), if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) <
        pDegree p z.2 then w z.2 else 0) * partitionSum p m T := by
    simp only [pow_add]
    exact factor_free_coordinate (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < pDegree p z.2) w
  -- For available monomials both degrees count toward the cap.
  have hAvailableCount : ∑' x : MonomialIndex p m N, weightBase p m T ^ (levelWeight p x.1.2.1 + levelWeight p x.1.2.2) =
      ∑' pair : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (pDegree p pair.1 + pDegree p pair.2) : ℕ) : ℝ≥0∞) * (w pair.1 * w pair.2) := by
    simp only [pow_add]
    exact available_monomial_count (pDegree p) w (N * p ^ m)
  rw [hLowCount, hExcessCount]
  refine strict_dimension_comparison hq hZne hZFinite ENNReal.ofReal_ne_top hK
    (constraint_mass_bound (pDegree p) w ((D + i) * p ^ m) (D * p ^ m) (i * p ^ m)
      (add_mul D i (p ^ m)).symm _ (excess p m D i T hp hT hm hi))
    (scaled_harmonic_balance hq hT hμ0 hμ hBalance) ?_
  rw [hAvailableCount]
  exact available_mass_bound (pDegree p) w (N * p ^ m)

end RationalAbcReading.WeightedCount
