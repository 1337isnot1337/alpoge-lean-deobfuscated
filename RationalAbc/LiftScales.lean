import RationalAbc.FiniteBoxLaw

/-!
# Parameters of a single geometric level

Reading edition of Alpöge–Anonymous–Claude, project 11. The filter in
P.M50171:24–31 is principal. Fixing a point of its defining set lets
us state the numerical bounds directly. All specializations here use
the prime exponent 10 and the accuracy exponent 6 from P.M28597.
-/

noncomputable section
namespace RationalAbcReading.Preliminary.Levels

-- P.M62159:24–25 and P.M54950:27.
def denominator (n : ℕ) (J : ℝ) : ℕ := ⌈J ^ ((n + 4) * 10 + 20)⌉₊
def threshold (n : ℕ) (J : ℝ) : ℝ := Real.log (denominator n J)
def errorUnit (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

-- P.M59837:23.
def slope (t l : ℝ) : ℝ := (1 + 3 / √t) * levelLo (mesh t) l * logRatio (mesh t)

-- P.M54950:15–19. The size family uses C = 530b.
structure ScaleRange (n : ℕ) (J t : ℝ) : Prop where
  order : 0 < n
  large : 10 ^ 6 * ((orderCutoff 2000 n : ℝ) + 1) ^ 3 ≤ t
  power : t ^ (growthParameter n * 530) ≤ J
  growth : 5 * (2 * Real.log J + 4) ^ n ≤ √t

-- P.M50171:13–26 and P.M78262:26–30. These are the conditions on
-- (J,l) for the prescribed exponents b−1, 530, 6.
structure Admissible (n : ℕ) (J t l : ℝ) : Prop where
  order : 1 ≤ n
  exponent : (12 * 6 + 12) * (n + 1) + 9 ≤ growthParameter n - 1
  cutoff : orderCutoff 2000 n + 4 ≤ growthParameter n - 1
  large : 10 ^ 6 * ((orderCutoff 2000 n : ℝ) + 1) ^ 3 ≤ t
  lower : t ^ (growthParameter n - 1) ≤ l
  upper : l ^ 530 ≤ J
  log_le : Real.log J ≤ t

variable {n k : ℕ} {J t l : ℝ}

-- P.M28597:13–33. The error budget is uniform in every j + 1 ≤ n.
theorem growth_at (hJ : 1 ≤ J) (hk : k ≤ n) (h : 5 * (2 * Real.log J + 4) ^ n ≤ √t) :
    5 * (2 * Real.log J + 4) ^ k ≤ √t :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [Real.log_nonneg hJ]) hk) (by norm_num)).trans h

theorem sqrt_le_scale (ht : 1 ≤ t) : √t ≤ t := by
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  nlinarith [Real.mul_self_sqrt (show 0 ≤ t by linarith)]

theorem error_budget {X : ℝ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) : (5 * X - 4) * errorUnit t ≤ t⁻¹ ^ 5 := by
  have hs : 0 < √t := Real.sqrt_pos.2 (by linarith)
  have e : (5 * X - 4) * errorUnit t = (5 * X - 4) / √t * t⁻¹ ^ 5 := by unfold errorUnit; ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith) hs.le)

theorem degree_budget {X : ℝ} {b : ℕ} (ht : 1 ≤ t) (h : 5 * X ≤ √t) (hl : 0 ≤ l) (hl' : l ≤ t ^ b)
    (hb : 1 ≤ b) : (2 * X - 1) * l ^ 256 ≤ t ^ (b * 530) := by
  have h1 : 2 * X - 1 ≤ t := by linarith [sqrt_le_scale ht]
  calc (2 * X - 1) * l ^ 256 ≤ t * (t ^ b) ^ 256 :=
        mul_le_mul h1 (pow_le_pow_left₀ hl hl' 256) (by positivity) (by linarith)
    _ = t ^ (b * 256 + 1) := by rw [← pow_mul, pow_succ]; ring
    _ ≤ t ^ (b * 530) := pow_le_pow_right₀ ht (by omega)

-- P.M28597:39–67.
theorem ScaleRange.bounds (S : ScaleRange n J t) :
    ScaleBounds n (growthParameter n) (growthParameter n * 530) 2000 J t :=
  explicit_scale_bounds S.large S.power (log_le_scale S.order S.large S.power S.growth)

theorem ScaleRange.admissible (S : ScaleRange n J t)
    (h : t ^ growthParameter n / 2 ≤ l) (h' : l ≤ t ^ growthParameter n) :
    Admissible n J t l := by
  have hb : 1 ≤ growthParameter n := by unfold growthParameter; omega
  have ht : 2 ≤ t := by linarith [S.bounds.parameters.2.1, Nat.cast_nonneg (α := ℝ) n]
  have low : t ^ (growthParameter n - 1) ≤ l :=
    calc t ^ (growthParameter n - 1) = t ^ (growthParameter n - 1) * 2 / 2 := by ring
      _ ≤ t ^ (growthParameter n - 1) * t / 2 := by gcongr
      _ = t ^ growthParameter n / 2 := by rw [← pow_succ, Nat.sub_add_cancel hb]
      _ ≤ l := h
  refine ⟨S.order, by unfold growthParameter; omega, by unfold growthParameter; omega,
    S.large, low, ?_, S.bounds.log_le⟩
  calc l ^ 530 ≤ (t ^ growthParameter n) ^ 530 := pow_le_pow_left₀ (le_trans (by positivity) low) h' 530
    _ ≤ J := by rw [← pow_mul]; exact S.power

theorem Admissible.basic (s : Admissible n J t l) :
    10 ^ 6 * ((n : ℝ) + 1) ≤ t ∧ t ^ 4 ≤ l ∧ t ≤ l ∧ l ≤ J ∧ (2 : ℝ) ^ (n + 3) ≤ J := by
  have hn : n ≤ orderCutoff 2000 n := le_trans (le_max_left n 10) (le_max_left _ _)
  have hc : ((orderCutoff 2000 n : ℝ) + 1) ≤ ((orderCutoff 2000 n : ℝ) + 1) ^ 3 :=
    le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (orderCutoff 2000 n)]) (by norm_num)
  have ht : 10 ^ 6 * ((n : ℝ) + 1) ≤ t := by
    linarith [s.large, (Nat.cast_le.2 hn : (n : ℝ) ≤ orderCutoff 2000 n)]
  have ht' : 2 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have powers : ∀ i ≤ growthParameter n - 1, t ^ i ≤ l := fun i hi =>
    (pow_le_pow_right₀ (by linarith) hi).trans s.lower
  have hl : t ≤ l := by simpa using powers 1 (by have := s.cutoff; omega)
  have hJ : l ≤ J := (le_self_pow₀ (by linarith) (show (530 : ℕ) ≠ 0 by norm_num)).trans s.upper
  exact ⟨ht, powers 4 (by have := s.cutoff; omega), hl, hJ,
    (pow_le_pow_left₀ (by norm_num) ht' _).trans
      ((powers (n + 3) (by have := s.cutoff; omega)).trans hJ)⟩

-- P.M50171:119–143. Round the denominator up before taking the log.
theorem Admissible.threshold_bounds (s : Admissible n J t l) :
    20 ≤ threshold n J ∧ threshold n J ≤ ((n + 4) * 10 + 21) * t ∧
      (2 * J ^ 10) ^ (n + 3) * J ^ 20 ≤ denominator n J := by
  obtain ⟨ht, _, hl, hJ, hn⟩ := s.basic
  have h3 : 3 ≤ J := by linarith [Nat.cast_nonneg (α := ℝ) n]
  set N := (n + 4) * 10 + 20 with hN
  have h1 : 1 ≤ J ^ N := one_le_pow₀ (by linarith)
  have low : J ^ N ≤ denominator n J := Nat.le_ceil _
  have high : (denominator n J : ℝ) ≤ J ^ (N + 1) :=
    calc (denominator n J : ℝ) ≤ J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ J ^ N * 2 := by linarith
      _ ≤ J ^ N * J := by gcongr; linarith
      _ = J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ low⟩
  · have one : 1 ≤ Real.log J := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
    have hN' : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log J := hN'.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (J ^ N) := (Real.log_pow _ _).symm
      _ ≤ threshold n J := Real.log_le_log (by positivity) low
  · calc threshold n J ≤ Real.log (J ^ (N + 1)) := Real.log_le_log (by linarith) high
      _ = ((n + 4) * 10 + 21) * Real.log J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * 10 + 21) * t := mul_le_mul_of_nonneg_left s.log_le (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ J ^ 10 := hn.trans (le_self_pow₀ (by linarith) (by norm_num))
    calc (2 * J ^ 10) ^ (n + 3) * J ^ 20 = 2 ^ (n + 3) * ((J ^ 10) ^ (n + 3) * J ^ 20) := by ring
      _ ≤ J ^ 10 * ((J ^ 10) ^ (n + 3) * J ^ 20) := by gcongr
      _ = J ^ N := by rw [hN]; ring

-- P.M28597:68–88. The prime and size ranges of the local construction.
theorem Admissible.prime_bounds (s : Admissible n J t l) {P : Nat.Primes} (hP : J ^ 10 ≤ (P : ℕ)) :
    7 ≤ (P : ℕ) ∧ 2 ≤ l ∧ 2 * l ≤ (P : ℕ) := by
  obtain ⟨ht, _, hl, hJ, _⟩ := s.basic
  have h : 7 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : 2 * l ≤ J ^ 10 := calc
    2 * l ≤ J * J := by gcongr <;> linarith
    _ ≤ J ^ 10 := by rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  exact ⟨by exact_mod_cast (show (7 : ℝ) ≤ (P : ℕ) by linarith), by linarith, h2.trans hP⟩

theorem Admissible.size_lower (s : Admissible n J t l) {z : ℝ}
    (hz : (growthParameter n * 530 : ℕ) * t ≤ z) : 10 * threshold n J ≤ z := by
  have ht : 0 ≤ t := by linarith [s.basic.1, Nat.cast_nonneg (α := ℝ) n]
  have budget : 10 * ((n + 4) * 10 + 21) ≤ growthParameter n * 530 := by unfold growthParameter; omega
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.2 budget) ht
  push_cast at h hz
  linarith [s.threshold_bounds.2.1]

end RationalAbcReading.Preliminary.Levels
