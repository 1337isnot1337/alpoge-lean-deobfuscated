import RationalAbc.SizeMass

/-!
# The two families and the exchange budget

The comparison estimate changes only the order of the factors in the
distance bound. For the exchange error, the quadratic mass contributes
at most 2/5 and the finite prime correction at most 1/10, in units of
nλ²/t². The exchange inequality itself remains an arithmetic input.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M33051 · lines 20–32
-- Only the rules and unit invariance for ζ need to be supplied.
-- The properties of ζ' and the distance estimate follow from ApproximatesLevels.
def FirstFamilyLaws (A : ArithmeticData) : Prop := ∀ {n : ℕ} (W : SizeWindow A n),
  ∀ P ∈ primeWindow W.J,
    A.familyRules P (W.ζ P) (quadraticMass W.t W.Λ) (linearMass W.t W.Λ) (ceilingScale W.b W.t) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → A.Ω → ZMod ((P : ℕ) ^ n))
      a (β : σ → (ZMod ((P : ℕ) ^ n))ˣ),
      A.uniform (fun ω α => E α ω) → W.ζ P (fun α ω => β α * E α ω) a = W.ζ P E a

-- Project 11 · P.M33051 · lines 9–14
private theorem prime_bounds {J : ℝ} (_hJ : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primeWindow J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

-- Project 11 · P.M33051 · lines 16–32
theorem family_laws {A : ArithmeticData} (first : FirstFamilyLaws A) : FamilyLaws A := by
  intro n W P hP
  obtain ⟨h, h'⟩ := prime_bounds (by linarith [W.bounds.J_large]) hP
  obtain ⟨rules, units⟩ := first W P hP
  have B := W.approximates P h h'
  refine ⟨rules, B.isExact, fun E a hE => ?_, units⟩
  refine (B.comparison E a hE).trans (le_of_eq ?_)
  simp only [SizeWindow.comparisonError]
  push_cast
  ring

-- Project 11 · P.M28769 · lines 18–83
private theorem exchangeBudget (n k t J lam L K card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (hJ : 20 ≤ J)
    (seventh_le : t ^ 7 ≤ J) (hL : 0 ≤ L) (hL_le : L ≤ lam)
    (hmass : |K - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (hk_nonneg : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * K) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * K) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have J_pos : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have mesh_nn : 0 ≤ t⁻¹ ^ 2 := by positivity
  have mesh_upper : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL hL_le 2
  rw [abs_le] at hmass
  have mesh_sq : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right mesh_upper (sq_nonneg L)
  have mass_nn : 0 ≤ K := by nlinarith [sq_nonneg L]
  have mass_upper : K ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have factor_nn : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have count_le : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) count_le 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with Q_def
  have Q_nn : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX factor_nn (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have seventh_large : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) hJ 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have scale_le : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right seventh_le (sq_nonneg J)
      nlinarith
    have cubic_bound : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have main_nn : 0 ≤ n * lam ^ 2 := by positivity
  have factor : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [Q_def]; ring
  have ratio_le : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have correction_le : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left ratio_le main_nn
  have T1 : t⁻¹ ^ 2 * (n * K) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mass_upper hn) mesh_nn
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have correction_nn : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg main_nn (div_nonneg Q_nn P0.le)
  rw [factor]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * K) := mul_nonneg mesh_nn (mul_nonneg hn mass_nn)
    linarith
  · linarith

-- Project 11 · P.M36416 · lines 56–59
def ExchangeLaw (A : ArithmeticData) : Prop := ∀ {n : ℕ} (W : SizeWindow A n),
  (∀ P ∈ primeWindow W.J, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ →
    interlaced (fun j => a (α, j)) (fun j => a (γ, j)) → 2 * k + 8 ≤ ⌈W.J ^ 10⌉₊ →
    A.exchange P (W.ζ P) (quadraticMass W.t W.Λ) α γ a k (W.exchangeError k (∑ q, (a q : ℝ))))

-- Project 11 · P.M28769 · lines 85–130
-- The prime-wise exchange inequality (lines 95–116) is an arithmetic input.
-- Its error budget is proved below, uniformly for k,s ≤ J.
theorem exchange_bounds {A : ArithmeticData} (law : ExchangeLaw A) : ExchangeBounds A := by
  intro n W
  have hB := W.bounds
  have hT := W.liftData
  have hη := mesh_bounds hT.t_large
  refine ⟨law W, ?_⟩
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ W.t := hB.parameters.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have ht_large : (20 : ℝ) ≤ W.t := by linarith
    have seventh_le : W.t ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.b_large; omega)) hB.short_power_le
    have hL : 0 < W.t ^ W.b := by positivity
    have hsq := quadratic_mass_estimate (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * W.t ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := exchangeBudget n k W.t W.J ((ceilingScale W.b W.t : ℕ) : ℝ) (W.t ^ W.b) (quadraticMass W.t W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) ht_large hB.J_large seventh_le hL.le le_ceilingScale hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end RationalAbcReading.Preliminary
