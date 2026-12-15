import RationalAbc.SizeWindow

/-!
# From a weighted height bound to individual exceptional sets

Every prime has log p ≥ 1/2. A sum of err(p) log p bounded by J²
therefore allows at most 2J⁴ primes with err(p) > J⁻². Remove these
along with the initial exceptions. At each remaining prime uniform
sampling gives the prescribed residue coupling with mismatch ≤ J⁻⁴.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M48730 · lines 42–43
def Sampling (A : ArithmeticData) : Prop := ∀ (z : ℝ) (q : ℕ) [NeZero q],
  ∃ E : Unit → A.Ω → ZMod q, (A.uniform fun ω α => E α ω) ∧
    (0 ≤ z → (A.probability fun ω => ∃ α, E α ω ≠ (A.integerSample z 0 ω : ZMod q)) ≤ 2 * q / Real.exp z)

-- The source also bounds the mean. The passage to individual lifts uses
-- only the four estimates below.
-- Project 11 · P.M27798 · lines 47–58
structure LiftEstimate (A : ArithmeticData) {n : ℕ} (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, ResidueFamily A.Ω (A.Fibre P) (P : ℕ) n) (j : Fin n) (z : ℝ)
    (L : A.Ω → ℤ) (y : A.Global) (exceptional : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  err_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, A.degree y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  exceptional_card : (exceptional.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * primeCount J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ exceptional →
    ∀ E : Unit → A.Ω → ZMod ((P : ℕ) ^ n), (A.uniform fun ω α => E α ω) →
    (A.probability fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 → A.distance P (A.reduce P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

-- Project 11 · P.M27798 · lines 80–82
-- Project 11 · P.M15264 · lines 9–21
-- Specialize the level lift to the canonical integer sample.
def LevelLiftEstimate (A : ArithmeticData) : Prop := ∀ {n : ℕ} (W : SizeWindow A n)
    (j : Fin n) (z : ℝ), W.C * W.t ≤ z → z ≤ 2 * W.J → 0 ≤ z →
    ∃ y exceptional err, (A.regular y ∧ A.stepBound y ⌊W.t ^ (W.b + 5)⌋₊) ∧
      LiftEstimate A W.c₀ W.b W.C W.J W.t (quadraticMass W.t W.Λ) W.ζ j z
        (A.integerSample z 0) y exceptional err

-- Project 11 · P.M58324 · lines 11–13
theorem half_le_log_prime {P : ℕ} (hP : P.Prime) : (1 / 2 : ℝ) ≤ Real.log P := by
  have h2 : Real.log 2 ≤ Real.log P := Real.log_le_log two_pos (by exact_mod_cast hP.two_le)
  linarith [Real.log_two_gt_d9]

-- Project 11 · P.M15264 · lines 23–32
theorem scale_monomial_le {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have fourth_large : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right fourth_large (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb

-- Project 11 · P.M15264 · lines 34–60
theorem crude_mass_bounds {t : ℝ} {b : ℕ} {Λ : Finset ℝ} (_ht : 0 ≤ t) (hη : 0 < mesh t ∧ mesh t < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ levelHi (mesh t) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ quadraticMass t Λ ∧ quadraticMass t Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hη_pos, hη_small⟩ := hη
  have hlevelLo : ∀ l ∈ Λ, 0 ≤ levelLo (mesh t) l ∧ levelLo (mesh t) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold levelHi at h1
    unfold levelLo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have log_bounds : 0 ≤ logRatio (mesh t) ∧ logRatio (mesh t) ≤ 1 := by
    unfold logRatio
    have hpos : 0 < 1 - mesh t / 4 := by linarith
    have hr1 : 1 ≤ (1 + mesh t / 2) / (1 - mesh t / 4) := by
      rw [one_le_div hpos]; linarith
    have ratio_le_two : (1 + mesh t / 2) / (1 - mesh t / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + mesh t / 2) / (1 - mesh t / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) log_bounds.1, ?_⟩
  calc quadraticMass t Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) log_bounds.2).trans (pow_le_pow_left₀ (hlevelLo l hl).1 (hlevelLo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring

-- Project 11 · P.M15264 · lines 62–90
theorem total_height_le {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hJ : 20 ≤ J) (z_nonneg : 0 ≤ z)
    (hz : z ≤ 2 * J) (mass_nonneg : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (power_bound : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have sqrt_large : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact sqrt_large
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ mass_nonneg (by positivity)
  have main_le := mul_le_mul e2 hz z_nonneg (by positivity)
  have power_le : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left power_bound (by positivity)
  have constant_le : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have error_le : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add power_le constant_le) (by positivity)
  have main_eq : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have error_eq : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have J_nonneg : (0 : ℝ) ≤ J := by linarith
  have main_control := mul_le_mul_of_nonneg_right (scale_monomial_le ht hpb (2 * b + 3) (by omega)) J_nonneg
  have linear_control := mul_le_mul_of_nonneg_right (scale_monomial_le ht hpb (b + 2) (by omega)) J_nonneg
  have quadratic_control := scale_monomial_le ht hpb (2 * b + 14) (by omega)
  have four_J_le : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith

-- Project 11 · P.M15264 · lines 92–103
theorem large_error_count (S : Finset Nat.Primes) (f : Nat.Primes → ℝ) (hf : ∀ P, 0 ≤ f P) {T ε : ℝ}
    (h : ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) ≤ T) :
    ((S.filter fun P => ε < f P).card : ℝ) * (ε * (1 / 2)) ≤ T := by
  classical
  calc _ = (S.filter fun P => ε < f P).card • (ε * (1 / 2)) := (nsmul_eq_mul _ _).symm
    _ ≤ ∑ P ∈ S.filter (fun P => ε < f P), f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun P hP =>
          mul_le_mul (Finset.mem_filter.1 hP).2.le (half_le_log_prime P.2) (by norm_num) (hf P)
    _ ≤ ∑ P ∈ S, f P * Real.log ((P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
          mul_nonneg (hf P) (Real.log_natCast_nonneg _)
    _ ≤ T := h

-- Project 11 · P.M15264 · lines 105–110
theorem exceptional_budget {c J : ℝ} (hJ : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring

-- Project 11 · P.M15264 · lines 112–141
theorem mismatch_le {J t z : ℝ} {n p : ℕ} (hJ : 20 ≤ J) (log_le : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t)
    (hz : t ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have J_nonneg : 0 < J := by linarith
  have hn_pos : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have exp_log_J : Real.exp (Real.log J) = J := Real.exp_log J_nonneg
  have prime_pow_le : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have prime_bound : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) prime_bound n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, exp_log_J]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ t * t :=
            mul_le_mul (by linarith) log_le (Real.log_nonneg (by linarith)) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)

-- Project 11 · P.M15264 · lines 143–162
theorem residue_bound {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have t_pos : 0 < t := by linarith
  have cancel_five : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have scale_bound := scale_monomial_le ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have hJ : 1 ≤ J := by linarith
  have J_le_sq : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have sqrt_le : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [cancel_five]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

-- Project 11 · P.M15264 · lines 9–21, 164–223
open Classical in
theorem individual_lifts {A : ArithmeticData}
    (degree_nn : ∀ {y}, A.regular y → 0 ≤ A.degree y)
    (sample : Sampling A) (lift : LevelLiftEstimate A) : IndividualLifts A := by
  intro n W j z hz hz'
  have hB := W.bounds
  have hn_nonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht_large : (20 : ℝ) ≤ W.t := by linarith [hB.parameters.2.1]
  have J_pos : 0 < W.J := by linarith [hB.J_large]
  have z_nonneg : 0 ≤ z := by nlinarith
  have hC : (W.C : ℝ) * W.t ≤ z :=
    (mul_le_mul_of_nonneg_right hB.parameters.1 (by linarith : 0 ≤ W.t)).trans
      ((sq W.t).symm.le.trans hz)
  obtain ⟨y, exceptional, err, ⟨fin, step_bound⟩, sl⟩ := lift W j z hC hz' z_nonneg
  simp only [SizeWindow.slopeLoss, SizeWindow.degreeError, SizeWindow.residueError, SizeWindow.liftRadius]
  have hκ : 0 ≤ quadraticMass W.t W.Λ ∧ quadraticMass W.t W.Λ ≤ 2 * W.t ^ 2 * W.t ^ (2 * W.b) :=
    crude_mass_bounds (by linarith) (mesh_bounds W.liftData.t_large) W.liftData.mem W.liftData.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ W.t := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.parameters.2.1]
  have hH := total_height_le ht_large hB.b_large hB.J_large z_nonneg hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.parameters.2.2
    hB.power_le hB.short_power_le
  have hD := degree_nn fin
  -- The degree is nonnegative, so the weighted error sum inherits the height bound.
  have hsum : ∑ P ∈ primeWindow W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (primeWindow W.J)]
  have hM2 := exceptional_budget J_pos (large_error_count (primeWindow W.J) err sl.err_nonneg (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((primeWindow W.J).filter fun P : Nat.Primes => P.1 ∈ exceptional).card : ℝ) ≤ exceptional.card := by
    have hsub : ((primeWindow W.J).filter fun P : Nat.Primes => P.1 ∈ exceptional).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        exceptional := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  -- Remove primes already excluded by the lift, and those whose error exceeds J⁻².
  refine ⟨y, (primeWindow W.J).filter fun P => P.1 ∈ exceptional ∨ W.J⁻¹ ^ 2 < err P, fin, step_bound, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have mul_pow : W.t ^ W.b * W.t ^ W.C = W.t ^ (W.b + W.C) := by ring
    have sq_pow : (W.t ^ (W.b + 5)) ^ 2 = W.t ^ (2 * W.b + 10) := by ring
    rw [mul_pow, sq_pow] at h0
    exact h0
  · have hsub : ((primeWindow W.J).filter fun P => P.1 ∈ exceptional ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((primeWindow W.J).filter fun P : Nat.Primes => P.1 ∈ exceptional) ∪ ((primeWindow W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((primeWindow W.J).filter fun P => P.1 ∈ exceptional ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((primeWindow W.J).filter fun P : Nat.Primes => P.1 ∈ exceptional).card : ℝ) +
          (((primeWindow W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.exceptional_card]
  · intro P hP hbad
    have hnot : ¬ (P.1 ∈ exceptional ∨ W.J⁻¹ ^ 2 < err P) := fun h => hbad (Finset.mem_filter.2 ⟨hP, h⟩)
    push Not at hnot
    have prime_mem := Finset.mem_Icc.1 (Finset.mem_filter.1 (Finset.mem_subtype.1 hP)).1
    have h1 : W.J ^ 10 ≤ ((P : ℕ) : ℝ) := Nat.ceil_le.1 prime_mem.1
    have h2 : ((P : ℕ) : ℝ) ≤ 2 * W.J ^ 10 := (Nat.le_floor_iff (by positivity)).1 prime_mem.2
    have : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, uniform_sample, mismatch_bound⟩ := sample z ((P : ℕ) ^ n)
    have mismatch_small := (mismatch_bound z_nonneg).trans (mismatch_le hB.J_large hB.log_le hB.parameters.2.1 hz h2)
    refine ⟨E, by unfold ArithmeticData.coupled; exact ⟨uniform_sample, mismatch_small⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E uniform_sample mismatch_small).trans
      (residue_bound ht_large hB.b_large hB.short_power_le (sl.err_nonneg P) hnot.2)

end RationalAbcReading.Preliminary
