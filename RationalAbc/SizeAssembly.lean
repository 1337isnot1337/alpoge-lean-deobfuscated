import RationalAbc.SizeWindow

/-!
# One set of primes for every requested lift

For each pair (z, j), the arithmetic input gives a global lift and an
exceptional set of primes. Their union stays small because 100 n |𝔖| ≤ t³.
The two elementary inequalities below bound the additive errors when
writing these choices into the witness.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal BigOperators

noncomputable section

namespace RationalAbcReading.Preliminary

-- Project 11 · P.M68042 · lines 9–30
theorem degreeError_le (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hY_nonneg : 0 ≤ Y) (hY : Y ≤ J)
    (hJ : 8 * t ^ 31 ≤ J) (_hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have ht_pos : 0 < t := by linarith
  have hden : 0 < t ^ 17 := pow_pos ht_pos 17
  have hX_nonneg : 0 ≤ X := le_trans (by positivity) hX
  have hJ_nonneg : 0 ≤ J := le_trans (by positivity) hJ
  rw [le_div_iff₀ hden]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hY_nonneg (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 hX_nonneg]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg hX_nonneg hX_nonneg)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL hX_nonneg (hX_nonneg.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 hJ_nonneg

-- Project 11 · P.M68042 · lines 31–43
theorem residueError_le (t L : ℝ) (k : ℕ) (ht_large : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have ht_pos : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have hpow : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have cubic : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right ht_large (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q

-- Project 11 · P.M68042 · lines 45–226
theorem assemble_witness {A : ArithmeticData} (prune : PrimeWindowPruning)
    (lifts : IndividualLifts A) (exchange : ExchangeBounds A) (families : FamilyLaws A)
    (hK : MassBounds A) : AssembleWitness A := by
  intro n W 𝔖 h𝔖 hc
  have hB := W.bounds
  have ht_large : (20 : ℝ) ≤ W.t := by
    have h := hB.parameters.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ W.t
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.short_power_le
  have pow_le : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.b_large; omega)).trans tb
  have hJ_pos : 0 < W.J := by have := hB.J_large; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.J_large; linarith
  have hJ_window : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) ht_large 4
    have := pow_le 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hsquare : W.t ^ 2 ≤ 2 * W.J := by have := pow_le 2 (by norm_num); linarith
  have hcube : W.t ^ 3 ≤ W.J := pow_le 3 (by norm_num)
  -- Extend the choices arbitrarily outside the requested interval.
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.Global) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.regular y ∧ A.stepBound y W.liftRadius ∧ A.degree y ≤ (1 + W.slopeLoss) * ((j : ℕ) + 1) * quadraticMass W.t W.Λ * z + W.degreeError ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * primeCount W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ primeWindow W.J, P ∉ B → ∃ E, A.coupled ((P : ℕ) ^ n) (fun _ : Unit => A.integerSample z 0) E (W.J⁻¹ ^ 4) ∧
        A.distance P (A.reduce P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.residueError) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := lifts W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := lifts W j (W.t ^ 2) le_rfl hsquare
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B chosen using F
  -- A single union over sizes and coordinates costs at most 1/50 of the
  -- prime count plus J⁵. The size budget is used only here.
  set badPrimes : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with bad_def
  have bad_card : (badPrimes.card : ℝ) ≤ (primeCount W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * primeCount W.J + 2 * W.J ^ 4 with hX
    have h1 : badPrimes.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (chosen z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have cancel_cube : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have inv_cube_nn : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) inv_cube_nn
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [cancel_cube]
    have n_card_le : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right n_card_le (by positivity)
    have hP0 : (0 : ℝ) ≤ primeCount W.J := Nat.cast_nonneg _
    have weighted_count := mul_le_mul_of_nonneg_right e1 hP0
    have pow_five_nn : 0 ≤ W.J ^ 5 := by positivity
    calc (badPrimes.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * primeCount W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (primeCount W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, prime_spec⟩ := prune W.J hJ_window badPrimes bad_card
  have hsub : ∀ P ∈ primeWindow W.J \ badPrimes, P ∈ primeWindow W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((ceilingScale W.b W.t : ℝ≥0) : ℝ) = ((ceilingScale W.b W.t : ℕ) : ℝ) := NNReal.coe_natCast _
  have hceil : W.t ^ W.b ≤ ((ceilingScale W.b W.t : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := A.height_nonneg W.hA
  -- Keep all the lifts, and restrict every prime-wise law to the complement.
  refine ⟨{
    c₀ := W.c₀
    height_bound := W.hA
    primes := primeWindow W.J \ badPrimes
    minPrime := ⌈W.J ^ 10⌉₊
    logCap := 11 * W.t
    prime_bounds := fun P hP => ⟨(prime_spec P (hsub P hP)).2.2.1, (prime_spec P (hsub P hP)).2.2.2.trans (by linarith [hB.log_le])⟩
    lam := (ceilingScale W.b W.t : ℝ≥0)
    κ := quadraticMass W.t W.Λ
    κ₁ := linearMass W.t W.Λ
    κ' := exactMass (mesh W.t) W.Λ
    mass_nonneg := le_trans (by positivity) hKW.1
    comparisonError := W.comparisonError
    ζ := W.ζ
    ζ' := W.ζ'
    family_rules := fun P hP => (families W P (hsub P hP)).1
    unit_invariant := by
      intro P hP
      exact (families W P (hsub P hP)).2.2.2
    isExact := fun P hP => (families W P (hsub P hP)).2.1
    comparison := by
      intro P hP
      exact (families W P (hsub P hP)).2.2.1
    exchangeError := W.exchangeError
    exchange := by
      intro P hP
      exact (exchange W).1 P (hsub P hP)
    sizes := 𝔖
    sizes_nonneg := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    liftRadius := W.liftRadius
    slopeLoss := W.slopeLoss
    degreeError := W.degreeError
    residueError := W.residueError
    mismatch := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := chosen z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun hbad => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hbad⟩⟩
    radius := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    degreeCap := W.J ^ 3
    η := W.J⁻¹ ^ 2
    radius_pos := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    eta_pos := pow_pos (inv_pos.2 hJ_pos) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { count_lower := hcard
      prime_range := fun P hP => ⟨(prime_spec P (hsub P hP)).1, (prime_spec P (hsub P hP)).2.1⟩
      minPrime := Nat.le_ceil _
      logCap := rfl
      c₀ := hB.parameters.2.2
      lam := ?_
      mass := ?_
      comparisonError := ?_
      exchangeError := ?_
      liftRadius := Nat.floor_le (pow_nonneg t0 _)
      slopeLoss := rfl
      degreeError := ?_
      residueError := ?_
      mismatch := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      radius := rfl
      degreeCap := rfl
      η := rfl }
  · show ((ceilingScale W.b W.t : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
  · show ((ceilingScale W.b W.t : ℝ≥0) : ℝ) ^ 2 / 3 ≤ quadraticMass W.t W.Λ ∧ quadraticMass W.t W.Λ ≤ exactMass (mesh W.t) W.Λ ∧
      exactMass (mesh W.t) W.Λ ≤ (1 + 3 / W.t ^ 2) * quadraticMass W.t W.Λ ∧
      exactMass (mesh W.t) W.Λ ≤ 2 / 5 * ((ceilingScale W.b W.t : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.comparisonError ∧ W.comparisonError ≤ √(2 * n) * ((ceilingScale W.b W.t : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold SizeWindow.comparisonError mesh
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * W.t⁻¹ ^ 2 * ((ceilingScale W.b W.t : ℕ) : ℝ) =
      √(2 * n) * ((ceilingScale W.b W.t : ℕ) : ℝ) / W.t ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.exchangeError k s ∧ W.exchangeError k s ≤ n * ((ceilingScale W.b W.t : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (exchange W).2 k s hk hs0 hs
  · show 0 ≤ W.degreeError ∧ W.degreeError ≤ ((ceilingScale W.b W.t : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.degreeError = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold SizeWindow.degreeError
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have t20_le : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.b_large; omega)
      have pow_pos' := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right ht_large pow_pos'
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := t20_le
    have eight_mul_le : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := pow_le 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right ht_large h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact degreeError_le W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.power_le eight_mul_le c0 hB.parameters.2.2 hceil
  · show W.residueError ≤ ((ceilingScale W.b W.t : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold SizeWindow.residueError
    have hb_five : 5 ≤ W.b := by have := hB.b_large; omega
    refine residueError_le W.t _ (W.b - 5) ht_large (by have := hB.b_large; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hb_five]
    exact hceil

end RationalAbcReading.Preliminary
