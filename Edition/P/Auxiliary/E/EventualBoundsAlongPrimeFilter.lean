/- Reading edition
Transfers eventual statements from large J to the indexed prime filter and combines
admissibility, height and reduction estimates to produce approximating sequences with
little o reduction errors.
-/

module
public import P.Auxiliary.C.CeilLogPowerBounds
public import P.Auxiliary.A.AdmissibleFiltrationsAndLevelWitnessesPart2
public import P.Auxiliary.F.FiniteFieldCombinationBounds

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
open GrowthScale

variable {A : ArithmeticModel} {d : DegreeTheory A} {R : GrowthScale} {b C : ℕ} {Λ : ℝ → Finset ℝ}
  {ζ : ℝ → ∀ P : Nat.Primes, PrimePowerCombination (p := P) (A.res P) R.n} {κ : ℝ}

theorem segmentPoint {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ i in (R.U : Filter ℕ), q (R.J i) :=
    R.hU (R.hIndexJ.eventually h)

private theorem eventually_prime_filter_of_atTop {q : ℝ → Prop} (h : ∀ᶠ J in atTop, q J) : ∀ᶠ p in R.indexedPrimeFilter, q (R.J p.1) :=
  R.tendsto_fst_primesFilter.eventually (segmentPoint h)

theorem eventually_prime_in_window :
    ∀ᶠ p in R.indexedPrimeFilter, R.J p.1 ^ 10 ≤ ((p.2 : ℕ) : ℝ) ∧ ((p.2 : ℕ) : ℝ) ≤ 2 * R.J p.1 ^ 10 := by
  filter_upwards [eventually_prime_filter_of_atTop (R := R) (eventually_ge_atTop 1), (R.eventually_primesFilter_iff (q :=
      fun p => (p.2 : ℕ) ∈ R.joinShiftedUnit p.1)).2 (R.eventually_mem_primeWindow.mono fun _ hp _ => hp)]
    with p h1 hw
  exact ⟨(R.mem_coefficient_window_iff hw h1).2.1, (R.mem_coefficient_window_iff hw h1).2.2.1⟩

theorem eventually_scale_le_prime : ∀ᶠ p in R.indexedPrimeFilter, R.J p.1 ≤ ((p.2 : ℕ) : ℝ) := by
  filter_upwards [eventually_prime_filter_of_atTop (R := R) (eventually_ge_atTop 1), eventually_prime_in_window] with p h1 hw
  exact (le_self_pow₀ h1 (by norm_num)).trans hw.1

theorem eventually_tensor_admissible (hT : ∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J)) : ∀ᶠ p in R.indexedPrimeFilter,
    PrimePowerCombinationLaws (ζ (R.J p.1) p.2) (ackermannBound2 (R.J p.1) (Λ (R.J p.1))) (linearBudget (R.J p.1) (Λ (R.J p.1))) (ceilLogPow b
        (R.J p.1)) := by
  filter_upwards [eventually_prime_filter_of_atTop hT, eventually_prime_in_window] with p hT hw
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  rw [(hζ p.2 hw.1 hw.2).2]
  refine schemeTensor_bound _ _ (eta_of_scale_bounds ht) fun x hx => ⟨(mem x hx).1, (mem x hx).2.trans ?_⟩
  simpa using log_pow_le_ceil

theorem eventually_error_le (hT : ∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 κ)) (c : ℝ) {ε : ℝ} (hε : 0
        < ε) :
    ∀ᶠ J in atTop, ∀ P : ℝ, J ≤ P → etaOfScale J * (R.n * ackermannBound2 J (Λ J)) + c * ((Λ J).card + 1) ^ 2 *
        (ceilLogPow b J : ℝ) ^ 2 / P ≤
      ε * (ceilLogPow b J : ℝ) ^ 2 := by
  have first : Tendsto (fun J => etaOfScale J * R.n * (ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2)) atTop (𝓝 0) :=
      by
    simpa using (tendsto_eta_of_scale.mul_const (R.n : ℝ)).mul hκ
  have second : Tendsto (fun J : ℝ => 9 * |c| * (Real.log J ^ 4 / J)) atTop (𝓝 0) := by
    simpa using (tendsto_log_pow_div 4).const_mul (9 * |c|)
  filter_upwards [hT, first.eventually_lt_const (half_pos hε),
      second.eventually_lt_const (half_pos hε),
    eventually_gt_atTop 0] with J hT h1 h2 hIndexJ P hP
  have ht := hT.hLogLarge
  have hCeilLogSqPos : (0 : ℝ) < (ceilLogPow b J : ℝ) ^ 2 := by
    have := one_le_ceil_log_pow (b := b) ht
    positivity
  have h3 : ((Λ J).card + 1 : ℝ) ≤ 3 * Real.log J ^ 2 := by nlinarith [hT.card]
  have card : ((Λ J).card + 1 : ℝ) ^ 2 ≤ 9 * Real.log J ^ 4 := by
    nlinarith [pow_le_pow_left₀ (by positivity) h3 2]
  have A : etaOfScale J * (R.n * ackermannBound2 J (Λ J)) ≤ ε / 2 * (ceilLogPow b J : ℝ) ^ 2 := by
    have e : etaOfScale J * (R.n * ackermannBound2 J (Λ J)) = etaOfScale J * R.n * (ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) *
        (ceilLogPow b J : ℝ) ^ 2 := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h1.le hCeilLogSqPos.le
  have B : c * ((Λ J).card + 1) ^ 2 * (ceilLogPow b J : ℝ) ^ 2 / P ≤ ε / 2 * (ceilLogPow b J : ℝ) ^ 2 := by
    calc c * ((Λ J).card + 1) ^ 2 * (ceilLogPow b J : ℝ) ^ 2 / P
        ≤ |c| * (9 * Real.log J ^ 4) * (ceilLogPow b J : ℝ) ^ 2 / J := by
          refine div_le_div₀ (by positivity) ?_ hIndexJ hP
          exact mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self c) card (by positivity)
              (abs_nonneg c)) hCeilLogSqPos.le
      _ = 9 * |c| * (Real.log J ^ 4 / J) * (ceilLogPow b J : ℝ) ^ 2 := by ring
      _ ≤ ε / 2 * (ceilLogPow b J : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h2.le hCeilLogSqPos.le
  linarith

theorem eventually_pair_step (hT : ∀ᶠ J in atTop, ScaleHypotheses d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 κ))
    {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} {a : σ × Fin R.n →
        ℝ≥0} (k : ℕ) {ε : ℝ} (hNonzero : α ≠ γ)
    (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) (hε : 0 < ε) : ∀ᶠ p in R.indexedPrimeFilter,
      CoordinateUpdateGramBound (ζ (R.J p.1) p.2) (ackermannBound2 (R.J p.1) (Λ (R.J p.1))) α γ a k (ε *
          (ceilLogPow b (R.J p.1) : ℝ) ^ 2) := by
  obtain ⟨c, hc⟩ := exists_shear_error_bound hNonzero a ha k
  filter_upwards [eventually_prime_filter_of_atTop hT, eventually_prime_in_window, eventually_scale_le_prime, eventually_prime_filter_of_atTop (eventually_error_le hT hκ c hε),
    eventually_prime_filter_of_atTop (eventually_ge_atTop ((2 * k + 8 : ℕ) : ℝ))] with p hT hw hJP hGe hk
  obtain ⟨ht, mem, -, 𝒥, hζ, -⟩ := hT
  have hP : 2 * k + 8 ≤ (p.2 : ℕ) := by exact_mod_cast hk.trans hJP
  have main := hc p.2 (A.res p.2) (etaOfScale (R.J p.1)) (Λ (R.J p.1)) (𝒥 p.2 hw.1 hw.2) (ceilLogPow b (R.J
      p.1))
    (hζ p.2 hw.1 hw.2).1 (eta_of_scale_bounds ht).1 (eta_of_scale_bounds ht).2 (fun x hx => ⟨(mem x hx).1,
        (mem x hx).2.trans log_pow_le_ceil⟩) hP
  rw [(hζ p.2 hw.1 hw.2).2]
  intro E N β χ s hE hN hβ hs
  linarith [main E N β χ s hE hN hβ hs, hGe _ hJP]

theorem exists_approximating_shears {z : ℕ → ℝ} (hz : R.AdmissibleLogWidth z) :
    ∃ E : ∀ p : ℕ × Nat.Primes, Unit → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n), (∀ p, Uniform2 fun ω α => E p α ω) ∧
      ∀ᶠ p in R.indexedPrimeFilter, (prob fun ω => ∃ α, E p α ω ≠ (PrimeCoordinates.centeredCoord (z p.1) 0 ω : ZMod _)) ≤
          (R.J p.1)⁻¹ ^ 4 := by
  choose E hE hle using fun p : ℕ × Nat.Primes => exists_nondegenerate_approx (z p.1) ((p.2 : ℕ) ^ R.n)
  refine ⟨E, hE, ?_⟩
  set K := Real.log (2 ^ (R.n + 1))
  have hK : 0 ≤ K := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hEventuallyUniformBound : ∀ᶠ J in atTop, ∀ P y : ℝ, 0 ≤ P → P ≤ 2 * J ^ 10 → Real.log J ^ 2 ≤ y →
      2 * P ^ R.n / Real.exp y ≤ J⁻¹ ^ 4 := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (10 * R.n + 5 + K),
        eventually_gt_atTop 0]
      with J ht hIndexJ P y hP0 hP hy
    have hExpLogJ : Real.exp (Real.log J) = J := Real.exp_log hIndexJ
    have hLinearLogLeLogSq : K + (10 * R.n + 4) * Real.log J ≤ Real.log J ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 10 * R.n + 5 + K)]
    rw [div_le_iff₀ (Real.exp_pos y)]
    calc 2 * P ^ R.n ≤ 2 * (2 * J ^ 10) ^ R.n := by gcongr
      _ = J⁻¹ ^ 4 * (2 ^ (R.n + 1) * J ^ (10 * R.n + 4)) := by
        field_simp
        ring
      _ = J⁻¹ ^ 4 * Real.exp (K + ((10 * R.n + 4 : ℕ) : ℝ) * Real.log J) := by
          rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, hExpLogJ]
      _ ≤ J⁻¹ ^ 4 * Real.exp y := by
          gcongr
          push_cast
          linarith
  filter_upwards [eventually_prime_filter_of_atTop hEventuallyUniformBound, eventually_prime_in_window, R.tendsto_fst_primesFilter.eventually hz.1] with p hb hw hm
  have hZNonneg3 : 0 ≤ z p.1 := (by unfold GrowthScale.logSquaredScale; positivity : 0 ≤ R.logSquaredScale p.1).trans hm
  refine (hle p hZNonneg3).trans ?_
  push_cast
  exact hb _ _ (by positivity) hw.2 hm

theorem is_little_o_of_log_bound {ι : Type} {l : Filter ι} {J f : ι → ℝ} (hIndexJ : Tendsto J l atTop)
    (h : ∀ᶠ x in l, |f x| ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b) :
    f =o[l] fun x => (ceilLogPow b (J x) : ℝ) := by
  refine isLittleO_iff.2 fun c hc => ?_
  have hLogTendsto2 := Real.tendsto_log_atTop.comp hIndexJ
  filter_upwards [h, hLogTendsto2.eventually_gt_atTop 0, hLogTendsto2.eventually_ge_atTop (10 / c)] with x hx h0 h1
  simp only [Function.comp] at h0 h1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have small : 10 * (Real.log (J x))⁻¹ ≤ c := by
    rw [← div_eq_mul_inv, div_le_iff₀ h0]
    linarith [(div_le_iff₀ hc).1 h1]
  calc ‖f x‖ ≤ 10 * (Real.log (J x))⁻¹ * Real.log (J x) ^ b := hx
    _ ≤ c * Real.log (J x) ^ b := by gcongr
    _ ≤ c * ceilLogPow b (J x) := by
      gcongr
      exact log_pow_le_ceil

theorem sq_le_inv_mul_pow {t : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) : t ^ 2 ≤ t⁻¹ * t ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 3 := ⟨b - 3, by omega⟩
  rw [pow_succ' t (k + 2), ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact pow_le_pow_right₀ (by linarith) (by omega)

theorem error_term_le {t e : ℝ} (ht : 3 ≤ t) (hb : 3 ≤ b) (he : e ≤ 1) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e) ≤ 10 * t⁻¹ * t ^ b := by
  have u := sq_le_inv_mul_pow ht hb
  have s2 : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  have key : t ^ 2 * (t ^ b * (2 * t⁻¹ ^ 5)) = 2 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by
    field_simp
  have hu : 0 ≤ t⁻¹ * t ^ b := by positivity
  have hSqrtELeOne : √e ≤ 1 := Real.sqrt_le_one.2 he
  calc 2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √e)
      = 2 * t ^ 2 * (2 + √e) + 4 * t⁻¹ ^ 2 * (t⁻¹ * t ^ b) := by linear_combination 2 * key
    _ ≤ 2 * t ^ 2 * 3 + 4 * 1 * (t⁻¹ * t ^ b) := by
      gcongr
      linarith
    _ ≤ 10 * t⁻¹ * t ^ b := by nlinarith

section Lift
variable {c : ℝ} {j : Fin R.n} {z : ℕ → ℝ} {L : IntegerProcess} {y : ℕ → A.M.F} {badLocus : ℕ →
    Finset ℕ} {err : ℕ → Nat.Primes → ℝ}

theorem exists_choice_eventually {ι β : Type*} {l : Filter ι} {p q : ι → β → Prop} (hExists18 : ∀ i, ∃ x, p i x)
    (h : ∀ᶠ i in l, ∃ x, p i x ∧ q i x) : ∃ f : ι → β, (∀ i, p i (f i)) ∧ ∀ᶠ i in l, q i (f i) := by
  classical
  refine ⟨fun i => if hi : ∃ x, p i x ∧ q i x then hi.choose else (hExists18 i).choose, fun i => ?_,
    h.mono fun i hi => ?_⟩
  · dsimp only
    split_ifs with hi
    exacts [hi.choose_spec.1, (hExists18 i).choose_spec]
  · dsimp only
    split_ifs
    exact hi.choose_spec.2

theorem exists_certificate_sequence (hA : d.DegreeEstimates c) (hT : ∀ᶠ J in atTop,
    ScaleHypotheses d b C J (Λ J) (ζ J)) (hz : R.AdmissibleLogWidth z)
    (j : Fin R.n) : ∃ (y : ℕ → A.M.F) (badLocus : ℕ → Finset ℕ) (err : ℕ → Nat.Primes → ℝ),
      (∀ i, A.isFiniteBasic (y i) ∧ LocalModels.IsIntegerStep (y i) ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧
          ∀ᶠ i in (R.U : Filter ℕ),
        ApproxCertificate d c b C (R.J i) (ackermannBound2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (PrimeCoordinates.centeredCoord (z
            i) 0) (y i) (badLocus i)
          (err i) := by
  obtain ⟨hBelowFind, c', hc', hmax⟩ := hz
  have good : ∀ᶠ i in (R.U : Filter ℕ), ∃ x : A.M.F × Finset ℕ × (Nat.Primes → ℝ),
      (A.isFiniteBasic x.1 ∧ LocalModels.IsIntegerStep x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊) ∧ ApproxCertificate d c b C (R.J i)
        (ackermannBound2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j (z i) (PrimeCoordinates.centeredCoord (z i) 0) x.1 x.2.1 x.2.2 :=
            by
    filter_upwards [segmentPoint hT, hBelowFind, hmax, segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop (C :
        ℝ)),
      segmentPoint (eventually_ge_atTop 0)] with i hT hBelowFind hmax hC hIndexJ
    have ht := hT.hLogLarge
    unfold GrowthScale.logSquaredScale at hBelowFind
    have hZNonneg3 : 0 ≤ z i := (by positivity : (0 : ℝ) ≤ Real.log (R.J i) ^ 2).trans hBelowFind
    have lo : C * Real.log (R.J i) ≤ z i := by nlinarith
    have hi : z i ≤ 2 * R.J i := by nlinarith
    obtain ⟨y, badLocus, err, h1, h2⟩ := hT.exists_certificate hA j lo hi (PrimeCoordinates.centeredCoord_nearly_uniform hIndexJ hZNonneg3
        0)
    exact ⟨(y, badLocus, err), h1, h2⟩
  obtain ⟨f, hp, hq⟩ := exists_choice_eventually
    (p := fun i (x : A.M.F × Finset ℕ × (Nat.Primes → ℝ)) => A.isFiniteBasic x.1 ∧
        LocalModels.IsIntegerStep x.1 ⌊Real.log (R.J i) ^ (b + 5)⌋₊)
    (fun _ => ⟨(0, ∅, 0), ArithmeticModel.isFiniteBasic.topPath, LocalModels.IsIntegerStep.topPath.of_le2 (Nat.zero_le _)⟩) good
  exact ⟨fun i => (f i).1, fun i => (f i).2.1, fun i => (f i).2.2, hp, hq⟩

theorem exists_eventual_degree_error_bound (hc : 0 ≤ c) (hκ : Tendsto (fun J => ackermannBound2 J (Λ J) /
    (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 κ))
    (hz : R.AdmissibleLogWidth z) (h : ∀ᶠ i in (R.U : Filter ℕ),
        ApproxCertificate d c b C (R.J i) (ackermannBound2 (R.J i) (Λ (R.J i))) (ζ (R.J i)) j
      (z i) (L i) (y i) (badLocus i) (err i)) :
    ∃ g : ℕ → ℝ, Tendsto g (R.U : Filter ℕ) (𝓝 ((j + 1) * κ * R.budget z)) ∧ ∀ᶠ i in (R.U : Filter ℕ),
      ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ g i * ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i) := by
  have hTendsto19 : Tendsto R.J (R.U : Filter ℕ) atTop := R.hIndexJ.mono_left R.hU
  have hLogTendsto := Real.tendsto_log_atTop.comp hTendsto19
  have t1 : Tendsto (fun i => 1 + 3 / √(Real.log (R.J i))) (R.U : Filter ℕ) (𝓝 1) := by
    have := ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hLogTendsto)).const_mul
        3).const_add 1
    simpa [div_eq_mul_inv] using this
  have hRatioTendsto : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget z)) := by
    obtain ⟨hBelowFind, c', hc', hmax⟩ := hz
    have box : ∀ᶠ i in (R.U : Filter ℕ), z i / R.J i ∈ Set.Icc (0 : ℝ) 2 := by
      filter_upwards [hBelowFind, hmax, segmentPoint (eventually_gt_atTop 0)] with i h1 h2 hIndexJ
      unfold GrowthScale.logSquaredScale at h1
      exact ⟨div_nonneg ((sq_nonneg _).trans h1) hIndexJ.le, (div_le_iff₀ hIndexJ).2 (by nlinarith)⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (R.U.map fun i => z i / R.J i)
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    exact tendsto_nhds_limUnder ⟨a, ha⟩
  have hLogProductTendsto : Tendsto (fun i => 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b *
      Real.log (R.J i) ^ C +
      2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / ((ceilLogPow b (R.J i) : ℝ) ^ 2 *
          R.J i)) (R.U : Filter ℕ) (𝓝 0) := by
    have up : Tendsto (fun J : ℝ => 2 * (Real.log J ^ (b + C + 2) / J) + 4 * c * (Real.log J ^ (2 *
        b + 12) / J))
        atTop (𝓝 0) := by
      simpa using ((tendsto_log_pow_div _).const_mul 2).add ((tendsto_log_pow_div _).const_mul (4 *
          c))
    refine squeeze_zero' ?_ ?_ (up.comp hTendsto19)
    · filter_upwards [segmentPoint (eventually_gt_atTop 0),
        segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop 0)]
        with i hIndexJ ht
      positivity
    · filter_upwards [segmentPoint (eventually_gt_atTop 0),
        segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
        with i hIndexJ ht
      have hl : (1 : ℝ) ≤ (ceilLogPow b (R.J i) : ℝ) ^ 2 := one_le_pow₀ (one_le_ceil_log_pow ht)
      calc _ ≤ 2 * Real.log (R.J i) ^ 2 * (Real.log (R.J i) ^ b * Real.log (R.J i) ^ C +
            2 * c * (Real.log (R.J i) ^ (b + 5)) ^ 2) / R.J i :=
            div_le_div_of_nonneg_left (by positivity) hIndexJ (le_mul_of_one_le_left hIndexJ.le hl)
        _ = _ := by
          simp only [Function.comp]
          ring
  have lim := (((t1.mul_const ((j : ℝ) + 1)).mul (hκ.comp hTendsto19)).mul hRatioTendsto).add hLogProductTendsto
  rw [one_mul, add_zero] at lim
  refine ⟨_, lim, ?_⟩
  filter_upwards [h, segmentPoint (eventually_gt_atTop 0),
      segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop 3)]
    with i hs hIndexJ ht T
  have hl : (0 : ℝ) < (ceilLogPow b (R.J i) : ℝ) := zero_lt_one.trans_le (one_le_ceil_log_pow ht)
  refine (hs.height T).trans (le_of_eq ?_)
  simp only [Function.comp]
  field_simp

theorem dist_reduction_is_little_o (hb : 3 ≤ b) (h : ∀ᶠ i in (R.U : Filter ℕ),
    ApproxCertificate d c b C (R.J i) (ackermannBound2 (R.J i) (Λ (R.J i)))
      (ζ (R.J i)) j (z i) (L i) (y i) (badLocus i) (err i))
    (sectionMassDefect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
        R.J i ^ 4)
    {E : ∀ p : ℕ × Nat.Primes, Unit → SampleDomain → ZMod ((p.2 : ℕ) ^ R.n)} (exists_uniform_multiplier_of_lifts : ∀ p,
        Uniform2 fun ω α => E p α ω)
    (hat : ∀ᶠ p in R.indexedPrimeFilter, (prob fun ω => ∃ α, E p α ω ≠ (L p.1 ω : ZMod _)) ≤ (R.J p.1)⁻¹ ^ 4) :
    (fun p => dist (A.restrictValue p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter]
      fun p => (ceilLogPow b (R.J p.1) : ℝ) := by
  have hTendsto19 : Tendsto R.J (R.U : Filter ℕ) atTop := R.hIndexJ.mono_left R.hU
  have hEventuallyOutside : ∀ᶠ p in R.indexedPrimeFilter, (p.2 : ℕ) ∉ badLocus p.1 := by
    have hδ : Tendsto (fun i => 2 * (Real.log (R.J i))⁻¹ ^ 3) (R.U : Filter ℕ) (𝓝 0) := by
      simpa using ((tendsto_inv_log.comp hTendsto19).pow 3).const_mul 2
    have := R.eventually_not_mem_of_card_le_mul badLocus _ hδ (h.mono fun i hi => hi.hBadLocusCard)
    exact (R.eventually_primesFilter_iff (q := fun p => (p.2 : ℕ) ∉ badLocus p.1)).2 (this.mono fun _ hp _ => hp)
  have small : ∀ᶠ p in R.indexedPrimeFilter, err p.1 p.2 ≤ 1 / R.J p.1 ^ 2 :=
    R.eventually_primes_le_inv_sq err (h.mono fun i hi => hi.low_digit_sum_nonneg) sectionMassDefect
  refine is_little_o_of_log_bound (hTendsto19.comp R.tendsto_fst_primesFilter) ?_
  filter_upwards [R.tendsto_fst_primesFilter.eventually h, eventually_prime_in_window, hEventuallyOutside, small, hat,
    eventually_prime_filter_of_atTop (R := R) (Real.tendsto_log_atTop.eventually_ge_atTop 3),
    eventually_prime_filter_of_atTop (R := R) (log_pow_le_rpow_eventually (b + 5) one_pos), eventually_prime_filter_of_atTop (R :=
        R) (eventually_ge_atTop 8)]
    with p hs hw hPrime22 hGe hp ht hRpow hAuxBound
  have hIndexJ : 0 < R.J p.1 := by linarith
  rw [Real.rpow_one] at hRpow
  have he : 8 * Real.log (R.J p.1) ^ (b + 5) * err p.1 p.2 ≤ 1 := by
    have e0 := hs.low_digit_sum_nonneg p.2
    calc _ ≤ 8 * R.J p.1 * (1 / R.J p.1 ^ 2) := by gcongr
      _ = 8 / R.J p.1 := by field_simp
      _ ≤ 1 := (div_le_one hIndexJ).2 hAuxBound
  rw [abs_of_nonneg dist_nonneg]
  exact (hs.red p.2 hw.1 hw.2 hPrime22 (E p) (exists_uniform_multiplier_of_lifts p) hp).trans (error_term_le ht hb he)

theorem nonempty_lift_int (hA : d.DegreeEstimates c) (hb : 3 ≤ b) (hT : ∀ᶠ J in atTop,
    ScaleHypotheses d b C J (Λ J) (ζ J))
    (hκ : Tendsto (fun J => ackermannBound2 J (Λ J) / (ceilLogPow b J : ℝ) ^ 2) atTop (𝓝 κ)) (hz : R.AdmissibleLogWidth z) (j :
        Fin R.n) :
    ∃ (L : IntegerProcess) (y : ℕ → A.M.F) (E : _), R.BoxLaw L z ∧ IsAdmissibleExtension d R (fun i => ceilLogPow b (R.J i)) y ∧
      exists_ultrafilter_limit R.U (fun i => d.D (y i) / ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i)) ≤ (j + 1) * κ * R.budget z ∧
      R.PrimePowerApproximation (fun _ : Unit => L) E ∧
      (fun p => dist (A.restrictValue p.2 (y p.1)) (ζ (R.J p.1) p.2 (E p) (Pi.single ((), j) 1))) =o[R.indexedPrimeFilter]
        fun p => (ceilLogPow b (R.J p.1) : ℝ) := by
  obtain ⟨y, badLocus, err, hy, hs⟩ := exists_certificate_sequence hA hT hz j
  obtain ⟨g, hg, hle⟩ := exists_eventual_degree_error_bound hA.nonneg hκ hz hs
  obtain ⟨E, exists_uniform_multiplier_of_lifts, hat⟩ := exists_approximating_shears hz
  have hTendsto19 : Tendsto R.J (R.U : Filter ℕ) atTop := R.hIndexJ.mono_left R.hU
  set M := |((j : ℝ) + 1) * κ * R.budget z| + 1
  have hM : 1 ≤ M := le_add_of_nonneg_left (abs_nonneg _)
  have gb : ∀ᶠ i in (R.U : Filter ℕ), g i ≤ M :=
    hg.eventually_le_const (by simp only [M]; linarith [le_abs_self (((j : ℝ) + 1) * κ * R.budget z)])
  have hDNonneg5 : ∀ i, 0 ≤ d.D (y i) := fun i => d.D_nonneg (hy i).1
  have base : ∀ᶠ i in (R.U : Filter ℕ), 0 < (ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i ∧
      d.D (y i) ≤ M * ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i) ∧ ∀ T : Finset Nat.Primes,
        d.D (y i) + ∑ P ∈ T, err i P * Real.log P ≤ M * ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i) := by
    filter_upwards [hle, gb, segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        segmentPoint (eventually_gt_atTop 0)]
      with i hi hg hl hIndexJ
    have pos : 0 < (ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i := by
      have := one_le_ceil_log_pow (b := b) hl
      positivity
    have all T := (hi T).trans (mul_le_mul_of_nonneg_right hg pos.le)
    exact ⟨pos, by simpa using all ∅, all⟩
  have sectionMassDefect : ∀ᶠ i in (R.U : Filter ℕ), ∀ T : Finset Nat.Primes, ∑ P ∈ T, err i P * Real.log P ≤
      R.J i ^ 4 := by
    filter_upwards [base, segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop 3),
        segmentPoint (eventually_ge_atTop M),
      segmentPoint (log_pow_le_rpow_eventually (2 * b + 2) one_pos)] with i hb hl hIndexJ hRpow T
    rw [Real.rpow_one] at hRpow
    have hJ1 : 1 ≤ R.J i := hM.trans hIndexJ
    have hCeilLogSqLeJ : (ceilLogPow b (R.J i) : ℝ) ^ 2 ≤ R.J i :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (ceil_log_pow_le hl) 2).trans
        (by rw [← pow_mul]; convert hRpow using 2; ring)
    calc _ ≤ M * ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i) := by linarith [hb.2.2 T, hDNonneg5 i]
      _ ≤ R.J i * (R.J i * R.J i) := by gcongr
      _ ≤ R.J i ^ 4 := by nlinarith [mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤
          R.J i * (R.J i * R.J i))]
  refine ⟨fun i => PrimeCoordinates.centeredCoord (z i) 0, y, E, ⟨fun _ i => loc_sample (z i), fun _ => hz, ?_⟩,
    ⟨fun i => (hy i).1, ⟨fun i => ⌊Real.log (R.J i) ^ (b + 5)⌋₊, fun i => (hy i).2, ?_⟩, ?_, ?_⟩,
        ?_,
    ⟨.of_forall exists_uniform_multiplier_of_lifts, ?_⟩, dist_reduction_is_little_o hb hs sectionMassDefect exists_uniform_multiplier_of_lifts hat⟩
  ·
    refine (isBigO_zero (fun i => 1 / R.J i) _).congr' ?_ EventuallyEq.rfl
    filter_upwards [hz.1] with i hi
    unfold GrowthScale.logSquaredScale at hi
    rw [ModularEquidistribution.tv_unit_pi (loc_sample (z i))]
    exact (le_antisymm (dependence_sample_nonpos ((sq_nonneg _).trans hi)) (Real.iSup_nonneg fun _ => abs_nonneg
        _)).symm
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [segmentPoint (log_pow_le_rpow_eventually (b + 5) (by norm_num : (0 : ℝ) < 1 / 10)),
      segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop 0)] with i h h0
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), one_mul]
    exact (Nat.floor_le (by positivity)).trans (h.trans (Real.le_norm_self _))
  ·
    refine is_little_o_of_log_bound hTendsto19 ?_
    filter_upwards [hs, segmentPoint (Real.tendsto_log_atTop.eventually_ge_atTop 3)] with i hi hl
    have := sq_le_inv_mul_pow hl hb
    have : 0 ≤ (Real.log (R.J i))⁻¹ * Real.log (R.J i) ^ b := by positivity
    nlinarith [hi.mean]
  ·
    refine IsBigO.of_bound M ?_
    filter_upwards [base] with i hi
    rw [Real.norm_of_nonneg (hDNonneg5 i), Real.norm_of_nonneg hi.1.le]
    exact hi.2.1
  ·
    have box : ∀ᶠ i in (R.U : Filter ℕ), d.D (y i) / ((ceilLogPow b (R.J i) : ℝ) ^ 2 *
        R.J i) ∈ Set.Icc (0 : ℝ) M := by
      filter_upwards [base] with i hi
      exact ⟨div_nonneg (hDNonneg5 i) hi.1.le, (div_le_iff₀ hi.1).2 hi.2.1⟩
    obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds
      (R.U.map fun i => d.D (y i) / ((ceilLogPow b (R.J i) : ℝ) ^ 2 * R.J i))
      (by rw [Ultrafilter.coe_map, le_principal_iff]; exact box)
    refine le_of_tendsto_of_tendsto (tendsto_nhds_limUnder ⟨a, ha⟩) hg ?_
    filter_upwards [hle, base] with i hi hb
    exact (div_le_iff₀ hb.1).2 (by simpa using hi ∅)
  ·
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hat, eventually_prime_filter_of_atTop (R := R) (eventually_ge_atTop 1)] with p hp hIndexJ
    rw [Real.norm_eq_abs, abs_of_nonneg (by exact MeasureTheory.measureReal_nonneg), one_mul,
        one_div]
    refine hp.trans ((pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hIndexJ) (by
        norm_num)).trans ?_)
    simpa using le_abs_self (R.J p.1)⁻¹
end Lift

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
