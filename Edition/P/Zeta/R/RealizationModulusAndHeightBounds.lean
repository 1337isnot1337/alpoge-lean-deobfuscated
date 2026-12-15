/- Reading edition
Combines asymptotic log-cube, scale-ordering, exponential-power, and polynomial estimates
to verify modulus and height-approximation inequalities for every local component of a
realization at sufficiently large parameters.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.M.ModulusAdmissibilityAndProfiles

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.RegimeChecks

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eventually_mul_log_cube_le (C : ℝ) (hC : 0 < C) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * Real.log x ^ 3 ≤ x := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (inv_pos.2 hC)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨max x₀ 0, fun x hx => ?_⟩
  have h1 := hx₀ x (le_trans (le_max_left _ _) hx)
  have hx0 : 0 ≤ x := le_trans (le_max_right _ _) hx
  simp only [Real.norm_eq_abs, id] at h1
  rw [abs_of_nonneg hx0] at h1
  have h3 : Real.log x ^ 3 ≤ C⁻¹ * x := le_trans (le_abs_self _) h1
  calc C * Real.log x ^ 3 ≤ C * (C⁻¹ * x) := mul_le_mul_of_nonneg_left h3 hC.le
    _ = x := by field_simp

theorem scale_lo_le_Y (sc : InfiniteDepthScaling) : sc.lo ≤ sc.Y := by
  have hSupportNonempty : sc.ω.S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h1 := sc.ω.weightSum3
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := hSupportNonempty
  exact le_trans (sc.bounded2 P hP).1 (sc.bounded2 P hP).2

theorem pow_eq_exp_mul_log {r : ℝ} (hr : 0 < r) (k : ℕ) : r ^ k = Real.exp (k * Real.log r) := by
  rw [Real.exp_nat_mul, Real.exp_log hr]

theorem linear_comb_le_sq_of_cube_le {x ℓ D m n : ℝ} (hℓ : 1 ≤ ℓ) (hx : 1 ≤ x) (hD : 0 ≤ D)
    (hm : m ≤ x * ℓ ^ 2 + 1) (hn : n ≤ x + 1) (hEventually17 : 100 * D * ℓ ^ 3 ≤ x) :
    20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) ≤ x ^ 2 := by
  have hxl : x ≤ x * ℓ ^ 2 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hℓ)
  have h1 : m + n + 1 ≤ 5 * (x * ℓ ^ 2) := by linarith
  have h2 : 0 ≤ D * ℓ := mul_nonneg hD (by linarith)
  calc 20 * (m * (D * ℓ)) + 20 * (n * (D * ℓ)) + 20 * (D * ℓ) = 20 * ((m + n + 1) * (D * ℓ)) := by ring
    _ ≤ 20 * (5 * (x * ℓ ^ 2) * (D * ℓ)) := by
      have := mul_le_mul_of_nonneg_right h1 h2
      linarith
    _ = x * (100 * D * ℓ ^ 3) := by ring
    _ ≤ x * x := mul_le_mul_of_nonneg_left hEventually17 (by linarith)
    _ = x ^ 2 := by ring

theorem eventually_admissible_moduli :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
      (∀ p : R.supp, (R.L' p).IsAdmissibleModulus3 Support2.exponentBound Support2.exponentBound Support2.q ∧ (R.L' p).AdmissibleModulus Support2.exponentBound (Support2.exponentBound / 2) R.q' ∧
        R.q' * (R.L' p).Υ ≤ (R.L' p).top ∧ ((Support2.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2))) ∧
      (∀ p ∈ R.attachedSuppAtQ, (R.L' p).IsAdmissibleModulus3 Support2.sc.n R.r' Support2.q) ∧
      (∀ p : R.supp, (p.1.1.P : ℕ) = R.q₀ → (R.L' p).AdmissibleModulus Support2.exponentBound Support2.sc.n R.q') := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun bound5 _ windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = |B| + 2 + 2 * |E| := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨x₁, hx₁⟩ := eventually_mul_log_cube_le (100 * D + 1) (by positivity)
  refine ⟨max (max x₁ (Real.exp 1)) (5 + 5 * D), fun Support2 R hx => ?_⟩
  have hx1 : x₁ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxe : Real.exp 1 ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hXLarge : 5 + 5 * D ≤ Support2.x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < Support2.x := lt_of_lt_of_le (Real.exp_pos 1) hxe
  have hOneLeLogX : 1 ≤ Real.log Support2.x := by
    have := Real.log_le_log (Real.exp_pos 1) hxe
    rwa [Real.log_exp] at this
  have hLogXNonneg : 0 ≤ Real.log Support2.x := by linarith
  have hEventually17 : 100 * D * Real.log Support2.x ^ 3 ≤ Support2.x := by
    have h := hx₁ Support2.x hx1
    have : 0 ≤ Real.log Support2.x ^ 3 := by positivity
    linarith
  have ha : 0 ≤ a := R.ha0_2
  have hOneLeCH2 : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
  have hOneLeE : 1 ≤ E := by
    have : 0 ≤ (a + 12) * (cH : ℝ) := by positivity
    rw [hE]; linarith
  have hAbsE : |E| = E := abs_of_nonneg (by linarith)
  have hQZeroPos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
  have hxE : 0 < Support2.x ^ E := Real.rpow_pos_of_pos hx0 E
  have hLogQZeroLe : Real.log R.q₀ ≤ Real.log 2 + E * Real.log Support2.x := by
    have h := Real.log_le_log hQZeroPos (show (R.q₀ : ℝ) ≤ 2 * Support2.x ^ E by rw [hE]; exact R.hLogQBound5)
    rwa [Real.log_mul (by norm_num) hxE.ne', Real.log_rpow hx0] at h
  have hLogQ0_2 : E * Real.log Support2.x ≤ Real.log R.q₀ := by
    have h := Real.log_le_log hxE (show Support2.x ^ E ≤ (R.q₀ : ℝ) by rw [hE]; exact R.hqZeroLower)
    rwa [Real.log_rpow hx0] at h
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hAbsBLogNonneg : 0 ≤ |B| * Real.log Support2.x := mul_nonneg (abs_nonneg B) hLogXNonneg
  have hTwoLogQZeroLe : 2 * Real.log R.q₀ ≤ D * Real.log Support2.x := by
    rw [hD, hAbsE]; linarith
  have hLogXLeELog : Real.log Support2.x ≤ E * Real.log Support2.x := le_mul_of_one_le_left hLogXNonneg hOneLeE
  have hlg : Real.log Support2.x ≤ Real.log R.q₀ := le_trans hLogXLeELog hLogQ0_2
  have hg0 : 0 ≤ Real.log R.q₀ := by linarith
  have hSupportSpec := Support2.hSieve2
  have hOneLeZ : (1 : ℝ) ≤ R.Z := le_trans (by norm_num) R.hundred_le
  have hOneLeH : 1 ≤ Support2.h := le_trans (one_le_pow₀ hOneLeZ) R.hZPowLeH
  have hT : (100 : ℝ) ≤ Support2.sc.T := Support2.sc.hundred_le_T
  have hOneLeLo : 1 ≤ Support2.sc.lo := by
    have h1 : (1 : ℝ) ≤ Support2.h * Support2.sc.T := one_le_mul_of_one_le_of_one_le hOneLeH (by linarith)
    exact le_trans (one_le_pow₀ h1) hSupportSpec.lamLower
  have hScSpec := scale_lo_le_Y Support2.sc
  have hYPos : 0 < Support2.sc.Y := by linarith
  have hLoPos : 0 < Support2.sc.lo := by linarith
  have hLogLoNonneg : 0 ≤ Real.log Support2.sc.lo := Real.log_nonneg hOneLeLo
  have hLogLoLeLogY : Real.log Support2.sc.lo ≤ Real.log Support2.sc.Y := Real.log_le_log hLoPos hScSpec
  have hyw : Real.log Support2.sc.Y ≤ D * Real.log Support2.x := by
    have h := hSupportSpec.hLogBound18
    have : B * Real.log Support2.x ≤ |B| * Real.log Support2.x := mul_le_mul_of_nonneg_right (le_abs_self B) hLogXNonneg
    have : 0 ≤ |E| * Real.log Support2.x := mul_nonneg (abs_nonneg E) hLogXNonneg
    rw [hD]; linarith
  have hLogLoLe : Real.log Support2.sc.lo ≤ D * Real.log Support2.x := le_trans hLogLoLeLogY hyw
  have hw0 : 0 ≤ D * Real.log Support2.x := mul_nonneg hD0 hLogXNonneg
  have hQPos2 : (0 : ℝ) < Support2.q := by
    have := Support2.qNeZero.out
    exact_mod_cast Nat.pos_of_ne_zero this
  have hQSpec := Support2.xsq_le_log
  have hLogQLe := Support2.log_two_mul_cube_le
  have hXCubeLeZ : Support2.x ^ 3 ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      one_le_pow₀ (by exact_mod_cast R.hqZeroPrime.one_lt.le)
    have h2 : Support2.x ^ (3 : ℕ) ≤ Support2.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    have h3 : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    exact le_trans h2 (le_trans (le_mul_of_one_le_left h3 h1) R.hZLower)
  have hx3 : 3 * Support2.x ^ 2 + 1 ≤ Support2.x ^ 3 := by
    have h1 : 5 * Support2.x ^ 2 ≤ Support2.x * Support2.x ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h2 : 1 ≤ Support2.x ^ 2 := one_le_pow₀ (by linarith)
    calc 3 * Support2.x ^ 2 + 1 ≤ 5 * Support2.x ^ 2 := by linarith
      _ ≤ Support2.x * Support2.x ^ 2 := h1
      _ = Support2.x ^ 3 := by ring
  have hZLeZPow : R.Z ≤ R.Z ^ 5 := le_self_pow₀ hOneLeZ (by norm_num)
  have hZ2 : R.Z ≤ R.Z ^ 2 := le_self_pow₀ hOneLeZ (by norm_num)
  have supporting_filtration_unique : Support2.sc.n = ⌈Support2.x⌉₊ := hSupportSpec.n_eq
  have hNLeXAddOne : (Support2.sc.n : ℝ) ≤ Support2.x + 1 := by rw [supporting_filtration_unique]; exact (Nat.ceil_lt_add_one hx0.le).le
  have hn_ge : Support2.x ≤ (Support2.sc.n : ℝ) := by rw [supporting_filtration_unique]; exact Nat.le_ceil _
  have hCountLe : (Support2.exponentBound : ℝ) ≤ Support2.x * Real.log Support2.x ^ 2 + 1 :=
    (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ Support2.x * Real.log Support2.x ^ 2)).le
  have hBoundApplied := linear_comb_le_sq_of_cube_le hOneLeLogX (by linarith : (1 : ℝ) ≤ Support2.x) hD0 hCountLe hNLeXAddOne hEventually17
  have hmw : 0 ≤ (Support2.exponentBound : ℝ) * (D * Real.log Support2.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have hNMulNonneg : 0 ≤ (Support2.sc.n : ℝ) * (D * Real.log Support2.x) := mul_nonneg (Nat.cast_nonneg _) hw0
  have hCountLogLe : (Support2.exponentBound : ℝ) * Real.log Support2.sc.Y ≤ Support2.exponentBound * (D * Real.log Support2.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hny : (Support2.sc.n : ℝ) * Real.log Support2.sc.Y ≤ Support2.sc.n * (D * Real.log Support2.x) :=
    mul_le_mul_of_nonneg_left hyw (Nat.cast_nonneg _)
  have hng : (Support2.sc.n : ℝ) * Real.log R.q₀ ≤ Support2.sc.n * (D * Real.log Support2.x) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hQLtQZero : Q < R.q₀ := lt_of_le_of_lt R.hQK0 R.hKZeroLtQZero
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast R.hQPrime.pos
  have hLogQLeLogQZero : Real.log Q ≤ Real.log R.q₀ := Real.log_le_log hQPos (by exact_mod_cast hQLtQZero.le)
  have hQPrimeEq2 : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n := by
    simp only [RefinedSetup.q']; push_cast; ring
  have hQPrimeLeQ : (R.q' : ℝ) ≤ Support2.q := by
    rw [hQPrimeEq2]
    have h := R.hqLower2
    have h1 : 1 ≤ Support2.sc.lo ^ 3 := one_le_pow₀ hOneLeLo
    have h2 : 0 ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n := by positivity
    calc (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n * 1 := by ring
      _ ≤ (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ Support2.q := h
  have hQPrimeLe5 : R.q' ≤ Support2.q := by exact_mod_cast hQPrimeLeQ
  have hQLoPos : 0 < (Q : ℝ) * Support2.sc.lo ^ 3 := mul_pos hQPos (pow_pos hLoPos 3)
  have hLtQPrime : ∀ X : ℝ, X * ((Q : ℝ) * Support2.sc.lo ^ 3) ≤ Support2.q → X < R.q' := by
    intro X hX
    have h := R.hqUpper
    have e : (Q : ℝ) ^ (R.r' + 1) * (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 =
        ((Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n) * ((Q : ℝ) * Support2.sc.lo ^ 3) := by ring
    rw [e] at h
    rw [hQPrimeEq2]
    exact lt_of_mul_lt_mul_right (lt_of_le_of_lt hX h) hQLoPos.le
  have hExpForm : (Q : ℝ) * Support2.sc.lo ^ 3 = Real.exp (Real.log Q + 3 * Real.log Support2.sc.lo) := by
    rw [Real.exp_add, Real.exp_log hQPos, pow_eq_exp_mul_log hLoPos]
    norm_num
  have eq : (Support2.q : ℝ) = Real.exp (Real.log Support2.q) := (Real.exp_log hQPos2).symm
  have pf : ∀ p : R.supp, (5 : ℝ) ≤ ((R.L' p).P : ℝ) ∧ ((R.L' p).P : ℝ) ≤ (R.q₀ : ℝ) ^ 2 ∧
      ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * Support2.sc.lo ^ 2 ∧ (R.L' p).sc.Y = Support2.sc.Y ∧
      ((R.L' p).top : ℝ) = ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
    intro p
    have h5 : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).primeBound
    have hmem := (R.mem_supp p.1).1 p.2
    have hPLeQZeroSq : (R.L' p).P ≤ R.q₀ ^ 2 := by
      show (p.1.1.P : ℕ) ≤ R.q₀ ^ 2
      rcases hmem with h | h
      · exact h.2
      · rw [h]; exact le_trans hQLtQZero.le (Nat.le_self_pow two_ne_zero _)
    refine ⟨by exact_mod_cast h5, by exact_mod_cast hPLeQZeroSq, ?_, R.Y'_eq, Nat.cast_pow _ _⟩
    calc ((R.L' p).Υ : ℝ) = (((p.1.1.P : ℕ) : ℝ)) ^ (R.pl p.1 p.2).υ := Nat.cast_pow _ _
      _ ≤ _ := by rw [← R.hLoPrimeEq]; exact (R.pl p.1 p.2).hLoUpper
  have hPProps : ∀ p : R.supp, 0 < ((R.L' p).P : ℝ) ∧ 1 ≤ Real.log ((R.L' p).P : ℝ) ∧
      Real.log ((R.L' p).P : ℝ) ≤ D * Real.log Support2.x ∧
      (∀ k : ℕ, ((R.L' p).Υ : ℝ) ^ k ≤
        Real.exp (k * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo))) := by
    intro p
    obtain ⟨hPLower, hOneLeLogP, hPBound13, -, -⟩ := pf p
    have hPPos3 : (0 : ℝ) < (R.L' p).P := by linarith
    refine ⟨hPPos3, ?_, ?_, ?_⟩
    · have he : Real.exp 1 ≤ 5 := by
        have := Real.exp_one_lt_d9
        norm_num at this
        linarith
      have := Real.log_le_log (Real.exp_pos 1) (le_trans he hPLower)
      rwa [Real.log_exp] at this
    · have h := Real.log_le_log hPPos3 hOneLeLogP
      rw [Real.log_pow] at h
      push_cast at h
      linarith
    · intro k
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      calc ((R.L' p).Υ : ℝ) ≤ ((R.L' p).P : ℝ) * Support2.sc.lo ^ 2 := hPBound13
        _ = Real.exp (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo) := by
          rw [Real.exp_add, Real.exp_log hPPos3, pow_eq_exp_mul_log hLoPos 2]; norm_num
  have hUpsBound : ∀ p : R.supp, (Support2.q : ℝ) * (R.L' p).Υ ≤
      Real.exp (Real.log Support2.q + (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo)) := by
    intro p
    obtain ⟨-, -, -, hExtra3⟩ := hPProps p
    have h := hExtra3 1
    rw [pow_one, Nat.cast_one, one_mul] at h
    rw [Real.exp_add, Real.exp_log hQPos2]
    exact mul_le_mul_of_nonneg_left h hQPos2.le
  have hQUpsLeTop : ∀ p : R.supp, Support2.q * (R.L' p).Υ ≤ (R.L' p).top := by
    intro p
    obtain ⟨hPPos3, hStrict4, hExpBound26, -⟩ := hPProps p
    obtain ⟨-, -, -, -, htop⟩ := pf p
    have hc : R.Z ^ 5 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) := Nat.le_ceil _
    have h1 : (R.Z ^ 5 - 1) * 1 ≤ (R.Z ^ 5 - 1) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_left hStrict4 (by linarith)
    have h2 : R.Z ^ 5 * Real.log ((R.L' p).P : ℝ) ≤ (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) :=
      mul_le_mul_of_nonneg_right hc (by linarith)
    have : (Support2.q : ℝ) * (R.L' p).Υ ≤ (R.L' p).top := by
      rw [htop, pow_eq_exp_mul_log hPPos3]
      refine le_trans (hUpsBound p) (Real.exp_le_exp.2 ?_)
      linarith
    exact_mod_cast this
  have hUpsExp : ∀ p : R.supp, (Support2.q : ℝ) * (R.L' p).Υ ≤ Real.exp (R.Z ^ 2) := by
    intro p
    obtain ⟨-, -, hExpBound26, -⟩ := hPProps p
    refine le_trans (hUpsBound p) (Real.exp_le_exp.2 ?_)
    linarith
  have hQPrimeUpsLe : ∀ p : R.supp, R.q' * (R.L' p).Υ ≤ (R.L' p).top :=
    fun p => le_trans (Nat.mul_le_mul_right _ hQPrimeLe5) (hQUpsLeTop p)
  have hYPowLtQ : ∀ p : R.supp, (R.L' p).sc.Y ^ Support2.exponentBound * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
    intro p
    obtain ⟨-, -, hExpBound26, hExtra3⟩ := hPProps p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    rw [hY]
    apply hLtQPrime
    rw [hExpForm, pow_eq_exp_mul_log hYPos]
    calc Real.exp (Support2.exponentBound * Real.log Support2.sc.Y) * ((R.L' p).Υ : ℝ) ^ 2 *
          Real.exp (Real.log Q + 3 * Real.log Support2.sc.lo)
        ≤ Real.exp (Support2.exponentBound * Real.log Support2.sc.Y) *
          Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo)) *
          Real.exp (Real.log Q + 3 * Real.log Support2.sc.lo) := by
          gcongr; exact_mod_cast hExtra3 2
      _ ≤ Real.exp (Real.log Support2.q) := by
          rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
      _ = Support2.q := Real.exp_log hQPos2
  have hPPowLeQ : ∀ p : R.supp, (R.L' p).P ^ (Support2.exponentBound / 2) * (R.L' p).Υ ^ 2 ≤ R.q' := by
    intro p
    obtain ⟨hPPos3, hStrict4, hExpBound26, hExtra3⟩ := hPProps p
    have hd : ((Support2.exponentBound / 2 : ℕ) : ℝ) ≤ Support2.exponentBound := by exact_mod_cast Nat.div_le_self _ _
    have hHalfLogPLe : ((Support2.exponentBound / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ Support2.exponentBound * (D * Real.log Support2.x) :=
      le_trans (mul_le_mul_of_nonneg_right hd (by linarith))
        (mul_le_mul_of_nonneg_left hExpBound26 (Nat.cast_nonneg _))
    have : ((R.L' p).P : ℝ) ^ (Support2.exponentBound / 2) * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply hLtQPrime
      rw [hExpForm, pow_eq_exp_mul_log hPPos3]
      calc Real.exp (((Support2.exponentBound / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log Support2.sc.lo)
          ≤ Real.exp (((Support2.exponentBound / 2 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log Support2.sc.lo) := by
            gcongr; exact_mod_cast hExtra3 2
        _ ≤ Real.exp (Real.log Support2.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = Support2.q := Real.exp_log hQPos2
    exact_mod_cast this.le
  refine ⟨fun p => ⟨?_, ?_, hQPrimeUpsLe p, hUpsExp p⟩, fun p hp => ?_, fun p hp => ?_⟩
  ·
    obtain ⟨hPPos3, hStrict4, hExpBound26, hExtra3⟩ := hPProps p
    obtain ⟨-, -, -, hY, -⟩ := pf p
    unfold ZeroDensityData2.IsAdmissibleModulus3
    refine ⟨?_, ?_, Or.inl (hQUpsLeTop p)⟩
    · rw [hY, pow_eq_exp_mul_log hYPos]
      calc Real.exp (Support2.exponentBound * Real.log Support2.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (Support2.exponentBound * Real.log Support2.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo)) := by
            gcongr; exact_mod_cast hExtra3 4
        _ ≤ Real.exp (Real.log Support2.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = Support2.q := Real.exp_log hQPos2
    · have hmp : (Support2.exponentBound : ℝ) * Real.log ((R.L' p).P : ℝ) ≤ Support2.exponentBound * (D * Real.log Support2.x) :=
        mul_le_mul_of_nonneg_left hExpBound26 (Nat.cast_nonneg _)
      have : ((R.L' p).P : ℝ) ^ Support2.exponentBound * ((R.L' p).Υ : ℝ) ^ 4 ≤ Support2.q := by
        rw [pow_eq_exp_mul_log hPPos3]
        calc Real.exp (Support2.exponentBound * Real.log ((R.L' p).P : ℝ)) * ((R.L' p).Υ : ℝ) ^ 4
            ≤ Real.exp (Support2.exponentBound * Real.log ((R.L' p).P : ℝ)) *
              Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo)) := by
              gcongr; exact_mod_cast hExtra3 4
          _ ≤ Real.exp (Real.log Support2.q) := by
              rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
          _ = Support2.q := Real.exp_log hQPos2
      exact_mod_cast this
  ·
    unfold ZeroDensityData2.AdmissibleModulus
    exact ⟨(hYPowLtQ p).le, hPPowLeQ p, Or.inl (hQPrimeUpsLe p)⟩
  ·
    have hPQ : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2
    obtain ⟨hPPos3, hStrict4, hExpBound26, hExtra3⟩ := hPProps p
    obtain ⟨-, -, hPBound13, hY, -⟩ := pf p
    have hQP : ((R.L' p).P : ℝ) = Q := by
      show ((p.1.1.P : ℕ) : ℝ) = Q
      exact_mod_cast hPQ
    unfold ZeroDensityData2.IsAdmissibleModulus3
    refine ⟨?_, ?_, Or.inl (hQUpsLeTop p)⟩
    · rw [hY, pow_eq_exp_mul_log hYPos]
      calc Real.exp (Support2.sc.n * Real.log Support2.sc.Y) * ((R.L' p).Υ : ℝ) ^ 4
          ≤ Real.exp (Support2.sc.n * Real.log Support2.sc.Y) *
            Real.exp (4 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo)) := by
            gcongr; exact_mod_cast hExtra3 4
        _ ≤ Real.exp (Real.log Support2.q) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = Support2.q := Real.exp_log hQPos2
    · have hQLoLeQZeroPow : (Q : ℝ) ^ 4 * Support2.sc.lo ^ 5 ≤ (R.q₀ : ℝ) ^ Support2.sc.n := by
        rw [pow_eq_exp_mul_log hQPos, pow_eq_exp_mul_log hLoPos, pow_eq_exp_mul_log hQZeroPos, ← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : Support2.x * Real.log R.q₀ ≤ Support2.sc.n * Real.log R.q₀ := mul_le_mul_of_nonneg_right hn_ge hg0
        have h2 : (Support2.x - 4) * Real.log Support2.x ≤ (Support2.x - 4) * Real.log R.q₀ :=
          mul_le_mul_of_nonneg_left hlg (by linarith)
        have h3 : 5 * D * Real.log Support2.x ≤ (Support2.x - 4) * Real.log Support2.x :=
          mul_le_mul_of_nonneg_right (by linarith) hLogXNonneg
        push_cast
        linarith
      have hUpsLe3 : ((R.L' p).Υ : ℝ) ≤ Q * Support2.sc.lo ^ 2 := by rw [← hQP]; exact hPBound13
      have hn3 : 0 ≤ (Q : ℝ) ^ R.r' * Support2.sc.lo ^ 3 := mul_nonneg (by positivity) (pow_nonneg hLoPos.le 3)
      have : ((R.L' p).P : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ Support2.q := by
        rw [hQP]
        calc (Q : ℝ) ^ R.r' * ((R.L' p).Υ : ℝ) ^ 4 ≤ (Q : ℝ) ^ R.r' * ((Q : ℝ) * Support2.sc.lo ^ 2) ^ 4 := by
              gcongr
          _ = ((Q : ℝ) ^ R.r' * Support2.sc.lo ^ 3) * ((Q : ℝ) ^ 4 * Support2.sc.lo ^ 5) := by ring
          _ ≤ ((Q : ℝ) ^ R.r' * Support2.sc.lo ^ 3) * (R.q₀ : ℝ) ^ Support2.sc.n := mul_le_mul_of_nonneg_left hQLoLeQZeroPow hn3
          _ = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n * Support2.sc.lo ^ 3 := by ring
          _ ≤ Support2.q := R.hqLower2
      exact_mod_cast this
  ·
    obtain ⟨hPPos3, hStrict4, hExpBound26, hExtra3⟩ := hPProps p
    have hPEq6 : ((R.L' p).P : ℝ) = R.q₀ := by
      show ((p.1.1.P : ℕ) : ℝ) = R.q₀
      exact_mod_cast hp
    unfold ZeroDensityData2.AdmissibleModulus
    refine ⟨(hYPowLtQ p).le, ?_, Or.inl (hQPrimeUpsLe p)⟩
    have : ((R.L' p).P : ℝ) ^ Support2.sc.n * ((R.L' p).Υ : ℝ) ^ 2 < R.q' := by
      apply hLtQPrime
      rw [hPEq6, hExpForm, pow_eq_exp_mul_log hQZeroPos]
      calc Real.exp (Support2.sc.n * Real.log R.q₀) * ((R.L' p).Υ : ℝ) ^ 2 *
            Real.exp (Real.log Q + 3 * Real.log Support2.sc.lo)
          ≤ Real.exp (Support2.sc.n * Real.log R.q₀) *
            Real.exp (2 * (Real.log ((R.L' p).P : ℝ) + 2 * Real.log Support2.sc.lo)) *
            Real.exp (Real.log Q + 3 * Real.log Support2.sc.lo) := by
            gcongr; exact_mod_cast hExtra3 2
        _ ≤ Real.exp (Real.log Support2.q) := by
            rw [← Real.exp_add, ← Real.exp_add]; apply Real.exp_le_exp.2; linarith
        _ = Support2.q := Real.exp_log hQPos2
    exact_mod_cast this.le

end ZetaTheory.RegimeChecks
