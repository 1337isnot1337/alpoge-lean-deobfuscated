/- Reading edition
Given scale and interlacing bounds, J^(1/20) scaling yields degreeBudget3 ≤ J^(3/2),
d.D (fiber2 s) ≤ J^2, k*ρ ≤ J^(1/10), and towerApproximation on k⁻¹ • fiber2 s.
-/

import P.ExplicitBounds.C.CenteredFiberNormEstimates
import P.ExplicitBounds.L.LocalDistancesBetweenTranslatedFibers
import P.ExplicitBounds.T.TowerApproximationTransformations

open scoped NNReal BigOperators

noncomputable section

namespace ArithBounds.CoordinateTranslation

open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone ArithBounds.TowerApproximation2

def normalizedFiberTransfer : Prop :=
  ∀ {A : ArithmeticModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntRandomVariable} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : TranslationFamily Z α γ y ρ k N H π') {d : DegreeTheory A} {n : ℕ}
        (S : PrimeFrameData d n) (b C : ℕ) (J t : ℝ) (a : σ × Fin n → ℝ≥0) (e p m : ℝ) (s : ℤ × ℤ),
    PrimeFrameScaleBounds S b J t → LargeScaleConditions n b C S.degreeEstimateConstant J t → 0 < n → α ≠ γ → (∀ δ, Loc (Z δ))
        → A.isFiniteBasic y →
        towerApproximation S Z a y e p m →
    ∑ x, (a x : ℝ) ≤ t ^ 3 → InterlacingTails (fun j => a (α, j)) (fun j => a (γ, j)) →
    0 < k ∧ (k : ℝ) ≤ t ^ 9 → (H : ℝ) ≤ t ^ 10 → (ρ : ℝ) ≤ t ^ (b + 16) →
    d.D y ≤ J ^ (5 / 4 : ℝ) → F.IsAdmissiblePair s → ht s ≤ J ^ (3 / 2 : ℝ) →
    F.degreeBudget3 S ≤ J ^ (3 / 2 : ℝ) ∧ d.D (F.fiber2 s) ≤ J ^ 2 ∧
        ((k * ρ : ℕ) : ℝ) ≤ J ^ (1 / 10 : ℝ) ∧
      towerApproximation S (updateLinearCombination Z α γ s.2 s.1) a ((k : ℝ≥0)⁻¹ • F.fiber2 s) (e + 1 + S.lam *
          √(n / k))
          (p - π') (m + J ^ 5)

private lemma rpow_div_twenty_eq_pow {J : ℝ} (hJGeZero : 0 ≤ J) (j : ℕ) :
    J ^ ((j : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJGeZero]
  ring_nf

private lemma degree_budget_le_pow_thirty {k D c P L u : ℝ} (hu : 20 ≤ u) (hKNonneg6 : 0 ≤ k) (hk : k ≤ u)
    (hD : D ≤ u ^ 25) (hc : c ≤ u) (hP0 : 0 ≤ P) (hP : P ≤ u ^ 2) (hLNonneg4 : 0 ≤ L)
    (hL : L ≤ 2 * u * u ^ 2) : k * D + c * P ^ 2 * L ≤ u ^ 30 := by
  have h1 : k * D ≤ u ^ 26 := calc
    k * D ≤ k * u ^ 25 := by gcongr
    _ ≤ u * u ^ 25 := by gcongr
    _ = u ^ 26 := by ring
  have h2 : c * P ^ 2 * L ≤ 2 * u ^ 8 := calc
    c * P ^ 2 * L ≤ u * (u ^ 2) ^ 2 * (2 * u * u ^ 2) := by gcongr
    _ = 2 * u ^ 8 := by ring
  have h3 : 3 * u ^ 29 ≤ u ^ 30 := by rw [pow_succ' u 29]; gcongr; linarith
  have h4 : u ^ 26 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 8 ≤ u ^ 29 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma fiber_degree_le_pow_forty {T P h u : ℝ} (hu : 20 ≤ u) (hT : T ≤ u ^ 30) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hh : h ≤ u ^ 30) : T + P ^ 2 * h ≤ u ^ 40 := by
  have h1 : P ^ 2 * h ≤ u ^ 34 := calc
    P ^ 2 * h ≤ P ^ 2 * u ^ 30 := by gcongr
    _ ≤ (u ^ 2) ^ 2 * u ^ 30 := by gcongr
    _ = u ^ 34 := by ring
  have h2 : 2 * u ^ 39 ≤ u ^ 40 := by rw [pow_succ' u 39]; gcongr; linarith
  have h3 : u ^ 30 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : u ^ 34 ≤ u ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma prime_error_le_pow_hundred {k P T η u : ℝ} (hu : 20 ≤ u) (hk : k ≤ u) (hP0 : 0 ≤ P)
    (hP : P ≤ u ^ 2) (hT : T ≤ u ^ 30) (hη : η = (u ^ 40)⁻¹) :
    4 * P * T / η + 2 * (k + 1) * (2 * u ^ 30) ≤ u ^ 100 := by
  have hu0 : 0 ≤ u := by linarith
  have h1 : 4 * P * T / η ≤ 4 * u ^ 72 := by
    rw [hη, div_inv_eq_mul]
    calc 4 * P * T * u ^ 40 ≤ 4 * P * u ^ 30 * u ^ 40 := by gcongr
      _ ≤ 4 * u ^ 2 * u ^ 30 * u ^ 40 := by gcongr
      _ = 4 * u ^ 72 := by ring
  have h2 : 2 * (k + 1) * (2 * u ^ 30) ≤ 8 * u ^ 31 := calc
    2 * (k + 1) * (2 * u ^ 30) ≤ (4 * u) * (2 * u ^ 30) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * u ^ 31 := by ring
  have h3 : 12 * u ^ 99 ≤ u ^ 100 := by rw [pow_succ' u 99]; gcongr; linarith
  have h4 : u ^ 72 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h5 : u ^ 31 ≤ u ^ 99 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

private lemma div_add_sqrt_le {k e r μ lam n : ℝ} (hk : 1 ≤ k) (hr : r ≤ 1) (hLamLowerBound : 0 ≤ lam)
    (hμ : 2 * μ ≤ lam ^ 2 * n) : (k * e + √r) / k + √(2 * μ / k) ≤ e + 1 + lam * √(n / k) := by
  have hKPos : 0 < k := by linarith
  have h1 : (k * e + √r) / k ≤ e + 1 := by
    rw [div_le_iff₀ hKPos]
    nlinarith [Real.sqrt_le_one.mpr hr]
  have h2 : √(2 * μ / k) ≤ lam * √(n / k) := calc
    √(2 * μ / k) ≤ √(lam ^ 2 * (n / k)) := by rw [← mul_div_assoc]; gcongr
    _ = lam * √(n / k) := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hLamLowerBound]
  linarith

theorem normalized_fiber_transfer : normalizedFiberTransfer := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
    hD hs htSpec
  obtain ⟨hKPos, hkSpec⟩ := hk
  have hJNonneg : (0 : ℝ) ≤ J := by linarith [hB.hJLarge]
  have hTwentyLeT : (20 : ℝ) ≤ t := by linarith [hB.htLarge.2.1, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hOneLeT : (1 : ℝ) ≤ t := by linarith
  set u : ℝ := J ^ (1 / 20 : ℝ)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hJNonneg _
  have hJPow2 (j : ℕ) : J ^ ((j : ℝ) / 20) = u ^ j := rpow_div_twenty_eq_pow hJNonneg j
  have hJEq : J = u ^ 20 := by rw [← hJPow2]; norm_num
  have hPowLe : (t ^ (b + 30)) ^ 10 ≤ (u ^ 2) ^ 10 := by
    rw [← pow_mul, ← pow_mul, mul_comm, ← hJEq]; exact hB.hPowB
  have hTPowLe : t ^ (b + 30) ≤ u ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hPowLe
  have htu : t ^ 25 ≤ u := by
    refine (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (20 : ℕ) ≠ 0)).mp ?_
    calc (t ^ 25) ^ 20 ≤ (t ^ (b + 30)) ^ 10 := by
          rw [← pow_mul, ←
              pow_mul]; exact pow_le_pow_right₀ hOneLeT (by linarith [hB.hbLarge])
      _ ≤ (u ^ 2) ^ 10 := hPowLe
      _ = u ^ 20 := by ring
  have hTPowLeU (j : ℕ) (hj : j ≤ 25) : t ^ j ≤ u := (pow_le_pow_right₀ hOneLeT hj).trans htu
  have hTwentyLeU : (20 : ℝ) ≤ u := by linarith [hTPowLeU 1 le_add_self, pow_one t]
  have hULeJ : u ≤ J := by rw [hJEq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have hku : (k : ℝ) ≤ u := hkSpec.trans (hTPowLeU 9 (by norm_num))
  have hHLeU : (H : ℝ) ≤ u := hH.trans (hTPowLeU 10 (by norm_num))
  have hKRho : (k : ℝ) * ρ ≤ u ^ 2 := calc
    (k : ℝ) * ρ ≤ t ^ 9 * t ^ (b + 16) := by gcongr
    _ ≤ t ^ (b + 30) := by rw [← pow_add]; exact pow_le_pow_right₀ hOneLeT (by omega)
    _ ≤ u ^ 2 := hTPowLe
  have h32 : J ^ (3 / 2 : ℝ) = u ^ 30 := by rw [← hJPow2]; norm_num
  have hts' : ht s ≤ u ^ 30 := h32 ▸ htSpec
  have hFBound : F.degreeBudget3 S ≤ u ^ 30 := by
    refine degree_budget_le_pow_thirty hTwentyLeU (by positivity) hku ?_ (hN.degreeEstimateConstant.trans (hTPowLeU 2 (by norm_num)))
      (by positivity) hKRho (by exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * ρ))) ?_
    · exact hD.trans (by rw [← hJPow2]; norm_num)
    · exact (Real.log_le_self (by positivity)).trans (by gcongr)
  refine ⟨h32 ▸ hFBound, ?_, ?_, ?_⟩
  ·
    rw [show J ^ 2 = u ^ 40 by rw [hJEq]; ring]
    exact (fiber_arithmetic_bounds F S s hy hs).2.2.2.trans (fiber_degree_le_pow_forty hTwentyLeU hFBound (by positivity) hKRho hts')
  · rw [show J ^ (1 / 10 : ℝ) = u ^ 2 by rw [← hJPow2]; norm_num]
    exact_mod_cast hKRho
  have hUBound : u ^ 200 ≤ S.primeLowerBound :=
      by rw [show u ^ 200 = J ^ 10 by rw [hJEq]; ring]; exact hN.primeLowerBound
  have hUMulLe : 20 * u ≤ u ^ 200 := calc
    20 * u ≤ u * u := by gcongr
    _ = u ^ 2 := (sq u).symm
    _ ≤ u ^ 200 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hp : 2 * k + 8 ≤ S.primeLowerBound ∧ 2 * H < S.primeLowerBound := by
    constructor
    · exact_mod_cast (show ((2 * k + 8 : ℕ) : ℝ) ≤ S.primeLowerBound by push_cast; linarith)
    · exact_mod_cast (show ((2 * H : ℕ) : ℝ) < S.primeLowerBound by push_cast; linarith)
  have hT : ht s + Real.log (H + 1) ≤ 2 * u ^ 30 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < H + 1 by positivity)
    have : u ≤ u ^ 30 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hη : S.η = (u ^ 40)⁻¹ := by rw [hN.η, hJEq, inv_pow, ← pow_mul]
  refine approx_mono S _ _ _ _ _ _ _ _ _
    (centered_fiber_norm_bounds F S s a e p m _ hn hαγ hL hy hR hI hKPos hp hs hT).1 ?_ le_rfl ?_
  ·
    refine div_add_sqrt_le (Nat.one_le_cast.mpr hKPos) ?_ S.lam.coe_nonneg ?_
    · rw [hη, ← div_eq_mul_inv, div_le_one (by positivity)]
      have : 4 * u ^ 2 ≤ u ^ 3 := by rw [pow_succ' u 2]; gcongr; linarith
      have : u ^ 3 ≤ u ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    · have hcb := (hN.frameErrorBound k _ (hku.trans hULeJ) (by positivity)
        (ha.trans ((hTPowLeU 3 (by norm_num)).trans hULeJ))).2
      have hKappa := (interlacing_mass_bounds n S.κ _ _ S.kappaNonneg hI).2
      obtain ⟨-, hκκ', -, hκ'⟩ := hN.kappaBounds
      have hNNonneg : (0 : ℝ) ≤ n := n.cast_nonneg
      have : (n : ℝ) * (S.lam : ℝ) ^ 2 / (2 * t ^ 2) ≤ n * (S.lam : ℝ) ^ 2 / 800 := by
        gcongr; nlinarith
      have : (n : ℝ) * S.κ ≤ n * (2 / 5 * (S.lam : ℝ) ^ 2) := by gcongr; linarith
      linarith [mul_nonneg hNNonneg (sq_nonneg (S.lam : ℝ))]
  ·
    rw [show J ^ 5 = u ^ 100 by rw [hJEq]; ring]
    linarith [prime_error_le_pow_hundred hTwentyLeU hku (by positivity) hKRho hFBound hη]

end ArithBounds.CoordinateTranslation
