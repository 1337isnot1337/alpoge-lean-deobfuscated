/- Reading edition
Establishes monotonicity, positivity, twelfth-power and logarithm formulas for the
invariant size bound and combines them with abc and divisibility hypotheses.
-/

module
public import P.Consequences.C.ConductorAndTamagawaBoundImplications
public import P.Consequences.M.MainCurveTheoremsPart2
public import P.Consequences.A.AbcBoundForIntegerTriples
public import P.Consequences.W.WeightedRadicalToInvariantPower
public import P.Consequences.M.MinimalModelCommonScale
public import P.Consequences.W.WeightedRadicalBoundFromScaledAbc
public import P.Consequences.E.ExplicitDivisorCountBoundProof

@[expose] public section

namespace ArithmeticResults

open StatementData Real

private theorem invariant_power_bound_of_natural_inequality {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K)
    (h : AbcInequalityAt ε K) : ExplicitInvariantPowerBound ε K :=
  invariant_power_of_radical_power ε K hε hε' hK minimal_model_common_scale_bound
    (gcd_scaled_abc_implies_radical_bound ε K hε hε' hK (abc_bound_implies_gcd_scaled_bound ε K h))

private theorem size_root_mono {ε K : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 5) (hK : 1 ≤ K) {a b : ℕ}
    (hab : a ≤ b) :
    importedSizeRoot ε K a ≤ importedSizeRoot ε K b := by
  have he : 0 ≤ 1 / (2 * (1 - 5 * ε)) := by
    have : 0 < 2 * (1 - 5 * ε) := by linarith
    positivity
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hPowMono3 : (0 : ℝ) ≤ 36 * (a : ℝ) := by positivity
  unfold importedSizeRoot
  gcongr

private theorem size_root_pos {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    0 < importedSizeRoot ε K a := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_pos (by linarith) (rpow_pos_of_pos (by positivity) _)
  unfold importedSizeRoot
  positivity

private theorem size_root_pow_twelve {ε K : ℝ} (hε' : ε < 1 / 5) (hK : 1 ≤ K) (a : ℕ) :
    importedSizeRoot ε K a ^ 12 = 6 ^ 12 * (K * (36 * (a : ℝ)) ^ (1 + ε)) ^ (6 / (1 - 5 * ε)) := by
  have hX : 0 ≤ K * (36 * (a : ℝ)) ^ (1 + ε) :=
    mul_nonneg (by linarith) (rpow_nonneg (by positivity) _)
  have hNonzero : (1 - 5 * ε) ≠ 0 := by linarith
  rw [importedSizeRoot, mul_pow, ← rpow_natCast (_ ^ _), ← rpow_mul hX]
  congr 2
  push_cast
  field_simp
  ring

private theorem log_size_root_eq {ε K : ℝ} (hK : 1 ≤ K) {a : ℕ} (ha : 1 ≤ a) :
    log (importedSizeRoot ε K a) =
      log 6 + (log K + (1 + ε) * log (36 * (a : ℝ))) / (2 * (1 - 5 * ε)) := by
  have ha' : (0 : ℝ) < 36 * a := by
    have : (0 : ℝ) < a := by exact_mod_cast ha
    positivity
  have hK0 : 0 < K := by linarith
  have hX : 0 < K * (36 * (a : ℝ)) ^ (1 + ε) := mul_pos hK0 (rpow_pos_of_pos ha' _)
  rw [importedSizeRoot, log_mul (by norm_num) (rpow_pos_of_pos hX _).ne', log_rpow hX,
    log_mul hK0.ne' (rpow_pos_of_pos ha' _).ne', log_rpow ha']
  ring

theorem conductor_bound_of_abc_and_divisibility : CombinedBoundsOfRadicalAndTamagawa := by
  intro hT hD ε K hε hε' hK hParameterBounds3 W hΔ hMin2 N hN
  obtain ⟨hN1, hdvd⟩ := hT W hΔ hMin2
  rw [← hN] at hN1 hdvd
  have htReal2 : curveWeightedRadical W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have htLower : 1 ≤ curveWeightedRadical W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := size_root_mono hε hε' hK htReal2
  have hS0 : 0 ≤ importedSizeRoot ε K (curveWeightedRadical W) := (size_root_pos hK htLower).le
  have hSizeAux5 : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      importedSizeRoot ε K N ^ 12 := by
    refine ((invariant_power_bound_of_natural_inequality hε hε' hK hParameterBounds3) W hΔ hMin2).trans ?_
    rw [← size_root_pow_twelve hε' hK]
    exact pow_le_pow_left₀ hS0 hmono 12
  refine ⟨hSizeAux5, ?_, ?_⟩
  · refine (explicit_abc_faltings_bound ε K hε hε' hK hParameterBounds3 W hΔ hMin2).trans ?_
    rw [← log_size_root_eq hK htLower]
    exact log_le_log (size_root_pos hK htLower) hmono
  · intro k hk
    have hProductAux4 : 0 ≤ importedSizeRoot ε K N := hS0.trans hmono
    have hDiscLe2 : (W.Δ.natAbs : ℝ) ≤ importedSizeRoot ε K N ^ 12 := by
      refine le_trans ?_ hSizeAux5
      rw [Nat.cast_natAbs]
      push_cast
      have h0 : (0 : ℝ) ≤ |(W.Δ : ℝ)| := abs_nonneg _
      exact le_trans (by linarith) (le_max_right _ _)
    calc (importedTamagawaProduct W : ℝ) ≤ (W.Δ.natAbs.divisors.card : ℝ) := by
          exact_mod_cast (hD W hΔ hMin2).2
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (W.Δ.natAbs : ℝ) ^ (1 / (k : ℝ)) :=
          divisor_count_explicit_root_bound k _ hk
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (importedSizeRoot ε K N ^ 12) ^ (1 / (k : ℝ)) := by
          gcongr
      _ = (2 * k) ^ 2 ^ k * importedSizeRoot ε K N ^ (12 / k : ℝ) := by
          rw [← rpow_natCast (importedSizeRoot ε K N), ← rpow_mul hProductAux4]
          push_cast
          ring_nf

end ArithmeticResults
