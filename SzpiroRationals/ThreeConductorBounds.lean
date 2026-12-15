import SzpiroRationals.TamagawaBound
import SzpiroRationals.AnalyticBound

/-!
# The three bounds in terms of the conductor

Reading edition of project 10, `P.M47790`, lines 43–48, `P.M17286`, line 8, and `P.M75345`,
lines 63–97.

`AbcImpliesConductorBounds` says that for `0 < ε`, `ε < 1/5`, `1 ≤ K` and
`NaturalInequalityAt ε K`, every globally minimal integral `W` with `Δ ≠ 0` and conductor `N`
satisfies three bounds: `max(|c₄|³, c₆², 1728 |Δ|) ≤ sizeRoot ε K N ^ 12`,
`faltingsHeightInt W ≤ log (sizeRoot ε K N)`, and
`tamagawaProduct W ≤ (2k)^(2^k) · sizeRoot ε K N ^ (12 / k)` for every `k ≥ 1`.

`comparisonAndTamagawaBoundImplyConductorBounds` proves it under
`WeightedRadicalDividesConductor` and `TamagawaProductBound`. Its proof is the source proof,
line for line. `invariantBound_of_abc_of_conductor`, `faltingsHeightInt_le_log_sizeRoot` and
`tamagawaProduct_le_of_abc_of_conductor` are adaptations of its three conclusions.
-/

namespace SzpiroRationals

open RationalAbcReading Real

-- Project 10 · P.M47790 · lines 43–48
/-- For `0 < ε < 1/5`, `1 ≤ K` and `NaturalInequalityAt ε K`, every globally minimal integral `W`
with `Δ ≠ 0` and conductor `N` satisfies `max(|c₄|³, c₆², 1728 |Δ|) ≤ sizeRoot ε K N ^ 12`,
`faltingsHeightInt W ≤ log (sizeRoot ε K N)` and, for every `k ≥ 1`,
`tamagawaProduct W ≤ (2k)^(2^k) · sizeRoot ε K N ^ (12 / k)`. -/
def AbcImpliesConductorBounds : Prop :=
  ∀ ε K : ℝ, 0 < ε → ε < 1 / 5 → 1 ≤ K → NaturalInequalityAt ε K → ∀ W : WeierstrassCurve ℤ,
    W.Δ ≠ 0 → IsGloballyMinimal W → ∀ N : ℕ, N = conductor (W.baseChange ℚ) →
      ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤ sizeRoot ε K N ^ 12 ∧
      faltingsHeightInt W ≤ log (sizeRoot ε K N) ∧
      ∀ k : ℕ, 1 ≤ k → (tamagawaProduct W : ℝ) ≤ (2 * k) ^ 2 ^ k * sizeRoot ε K N ^ (12 / k : ℝ)

-- Project 10 · P.M17286 · lines 8–8
/-- `WeightedRadicalDividesConductor` and `TamagawaProductBound` imply
`AbcImpliesConductorBounds`. -/
def ComparisonAndTamagawaBoundImplyConductorBounds : Prop :=
  WeightedRadicalDividesConductor → TamagawaProductBound → AbcImpliesConductorBounds

-- Project 10 · P.M75345 · lines 63–97
/-- `ComparisonAndTamagawaBoundImplyConductorBounds` holds. -/
theorem comparisonAndTamagawaBoundImplyConductorBounds :
    ComparisonAndTamagawaBoundImplyConductorBounds := by
  intro hT hD ε K hε hε5 hK habc W hΔ hW N hN
  obtain ⟨hN1, hdvd⟩ := hT W hΔ hW
  rw [← hN] at hN1 hdvd
  have hle : curveWeightedRadical W ≤ N := Nat.le_of_dvd (by omega) hdvd
  have hpos : 1 ≤ curveWeightedRadical W := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hmono := sizeRoot_mono hε hε5 hK hle
  have hS0 : 0 ≤ sizeRoot ε K (curveWeightedRadical W) := (sizeRoot_pos hK hpos).le
  have hfirst : ((max (max (|W.c₄| ^ 3) (W.c₆ ^ 2)) (1728 * |W.Δ|) : ℤ) : ℝ) ≤
      sizeRoot ε K N ^ 12 := by
    refine ((explicitInvariantPowerBound_of_abc hε hε5 hK habc) W hΔ hW).trans ?_
    rw [← sizeRoot_pow_twelve hε5 hK]
    exact pow_le_pow_left₀ hS0 hmono 12
  refine ⟨hfirst, ?_, ?_⟩
  · refine (abcImpliesFaltingsHeightIntBound ε K hε hε5 hK habc W hΔ hW).trans ?_
    rw [← log_sizeRoot hK hpos]
    exact log_le_log (sizeRoot_pos hK hpos) hmono
  · intro k hk
    have hS : 0 ≤ sizeRoot ε K N := hS0.trans hmono
    have hΔS : (W.Δ.natAbs : ℝ) ≤ sizeRoot ε K N ^ 12 := by
      refine le_trans ?_ hfirst
      rw [Nat.cast_natAbs]
      push_cast
      have h0 : (0 : ℝ) ≤ |(W.Δ : ℝ)| := abs_nonneg _
      exact le_trans (by linarith) (le_max_right _ _)
    calc (tamagawaProduct W : ℝ) ≤ (W.Δ.natAbs.divisors.card : ℝ) := by
          exact_mod_cast (hD W hΔ hW).2
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (W.Δ.natAbs : ℝ) ^ (1 / (k : ℝ)) :=
          divisorCountBound k _ hk
      _ ≤ ((2 * k) ^ 2 ^ k : ℕ) * (sizeRoot ε K N ^ 12) ^ (1 / (k : ℝ)) := by
          gcongr
      _ = (2 * k) ^ 2 ^ k * sizeRoot ε K N ^ (12 / k : ℝ) := by
          rw [← rpow_natCast (sizeRoot ε K N), ← rpow_mul hS]
          push_cast
          ring_nf

end SzpiroRationals
