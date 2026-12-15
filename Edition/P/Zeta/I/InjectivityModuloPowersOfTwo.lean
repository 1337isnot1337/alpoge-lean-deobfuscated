/- Reading edition
Shows that reducing the integer encoding modulo 2ⁿ remains injective whenever 2ⁿ exceeds
twice the absolute bound on the encoded values.
-/

module
public import P.Zeta.F.FilterModuliAndGradedFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.TwoPowReduction

theorem encode_mod_two_pow_injective {κ m N n : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)} (hinj : Function.Injective (gridLiftInt 𝓔 N))
    {radius9 : ℝ} (hR : ∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) (hn : 2 * radius9 < (2 : ℝ) ^ n) :
    Function.Injective fun (x : weightedSimplex 𝓔 N) (α : CoordIndex2 κ m) => ((gridLiftInt 𝓔 N x α : ℤ) : ZMod (2 ^ n)) := by
  intro x y hxy
  apply hinj
  funext α
  have h : ((gridLiftInt 𝓔 N x α : ℤ) : ZMod (2 ^ n)) = ((gridLiftInt 𝓔 N y α : ℤ) : ZMod (2 ^ n)) := congrFun hxy α
  have hd : ((2 ^ n : ℕ) : ℤ) ∣ gridLiftInt 𝓔 N y α - gridLiftInt 𝓔 N x α :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (gridLiftInt 𝓔 N x α) (gridLiftInt 𝓔 N y α) (2 ^ n)).1 h
  have hr : |(gridLiftInt 𝓔 N y α : ℝ) - gridLiftInt 𝓔 N x α| < (2 : ℝ) ^ n :=
    calc |(gridLiftInt 𝓔 N y α : ℝ) - gridLiftInt 𝓔 N x α| ≤ |(gridLiftInt 𝓔 N y α : ℝ)| + |(gridLiftInt 𝓔 N x α : ℝ)| := abs_sub _ _
      _ ≤ radius9 + radius9 := add_le_add (hR y α) (hR x α)
      _ = 2 * radius9 := by ring
      _ < 2 ^ n := hn
  have hz : |gridLiftInt 𝓔 N y α - gridLiftInt 𝓔 N x α| < ((2 ^ n : ℕ) : ℤ) := by
    have : ((|gridLiftInt 𝓔 N y α - gridLiftInt 𝓔 N x α| : ℤ) : ℝ) < (((2 ^ n : ℕ) : ℤ) : ℝ) := by
      rw [Int.cast_abs]
      push_cast
      exact hr
    exact_mod_cast this
  have := Int.eq_zero_of_abs_lt_dvd hd hz
  linarith

end ZetaTheory.Filter.TwoPowReduction
