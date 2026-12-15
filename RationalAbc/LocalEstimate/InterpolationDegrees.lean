import RationalAbc.LocalEstimate.NormalizedComparison

/-!
# From the interpolation degree to the degree of a single cut

Project 11, P.M96521:23–41 and P.M04019:148–166. The sign of the
degree of a regular subspace makes every term of the global degree
sum nonnegative. One step can therefore cost at most that total.

We assume the degree sum, endpoint laws, regularity, the initial
interpolation degree estimate and the local comparison of P.M56624.
The last result provides the two bounds requested by the `atPoint`
argument of `Path.of_interpolation` when applied at each index.
-/

noncomputable section
open scoped NNReal Real
namespace RationalAbcReading.LocalGeometry
open LinearSystems PrimeGeometry.Estimates Preliminary Preliminary.Selection
open LocalEstimate UniformTransfer WeightedCount.Support
open Preliminary.Selection.IntegerFrame Preliminary.Exchange
namespace PrimeCosts
namespace Congruence

variable {A : PrimeArithmetic} {U : UnitModel A} {R : ℕ} {y : A.Global}

-- P.M96521:23–41. Antitonicity forces the exterior steps to be top or bottom, each of degree zero.
theorem step_le_total (regular : ∀ c : ℤ, U.P.regular (U.step y c))
    (anti : Antitone (U.step y))
    (low : U.step y (-(R : ℝ)) = ⊤) (high : U.step y (R + 1) = ⊥)
    (top : U.d.deg ⊤ = 0) (bot : U.d.deg ⊥ = 0)
    (total : A.degree y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, U.d.deg (U.step y i))
    (c : ℤ) : -U.d.deg (U.step y c) ≤ A.degree y := by
  have nonneg : ∀ i : ℤ, 0 ≤ -U.d.deg (U.step y i) :=
    fun i => neg_nonneg.2 (U.nonpos _ (regular i))
  rw [total, ← Finset.sum_neg_distrib]
  by_cases hc : c ∈ Finset.Ioc (-(R : ℤ)) R
  · exact Finset.single_le_sum (fun i _ => nonneg i) hc
  · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun i _ => nonneg i)
    rcases le_or_gt c (-(R : ℤ)) with hle | hgt
    · have mono := anti (show ((c : ℤ) : ℝ) ≤ -(R : ℝ) by exact_mod_cast hle)
      rw [low, top_le_iff] at mono
      rw [mono, top, neg_zero]
    · have hR : (R : ℤ) + 1 ≤ c := by
        by_contra hc'
        exact hc (Finset.mem_Ioc.2 ⟨hgt, by omega⟩)
      have mono := anti (show (R : ℝ) + 1 ≤ ((c : ℤ) : ℝ) by exact_mod_cast hR)
      rw [high, le_bot_iff] at mono
      rw [mono, bot, neg_zero]

variable {n b C Q k ρ : ℕ} {J t : ℝ}
  {S : SizeWitness A.arithmetic n}

/-- P.M04019:148–166. Use the actual node height bound H = k and
the path weights of total mass at most Q²⁸. The argument Z stands
for the tuple after the shear, p for the resulting coupling threshold. -/
theorem step_and_close (pre : Preconditions S b C J t Q) (L : Levels.Geometry A.arithmetic)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → A.arithmetic.Ω → ℤ}
    {a : σ × Fin n → ℝ≥0} {α γ : σ} {d h p : ℝ}
    (regular : ∀ c : ℤ, U.P.regular (U.step y c)) (anti : Antitone (U.step y))
    (low : U.step y (-(R : ℝ)) = ⊤) (high : U.step y (R + 1) = ⊥)
    (top : U.d.deg ⊤ = 0) (bot : U.d.deg ⊥ = 0)
    (total : A.degree y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, U.d.deg (U.step y i))
    (ha : ∑ i, (a i : ℝ) ≤ (Q : ℝ) ^ 28)
    (hint : interlaced (fun j => a (α, j)) (fun j => a (γ, j)))
    (hk : k = Q ^ 122) (hρ : ρ = ⌊t ^ (b + 16)⌋₊) (hd : d ≤ J ^ (5 / 4 : ℝ))
    (height : h ≤ J ^ (3 / 2 : ℝ))
    (degree : A.degree y ≤ nodeBudget S k ρ k d + ((k : ℝ) * ρ) ^ 2 * h)
    (raw : ∀ T : ℝ, 2 * k + 8 ≤ S.minPrime ∧ 2 * k < S.minPrime →
      h + Real.log (k + 1) ≤ T →
      CloseOn S Z a (L.scale (k : ℝ≥0)⁻¹ y)
        ((k * ((S.lam : ℝ) / (Q : ℝ) ^ 60) + √(4 * ((k : ℝ) * ρ) * S.η)) / k +
          √(2 * (weightedMoment n S.κ (fun j => a (α, j)) -
            weightedMoment n S.κ (fun j => a (γ, j)) + S.exchangeError k (∑ q, (a q : ℝ))) / k))
        p (J ^ 6 + 4 * ((k : ℝ) * ρ) * nodeBudget S k ρ k d / S.η + 2 * ((k : ℝ) + 1) * T)) :
    (∀ c : ℤ, -U.d.deg (U.step y c) ≤ J ^ 2) ∧
      CloseOn S Z a (L.scale (k : ℝ≥0)⁻¹ y)
        ((S.lam : ℝ) / (Q : ℝ) ^ 60 + 1 + S.lam * √((n : ℝ) / k)) p (J ^ 6 + J ^ 5) := by
  have pos : 0 < k := by rw [hk]; exact pow_pos (by have := pre.large; omega) _
  have one : (1 : ℝ) ≤ Q := by exact_mod_cast (by have := pre.large; omega : 1 ≤ Q)
  have qt : ∀ i : ℕ, i ≤ 200 → (Q : ℝ) ^ i ≤ t :=
    fun i hi => (pow_le_pow_right₀ one hi).trans pre.power
  have ht : 1 ≤ t := (one_le_pow₀ one).trans pre.power
  have kle : (k : ℝ) ≤ t := by rw [hk, Nat.cast_pow]; exact qt 122 (by decide)
  have small : ∑ i, (a i : ℝ) ≤ t ^ 3 :=
    ha.trans ((qt 28 (by decide)).trans (le_self_pow₀ ht (by decide)))
  have radius : (ρ : ℝ) ≤ t ^ (b + 16) := by rw [hρ]; exact Nat.floor_le (by positivity)
  obtain ⟨_, upper, _, close⟩ := normalized_comparison
    (y := y) (H := k) (e := (S.lam : ℝ) / (Q : ℝ) ^ 60) (m := J ^ 6)
    pre.num pre.scale L small hint ⟨pos, kle.trans (le_self_pow₀ ht (by decide))⟩
    (kle.trans (le_self_pow₀ ht (by decide))) radius hd height degree raw
  exact ⟨fun c => (step_le_total regular anti low high top bot total c).trans upper, close⟩

end Congruence
end PrimeCosts
end RationalAbcReading.LocalGeometry
