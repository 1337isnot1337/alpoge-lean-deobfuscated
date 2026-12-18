/- Reading edition
Proves a Fano-type bound on `H D` using `H β`, the binary entropy of the approximation error
probability, and that probability times `Real.log (Fintype.card Γ)`. The distance between two cone
vectors, and between their finite box sums, is at most four times the square root of the entropy of
the residue difference. The square root of the entropy of the mismatch variable is at most `2 *
hKBound6 τ S` when the mismatch probability is at most `τ` and `∑ α, Real.log (Q α) ≤ S`.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.P.PredictionErrorAndPartitionDistance
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ConeEntropyBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

theorem entropy_le_of_approx_function {Γ Δ : Type} [Fintype Γ] {D : SampleDomain → Γ} {β : SampleDomain → Δ} (hD : Loc D) (hβ : Loc β)
    (f : Δ → Γ) :
    H D ≤ H β + Real.binEntropy (prob fun o => D o ≠ f (β o)) +
      (prob fun o => D o ≠ f (β o)) * Real.log (Fintype.card Γ) := by
  have h1 := conditional_entropy_le_fano hD hβ f Finset.univ fun _ => Finset.mem_univ _
  have h2 : H D ≤ H (pair2 D β) := entropy_le_of_measurable (hD.pair2 hβ) fun o o' h => congrArg Prod.fst h
  rw [Finset.card_univ] at h1
  linarith

theorem cone_dist_le_sqrt_entropy_sub (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a)
    (hALeOne : ∀ m μ, a m μ ≤ 1) {E E' : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (hRenamed : Uniform2 E') :
    dist (w.cone2 P n a E) (w.cone2 P n a E') ≤ 4 * √(H fun o => E o - E' o) := by
  unfold Setup2.cone2
  split_ifs with h7
  · rw [(w.core P).isometry_pushforward.dist_eq]
    have hm := ZeroEstimates.Cone.dist_layeredDigitSum_le_entropy (w.sys P h7) ha (ϱ := 1) (fun μ _ => hALeOne 0 μ) hE hRenamed
    simpa using hm
  · rw [dist_self]; positivity

theorem boxSum_cone_dist_le_sqrt_entropy {σ : Type} [Fintype σ] [DecidableEq σ] (P : Nat.Primes) (hP : 7 ≤ (P : ℕ))
    {n : ℕ} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, IsDecreasingProfile n (a α)) (hALeOne : ∀ α m μ, a α m μ ≤ 1)
    {E E' : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => E α o) (hRenamed : Uniform2 fun o α => E' α o) :
    dist (coneSum Finset.univ fun α => w.cone2 P n (a α) (E α))
        (coneSum Finset.univ fun α => w.cone2 P n (a α) (E' α)) ≤
      4 * √(H fun o => (fun α => E α o) - fun α => E' α o) := by
  have hBoxSumEq : ∀ F : σ → SampleDomain → ZMod ((P : ℕ) ^ n), (coneSum Finset.univ fun α => w.cone2 P n (a α) (F α)) =
      (w.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.sys P hP) n a fun o α => F α o) := fun F => by
    unfold ZeroEstimates.Cone.coneSum2
    simp only [Setup2.cone2, dif_pos hP]
    exact (AuxiliaryTheory.PrimeCoordinates.LogCircle.map_filtration_box_sum _ _ _ _).symm
  rw [hBoxSumEq E, hBoxSumEq E', (w.core P).isometry_pushforward.dist_eq]
  have hm := ZeroEstimates.Cone.dist_cone_sum_le_entropy (w.sys P hP) ha (ϱ := 1) (fun α μ _ => hALeOne α 0 μ) hE hRenamed
  simpa using hm

theorem sqrt_entropy_mismatch_le_error {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    {X X' : SampleDomain → ∀ α, ZMod (Q α)} (hX : Loc X) (hX' : Loc X') {τ S : ℝ} (hTauLower : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hpr : prob (fun o => X o ≠ X' o) ≤ τ) (hS : ∑ α, Real.log (Q α) ≤ S) :
    √(H fun o => if X o = X' o then none else some (X o, X' o)) ≤ 2 * hKBound6 τ S := by
  classical
  have hβ : Loc fun o => if X o = X' o then none else some (X o, X' o) :=
    (hX.pair2 hX').comp fun x : (∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)) =>
      if x.1 = x.2 then none else some (x.1, x.2)
  have hMismatchEq : (prob fun o => (if X o = X' o then none else some (X o, X' o)) ≠ none) = prob fun o => X o ≠ X' o :=
    Locality.prob_congr fun o => by split_ifs with h <;> simp [h]
  have hQNeZero : ∀ α, (Q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α)
  have hCardEqProd : ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∏ α, (Q α : ℝ) := by
    simp only [Fintype.card_pi, ZMod.card, Nat.cast_prod]
  have hLogCardEqSum : Real.log ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) = ∑ α, Real.log (Q α) := by
    rw [hCardEqProd, Real.log_prod fun α _ => hQNeZero α]
  have hS0 : 0 ≤ S := le_trans (Finset.sum_nonneg fun α _ => Real.log_natCast_nonneg _) hS
  have hc1 : (1 : ℝ) ≤ ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hLogOptionCardBound : Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) ≤ 1 + 2 * S := by
    rw [Fintype.card_option, Fintype.card_prod]
    push_cast
    obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ((Fintype.card (∀ α, ZMod (Q α)) : ℕ) : ℝ) := ⟨_, rfl⟩
    rw [← hc] at hLogCardEqSum hc1 ⊢
    have hc0 : 0 < c := by linarith
    have h1 : Real.log (c * c + 1) ≤ Real.log (2 * (c * c)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_mul (by norm_num) (mul_pos hc0 hc0).ne', Real.log_mul hc0.ne' hc0.ne', hLogCardEqSum] at h1
    have h2 := Real.log_two_lt_d9
    linarith
  have hF := entropy_le_fano_const hβ none
  rw [hMismatchEq] at hF
  have hp0 := Locality.prob_nonneg fun o => X o ≠ X' o
  have hb := binEntropy_le_three_mul_rpow hp0 (Locality.prob_le_one2 _)
  have hr : (prob fun o => X o ≠ X' o) ^ ((3 : ℝ) / 4) ≤ τ ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hp0 hpr (by norm_num)
  have hLogOptionCardNonneg : 0 ≤ Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α))))) :=
    Real.log_natCast_nonneg _
  have hpL : (prob fun o => X o ≠ X' o) * Real.log (Fintype.card (Option ((∀ α, ZMod (Q α)) × (∀ α, ZMod (Q α)))))
      ≤ τ + 2 * (τ * S) :=
    calc _ ≤ τ * (1 + 2 * S) := mul_le_mul hpr hLogOptionCardBound hLogOptionCardNonneg hTauLower
      _ = τ + 2 * (τ * S) := by ring
  have hTauLeRpow : τ ≤ τ ^ ((3 : ℝ) / 4) := by
    rcases hTauLower.eq_or_lt with h | h
    · rw [← h]; simp
    · have := Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num : (3 : ℝ) / 4 ≤ 1)
      rwa [Real.rpow_one] at this
  have hSquareEq : hKBound6 τ S ^ 2 = 3 * τ ^ ((3 : ℝ) / 4) + τ * S := by
    unfold hKBound6; rw [Real.sq_sqrt (by positivity)]
  have h4 : (2 * hKBound6 τ S) ^ 2 = 4 * hKBound6 τ S ^ 2 := by ring
  have hle : H (fun o => if X o = X' o then none else some (X o, X' o)) ≤ (2 * hKBound6 τ S) ^ 2 := by
    have hTauRpowNonneg : 0 ≤ τ ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hTauLower _
    have hTauMulSNonneg : 0 ≤ τ * S := mul_nonneg hTauLower hS0
    rw [h4, hSquareEq]; linarith
  calc _ ≤ √((2 * hKBound6 τ S) ^ 2) := Real.sqrt_le_sqrt hle
    _ = 2 * hKBound6 τ S := Real.sqrt_sq (by unfold hKBound6; positivity)

end ZetaTheory.PrimePowerApproximation.ConeEntropyBounds
