/- Reading edition
Constructs larger moduli Q0 whose logarithms lie in a prescribed window, whose scaled
versions dominate given moduli by T⁴, and whose upper coordinates exceed lower ones by
Hn·T⁴.
-/

module

public import P.Zeta.P.PairedResidueBoxTransformations
public import P.Zeta.P.PrimePowerApproximationConditions

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.ModulusSelection

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

set_option maxHeartbeats 800000 in
theorem exists_admissible_moduli {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a q α)]
    (ha : e.AdmissibleScale a q) (hALeTwo2 : a ≤ 2) {Hn lo U : ℝ} (hOneLeHn6 : 1 ≤ Hn) (hT : 2 ≤ sc.T)
    (hq : ∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U)
    (Q' : σ → ℕ) [∀ α, NeZero (Q' α)] (hQ' : ∀ α, (e.scaledModuli a q α : ℝ) * sc.T ^ 10 ≤ Q' α)
    (hQRange : ∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U - Real.log Hn - 20 * Real.log sc.T) :
    ∃ (Q₀ : σ → ℕ) (_ : ∀ α, NeZero (Q₀ α)) (_ : ∀ α, NeZero (e.scaledModuli a Q₀ α)),
      e.AdmissibleScale a Q₀ ∧ (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U) ∧
      (∀ α, (Q' α : ℝ) * sc.T ^ 4 ≤ e.scaledModuli a Q₀ α) ∧
      (∀ α, lo ≤ Real.log (e.scaledModuli a Q₀ α) ∧ Real.log (e.scaledModuli a Q₀ α) ≤ U) ∧
      ∀ π, Hn * sc.T ^ 4 * Q₀ (e.lo π) ≤ Q₀ (e.up π) := by
  classical
  have hTPos : (0:ℝ) < sc.T := by linarith
  have ha0 : 0 < a := ha.1
  have hOneLeAReal : (1:ℝ) ≤ a := by exact_mod_cast ha.1
  have hALeTwo : (a:ℝ) ≤ 2 := by exact_mod_cast hALeTwo2
  have hHnPos : (0:ℝ) < Hn := by linarith
  have hs : (0:ℝ) < sc.T ^ 10 := by positivity
  set u : ℝ := sc.T ^ 4 with hu
  have hSixteenLeU : (16:ℝ) ≤ u := by
    have h : (2:ℝ) ^ 4 ≤ sc.T ^ 4 := by gcongr
    rw [hu]; norm_num at h; linarith
  have hOneLeQPrime : ∀ β, (1:ℝ) ≤ Q' β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q' β))
  have hOneLeQ : ∀ β, (1:ℝ) ≤ q β := fun β => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q β))
  have hbound : ∀ β, (Q' β : ℝ) * Hn * u ^ 5 ≤ Real.exp U := by
    intro β
    have h := (hQRange β).2
    have hQp : (0:ℝ) < Q' β := by linarith [hOneLeQPrime β]
    have hpos : (0:ℝ) < (Q' β : ℝ) * Hn * u ^ 5 := by positivity
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.mpr
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, hu, Real.log_pow]
    push_cast
    linarith
  have key : ∀ X : ℝ, 0 ≤ X → X * Hn * u ^ 5 ≤ Real.exp U →
      8 * (X * u) ≤ Real.exp U ∧ 40 * (Hn * u ^ 2 * X) ≤ Real.exp U := by
    intro X hX h
    have h4 : (16:ℝ) ^ 4 ≤ u ^ 4 := by gcongr
    have h3 : (16:ℝ) ^ 3 ≤ u ^ 3 := by gcongr
    have hEightLeHnUFourth : 8 ≤ Hn * u ^ 4 := by nlinarith
    have hu3 : 40 ≤ u ^ 3 := by nlinarith
    have hXUNonneg : 0 ≤ X * u := mul_nonneg hX (by linarith)
    have hHnUSqXNonneg : 0 ≤ Hn * u ^ 2 * X := mul_nonneg (by positivity) hX
    constructor
    · calc 8 * (X * u) = (X * u) * 8 := by ring
        _ ≤ (X * u) * (Hn * u ^ 4) := mul_le_mul_of_nonneg_left hEightLeHnUFourth hXUNonneg
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
    · calc 40 * (Hn * u ^ 2 * X) = (Hn * u ^ 2 * X) * 40 := by ring
        _ ≤ (Hn * u ^ 2 * X) * u ^ 3 := mul_le_mul_of_nonneg_left hu3 hHnUSqXNonneg
        _ = X * Hn * u ^ 5 := by ring
        _ ≤ _ := h
  have hIntervalBound : ∀ (x : ℕ) (β : σ), (Q' β : ℝ) ≤ x → (x : ℝ) ≤ Real.exp U →
      lo ≤ Real.log x ∧ Real.log x ≤ U := by
    intro x β h1 h2
    have hx : (0:ℝ) < x := lt_of_lt_of_le (by linarith [hOneLeQPrime β]) h1
    refine ⟨le_trans (hQRange β).1 (Real.log_le_log (by linarith [hOneLeQPrime β]) h1), ?_⟩
    have := Real.log_le_log hx h2
    rwa [Real.log_exp] at this
  have scaledModulus_up : ∀ (r : σ → ℕ) (π : Pl), e.scaledModuli a r (e.up π) = a * r (e.up π) := by
    intro r π; simp [PairDecomposition.scaledModuli, PairDecomposition.up]
  have scaledModulus_lo : ∀ (r : σ → ℕ) (π : Pl), e.scaledModuli a r (e.lo π) = r (e.lo π) / a := by
    intro r π; simp [PairDecomposition.scaledModuli, PairDecomposition.lo]
  have hReindex : ∀ (r : σ → ℕ) (j : Rest), e.scaledModuli a r (e (Sum.inr j)) = r (e (Sum.inr j)) := by
    intro r j; simp [PairDecomposition.scaledModuli]
  obtain ⟨c, hc⟩ : ∃ c : σ → ℕ, ∀ β, c β = ⌈(Q' β : ℝ) * u⌉₊ := ⟨_, fun _ => rfl⟩
  have hQPrimeMulULeC : ∀ β, (Q' β : ℝ) * u ≤ c β := fun β => by rw [hc]; exact Nat.le_ceil _
  have hcu : ∀ β, (c β : ℝ) ≤ 2 * ((Q' β : ℝ) * u) := fun β => by
    have h1 : (1:ℝ) ≤ Q' β * u := by nlinarith [hOneLeQPrime β]
    have h2 := Nat.ceil_lt_add_one (show (0:ℝ) ≤ Q' β * u by linarith)
    rw [hc]; linarith
  obtain ⟨d, hd⟩ : ∃ d : Pl → ℕ, ∀ π, d π = ⌈Hn * u * ((a * c (e.lo π) : ℕ) : ℝ)⌉₊ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Q₀, hQZeroDef⟩ : ∃ Q₀ : σ → ℕ, ∀ α, Q₀ α = Sum.elim
      (fun p : Pl × Fin 2 => if p.2 = 0 then c α + d p.1 else a * c α) (fun _ => c α) (e.symm α) :=
    ⟨_, fun _ => rfl⟩
  have hQZeroUp : ∀ π, Q₀ (e.up π) = c (e.up π) + d π := by
    intro π; rw [hQZeroDef]; simp [PairDecomposition.up]
  have hQZeroLo : ∀ π, Q₀ (e.lo π) = a * c (e.lo π) := by
    intro π; rw [hQZeroDef]; simp [PairDecomposition.lo]
  have hQZeroInr : ∀ j, Q₀ (e (Sum.inr j)) = c (e (Sum.inr j)) := by
    intro j; rw [hQZeroDef]; simp
  have hQZeroBounds : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α ∧ (Q' α : ℝ) ≤ Q₀ α ∧ (Q₀ α : ℝ) ≤ Real.exp U ∧
      (Q' α : ℝ) * u ≤ e.scaledModuli a Q₀ α ∧ (e.scaledModuli a Q₀ α : ℝ) ≤ Real.exp U := by
    have hQZeroUpBounds : ∀ π, (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.up π) ∧ (Q' (e.up π) : ℝ) ≤ Q₀ (e.up π) ∧
        (Q₀ (e.up π) : ℝ) ≤ Real.exp U ∧ (Q' (e.up π) : ℝ) * u ≤ e.scaledModuli a Q₀ (e.up π) ∧
        (e.scaledModuli a Q₀ (e.up π) : ℝ) ≤ Real.exp U := by
      intro π
      have h := hQ' (e.up π)
      rw [scaledModulus_up] at h
      push_cast at h
      rw [scaledModulus_up, hQZeroUp]
      push_cast
      have hQUpLower := hOneLeQPrime (e.up π)
      have hQl := hOneLeQPrime (e.lo π)
      have hEndpointClosed := hQPrimeMulULeC (e.up π)
      have hCuInr := hcu (e.up π)
      have hCuLo := hcu (e.lo π)
      have hDCastNonneg : (0:ℝ) ≤ d π := Nat.cast_nonneg _
      have hQUpMulTPowLeQPrime : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ Q' (e.up π) := by
        have : (q (e.up π) : ℝ) * sc.T ^ 10 ≤ a * q (e.up π) * sc.T ^ 10 := by
          have : (0:ℝ) ≤ q (e.up π) * sc.T ^ 10 := by positivity
          nlinarith
        linarith
      have hQLeQu : (Q' (e.up π) : ℝ) ≤ Q' (e.up π) * u := by nlinarith
      have hac : (a : ℝ) * c (e.lo π) ≤ 4 * ((Q' (e.lo π) : ℝ) * u) := by
        have : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
        nlinarith
      have hDLeScaledQPrimeLo : (d π : ℝ) ≤ 5 * (Hn * u ^ 2 * Q' (e.lo π)) := by
        have h2 := Nat.ceil_lt_add_one
          (show (0:ℝ) ≤ Hn * u * ((a * c (e.lo π) : ℕ) : ℝ) by positivity)
        rw [← hd] at h2
        push_cast at h2
        have h3 : Hn * u * ((a : ℝ) * c (e.lo π)) ≤ Hn * u * (4 * ((Q' (e.lo π) : ℝ) * u)) :=
          mul_le_mul_of_nonneg_left hac (by positivity)
        have h4 : (1:ℝ) ≤ Hn * u ^ 2 * Q' (e.lo π) := by
          have : (1:ℝ) ≤ u ^ 2 := by nlinarith
          have : (1:ℝ) ≤ Hn * u ^ 2 := by nlinarith
          nlinarith
        nlinarith
      have k1_2 := (key _ (by linarith) (hbound (e.up π))).1
      have hLowerIndexBound := (key _ (by linarith) (hbound (e.lo π))).2
      have hsum : (c (e.up π) : ℝ) + d π ≤ Real.exp U / 2 := by nlinarith
      have hCUpAddDNonneg : (0:ℝ) ≤ (c (e.up π) : ℝ) + d π := by positivity
      refine ⟨by linarith, by linarith, by linarith, ?_, ?_⟩
      · nlinarith
      · nlinarith
    have hlo : ∀ π, (q (e.lo π) : ℝ) * sc.T ^ 10 ≤ Q₀ (e.lo π) ∧ (Q' (e.lo π) : ℝ) ≤ Q₀ (e.lo π) ∧
        (Q₀ (e.lo π) : ℝ) ≤ Real.exp U ∧ (Q' (e.lo π) : ℝ) * u ≤ e.scaledModuli a Q₀ (e.lo π) ∧
        (e.scaledModuli a Q₀ (e.lo π) : ℝ) ≤ Real.exp U := by
      intro π
      obtain ⟨m, hm⟩ := ha.2 π
      have h := hQ' (e.lo π)
      rw [scaledModulus_lo, hm, Nat.mul_div_cancel_left m ha0] at h
      rw [scaledModulus_lo, hQZeroLo, Nat.mul_div_cancel_left _ ha0, hm]
      push_cast
      have hQl := hOneLeQPrime (e.lo π)
      have hEndpointClosed := hQPrimeMulULeC (e.lo π)
      have hCuInr := hcu (e.lo π)
      have hc0 : (0:ℝ) ≤ c (e.lo π) := Nat.cast_nonneg _
      have hQLeQu : (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      have k1_2 := (key _ (by linarith) (hbound (e.lo π))).1
      have hm0 : (0:ℝ) ≤ m * sc.T ^ 10 := by positivity
      have hac : (c (e.lo π) : ℝ) ≤ a * c (e.lo π) := by nlinarith
      refine ⟨?_, by linarith, by nlinarith, hEndpointClosed, by linarith⟩
      have : (a : ℝ) * m * sc.T ^ 10 ≤ 2 * (m * sc.T ^ 10) := by nlinarith
      have : 2 * (Q' (e.lo π) : ℝ) ≤ Q' (e.lo π) * u := by nlinarith
      nlinarith
    have hQZeroInrBounds : ∀ j, (q (e (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ (e (Sum.inr j)) ∧
        (Q' (e (Sum.inr j)) : ℝ) ≤ Q₀ (e (Sum.inr j)) ∧ (Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U ∧
        (Q' (e (Sum.inr j)) : ℝ) * u ≤ e.scaledModuli a Q₀ (e (Sum.inr j)) ∧
        (e.scaledModuli a Q₀ (e (Sum.inr j)) : ℝ) ≤ Real.exp U := by
      intro j
      have h := hQ' (e (Sum.inr j))
      rw [hReindex] at h
      rw [hReindex, hQZeroInr]
      have hQl := hOneLeQPrime (e (Sum.inr j))
      have hEndpointClosed := hQPrimeMulULeC (e (Sum.inr j))
      have hCuInr := hcu (e (Sum.inr j))
      have hQLeQu : (Q' (e (Sum.inr j)) : ℝ) ≤ Q' (e (Sum.inr j)) * u := by nlinarith
      have k1_2 := (key _ (by linarith) (hbound (e (Sum.inr j)))).1
      refine ⟨by linarith, by linarith, by linarith, hEndpointClosed, by linarith⟩
    intro α
    obtain ⟨x, rfl⟩ := e.surjective α
    rcases x with ⟨π, i⟩ | j
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · exact hQZeroUpBounds π
      · exact hlo π
    · exact hQZeroInrBounds j
  refine ⟨Q₀, fun α => ⟨?_⟩, fun α => ⟨?_⟩, ⟨ha.1, fun π => ?_⟩, fun α => (hQZeroBounds α).1,
    fun α => hIntervalBound _ α (hQZeroBounds α).2.1 (hQZeroBounds α).2.2.1, fun α => (hQZeroBounds α).2.2.2.1,
    fun α => hIntervalBound _ α (by nlinarith [(hQZeroBounds α).2.2.2.1, hOneLeQPrime α]) (hQZeroBounds α).2.2.2.2, fun π => ?_⟩
  · have h1 : (0:ℝ) < Q₀ α := lt_of_lt_of_le (mul_pos (by linarith [hOneLeQ α]) hs) (hQZeroBounds α).1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · have h1 : (0:ℝ) < e.scaledModuli a Q₀ α :=
      lt_of_lt_of_le (mul_pos (by linarith [hOneLeQPrime α]) (by linarith)) (hQZeroBounds α).2.2.2.1
    exact Nat.pos_iff_ne_zero.mp (by exact_mod_cast h1)
  · rw [hQZeroLo]; exact dvd_mul_right a _
  · rw [hQZeroLo, hQZeroUp, hd]
    have h1 := Nat.le_ceil (Hn * u * ((a * c (e.lo π) : ℕ) : ℝ))
    have h0 : (0:ℝ) ≤ c (e.up π) := Nat.cast_nonneg _
    push_cast at h1 ⊢
    linarith

end ZetaTheory.WeightedStepFiberCompatibility.ModulusSelection
