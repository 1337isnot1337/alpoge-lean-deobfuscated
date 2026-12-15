/- Reading edition
Bounds the distance between paired sheared upper-coordinate partitions before and after
box addition using modulus separation and a logarithmic error estimate.
-/

module
public import P.Zeta.S.ShearOffsetCoordinateFormulas
public import P.Zeta.B.BooleanEntropyBound
public import P.Zeta.L.LowerCarryProbabilityBound
public import P.Zeta.E.EntropySubadditivity
public import P.Zeta.E.EntropyErrorSqrtArithmetic
public import P.Zeta.W.WraparoundCountingBounds
public import P.Zeta.S.ShearCarryIndicators
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedPartitionDistance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry

theorem dist_sheared_pair_add_partition_le {K : Type} [Field K] (W : EquivariantModel K) {Pl Rest σ : Type} [Fintype Pl]
    [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ) {N Q : σ → ℕ} [∀ α, NeZero (N α)]
    [∀ α, NeZero (Q α)] (u : ℤ) {denominator3 T : ℝ} (hIndexJ : 2 ≤ denominator3) (hT : 100 ≤ T) (hEval13 : scaleGap e N (|u| * denominator3) 1)
    (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N) (h : Uniform2 (pair2 B' Z)) :
    dist (partitionValue W (pair2 (shearedUpper e u Z) (shearedUpper e u B')))
      (partitionValue W (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o)) (shearedUpper e u Z))) ≤
        √(Fintype.card σ) * (4 * √(10 * Real.log denominator3 / denominator3) + 4 / T) := by
  classical
  have hu : ∀ π, |u| * (N (e.lo π) : ℤ) ≤ N (e.up π) := by
    intro π
    have h1 := hEval13 π
    have hNPos7 : (0 : ℝ) ≤ N (e.lo π) := Nat.cast_nonneg _
    have ha : (0 : ℝ) ≤ |(u : ℝ)| := abs_nonneg _
    have hk : |(u : ℝ)| * N (e.lo π) * 1 ≤ |(u : ℝ)| * N (e.lo π) * denominator3 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg ha hNPos7)
    have h2 : |(u : ℝ)| * (N (e.lo π) : ℝ) ≤ N (e.up π) := by
      push_cast at h1
      linarith
    have h3 : ((|u| * (N (e.lo π) : ℤ) : ℤ) : ℝ) ≤ ((N (e.up π) : ℤ) : ℝ) := by
      push_cast; exact h2
    exact_mod_cast h3
  have hNLeQ : ∀ α, N α ≤ Q α := by
    intro α
    have h1 := hQ α
    have hOneLeT8 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
    have hNPos7 : (0 : ℝ) ≤ N α := Nat.cast_nonneg _
    have h2 : (N α : ℝ) * 1 ≤ N α * T ^ 8 := mul_le_mul_of_nonneg_left hOneLeT8 hNPos7
    have : (N α : ℝ) ≤ Q α := by linarith
    exact_mod_cast this
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := h.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  have key : ∀ (b : Box Q) (z : Box N) (π : Pl), e.shearMatrix u (liftAdd b z) (e.up π) =
      e.shearMatrix u b (e.up π) +
        (((if shearWraps e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((if lowerCarries e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((e.shearMatrix u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    have h1 : e.shearMatrix u (liftAdd b z) (e.up π) = shearOffset e u b z (e.up π) +
        (((e.shearMatrix u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
      simp only [shearOffset, sub_add_cancel]
    rw [h1, shearOffset_up_formula e u b z π (hu π) (hNLeQ _), e.shear_matrix_up u b π]
  have hBoxUpEq : ∀ (b : Box Q) (z : Box N) (π : Pl), e.shearMatrix u b (e.up π) =
      e.shearMatrix u (liftAdd b z) (e.up π) -
        (((if shearWraps e u z π then Int.sign u * (N (e.up π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) +
        (((if lowerCarries e b z π then u * (Q (e.lo π) : ℤ) else 0) : ℤ) : ZMod (Q (e.up π))) -
        (((e.shearMatrix u z (e.up π)).val : ℕ) : ZMod (Q (e.up π))) := by
    intro b z π
    rw [key b z π]
    ring
  have hLocPairZB : Loc (pair2 (shearedUpper e u Z) (shearedUpper e u B')) :=
    hloc fun p => ((fun π => e.shearMatrix u p.2 (e.up π)), fun π => e.shearMatrix u p.1 (e.up π))
  have hLocPairDiffZ : Loc (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o)) (shearedUpper e u Z)) :=
    hloc fun p => ((fun π => e.shearMatrix u (liftAdd p.1 p.2) (e.up π)), fun π => e.shearMatrix u p.2 (e.up π))
  have hLocPlanes : Loc (fun o (π : Pl) => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π)) :=
    hloc fun p π => (shearWraps e u p.2 π, lowerCarries e p.1 p.2 π)
  have h1 : H (pair2 (pair2 (shearedUpper e u Z) (shearedUpper e u B')) (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o))
      (shearedUpper e u Z))) - H (pair2 (shearedUpper e u Z) (shearedUpper e u B')) ≤
      H (fun o (π : Pl) => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π)) := by
    have hm := entropy_le_of_measurable (hloc fun p => (((fun π => e.shearMatrix u p.2 (e.up π)), fun π => e.shearMatrix u p.1 (e.up π)),
        fun π => (shearWraps e u p.2 π, lowerCarries e p.1 p.2 π)))
      (Z' := pair2 (pair2 (shearedUpper e u Z) (shearedUpper e u B')) (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o))
        (shearedUpper e u Z))) (by
        intro x y hxy
        simp only [pair2, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨hs, ht⟩, hl⟩ := hxy
        refine ⟨⟨hs, ht⟩, ?_, hs⟩
        funext π
        have hw : shearWraps e u (Z x) π = shearWraps e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : lowerCarries e (B' x) (Z x) π = lowerCarries e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.shearMatrix u (Z x) (e.up π) = e.shearMatrix u (Z y) (e.up π) := congrFun hs π
        have ht' : e.shearMatrix u (B' x) (e.up π) = e.shearMatrix u (B' y) (e.up π) := congrFun ht π
        simp only [shearedUpper]
        rw [key, key, hw, hc, hs', ht'])
    have hp := joint_entropy_le_add hLocPairZB hLocPlanes
    have hm' : H (pair2 (pair2 (shearedUpper e u Z) (shearedUpper e u B')) (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o)) (shearedUpper e u Z))) ≤
        H (pair2 (pair2 (shearedUpper e u Z) (shearedUpper e u B')) (fun o (π : Pl) => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π))) := hm
    linarith
  have h2 : H (pair2 (pair2 (shearedUpper e u Z) (shearedUpper e u B')) (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o))
      (shearedUpper e u Z))) - H (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o)) (shearedUpper e u Z)) ≤
      H (fun o (π : Pl) => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π)) := by
    have hm := entropy_le_of_measurable (hloc fun p => (((fun π => e.shearMatrix u (liftAdd p.1 p.2) (e.up π)),
        fun π => e.shearMatrix u p.2 (e.up π)), fun π => (shearWraps e u p.2 π, lowerCarries e p.1 p.2 π)))
      (Z' := pair2 (pair2 (shearedUpper e u Z) (shearedUpper e u B')) (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o))
        (shearedUpper e u Z))) (by
        intro x y hxy
        simp only [pair2, Prod.mk.injEq] at hxy ⊢
        obtain ⟨⟨ha, hs⟩, hl⟩ := hxy
        refine ⟨⟨hs, ?_⟩, ha, hs⟩
        funext π
        have hw : shearWraps e u (Z x) π = shearWraps e u (Z y) π := congrArg Prod.fst (congrFun hl π)
        have hc : lowerCarries e (B' x) (Z x) π = lowerCarries e (B' y) (Z y) π := congrArg Prod.snd (congrFun hl π)
        have hs' : e.shearMatrix u (Z x) (e.up π) = e.shearMatrix u (Z y) (e.up π) := congrFun hs π
        have ha' : e.shearMatrix u (liftAdd (B' x) (Z x)) (e.up π) = e.shearMatrix u (liftAdd (B' y) (Z y)) (e.up π) :=
          congrFun ha π
        simp only [shearedUpper]
        rw [hBoxUpEq (B' x) (Z x), hBoxUpEq (B' y) (Z y), hw, hc, hs', ha'])
    have hp := joint_entropy_le_add hLocPairDiffZ hLocPlanes
    have hm' : H (pair2 (pair2 (shearedUpper e u Z) (shearedUpper e u B')) (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o)) (shearedUpper e u Z))) ≤
        H (pair2 (pair2 (shearedUpper e u fun o => liftAdd (B' o) (Z o)) (shearedUpper e u Z)) (fun o (π : Pl) => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π))) := hm
    linarith
  have hAuxPos : (0 : ℝ) < denominator3 := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have hInvLeHalf : 1 / denominator3 ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hIndexJ
  have hpT : (T ^ 8)⁻¹ ≤ 1 / 2 := by
    have hTPow8 : (2 : ℝ) ≤ T ^ 8 := le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ T) (by norm_num))
    rw [one_div]
    exact inv_anti₀ (by norm_num) hTPow8
  have hPlaneBound : ∀ π : Pl, H (fun o => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π)) ≤
      (1 / denominator3) * Real.log (1 / (1 / denominator3)) + 2 * (1 / denominator3) +
        ((T ^ 8)⁻¹ * Real.log (1 / (T ^ 8)⁻¹) + 2 * (T ^ 8)⁻¹) := by
    intro π
    have hw := entropy_bool_le_of_prob_le (hloc fun p => shearWraps e u p.2 π) (prob_shear_wraps_le_inv e u h.snd hAuxPos hEval13 π) hInvLeHalf
    have hc := entropy_bool_le_of_prob_le (hloc fun p => lowerCarries e p.1 p.2 π) (prob_lower_carries_le e h hTPos hQ π) hpT
    have hp := joint_entropy_le_add (hloc fun p => shearWraps e u p.2 π) (hloc fun p => lowerCarries e p.1 p.2 π)
    simp only [pair2] at hp
    linarith
  have hΛ := entropy_pi_le_sum (fun (π : Pl) o => (shearWraps e u (Z o) π, lowerCarries e (B' o) (Z o) π))
    (fun π => hloc fun p => (shearWraps e u p.2 π, lowerCarries e p.1 p.2 π))
  have hsum := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hPlaneBound π
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hCardPlLeCardSigma : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) fun a b hab => by
      simpa [PairDecomposition.up] using hab
  have hnum := two_sqrt_entropy_bound_le hIndexJ hT (Nat.cast_nonneg _) hCardPlLeCardSigma (hΛ.trans hsum)
  have hd := dist_partition_element_le (W := W) hLocPairZB hLocPairDiffZ
  have hs1 := Real.sqrt_le_sqrt h1
  have hSqrtLe := Real.sqrt_le_sqrt h2
  linarith

end ZetaTheory.IsAdmissibleZeta.ShearedPartitionDistance
