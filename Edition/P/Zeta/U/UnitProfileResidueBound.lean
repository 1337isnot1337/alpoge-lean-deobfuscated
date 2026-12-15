/- Reading edition
Under band approximant existence and harmonic balance, proves an asymptotic upper bound
with a logarithmic root error term and inverse scale power on a quantity involving
unit-profile fiber elements.
-/

module
public import P.Zeta.F.FiberElementPrimeApprox
public import P.Zeta.S.ShearedPartitionAdditionDistance
public import P.Zeta.R.ResiduePartitionDecomposition
public import P.Zeta.S.ShearAuxiliaryLemmas
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.UnitProfileResidueBound

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2
open ZetaTheory.IsAdmissibleZeta.ShearAuxiliary

open Classical in
theorem for_most_good_primes_of_forall_mem {ω : PrimeWeights2} {ε : ℝ} (hε : 0 ≤ ε) {R : Nat.Primes → Prop} (h : ∀ P ∈ ω.S, R P) :
    ω.ForMostGoodPrimes ε R := by
  unfold PrimeWeights2.ForMostGoodPrimes
  rw [Finset.filter_false_of_mem (fun P hP => not_not.2 (h P hP)), Finset.sum_empty]
  exact hε

open Classical in
theorem unitProfile_residue_bound (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (denominator3 : ℝ), 2 ≤ denominator3 → scaleGap e N 1 denominator3 → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
      sc.ω.ForMostGoodPrimes (sc.T ^ c₁)⁻¹ fun P => ∀ (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 sc.τ E (fun α => lift2 fun o => liftAdd (B' o) (Z o) α) →
          ∃ ev : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer ev ∧
            dist (w.A.restrictValue P (partitionValue w.A.toEquivariantModel (shearedUpper e v Z) ⊞₂ partitionValue w.A.toEquivariantModel (shearedUpper e v B')))
              ((w.core P).shiftIncrement (coneSum Finset.univ
                (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) 0 (E (e.up π)) (E (e.lo π))
                  (((v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ⊞₂ ev)) ≤
              √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) + (sc.T ^ c₁)⁻¹ := by
  classical
  refine ⟨8 * c₁ + 64, ?_⟩
  intro c hc w sc g hBalance hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC denominator3 hBound hGapLe Θ hΘ B' Z hU v hV
  apply for_most_good_primes_of_forall_mem (inv_nonneg.2 (pow_nonneg (by linarith [sc.hundred_le_T]) _))
  intro P hPLeY2 hPrimeGeSeven _ E hE
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hβ : sc.T ^ c ≤ g.β := hBalance.2.2.2.1
  have hTPowLeBetaTPow : sc.T ^ c ≤ (g.β * sc.T) ^ c := by
    apply pow_le_pow_left₀ hTPos.le
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hβ
    nlinarith
  have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine le_trans hC.card_le ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCardPlLeCardSigma : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    exact_mod_cast Fintype.card_le_of_injective (fun π => e.up π) (up_injective e)
  have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hPLeY2).2
  have hloc : ∀ {Γ : Type} (f : Box Q × Box N → Γ), Loc (fun o => f (B' o, Z o)) := by
    intro Γ f
    obtain ⟨I, hI⟩ := hU.1
    exact ⟨I, fun x y hxy => congrArg f (hI hxy)⟩
  let Φ : Box Q × Box N ≃ Box Q × Box N :=
    (Equiv.prodComm _ _).trans ((Equiv.prodShear (Equiv.refl (Box N))
      (fun z => Equiv.addRight (fun α => (((z α).val : ℕ) : ZMod (Q α))))).trans (Equiv.prodComm _ _))
  have hCombinedZNondeg : Uniform2 (pair2 (fun o => liftAdd (B' o) (Z o)) Z) := hU.comp (uniform_fibers_equiv Φ)
  have hMappedCombinedZNondeg : Uniform2 (pair2 (shearedUpper e v fun o => liftAdd (B' o) (Z o)) (shearedUpper e v Z)) := by
    have h2 := hCombinedZNondeg.comp (uniform_fibers_equiv ((e.shearMatrix (q := Q) v).prodCongr (e.shearMatrix (q := N) v)))
    exact h2.comp (upper_projection_isBalanced e (Q := Q) (N := N))
  have hMappedZBPrimeNondeg : Uniform2 (pair2 (shearedUpper e v Z) (shearedUpper e v B')) := by
    have h1 := hU.comp (uniform_fibers_equiv (Equiv.prodComm (Box Q) (Box N)))
    have h2 := h1.comp (uniform_fibers_equiv ((e.shearMatrix (q := N) v).prodCongr (e.shearMatrix (q := Q) v)))
    exact h2.comp (upper_projection_isBalanced e (Q := N) (N := Q))
  have hBetaPos : 0 < g.β := lt_of_lt_of_le (pow_pos hTPos c) hβ
  have hBetaTPowPos : (0 : ℝ) < (g.β * sc.T) ^ c := pow_pos (mul_pos hBetaPos hTPos) c
  have hCardPlLeT : (Fintype.card Pl : ℝ) ≤ sc.T := hCardPlLeCardSigma.trans hCardSigmaLeT
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hInvBetaTPowLeInvTPow : ((g.β * sc.T) ^ c)⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ (by positivity) hTPowLeBetaTPow
  have hLHS : w.A.restrictValue P (partitionValue w.A.toEquivariantModel (shearedUpper e v Z) ⊞₂ partitionValue w.A.toEquivariantModel (shearedUpper e v B')) =
      partitionValue (w.A.res P) (pair2 (shearedUpper e v Z) (shearedUpper e v B')) := by
    rw [← (partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hMappedZBPrimeNondeg.linear_independent_of_cover).1, reduce_partitionElement (A := w.A) P hMappedZBPrimeNondeg.1]
  have hNCondition : scaleGap e N (|v| * denominator3) 1 := by
    intro π
    have h1 := hGapLe π
    rcases hV with rfl | rfl
    · simp
    · simpa using h1
  have hHundredLeTPow : (100 : ℝ) ≤ sc.T ^ (c₁ + 2) := le_trans hT (le_self_pow₀ hOneLeT (by omega))
  have hNScaledLeQ : ∀ α, (N α : ℝ) * (sc.T ^ (c₁ + 2)) ^ 8 ≤ Q α := by
    intro α
    have hTPowEightLeTPowC : (sc.T ^ (c₁ + 2)) ^ 8 ≤ sc.T ^ c := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hOneLeT (by omega)
    exact le_trans (mul_le_mul_of_nonneg_left hTPowEightLeTPowC (Nat.cast_nonneg _)) (hC.alphaProductBound α)
  have d1 := ZetaTheory.IsAdmissibleZeta.ShearedPartitionDistance.dist_sheared_pair_add_partition_le (w.A.res P) e v hBound hHundredLeTPow hNCondition hNScaledLeQ B' Z hU
  have hSumPPowDivQBound : ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤
      Fintype.card Pl * ((g.β * sc.T) ^ c)⁻¹ := by
    calc ∑ π : Pl, ((((P : ℕ) ^ sc.n : ℕ) : ℝ)) / (Q (e.up π) : ℝ) ≤ ∑ place3 : Pl, ((g.β * sc.T) ^ c)⁻¹ := by
          apply Finset.sum_le_sum
          intro π _
          have hQPos9 : (0 : ℝ) < Q (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
          have hq := hC.alphaBound2 (e.up π)
          have hpn : (((P : ℕ) : ℝ)) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
          rw [div_le_iff₀ hQPos9, inv_mul_eq_div, le_div_iff₀ hBetaTPowPos]
          push_cast
          nlinarith
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCardPlScaledLe : (Fintype.card Pl : ℝ) * ((g.β * sc.T) ^ c)⁻¹ ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have h0 : (0 : ℝ) ≤ ((g.β * sc.T) ^ c)⁻¹ := by positivity
    have h1 : (0 : ℝ) ≤ (sc.T ^ c)⁻¹ := by positivity
    nlinarith
  obtain ⟨hBScaleBound, hfB⟩ := entropy_error_le_of_le_inv_pow hT hc (by positivity) hCardPlScaledLe
  have hQPos9 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hNPos : ∀ α, (0 : ℝ) < N α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hcard : Real.log (Fintype.card ((∀ π, ZMod (Q (e.up π))) × (∀ π, ZMod (N (e.up π))))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun π _ => (hQPos9 _).ne')
      (Finset.prod_ne_zero_iff.2 fun π _ => (hNPos _).ne'),
      Real.log_prod (fun π _ => (hQPos9 _).ne'), Real.log_prod (fun π _ => (hNPos _).ne')]
    have hb : ∀ π : Pl, Real.log (Q (e.up π)) + Real.log (N (e.up π)) ≤ 2 * (sc.T / 100) := by
      intro π
      have hNUpLeQUp : (N (e.up π) : ℝ) ≤ Q (e.up π) := by
        have := hC.alphaProductBound (e.up π)
        nlinarith [hNPos (e.up π)]
      have := Real.log_le_log (hNPos _) hNUpLeQUp
      have := hC.hLogQLe6 (e.up π)
      linarith
    have hs := Finset.sum_le_sum fun (π : Pl) (_ : π ∈ Finset.univ) => hb π
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
    nlinarith
  obtain ⟨k, hKSpec, hKAux, d2⟩ := ZetaTheory.IsAdmissibleZeta.ResiduePartitionDecomposition.exists_residue_partition_remainder (w.A.res P) ((P : ℕ) ^ sc.n)
    (shearedUpper e v fun o => liftAdd (B' o) (Z o)) (shearedUpper e v Z) hMappedCombinedZNondeg hSumPPowDivQBound hBScaleBound hcard
  have hQCondition : scaleGap e Q (|v| * (g.β * sc.T) ^ c) 1 := by
    intro π
    have h1 := hC.piBound π
    have hH := hC.one_le_height_of_totalRadius_pos
    have hx : (0 : ℝ) ≤ (g.β * sc.T) ^ c * Q (e.lo π) := mul_nonneg hBetaTPowPos.le (hQPos9 _).le
    rcases hV with rfl | rfl
    · simp
    · simp only [abs_one, Int.cast_one, one_mul, mul_one] at h1 ⊢
      nlinarith
  have hCombinedNondeg : Uniform2 (fun o => liftAdd (B' o) (Z o)) := hCombinedZNondeg.toPaired
  have hpr := prob_sheared_upper_ne_le e (fun o => liftAdd (B' o) (Z o)) hCombinedNondeg v hBetaTPowPos hQCondition E hE
  have hCardPlErrorBound : (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ 3 * sc.T * (sc.T ^ c)⁻¹ := by
    have he := hBalance.1.1
    have he0 := sc.tPowInvPos
    have hEDivTLeOne : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]
      have := sc.power_bound
      have : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith
      linarith
    have hEDivTPowLeSelf : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) hEDivTLeOne (by norm_num)
    have hτ1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le hOneLeT
    have hτ := sc.tauBound2
    have hinv : 1 / (g.β * sc.T) ^ c ≤ (sc.T ^ c)⁻¹ := by rw [one_div]; exact hInvBetaTPowLeInvTPow
    have hsum : 1 / (g.β * sc.T) ^ c + 2 * sc.τ ≤ 3 * (sc.T ^ c)⁻¹ := by linarith
    have hpos : 0 ≤ 1 / (g.β * sc.T) ^ c + 2 * sc.τ := by
      have := sc.tauPos
      positivity
    calc (Fintype.card Pl : ℝ) * (1 / (g.β * sc.T) ^ c + 2 * sc.τ) ≤ sc.T * (3 * (sc.T ^ c)⁻¹) :=
          mul_le_mul hCardPlLeT hsum hpos hTPos.le
      _ = 3 * sc.T * (sc.T ^ c)⁻¹ := by ring
  obtain ⟨hCScaleBound, hfC⟩ := entropy_error_le_of_le_inv_pow hT hc (by have := sc.tauPos; positivity) hCardPlErrorBound
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast (Fact.out : (P : ℕ).Prime).pos
  have hLogCardMapsLeTSq : Real.log (Fintype.card (Pl → ZMod ((P : ℕ) ^ sc.n))) ≤ sc.T ^ 2 := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log hP0 hPLeY
    have hnl := sc.depthBound2
    have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have hNLogPLeT : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ sc.T := le_trans (mul_le_mul_of_nonneg_left hLogPLeLogY hNNonneg) hnl
    have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_lt.le)
    have hNLogPNonneg : 0 ≤ (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) := mul_nonneg hNNonneg hLogPNonneg
    calc (Fintype.card Pl : ℝ) * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) ≤ sc.T * sc.T :=
          mul_le_mul hCardPlLeT hNLogPLeT hNLogPNonneg hTPos.le
      _ = sc.T ^ 2 := by ring
  have hCoordLoc : Loc (fun o π => (((shearedUpper e v (fun o => liftAdd (B' o) (Z o)) o π).val : ℕ) :
      ZMod ((P : ℕ) ^ sc.n))) :=
    hloc (fun p π => (((e.shearMatrix v (liftAdd p.1 p.2) (e.up π)).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
  have hLinearCombinationLoc : Loc (fun o π => E (e.up π) o + (v : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) o) :=
    hE.1.1.comp (fun coords π => coords (e.up π) + (v : ZMod ((P : ℕ) ^ sc.n)) * coords (e.lo π))
  have d3 := ZeroEstimates.partition_dist_le_of_disagreement (w.A.res P) hCoordLoc hLinearCombinationLoc hpr hCScaleBound hLogCardMapsLeTSq
  have hCastValVEq : ((((v : ZMod (P : ℕ))).val : ℕ) : ZMod ((P : ℕ) ^ sc.n)) = (v : ZMod ((P : ℕ) ^ sc.n)) := by
    haveI : Fact (1 < (P : ℕ)) := ⟨(Fact.out : (P : ℕ).Prime).one_lt⟩
    rcases hV with rfl | rfl
    · simp
    · simp [ZMod.val_one]
  refine ⟨partitionValue (w.core P).W' hKSpec, Invariant2.fixed_by_finite_coord_stabilizer (partitionElement_fixedByStabilizer hKAux) hKAux, ?_⟩
  rw [hLHS, shift_increment_box_sum_eq w P hPrimeGeSeven sc.n e E hE.1 (v : ZMod (P : ℕ)) hKSpec hKAux, hCastValVEq]
  refine le_trans (dist_triangle _ (partitionValue (w.A.res P)
    (pair2 (shearedUpper e v fun o => liftAdd (B' o) (Z o)) (shearedUpper e v Z))) _) ?_
  refine le_trans (add_le_add d1 (le_trans (dist_triangle _ _ _) (add_le_add d2
    (dist_add_right_le2 (w.A.res P) _ _ _ d3)))) ?_
  have hA : √(Fintype.card σ : ℝ) * (4 * √(10 * Real.log denominator3 / denominator3)) ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log denominator3 / denominator3) := by
    refine mul_four_mul_le_of_eq_zero_or_four_le (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨α⟩⟩
    · left; simp [Fintype.card_eq_zero]
    · right
      exact four_le_log_bound hT (by omega) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α)))
        (hC.alphaProductBound α) (hΘ α)
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
  have hsq : √(Fintype.card σ : ℝ) ≤ sc.T :=
    (Real.sqrt_le_sqrt (hCardSigmaLeT.trans hTLeTSq)).trans_eq (Real.sqrt_sq hTPos.le)
  exact weighted_error_le_add_inv_pow hT (Real.sqrt_nonneg _) hsq hA hfB hfC

end ZetaTheory.IsAdmissibleZeta.UnitProfileResidueBound
