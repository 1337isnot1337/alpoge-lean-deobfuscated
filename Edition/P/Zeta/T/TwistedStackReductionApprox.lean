/- Reading edition
Above a threshold constant depending on `c₁`, a sheared stacked approximant has a path
approximation with error `(sc.T ^ c₁)⁻¹`, and for most good primes its reduction is
within `(sc.T ^ c₁)⁻¹` of a box sum of shifted layered digit sums. The hypotheses are
the scale conditions, the bound `(g.β * sc.T) ^ c ≤ sc.G`, level induction data, a
shift `u` with `|u| ≤ H`, and uniformity of the box family `B`. The prime statement
also assumes `7 ≤ (P : ℕ)` and the reduction bounds on `E`.
Warning: `ScaleConditions2`, `GradedFamilies2`, and `Bounds5` are assumed hypothesis
packages. The field `threshold_le_half` states no bound by a half in this file. The field `names` carries the per-index prime statement,
not names.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Zeta.R.ReweightedShearedBoxFamily
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.Zeta.S.ShearReductionAndFlatConeSums
public import P.Zeta.F.FiniteSumApproximationBudgets
public import P.ZeroEstimates.W.WeightedRationalApproximantAssembly
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.ZeroEstimates.C.CorePushforwardCompatibility
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.TwistedStackApprox

open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2
open ZetaTheory.IsAdmissibleZeta.ShearReductionBounds

open Classical in
theorem twistedStack_approx_and_reduction_le (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ B : SampleDomain → Box Q, Uniform2 B →
      w.PathApproximation ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y B) (sc.G ^ 2) (sc.G ^ 4) (sc.T ^ c₁)⁻¹ ∧
      sc.ω.ForMostGoodPrimes (sc.T ^ c₁)⁻¹ fun P => ∀ (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n), Bounds5 sc.τ E (fun α => lift2 fun o => B o α) →
          dist (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y B))
            ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
              (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ (sc.T ^ c₁)⁻¹ := by
  refine ⟨4 * (c₁ + 3), ?_⟩
  intro c hc w sc g hR hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC J u hu B hB
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have he0 := sc.tPowInvPos
  have hELeInvTPow : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
  have hTPowPos : (0 : ℝ) < sc.T ^ c := by positivity
  have hOneLeBeta : (1 : ℝ) ≤ g.β := (one_le_pow₀ hOneLeT).trans hR.2.2.2.1
  have hTLeBetaT : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hTPos.le hOneLeBeta
  have hTPowLeG : sc.T ^ c ≤ sc.G := (pow_le_pow_left₀ hTPos.le hTLeBetaT c).trans hG
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hC.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hcard0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨cardSucc, hCardSuccDef⟩ : ∃ cardSucc : ℕ, cardSucc = Fintype.card σ + 1 := ⟨_, rfl⟩
  have hCardSuccCast : (cardSucc : ℝ) = Fintype.card σ + 1 := by rw [hCardSuccDef]; push_cast; ring
  have hOneLeCardSucc : (1 : ℝ) ≤ cardSucc := by rw [hCardSuccCast]; linarith
  have hCardSuccLe : (cardSucc : ℝ) ≤ 2 * sc.T := by rw [hCardSuccCast]; linarith
  have hTPowAddEightLeG : sc.T ^ (c₁ + 8) ≤ sc.G := (pow_le_pow_right₀ hOneLeT (by omega)).trans hTPowLeG
  obtain ⟨n1, hDegreeSpec, sampleDegrees, hPeriod⟩ := finite_sum_approximation_bounds c₁ hT hTPowAddEightLeG hOneLeCardSucc hCardSuccLe
  have hELeInvTPowAddThree : sc.e ≤ (sc.T ^ (c₁ + 3))⁻¹ :=
    hELeInvTPow.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  have hInvTPowPos : (0 : ℝ) < (sc.T ^ (c₁ + 3))⁻¹ := by positivity
  have hInvTPowLeOne : (sc.T ^ (c₁ + 3))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hOneLeG : 1 ≤ sc.G := by linarith [sc.threshold_le_half]
  have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos]; exact hOneLeT)
  have hGLeGDivE : sc.G ≤ sc.G / sc.e := le_div_self (by linarith) he0 he1
  have hΛ := sampleDegrees.trans ((pow_le_pow_left₀ (by linarith) hGLeGDivE 20).trans sc.lambdaLe)
  have hsum := w.weighted_box_sum_path_approx Finset.univ (N := cardSucc) (by rw [Finset.card_univ, hCardSuccDef]; omega)
    (by rw [hCardSuccDef]; omega)
    (fun α => (J α).Y fun o => e.shearMatrix u (B o) α) (fun _ => (1 : ℝ≥0)) sc.ω
    (R₀ := sc.G) (B₀ := sc.G) (e₀ := (sc.T ^ (c₁ + 3))⁻¹) (e₁ := (sc.T ^ (c₁ + 3))⁻¹)
    (S := (cardSucc : ℝ) * (sc.G + 2))
    (fun α _ => (J α).mean _ (sheared_coord_nondegenerate e u hB α))
    (fun α _ => by
      obtain ⟨y, hy, hd⟩ := (J α).approx _ (sheared_coord_nondegenerate e u hB α)
      exact ⟨y, hy, hd.trans hELeInvTPowAddThree⟩)
    (fun _ _ => le_rfl) hOneLeG (by linarith) hInvTPowPos hInvTPowLeOne hInvTPowPos rfl hΛ
  simp only [one_smul] at hsum
  have hY : (shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y B =
      coneSum Finset.univ fun α => (J α).Y fun o => e.shearMatrix u (B o) α := rfl
  refine ⟨?_, ?_⟩
  · rw [hY]
    refine Setup2.PathApproximation.mono w hsum.1 n1 hDegreeSpec ?_
    have : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
    linarith
  obtain ⟨M, hMDef⟩ : ∃ M : ℝ, M = sc.T ^ (c₁ + 2) := ⟨_, rfl⟩
  have hM1 : sc.T ≤ M := by rw [hMDef]; exact le_self_pow₀ hOneLeT (by omega)
  have hMPos : 0 < M := by linarith
  have hMFourthLeTPow : M ^ 4 ≤ sc.T ^ c := by
    rw [hMDef, ← pow_mul]; exact pow_le_pow_right₀ hOneLeT (by omega)
  have hELeInvMFourth : sc.e ≤ (M ^ 4)⁻¹ := hELeInvTPow.trans (inv_anti₀ (by positivity) hMFourthLeTPow)
  have hTi : sc.T⁻¹ ≤ 1 / 100 := by
    rw [inv_le_comm₀ hTPos (by norm_num)]; norm_num; linarith
  have hInvMLeInvT : M⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hTPos hM1
  have hInvMFourthLeInvM : (M ^ 4)⁻¹ ≤ M⁻¹ := inv_anti₀ hMPos (le_self_pow₀ (by linarith) (by norm_num))
  obtain ⟨τ', hTauDef⟩ : ∃ τ' : ℝ, τ' = 3 * (M ^ 4)⁻¹ := ⟨_, rfl⟩
  have hTauLeE : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le hOneLeT
    have h2 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one hTPos]; linarith [sc.power_bound, (div_le_one hTPos).mpr (show (1:ℝ) ≤ sc.T from hOneLeT)]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T := pow_le_of_le_one h0 h2 (by norm_num)
    linarith [sc.tauBound2]
  have hK : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
  have hKM : ((g.β * sc.T) ^ c)⁻¹ ≤ (M ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (hMFourthLeTPow.trans (pow_le_pow_left₀ hTPos.le hTLeBetaT c))
  have hTauPrimeLower : 2 * sc.τ + ((g.β * sc.T) ^ c)⁻¹ ≤ τ' := by rw [hTauDef]; linarith
  have hττ' : sc.τ ≤ τ' := by linarith [sc.tauPos, inv_nonneg.2 hK.le]
  have hτ2 : 2 * τ' ≤ 1 := by rw [hTauDef]; linarith
  have hP0 : ∀ P ∈ sc.ω.S, (0 : ℝ) < ((P : ℕ) : ℝ) := fun P _ => by exact_mod_cast P.prop.pos
  have hPrimePowLeYPow : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := fun P hP =>
    pow_le_pow_left₀ (hP0 P hP).le (sc.bounded2 P hP).2 _
  have hq : ∀ (Q' : ℕ) [NeZero Q'], 10 * sc.Y ^ sc.n ≤ sc.τ * Q' →
      ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / Q' ≤ sc.τ := by
    intro Q' _ hQ' P hP
    rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q'))]
    linarith [hPrimePowLeYPow P hP, pow_nonneg (hP0 P hP).le sc.n]
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have h1 : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (hP0 P hP) (sc.bounded2 P hP).2
    exact (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)).trans sc.depthBound2
  have hW : ∀ α, ∃ J' : w.RationalApproximantFamily sc.ω (Q α) sc.n (st α) sc.G sc.G (sc.e + 4 * hKBound6 (2 * τ') sc.T) τ' sc.e,
      J'.Y = (J α).Y := fun α =>
    Setup2.RationalApproximantFamily.of_radius_le w (J α).toRationalApproximantFamily (J α).toBoundedStep (J α).le_one hττ' hτ2 (hq _ (J α).hat) hh
  choose approxFamily hApproxFamilyYEq using hW
  obtain ⟨κ, hKappaDef⟩ : ∃ κ : ℝ, κ = sc.e + 4 * hKBound6 (2 * τ') sc.T := ⟨_, rfl⟩
  obtain ⟨primeCondition, hPrimeConditionDef⟩ : ∃ primeCondition : σ → Nat.Primes → Prop, primeCondition = fun (α : σ) (P : Nat.Primes) => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      IsApproximateReduction τ' E (lift2 fun o => e.shearMatrix u (B o) α) →
        dist (w.A.restrictValue P ((J α).Y fun o => e.shearMatrix u (B o) α)) (w.cone2 P sc.n (st α) E) ≤ κ := ⟨_, rfl⟩
  have hMostPrimesPerIndex : ∀ α ∈ (Finset.univ : Finset σ), sc.ω.ForMostGoodPrimes sc.e (primeCondition α) := by
    intro α _
    have h := (approxFamily α).names _ (sheared_coord_nondegenerate e u hB α)
    rw [hApproxFamilyYEq α] at h
    rw [hPrimeConditionDef, hKappaDef]
    exact h
  have hMostPrimesCombined := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.forMostGoodPrimes_finset_conj sc.ω Finset.univ (fun _ => sc.e) primeCondition hMostPrimesPerIndex) hsum.2
  have hSumEAddInvPowLe : (∑ _α ∈ (Finset.univ : Finset σ), sc.e) + (sc.T ^ (c₁ + 3))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h1 : sc.e ≤ 3 * (sc.T ^ (c₁ + 2))⁻¹ := by
      have : sc.e ≤ (sc.T ^ (c₁ + 2))⁻¹ := hELeInvTPow.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
      have : (0 : ℝ) ≤ (sc.T ^ (c₁ + 2))⁻¹ := by positivity
      linarith
    have h2 : (Fintype.card σ : ℝ) * sc.e ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) :=
      mul_le_mul hcard h1 he0.le hTPos.le
    have h3 := sum_inv_pow_errors_le_inv_pow c₁ hT
    have h4 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ / 2 := by positivity
    linarith
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hMostPrimesCombined (le_trans le_rfl hSumEAddInvPowLe) ?_
  rintro P - ⟨hnm, hPrimeConditions⟩ hPrimeGeSeven _ E hE
  have hScaledLowerLeUpper : ∀ π, H * (g.β * sc.T) ^ c * Q (e.lo π) ≤ Q (e.up π) := fun π => by
    have := hC.piBound π
    rwa [mul_one] at this
  obtain ⟨hShearUniform, hShearSpec⟩ := exists_approximation_with_bounds (m := (P : ℕ) ^ sc.n) e hK sc.tauPos.le hu hScaledLowerLeUpper hB hE
  obtain ⟨E', hEPrimeDef⟩ : ∃ E' : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      E' = fun α o => e.shearMatrix (q := fun _ => (P : ℕ) ^ sc.n) u (fun β => E β o) α := ⟨_, rfl⟩
  have hEPrimeUniform : Uniform2 fun o α => E' α o := by rw [hEPrimeDef]; exact hShearUniform
  have hReducedDistBound : ∀ α, dist (w.A.restrictValue P ((J α).Y fun o => e.shearMatrix u (B o) α))
      (w.cone2 P sc.n (st α) (E' α)) ≤ κ := by
    intro α
    have h := hnm α (Finset.mem_univ α)
    simp only [hPrimeConditionDef] at h
    refine h (E' α) ⟨box_coord_nondegenerate hEPrimeUniform α, ?_⟩
    rw [hEPrimeDef]
    exact (hShearSpec α).trans hTauPrimeLower
  have hc : ∀ α, w.cone2 P sc.n (st α) (E' α) =
      (w.core P).shiftIncrement (layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st α) (E' α)) := by
    intro α
    simp [Setup2.cone2, hPrimeGeSeven]
  obtain ⟨ℒ, hFamilySpec, hmem, -, -⟩ := (w.sys P hPrimeGeSeven).exists_common_flat_orthogonal_cone hEPrimeUniform
  have hMemL2 : ∀ α, layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st α) (E' α) ∈ ℒ := fun α =>
    hmem α _ (Cone.layered_digit_sum_mem_cone _ (J α).toBoundedStep)
  have hEPrimeUp : ∀ π, E' (e.up π) =
      fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω := by
    intro π
    rw [hEPrimeDef]
    funext ω
    exact shear_uniform_modulus_pair e u _ π
  have hlo : ∀ π, E' (e.lo π) = E (e.lo π) := by
    intro π
    rw [hEPrimeDef]
    funext ω
    exact e.shear_matrix_of_not_upper u _ _ (lo_not_upper e π)
  have hEPrimeInr : ∀ i, E' (e (Sum.inr i)) = E (e (Sum.inr i)) := by
    intro i
    rw [hEPrimeDef]
    funext ω
    exact e.shear_matrix_of_not_upper u _ _ (rest_not_upper e i)
  have hBoxSumCore : (w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e.up π))
            (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
          layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e.lo π)) (E (e.lo π)))
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) =
      coneSum Finset.univ fun α => w.cone2 P sc.n (st α) (E' α) := by
    simp only [hc]
    rw [← shift_finsetBoxSum, finset_box_sum_marked_pairs hFamilySpec e _ hMemL2]
    simp only [hEPrimeUp, hlo, hEPrimeInr]
  rw [hBoxSumCore, hY]
  have h2 : dist (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y fun o => e.shearMatrix u (B o) α))
      (coneSum Finset.univ fun α => w.cone2 P sc.n (st α) (E' α)) ≤ ∑ _α ∈ (Finset.univ : Finset σ), κ :=
    (dist_finset_box_sum_le_sum_dist7 _ _ _).trans (Finset.sum_le_sum fun α _ => hReducedDistBound α)
  have hk := error_bound_le_half_inv hT hM1
  have hSqrtTermNonneg : 0 ≤ hKBound6 (2 * τ') sc.T := Real.sqrt_nonneg _
  have hKappaNonneg : 0 ≤ κ := by rw [hKappaDef]; linarith
  have hκ : κ ≤ 3 * M⁻¹ := by
    have : hKBound6 (2 * τ') sc.T ≤ M⁻¹ / 2 := by rw [hTauDef]; exact hk
    rw [hKappaDef]
    linarith
  have h3 : ∑ _α ∈ (Finset.univ : Finset σ), κ ≤ sc.T * (3 * (sc.T ^ (c₁ + 2))⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hMDef]
    exact mul_le_mul hcard hκ hKappaNonneg hTPos.le
  have h4 := sum_inv_pow_errors_le_inv_pow c₁ hT
  have hReducedDistTriangle := dist_triangle (w.A.restrictValue P (coneSum Finset.univ fun α => (J α).Y fun o => e.shearMatrix u (B o) α))
    (coneSum Finset.univ fun α => w.A.restrictValue P ((J α).Y fun o => e.shearMatrix u (B o) α))
    (coneSum Finset.univ fun α => w.cone2 P sc.n (st α) (E' α))
  linarith

end ZetaTheory.IsAdmissibleZeta.TwistedStackApprox
