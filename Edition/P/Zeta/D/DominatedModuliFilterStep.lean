/- Reading edition
Shows there is an exponent c, taken as 20, such that under the scale bounds, with moduli
dominated at scale (βT)^c and each log modulus at most T^(1/1000)/2, vanishing-weight
families admit a filtering estimate for most good primes, in three node variants, with
distance at most the low digit sum and mean zero.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProjectiveNodeLevels
public import P.Zeta.B.BinomialCarryProbabilityBounds
public import P.Zeta.S.ScaleParameterArithmeticPart2
public import P.Zeta.B.BinomialShiftConeSummation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.DominatedModuliFilter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

open ZetaTheory.CarryTransformProbability

section Branching

variable {w : ZeroEstimates.Setup2} {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ))

private theorem dominated_stack_aux_bound {sc : InfiniteDepthScaling} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.VanishingWeights sc (Q i) a) {B : SampleDomain → ResidueBox (κ := κ) Q} (hB : Uniform2 B) {K : ℝ} (hK : 0 < K)
    (hF : isModuliDominated K Q) {b : ℤ} (hb : |b| ≤ 2) {τ' err : ℝ}
    (hτ' : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ')
    (hP : ∀ E' : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, IsApproximateReduction τ' (E' α) (lift2 fun o => binomialShift b (B o) α)) →
        dist (w.A.restrictValue P (coneSum Finset.univ fun α : CoordIndex2 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J α.2).Y (fun o => binomialShift b (B o) α)))
          (coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.cone2 P sc.n a (E' α)) ≤ err)
    (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n)) (hE : Bounds5 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.restrictValue P ((placeModFamily (κ := κ) J (some b)).Y B))
        ((w.core P).shiftIncrement (coneSum Finset.univ fun k : Fin κ =>
          nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b))) ≤ err ∧
      (coneSum Finset.univ fun k : Fin κ =>
          nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) (some b)).mean2 = 0 := by
  classical
  have hShiftNondeg : Uniform2 fun o α =>
      binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α :=
    Locality.nondegenerate_comp_equiv hE.1 (Equiv.ofBijective _ (binomial_shear_bijective (κ := κ)
      (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b))
  have hNondegAll4 : ∀ α : CoordIndex2 κ m, IsApproximateReduction τ' (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b
      (fun β => E β o) α) (lift2 fun o => binomialShift b (B o) α) := fun α =>
    ⟨(nondegenerate_family_iff.1 hShiftNondeg).1 α, (shifted_vector_nondegenerate hK hF hb hB hE α.1 α.2).trans (hτ' α.2)⟩
  have hd := hP _ hNondegAll4
  obtain ⟨𝒦, hKFamily, hmem, hIn⟩ := exists_set_in_fixed_polar_containing_evals (w := w) h7 (J 0).toBoundedStep hShiftNondeg
  have auxiliaryBlockCompatibility := shifted_digitSum_mem_cone h7 (J 0).toBoundedStep b E hShiftNondeg hKFamily hmem
  have hcone : (coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.cone2 P sc.n a
      (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) =
      (w.core P).shiftIncrement (coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        layeredDigitSum (w.sys P h7) sc.n a
          (fun o => binomialShift (κ := κ) (Q := fun _ : Fin (m + 1) => (P : ℕ) ^ sc.n) b (fun β => E β o) α)) := by
    rw [Core.shift_finsetBoxSum]
    refine finsetBoxSum_congr fun α _ => ?_
    rw [Core.pushforward_smul]
    simp only [Setup2.cone2, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [auxiliaryBlockCompatibility, ← hcone]
    exact hd
  · rw [auxiliaryBlockCompatibility]
    exact InFixedPolar.mean2 (hIn _ (hKFamily.finsetBoxSum_mem fun α _ => hKFamily.smul _ _ (hmem α)))

private theorem dominated_stack_aux_fixed {sc : InfiniteDepthScaling} {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    {a : ℕ → ℝ → ℝ≥0} (J : ∀ i, w.VanishingWeights sc (Q i) a) {B : SampleDomain → ResidueBox (κ := κ) Q} {τ' err : ℝ} (hτ' : sc.τ ≤ τ')
    (hP : ∀ E' : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n),
      (∀ α, IsApproximateReduction τ' (E' α) (lift2 fun o => revModVector (B o) α)) →
        dist (w.A.restrictValue P (coneSum Finset.univ fun α : CoordIndex2 κ m =>
            ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • (J (Fin.rev α.2)).Y (fun o => revModVector (B o) α)))
          (coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.cone2 P sc.n a (E' α)) ≤ err)
    (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n)) (hE : Bounds5 sc.τ E (fun α o => ((B o α).val : ℤ))) :
    dist (w.A.restrictValue P ((placeModFamily (κ := κ) J none).Y B))
        ((w.core P).shiftIncrement (coneSum Finset.univ fun k : Fin κ =>
          nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none)) ≤ err ∧
      (coneSum Finset.univ fun k : Fin κ =>
          nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
            (fun o i => E (k, i) o) none).mean2 = 0 := by
  classical
  set σ : CoordIndex2 κ m ≃ CoordIndex2 κ m := Equiv.prodCongr (Equiv.refl (Fin κ)) Fin.revPerm with hσ
  have hShiftNondeg : Uniform2 fun o (α : CoordIndex2 κ m) => E (α.1, Fin.rev α.2) o := by
    have h := Locality.nondegenerate_comp_equiv hE.1 (Equiv.arrowCongr σ (Equiv.refl (ZMod ((P : ℕ) ^ sc.n))))
    convert h using 1
    funext o α
    simp [hσ, Equiv.arrowCongr, Fin.revPerm]
    rfl
  have hNondegAll : ∀ α, Uniform2 (E α) := fun α => (nondegenerate_family_iff.1 hE.1).1 α
  have hNondegAll4 : ∀ α : CoordIndex2 κ m, IsApproximateReduction τ' (E (α.1, Fin.rev α.2)) (lift2 fun o => revModVector (B o) α) := fun α =>
    ⟨hNondegAll _, (hE.2 (α.1, Fin.rev α.2)).trans hτ'⟩
  have hd := hP _ hNondegAll4
  obtain ⟨𝒦, hKFamily, hmem, hIn⟩ := exists_set_in_fixed_polar_containing_evals (w := w) h7 (J 0).toBoundedStep hShiftNondeg
  have auxiliaryBlockCompatibility := boxSum_reindex_rev_eq h7 (J 0).toBoundedStep E hNondegAll hKFamily hmem
  have hcone : (coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) • w.cone2 P sc.n a
      (E (α.1, Fin.rev α.2))) =
      (w.core P).shiftIncrement (coneSum Finset.univ fun α : CoordIndex2 κ m => ((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) •
        layeredDigitSum (w.sys P h7) sc.n a (E (α.1, Fin.rev α.2))) := by
    rw [Core.shift_finsetBoxSum]
    refine finsetBoxSum_congr fun α _ => ?_
    rw [Core.pushforward_smul]
    simp only [Setup2.cone2, h7, ↓reduceDIte]
  refine ⟨?_, ?_⟩
  · rw [auxiliaryBlockCompatibility, ← hcone]
    exact hd
  · rw [auxiliaryBlockCompatibility]
    exact InFixedPolar.mean2 (hIn _ (hKFamily.finsetBoxSum_mem fun α _ => hKFamily.smul _ _ (hmem α)))

end Branching

private theorem one_le_Y2 (sc : InfiniteDepthScaling) : 1 ≤ sc.Y := by
  obtain ⟨P₀, hP₀⟩ : sc.ω.S.Nonempty :=
    Finset.nonempty_of_sum_ne_zero (by rw [sc.ω.weightSum3]; norm_num)
  have h1 := (sc.bounded2 P₀ hP₀).2
  have h2 : (7 : ℝ) ≤ (P₀ : ℕ) := by exact_mod_cast sc.ω.primeGe P₀ hP₀
  linarith


theorem exists_dominated_moduli_filter : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.VanishingWeights sc (Q i) a) (B : SampleDomain → ResidueBox (κ := κ) Q), Uniform2 B →
      sc.ω.ForMostGoodPrimes (1 / 16) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n)),
        Bounds5 sc.τ E (fun α o => ((B o α).val : ℤ)) → ∀ v : Fin 3,
        dist (w.A.restrictValue P ((placeModFamily (κ := κ) J (nodeOfIndex2 v)).Y B))
            ((w.core P).shiftIncrement (coneSum Finset.univ fun k : Fin κ =>
              nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (nodeOfIndex2 v))) ≤ PrimePowerApproximation.lowDigitSum sc 2 ∧
          (coneSum Finset.univ fun k : Fin κ =>
              nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (nodeOfIndex2 v)).mean2 = 0 := by
  refine ⟨20, ?_⟩
  intro w sc g hScaleBounds Θ hΘ hThetaPowLeT κ m hm1 hMLeTheta hKappaLeTheta Q _ hF _ a J B hB
  classical
  have hT := sc.hundred_le_T
  have hTLeG := sc.threshold_le_half
  have hTPos : 0 < sc.T := by linarith
  have he0 := sc.tPowInvPos
  have hELeInvTPow : sc.e ≤ (sc.T ^ 20)⁻¹ := hScaleBounds.width_params_exist.1.1
  have hInvBetaLeTau : g.β⁻¹ ≤ sc.τ := hScaleBounds.width_params_exist.1.2
  have hTauPos := sc.tauPos
  have hBetaPos := g.betaPos
  have hThetaLeT : Θ ≤ sc.T := (le_self_pow₀ (by linarith : (1 : ℝ) ≤ Θ) (by norm_num : (20 : ℕ) ≠ 0)).trans hThetaPowLeT
  have hMLeT : (m : ℝ) ≤ sc.T := hMLeTheta.trans hThetaLeT
  have hKappaLeT : (κ : ℝ) ≤ sc.T := hKappaLeTheta.trans hThetaLeT
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) = κ * (m + 1) := by simp [CoordIndex2]
  have hKappaNonneg : (0 : ℝ) ≤ κ := by positivity
  have hN2 : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ 2 * sc.T ^ 2 := by
    rw [hcard]
    have : (m : ℝ) + 1 ≤ 2 * sc.T := by linarith
    have := mul_le_mul hKappaLeT this (by positivity) hTPos.le
    nlinarith
  have hCardAddOneLeGSq : (Fintype.card (CoordIndex2 κ m) : ℝ) + 1 ≤ 3 * sc.G ^ 2 := by
    have : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ hTPos.le hTLeG 2
    nlinarith
  have hMLeG : (m : ℝ) ≤ sc.G := hMLeT.trans hTLeG
  have hTMulInvTPowLeOne : sc.T * (sc.T ^ 20)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_self_pow₀ (by linarith) (by norm_num)
  have hMMulELeOne : (m : ℝ) * sc.e ≤ 1 :=
    (mul_le_mul hMLeT hELeInvTPow he0.le hTPos.le).trans hTMulInvTPowLeOne
  have hScaleEstimate := scaled_tolerance_le hT he0.le hELeInvTPow hTauPos.le sc.tauBound2 hMLeT
  set τ' : ℝ := (sc.T ^ 40)⁻¹ with hTauDef
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hττ' : sc.τ ≤ τ' := by nlinarith
  have hτ1 : 2 * τ' ≤ 1 := by
    have : (100 : ℝ) ≤ sc.T ^ 40 := hT.trans (le_self_pow₀ (by linarith) (by norm_num))
    have : τ' ≤ 100⁻¹ := by rw [hTauDef]; exact inv_anti₀ (by norm_num) this
    linarith
  set K : ℝ := (g.β * sc.T) ^ 20 with hKEq
  have hK0 : 0 < K := by positivity
  have hTauLeOne : sc.τ ≤ 1 := by linarith
  have hOneDivKLeTau : 1 / K ≤ sc.τ := by
    have h1 : sc.τ⁻¹ ≤ g.β := (inv_le_comm₀ hBetaPos hTauPos).1 hInvBetaLeTau
    have h2 : 1 ≤ sc.τ⁻¹ := (one_le_inv₀ hTauPos).2 hTauLeOne
    have h3 : g.β ≤ g.β * sc.T := le_mul_of_one_le_right hBetaPos.le (by linarith)
    have h4 : g.β * sc.T ≤ K := le_self_pow₀ (by linarith) (by norm_num)
    rw [one_div]
    exact (inv_le_comm₀ hK0 hTauPos).2 (by linarith)
  have hY := one_le_Y2 sc
  have hTwoDivQLeTauDivFive : ∀ i, 2 / (Q i : ℝ) ≤ sc.τ / 5 := by
    intro i
    have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
    have h1 := (J i).hat
    have h2 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ hY
    rw [div_le_div_iff₀ hQ (by norm_num)]
    linarith
  have hTauLe10 : ∀ i : Fin (m + 1), (m + 1) * sc.τ + (2 / K + 2 / Q i) ≤ τ' := by
    intro i
    have a1 : 2 / K ≤ 2 * sc.τ := by
      have : 2 / K = 2 * (1 / K) := by ring
      rw [this]; linarith
    have a2 := hTwoDivQLeTauDivFive i
    nlinarith
  have hwt : ∀ α : CoordIndex2 κ m, (((m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) : ℝ≥0) : ℝ) ≤ m := fun α => by
    exact_mod_cast (tsub_le_self : (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0) ≤ m)
  have hShiftedNondegenerate : ∀ b : ℤ, ∀ α : CoordIndex2 κ m, Uniform2 fun o => binomialShift b (B o) α := fun b α =>
    (nondegenerate_family_iff.1 (Locality.nondegenerate_comp_equiv hB (Equiv.ofBijective _ (binomial_shear_bijective (κ := κ) (Q := Q) b)))).1 α
  have hBaseNondegenerate : ∀ α : CoordIndex2 κ m, Uniform2 fun o => revModVector (B o) α := fun α =>
    (nondegenerate_family_iff.1 (Locality.nondegenerate_comp_equiv hB (Equiv.ofBijective _ (revModVector_bijective (κ := κ) (Q := Q))))).1 α
  have M0 := weighted_approximation_error_le (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => binomialShift (-1) (B o) α)
    (hShiftedNondegenerate (-1)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 hCardAddOneLeGSq hMLeG hMMulELeOne
  have hShiftedErrorNegTwo := weighted_approximation_error_le (w := w) hm1 (q := fun α => Q α.2) (fun α => J α.2) (fun α o => binomialShift (-2) (B o) α)
    (hShiftedNondegenerate (-2)) (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 hCardAddOneLeGSq hMLeG hMMulELeOne
  have M2 := weighted_approximation_error_le (w := w) hm1 (q := fun α => Q (Fin.rev α.2)) (fun α => J (Fin.rev α.2))
    (fun α o => revModVector (B o) α) hBaseNondegenerate (fun α => (m : ℝ≥0) - ((α.2 : ℕ) : ℝ≥0)) hwt hττ' hτ1 hCardAddOneLeGSq hMLeG hMMulELeOne
  have hCardAddOneMulE : ((Fintype.card (CoordIndex2 κ m) : ℝ) + 1) * sc.e ≤ 1 / 48 := by
    have hTPowEighteenLower : (144 : ℝ) ≤ sc.T ^ 18 := by
      have : (100 : ℝ) ^ 18 ≤ sc.T ^ 18 := pow_le_pow_left₀ (by norm_num) hT 18
      have : (144 : ℝ) ≤ 100 ^ 18 := by norm_num
      linarith
    calc ((Fintype.card (CoordIndex2 κ m) : ℝ) + 1) * sc.e ≤ (3 * sc.T ^ 2) * (sc.T ^ 20)⁻¹ :=
          mul_le_mul (by nlinarith) hELeInvTPow he0.le (by positivity)
      _ = 3 / sc.T ^ 18 := by field_simp
      _ ≤ 1 / 48 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hSqrtTermNonneg : 0 ≤ hKBound6 (2 * τ') sc.T := Real.sqrt_nonneg _
  have hCardScaleEstimate := error_sum_le_rpow hT he0.le hELeInvTPow hN2 hm0 hMLeT hSqrtTermNonneg (hk_bound_le_inv_pow_nine hT)
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω M0 hShiftedErrorNegTwo) M2) (by linarith) ?_
  rintro P _ ⟨⟨h0, h1⟩, h2⟩ h7 E hE v
  fin_cases v
  · have h := dominated_stack_aux_bound (w := w) h7 J hB hK0 hF (b := -1) (by norm_num) hTauLe10 h0 E hE
    exact ⟨h.1.trans hCardScaleEstimate, h.2⟩
  · have h := dominated_stack_aux_bound (w := w) h7 J hB hK0 hF (b := -2) (by norm_num) hTauLe10 h1 E hE
    exact ⟨h.1.trans hCardScaleEstimate, h.2⟩
  · have h := dominated_stack_aux_fixed (w := w) h7 J hττ' h2 E hE
    exact ⟨h.1.trans hCardScaleEstimate, h.2⟩

end ZetaTheory.Filter.DominatedModuliFilter
