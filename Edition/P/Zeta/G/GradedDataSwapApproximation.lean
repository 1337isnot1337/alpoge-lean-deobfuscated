/- Reading edition
Under band approximant existence and harmonic balance, proves a swap theorem constructing
nearby graded filtration data whose fiber elements and scaled partition-element pairings
stay within explicit inverse-scale error bounds.
-/

module

public import P.Analytic.M.MeasureTheoryPublicExports
public import P.ZeroEstimates.I.IndependentDigitFamiliesAndEntropy

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.GradedDataSwap

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2

theorem swap (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ hi : ℝ, (σ' : ℝ) ≤ hi → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) →
    ∀ D : LocalModels.Data2 w.A.M (k + 1), (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = LocalModels.normalizeTrunc R (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))) →
      D.z (Fin.last k) = LocalModels.normalizeTrunc R (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) →
    ∃ D' : LocalModels.Data2 w.A.M (k + 1), D'.g = D.g ∧ (∀ u, D'.R u = R) ∧ (∀ u, w.A.isFiniteBasic (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ ((σ' : ℝ) + hi) * sc.G ^ 20) ∧
      (∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4) ∧
      dist (D'.z (Fin.last k)) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) ≤ hi * (sc.T ^ c₁)⁻¹ + 4 ∧
      ∀ u, dist (D.z u) (D'.z u) ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
  classical
  obtain ⟨baseConst, hBaseSpec⟩ := WittInputsSetup.opposite_witt_inputs hS c₁
  refine ⟨max baseConst (max c₁ 30), ?_⟩
  intro c hc w sc g hBalance hGAux Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ hScaled hCS J k ν hk hν σ' hσ' hi hLo2 hhi R
    hR1 hRLower5 hRLeGPow2 B' Z hNondegPair11 D hREq3 hDz dist_eq4
  have hc1 : baseConst ≤ c := le_trans (le_max_left _ _) hc
  have hC1Le : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h30Le : 30 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hGOne : (1 : ℝ) ≤ sc.G := by linarith
  have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hBalance.2.2.2.1
  have hTPowLeG : sc.T ^ c ≤ sc.G := by
    refine le_trans ?_ hGAux
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have hTPowLeGFourth : sc.T ^ c₁ ≤ sc.G ^ 4 :=
    le_trans (pow_le_pow_right₀ hOneLeT hC1Le) (le_trans hTPowLeG (le_self_pow₀ hGOne (by norm_num)))
  have hT30LeG : sc.T ^ 30 ≤ sc.G := le_trans (pow_le_pow_right₀ hOneLeT h30Le) hTPowLeG
  have hInvG4Le : (sc.G ^ 4)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := inv_anti₀ (by positivity) hTPowLeGFourth
  have hInvNonneg : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have hInvTPowLeOne : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hInvFourthLeOne : (sc.G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hGOne)
  have hRpowLe : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num : (1 : ℝ) / 100 ≤ 1)
    rwa [Real.rpow_one] at h
  have hSigmaNonneg : (0 : ℝ) ≤ σ' := NNReal.coe_nonneg σ'
  have hSigmaOne : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ'
  have hHiNonneg : 0 ≤ hi := le_trans hSigmaNonneg hLo2
  have hSigmaLeG2 : (σ' : ℝ) ≤ sc.G ^ 2 := by
    have h5 : (0 : ℝ) < sc.G ^ 5 := by positivity
    have h7 : sc.G ^ 2 * sc.G ^ 5 = sc.G ^ 7 := by ring
    have : (σ' : ℝ) * sc.G ^ 5 ≤ sc.G ^ 2 * sc.G ^ 5 := by linarith
    exact le_of_mul_le_mul_right this h5
  have hKLeG : (k : ℝ) ≤ sc.G := le_trans hk (le_trans hRpowLe hTLeG)
  have hKSigma : (k : ℝ) * σ' ≤ sc.G ^ 3 := by
    calc (k : ℝ) * σ' ≤ sc.G * sc.G ^ 2 := mul_le_mul hKLeG hSigmaLeG2 hSigmaNonneg (by linarith)
      _ = sc.G ^ 3 := by ring
  have hHiLe : hi ≤ sc.G ^ 3 := by linarith
  have hti : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiNonneg
  obtain ⟨hFstNondeg, hSndNondeg, hIndep⟩ := nondegenerate_pair_iff.mp hNondegPair11
  have hfo : ∀ {M : σ → ℕ} (V : SampleDomain → Box M), determinedBy (restrictLower e V) V := fun V ω ω' h => by
    show (fun x => V ω (lowerIndex e x)) = (fun x => V ω' (lowerIndex e x))
    rw [h]
  have hind : Indep (restrictLower e Z) (restrictLower e B') := hIndep.symm.mono (hfo Z) (hfo B')
  have hCardLe : Fintype.card (Pl ⊕ Rest) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
    omega
  have hLogModuliAux : ∀ {M : σ → ℕ} [∀ α, NeZero (M α)], (∀ α, Real.log (M α) ≤ sc.T / 100) →
      ∀ V : SampleDomain → Box M, Loc V → H (restrictLower e V) ≤ sc.T ^ 2 := by
    intro M _ hM V hV
    have hL : Loc (restrictLower e V) := hV.of_determined (hfo V)
    refine le_trans (ZeroEstimates.entropy_le_log_card hL) ?_
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have hLogBound : ∀ x : Pl ⊕ Rest, Real.log (M (lowerIndex e x)) ≤ sc.T / 100 := fun x => hM _
    refine le_trans (Finset.sum_le_sum fun x _ => hLogBound x) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hCardLeT : (Fintype.card (Pl ⊕ Rest) : ℝ) ≤ sc.T := by
      have h := hCS.card_le
      have h' : (Fintype.card (Pl ⊕ Rest) : ℝ) ≤ Fintype.card σ := by exact_mod_cast hCardLe
      linarith
    have hT100Nonneg : (0 : ℝ) ≤ sc.T / 100 := by positivity
    calc (Fintype.card (Pl ⊕ Rest) : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
          mul_le_mul_of_nonneg_right hCardLeT hT100Nonneg
      _ ≤ sc.T ^ 2 := by nlinarith
  have hLogNLeTHundredth : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
    intro α
    have hNPos : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hNLeQ : (N α : ℝ) ≤ Q α := by
      have h1 := hCS.alphaProductBound α
      have h2 : (N α : ℝ) ≤ N α * sc.T ^ c := le_mul_of_one_le_right hNPos.le (one_le_pow₀ hOneLeT)
      linarith
    exact le_trans (Real.log_le_log hNPos hNLeQ) (hCS.hLogQLe6 α)
  obtain ⟨hsum, hIneq⟩ := WittInputsSetup.partition_pair_add_and_approx w (restrictLower e Z) (restrictLower e B') hind.1 hind.2.1 hind hT hT30LeG
    (hLogModuliAux hLogNLeTHundredth Z hSndNondeg.1) (hLogModuliAux hCS.hLogQLe6 B' hFstNondeg.1) hi.toNNReal (by rw [hti]; exact hHiLe)
  have hRBound2 : ((hi.toNNReal : ℝ≥0) : ℝ) * (sc.G / 2 + (sc.G ^ 4)⁻¹) + 4 ≤ R := by
    rw [hti]
    have h1 : hi * (sc.G ^ 4)⁻¹ ≤ hi := mul_le_of_le_one_right hHiNonneg hInvFourthLeOne
    have h2 : 100 * hi ≤ hi * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) hHiNonneg
      linarith
    have h3 : 100 ≤ (σ' : ℝ) * sc.G := by
      have := mul_le_mul hSigmaOne (show (100 : ℝ) ≤ sc.G by linarith) (by norm_num) hSigmaNonneg
      linarith
    have h4 : hi * (sc.G / 2 + (sc.G ^ 4)⁻¹) = hi * sc.G / 2 + hi * (sc.G ^ 4)⁻¹ := by ring
    have h5 : ((σ' : ℝ) + hi) * sc.G = σ' * sc.G + hi * sc.G := by ring
    linarith
  have hHiOne : 1 ≤ hi.toNNReal := by
    rw [← NNReal.coe_le_coe, hti, NNReal.coe_one]
    linarith
  obtain ⟨regrouped, hHiLower, hHiUpper, hHiScale2, hHiEstimate, hHiConclusion⟩ := WittInputsSetup.exists_integer_step_of_path_approximation hIneq hHiOne hRBound2
  rw [hti] at hHiScale2 hHiEstimate hHiConclusion
  rw [← hsum] at hHiEstimate hHiConclusion
  have hRBound : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) + 4 ≤ R := by
    have hG4One : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ hGOne
    have h1 : (σ' : ℝ) * sc.G ^ 5 = σ' * sc.G ^ 4 * sc.G := by ring
    have h2 : 100 * ((σ' : ℝ) * sc.G ^ 4) ≤ σ' * sc.G ^ 4 * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) (by positivity : (0 : ℝ) ≤ σ' * sc.G ^ 4)
      linarith
    have h3 : (σ' : ℝ) ≤ σ' * sc.G ^ 4 := le_mul_of_one_le_right hSigmaNonneg hG4One
    have h4 : (σ' : ℝ) * (sc.T ^ c₁)⁻¹ ≤ σ' := mul_le_of_le_one_right hSigmaNonneg hInvTPowLeOne
    have h5 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) = σ' * sc.G ^ 4 + σ' * (sc.T ^ c₁)⁻¹ := by ring
    linarith
  have hfin : ∀ u : Fin k, ∃ z : w.A.M.F, LocalModels.IsIntegerStep z R ∧ w.A.isFiniteBasic z ∧ w.d.D z ≤ ((σ' : ℝ) + hi) * sc.G ^ 20 ∧
      dist z (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4 ∧
      dist (D.z u.castSucc) z ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
    intro u
    have hResult := hBaseSpec c hc1 w sc g hBalance hGAux e st m l L q₀ N Q hScaled hCS J (ν u) (hν u) (pair2 B' Z) hNondegPair11
    obtain ⟨z, hzI, hzAux, hDV, hZAux, hzEq⟩ := WittInputsSetup.exists_integer_step_of_path_approximation hResult hσ' hRBound
    refine ⟨z, hzI, hzAux, ?_, hZAux, ?_⟩
    · exact le_trans hDV (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [hDz u, dist_comm]
      have h := mul_le_mul_of_nonneg_right (show (σ' : ℝ) ≤ σ' + hi by linarith) hInvNonneg
      linarith
  choose zChoice hzf using hfin
  set z' : Fin (k + 1) → w.A.M.F := fun v => Fin.lastCases (motive := fun _ => w.A.M.F) regrouped zChoice v with hz'
  have hZLast : z' (Fin.last k) = regrouped := by simp [hz']
  have hZCast : ∀ u : Fin k, z' u.castSucc = zChoice u := fun u => by simp [hz']
  have hint : ∀ v, LocalModels.IsIntegerStep (z' v) (D.R v) := by
    intro v
    rw [hREq3 v]
    refine Fin.lastCases ?_ (fun u => ?_) v
    · rw [hZLast]; exact hHiLower
    · rw [hZCast]; exact (hzf u).1
  refine ⟨⟨D.g, D.det, D.pairwise_first_rows_independent, z', D.R, hint⟩, rfl, hREq3, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.A.isFiniteBasic (z' (Fin.last k))
      rw [hZLast]; exact hHiUpper
    · show w.A.isFiniteBasic (z' u.castSucc)
      rw [hZCast]; exact (hzf u).2.1
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.d.D (z' (Fin.last k)) ≤ _
      rw [hZLast]
      exact le_trans hHiScale2 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · show w.d.D (z' u.castSucc) ≤ _
      rw [hZCast]; exact (hzf u).2.2.1
  · intro u
    show dist (z' u.castSucc) _ ≤ _
    rw [hZCast]; exact (hzf u).2.2.2.1
  · show dist (z' (Fin.last k)) _ ≤ _
    rw [hZLast]
    have h := mul_le_mul_of_nonneg_left hInvG4Le hHiNonneg
    linarith
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show dist (D.z (Fin.last k)) (z' (Fin.last k)) ≤ _
      rw [hZLast, dist_eq4, dist_comm]
      have h1 := mul_le_mul_of_nonneg_left hInvG4Le hHiNonneg
      have h2 := mul_le_mul_of_nonneg_right (show hi ≤ (σ' : ℝ) + hi by linarith) hInvNonneg
      linarith
    · show dist (D.z u.castSucc) (z' u.castSucc) ≤ _
      rw [hZCast]; exact (hzf u).2.2.2.2

end ZetaTheory.IsAdmissibleZeta.GradedDataSwap
