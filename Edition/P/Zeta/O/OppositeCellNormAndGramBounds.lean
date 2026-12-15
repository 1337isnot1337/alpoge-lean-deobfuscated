/- Reading edition
Combines band approximation and narrow support estimates to bound opposite cell norms, and
derives lower bounds for Gram pairings from sums of component norms.
-/

module

public import P.Zeta.O.OppositeCellStability
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.PrimeCoordinates.C.ChartFiberPointProperties
public import P.PrimeCoordinates.P.PenalizedEnergyEvaluationBounds
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.OppositeCellBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

theorem generic_fiber_norm_le_sum {A : ArithmeticModel} {k : ℕ} (D : LocalModels.Data2 A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    norm2 (D.supportFiltration.eval2 p) ≤ ∑ v, norm2 (D.z v) := by
  let D' : LocalModels.Data2 A.M k :=
    { g := D.g, det := D.det, pairwise_first_rows_independent := D.pairwise_first_rows_independent, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => PrimeCoordinates.GenericFiberSampling.isIntegerStep_zero }
  have hRadiusZero : D'.degree2 = 0 := by simp [LocalModels.Data2.degree2, D']
  have hm : mass2 (A.M.Sub Unit) = 1 := PrimeCoordinates.mass_sub_eq_one A
  have hNormNonpos : norm2 (D'.supportFiltration.eval2 p).center2 ≤ 0 := by
    have h := IntegralEvaluation.norm_truncation_le (D'.supportFiltration_eval_boundedBy hp)
    rwa [hRadiusZero, Nat.cast_zero] at h
  have hFiberMeanZero : (D'.supportFiltration.eval2 p).mean2 = 0 := by
    rw [D'.supportFiltration_degree_eq_sum hp]
    simp [D', Filtration2.first_moment_eq_zero2]
  have hsq := Filtration2.normOf_truncation_sq hm (D'.supportFiltration.eval2 p)
  have h0 : norm2 (D'.supportFiltration.eval2 p) = 0 := by
    have hc0 : norm2 (D'.supportFiltration.eval2 p).center2 = 0 := le_antisymm hNormNonpos (normOf_nonneg _)
    rw [hc0, hFiberMeanZero] at hsq
    have h2 : norm2 (D'.supportFiltration.eval2 p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := LocalModels.dist_supportFiltration_eval_le D D' rfl p hp
  calc norm2 (D.supportFiltration.eval2 p) ≤ dist (D.supportFiltration.eval2 p) (D'.supportFiltration.eval2 p) + norm2 (D'.supportFiltration.eval2 p) := PrimeCoordinates.EventMeasure.norm_le_dist_add_norm _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, norm2 (D.z v) := rfl

theorem neg_sum_mul_norm_le_gram {A : ArithmeticModel} {k : ℕ} (D : LocalModels.Data2 A.M k) (s : ℤ) (x : A.M.F) :
    -((∑ v, norm2 (D.z v)) * norm2 x) ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) x := by
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  have h1 := abs_inner_le_norm_mul_norm (D.supportFiltration.eval2 ((s : ℚ), 1)) x
  have h2 := generic_fiber_norm_le_sum D hp
  have h3 := normOf_nonneg x
  have h4 : norm2 (D.supportFiltration.eval2 ((s : ℚ), 1)) * norm2 x ≤ (∑ v, norm2 (D.z v)) * norm2 x :=
    mul_le_mul_of_nonneg_right h2 h3
  have h5 := neg_abs_le (pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) x)
  linarith

theorem norm_le_of_dist_smul_le {X : Type*} [MetricSpace X] [MetricCone X] {z y : X} {a : ℝ≥0} {e₀ ε : ℝ}
    (hz : dist z (a • y) ≤ e₀) (hy : norm2 y ≤ ε) : norm2 z ≤ e₀ + a * ε := by
  have h1 := PrimeCoordinates.EventMeasure.norm_le_dist_add_norm z (a • y)
  rw [normOf_smul] at h1
  have h2 : (a : ℝ) * norm2 y ≤ a * ε := mul_le_mul_of_nonneg_left hy a.2
  linarith


theorem profiles_zero_of_cubic_gap {c : ℕ} (hc : 1 ≤ c) {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} (hSizeLe17 : ScaleConditions2 c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) {Pl Rest σ : Type} [Fintype σ] {e : PairDecomposition Pl Rest σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (hC : LevelInductionData c sc g e st m l L q₀ N Q H)
    {lo hi : ℝ} (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) {σ' : ℝ}
    (hSigmaLeLo : σ' ≤ lo) (hEventually17 : sc.G ^ 3 < (σ' + hi) * sc.G + 3) : ∀ α j μ, st α j μ = 0 := by
  intro α j μ
  by_contra hNonzero
  obtain ⟨i, hi', hμ⟩ := hC.supp α j μ hNonzero
  obtain ⟨hlo, hUpper⟩ := hs α j μ hNonzero
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hβ : sc.T ^ c ≤ g.β := hSizeLe17.2.2.2.1
  have hExpKEtaLeT : Real.exp (g.K * g.η) ≤ sc.T := hSizeLe17.2.2.1
  have hOneLeTPow2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
  have hOneLeBeta : 1 ≤ g.β := hOneLeTPow2.trans hβ
  have hISuccLeK : ((i : ℝ) + 1) ≤ g.K := by
    have h1 := (Finset.mem_Ico.1 hi').2
    have h2 := hC.parameter_bounds
    have : i + 1 ≤ g.K := by omega
    exact_mod_cast this
  have hμB : μ ≤ g.β * sc.T := by
    have h1 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.2
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hISuccLeK g.etaPos.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T :=
      mul_le_mul_of_nonneg_left (h2.trans hExpKEtaLeT) g.betaPos.le
    linarith
  set B := g.β * sc.T with hB
  have hHundredLeB : 100 ≤ B := by nlinarith
  have hBLeG : B ≤ sc.G := (le_self_pow₀ (by linarith) (by omega)).trans hG
  have hHundredLeG : 100 ≤ sc.G := by linarith
  have hsum : σ' + hi ≤ 3 * sc.G := by linarith
  have h1 : (σ' + hi) * sc.G ≤ 3 * sc.G * sc.G := mul_le_mul_of_nonneg_right hsum (by linarith)
  have h2 : 3 * sc.G * sc.G + 3 ≤ sc.G ^ 3 := by
    have hHundredMulSqLeCube : 100 * (sc.G * sc.G) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul_of_nonneg_right hHundredLeG (mul_nonneg (by linarith) (by linarith))
    have hOneLeGSq : 1 ≤ sc.G * sc.G := by nlinarith
    have : sc.G ^ 3 = sc.G * (sc.G * sc.G) := by ring
    rw [this]
    nlinarith
  linarith

theorem four_quantities_zero_of_profiles_zero {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ]
    (e : PairDecomposition Pl Rest σ) (n : ℕ) {st : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α j μ, st α j μ = 0) :
    totalSelfEnergy n st = 0 ∧ levelMassDrop e n st = 0 ∧ upperTotalWeight e n st = 0 ∧ lowerTotalWeight e n st = 0 := by
  have hst : st = fun _ _ _ => 0 := by
    funext α j μ
    exact h α j μ
  subst hst
  simp [totalSelfEnergy, levelMassDrop, upperTotalWeight, lowerTotalWeight, crossEnergy, totalProfileMass, totalWeight5]

theorem opposite_cell_zero_of_is_empty {w : ZeroEstimates.Setup2} {Pl Rest σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (e : PairDecomposition Pl Rest σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, StructuralData w (ZMod (Q α)))
    (u : ℤ) (Z : SampleDomain → Box N) : (gradedComponent e J u N).Y Z = 0 := by
  have hQ : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
  show StructuralData.hProjNormSq _ Z = 0
  unfold StructuralData.hProjNormSq
  split_ifs with h
  · have h1 : (fun o => (pair2 h.choose Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
      funext o
      exact Subsingleton.elim _ _
    have hy : (TransferCertificate.reweight 1 Prod.fst (TransferCertificate.comap2 (fun V : Box Q × Box N => liftAdd V.1 V.2) shiftAdd_isBalanced
        (shearedFamily e J u))).Y (pair2 h.choose Z) = 0 := by
      show (TransferCertificate.comap2 (fun V : Box Q × Box N => liftAdd V.1 V.2) shiftAdd_isBalanced (shearedFamily e J u)).Y (pair2 h.choose Z) ⊞₂
        (1 : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => (pair2 h.choose Z o).1) = 0
      rw [h1, partitionElement_const, MetricCone.smul_zero2, box_zero]
      show StructuralData.lowerProfile J _ = 0
      simp [StructuralData.lowerProfile, coneSum, Finset.univ_eq_empty]
    rw [hy]
    exact EventMeasure.stabilizer_proj_eq_of_fixed2 (TransferCertificate.zero_fixedByStabilizer2 Z)
  · rfl

theorem partition_norm_le_of_log_card_box (w : ZeroEstimates.Setup2) {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Z : SampleDomain → Box N} (hDataZ : Uniform2 Z) {Γ : Type} (f : Box N → Γ) {T : ℝ} (hTPos4 : 0 ≤ T)
    (hT : Real.log (Fintype.card (Box N)) ≤ T ^ 2) : norm2 (partitionValue w.A.toEquivariantModel fun o => f (Z o)) ≤ T := by
  have hL : Loc Z := hDataZ.1
  have hFZLoc : Loc fun o => f (Z o) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have hFZDependsOnZ : determinedBy (fun o => f (Z o)) Z := fun o o' h => by simp only [h]
  have h2 := gram_partitionElement_of_coarser (W := w.A.toEquivariantModel) hL hFZDependsOnZ
  have h1 := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hFZLoc
  have h3 := normFromZero_partitionElement_sq (W := w.A.toEquivariantModel) hL
  have hcs := abs_inner_le_norm_mul_norm (partitionValue w.A.toEquivariantModel Z) (partitionValue w.A.toEquivariantModel fun o => f (Z o))
  have hPartitionNormLe : norm2 (partitionValue w.A.toEquivariantModel fun o => f (Z o)) ≤ norm2 (partitionValue w.A.toEquivariantModel Z) := by
    rcases (normOf_nonneg (partitionValue w.A.toEquivariantModel fun o => f (Z o))).eq_or_lt with h | h
    · rw [← h]; exact normOf_nonneg _
    · nlinarith [le_abs_self (pairing2 (partitionValue w.A.toEquivariantModel Z) (partitionValue w.A.toEquivariantModel fun o => f (Z o))),
        normOf_nonneg (partitionValue w.A.toEquivariantModel Z)]
  have h4 : norm2 (partitionValue w.A.toEquivariantModel Z) ^ 2 ≤ T ^ 2 := by rw [h3, hDataZ.H]; exact hT
  have h5 : norm2 (partitionValue w.A.toEquivariantModel Z) ≤ T :=
    (pow_le_pow_iff_left₀ (normOf_nonneg _) hTPos4 two_ne_zero).1 h4
  linarith

theorem weighted_sum_mul_le {k e₀ σ' hi T x ε₀ b S A : ℝ} (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ')
    (hT : 100 ≤ T) (hε : ε₀ * T = A) (hkAux4 : ε₀ ≤ 1) (hx0 : 0 ≤ x) (hNormLeEps : x ≤ ε₀) (hxb : x ≤ b)
    (hHiPos : 0 ≤ hi) (hFourHiLe4 : 4 * hi ≤ k * σ') (hS : S ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    S * x ≤ (k + 1) * e₀ * b + k * σ' * A := by
  have hε0 : 0 ≤ ε₀ := hx0.trans hNormLeEps
  have hKSigmaNonneg : 0 ≤ k * σ' := mul_nonneg hk hσ
  have h1 : S * x ≤ (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x := mul_le_mul_of_nonneg_right hS hx0
  have h2 : (k + 1) * e₀ * x ≤ (k + 1) * e₀ * b := mul_le_mul_of_nonneg_left hxb (by positivity)
  have h3 : k * σ' * ε₀ * x ≤ k * σ' * ε₀ * ε₀ := mul_le_mul_of_nonneg_left hNormLeEps (mul_nonneg hKSigmaNonneg hε0)
  have h4 : k * σ' * ε₀ * ε₀ ≤ k * σ' * ε₀ := by
    have := mul_le_mul_of_nonneg_left hkAux4 (mul_nonneg hKSigmaNonneg hε0)
    linarith
  have h5 : 100 * ε₀ ≤ A := by rw [← hε]; nlinarith
  have hKSigmaEpsLe : k * σ' * ε₀ ≤ k * σ' * A := by
    have := mul_le_mul_of_nonneg_left (show ε₀ ≤ A by linarith) hKSigmaNonneg
    linarith
  have h7 : hi * T * x ≤ hi * A := by
    rw [← hε]
    have := mul_le_mul_of_nonneg_left hNormLeEps (mul_nonneg hHiPos (by linarith : (0 : ℝ) ≤ T))
    nlinarith
  have hHiALeQuarter : hi * A ≤ k * σ' * A / 4 := by
    have hA : 0 ≤ A := by rw [← hε]; nlinarith
    nlinarith
  have hProductLeU : (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x =
      (k + 1) * e₀ * x + k * σ' * ε₀ * x + hi * T * x := by ring
  nlinarith

theorem opposite_cell_and_partition_bounds (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (σ' : ℝ), σ' ≤ lo →
    sc.G ^ 3 < (σ' + hi) * sc.G + 3 → ∀ (Z : SampleDomain → Box N), Uniform2 Z →
      (∀ α j μ, st α j μ = 0) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ≤ c * Θ ^ 2 * √(Fintype.card σ : ℝ)) ∧
      (∀ {Γ : Type} (f : Box N → Γ), norm2 (partitionValue w.A.toEquivariantModel fun o => f (Z o)) ≤ sc.T) := by
  obtain ⟨lowerBound, hL⟩ := oppositeCell_stable_under_modulus_change hS (2 * c₁ + 2)
  refine ⟨max lowerBound 1, le_max_right _ _, ?_⟩
  intro c hc w sc g hSizeLe17 hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi Θ hTheta J σ' hSigmaLeLo hEventually17 Z hZ
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : lowerBound ≤ c := (le_max_left _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hScaleBound := profiles_zero_of_cubic_gap hc1 hSizeLe17 hG hC hs hhi hSigmaLeLo hEventually17
  have hsq := (four_quantities_zero_of_profiles_zero e sc.n hScaleBound).1
  have hkAux4 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hε : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro u hu
    have h2 := (hL c hc0 w sc g hSizeLe17 hG e st m l L q₀ N Q H hC J u hu).2.1 Z hZ
    rw [hsq, sub_zero] at h2
    have h3 : norm2 ((gradedComponent e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u N).Y Z) ^ 2 ≤ ((sc.T ^ (c₁ + 1))⁻¹) ^ 2 := by
      have h4 := (le_abs_self _).trans h2
      rw [inv_pow, ← pow_mul]
      have h5 : (c₁ + 1) * 2 = 2 * c₁ + 2 := by ring
      rw [h5]
      exact h4
    exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity) two_ne_zero).1 h3
  refine ⟨hScaleBound, hε, ?_, ?_⟩
  · intro u hu
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [opposite_cell_zero_of_is_empty]
      simp
    · obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α))
      have hTLePow : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
      have hQ : sc.T ≤ Q α := by
        have h1 := hC.alphaProductBound α
        have h2 : sc.T ^ c ≤ (N α : ℝ) * sc.T ^ c := le_mul_of_one_le_left (by positivity) hN1
        linarith
      have hProductLeU : Real.exp 1 ≤ Q α := by
        have := Real.exp_one_lt_d9
        linarith
      have hOneLeTheta : 1 ≤ Θ := by
        have h1 : Real.log (Real.exp 1) ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos 1) hProductLeU
        rw [Real.log_exp] at h1
        exact h1.trans (hTheta α)
      have hM1 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hpos)
      have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have hOneLeThetaSq : 1 ≤ Θ ^ 2 := one_le_pow₀ hOneLeTheta
      have h1 : 1 ≤ (c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcR hOneLeThetaSq) hM1
      exact (hε u hu).trans (hkAux4.trans h1)
  · intro Γ f
    refine partition_norm_le_of_log_card_box w hZ f (by linarith) ?_
    have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
      simp only [WeightedStepFiberCompatibility.Box, Fintype.card_pi, ZMod.card]
      push_cast
      rfl
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
    have hOneLeTPow : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have hLogNLeTHundredth : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
      intro α
      have hNPos : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
      have h1 := hC.alphaProductBound α
      have h2 : (N α : ℝ) ≤ Q α := by nlinarith
      exact (Real.log_le_log hNPos h2).trans (hC.hLogQLe6 α)
    have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hLogNLeTHundredth α
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hM : (Fintype.card σ : ℝ) ≤ sc.T := by
      have h1 := hC.card_le
      have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith

theorem generic_fiber_gram_lower_bound {A' : ArithmeticModel} {n : ℕ} (D : LocalModels.Data2 A'.M n) (s : ℤ) (y : A'.M.F) {k e₀ σ' hi T ε₀ b A : ℝ}
    (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ') (hT : 100 ≤ T) (hε : ε₀ * T = A) (hkAux4 : ε₀ ≤ 1)
    (hNormLeEps : norm2 y ≤ ε₀) (hxb : norm2 y ≤ b) (hHiPos : 0 ≤ hi) (hFourHiLe4 : 4 * hi ≤ k * σ')
    (hS : ∑ v, norm2 (D.z v) ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    -((k + 1) * e₀ * b + k * σ' * A) ≤ pairing2 (D.supportFiltration.eval2 ((s : ℚ), 1)) y := by
  have h1 := weighted_sum_mul_le hk he₀ hσ hT hε hkAux4 (normOf_nonneg y) hNormLeEps hxb hHiPos hFourHiLe4 hS
  have h2 := neg_sum_mul_norm_le_gram D s y
  linarith

theorem inv_pow_succ_mul_self {T : ℝ} (hT : 0 < T) (c₁ : ℕ) : (T ^ (c₁ + 1))⁻¹ * T = (T ^ c₁)⁻¹ := by
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]

end ZetaTheory.OppositeCellBounds
