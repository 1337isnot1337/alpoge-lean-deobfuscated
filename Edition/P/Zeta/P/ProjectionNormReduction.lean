/- Reading edition
This module proves `proj_norm_reduction_most_primes`. Assume
`PrimePowerApproximation.isAdmissible2 sc`, `(sc.G * sc.T) ^ 280 ≤ sc.ω.Λ`, `Uniform2 X`,
`x.mean2 = 0`, `Invariant2 X x`, `o ≤ sc.T ^ (-(1 / 2 : ℝ))`, and
`w.PathApproximation x sc.G sc.G o`. Then
`sc.ω.ForMostGoodPrimes (PrimePowerApproximation.lowDigitSum sc 1)` holds for the primes `P`
at which `norm2 (fixedProj (w.A.restrictValue P x)) ≤ 4 * o + PrimePowerApproximation.lowDigitSum sc 1`.
This is a one-sided upper bound, not preservation of the projected norm. Supporting private
results approximate box sums and box averages by rational elements and control their
reductions at most good primes. Warning: `hShiftLift2` binds threshold inequalities, with
no shift and no lift. Warning: `PrimePowerApproximation.lowDigitSum` is a reciprocal power
of `sc.T`, not a sum of digits. Warning: `hCoeffDvd` binds a defining equation, with no
coefficient and no divisibility.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.ZeroEstimates.P.ProjectionApproximationAcrossPrimes
public import P.ZeroEstimates.P.PathApproximationBoxSumsAndReductions
public import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.F.FiniteStabilizerProjectionSampling
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.Auxiliary.F.FiltrationDiscretizationEstimates
public import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
public import P.Zeta.S.ScalingParameterBudget

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.ProjectionNormReduction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling}

private theorem norm_from_zero_le_add_dist {X : Type} [MetricSpace X] [MetricCone X] (a b : X) : norm2 a ≤ norm2 b + dist a b := by
  unfold norm2
  linarith [dist_triangle a b 0]

private theorem exists_rat_approx_box_add2 (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {p u : w.A.M.F} {R R' B B' δ S : ℝ}
    (hp : IsRat w.d p R B) (hu : IsRat w.d u R' B') (hδ : 0 < δ) (hS : R + 2 * δ ≤ S) (hS' : R' + 2 * δ ≤ S) :
    ∃ v, IsRat w.d v (R + R' + 8 * δ) (B + B' + 2000 * S * (2 * S / δ)) ∧ dist v (p ⊞₂ u) ≤ 8 * δ ∧
      ω.ForMostGoodPrimes ((B + B' + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ)) fun P =>
        dist (w.A.restrictValue P v) (w.A.restrictValue P p ⊞₂ w.A.restrictValue P u) ≤ 9 * δ := by
  have hm := mass_sub_eq_one w.A
  have hSizeNonneg : 0 ≤ R := hp.range.radius_nonneg2 hm
  have hS0 : 0 < S := by linarith
  obtain ⟨y', z', hy', hz', hfin, hrange, hD, hRangeAux⟩ :=
    w.exists_box_sum_approx (x := p) (x' := u) ⟨p, hp, (dist_self p).le⟩ ⟨u, hu, (dist_self u).le⟩ hδ hS hS'
  have hDegY := Filtration2.abs_degree_sub_le_dist hm y' p
  have hDegZ := Filtration2.abs_degree_sub_le_dist hm z' u
  rw [hp.mean, sub_zero] at hDegY
  rw [hu.mean, sub_zero] at hDegZ
  have hMeanBound : |(y' ⊞₂ z').mean2| ≤ 4 * δ := by
    rw [Filtration2.degree_box]
    have := abs_add_le y'.mean2 z'.mean2
    linarith
  have hc := ForwardStep.dist_centered_eq_abs_first_moment (y' ⊞₂ z')
  have hBoxDist := MetricCone.dist_box_eq_of_compatible y' z' p u
  refine ⟨(y' ⊞₂ z').center2, ?_, ?_, ?_⟩
  · refine (IsRat.center2 w.additionLawsExistIff hfin hrange).mono ?_ hD
    linarith
  · linarith [dist_triangle (y' ⊞₂ z').center2 (y' ⊞₂ z') (p ⊞₂ u)]
  · have hK : 0 < δ ^ 2 / (8 * S) := by positivity
    refine PrimeWeights2.ForMostGoodPrimes.mono ω (hRangeAux ω _ hK) le_rfl ?_
    rintro P - ⟨h1, -⟩
    have hsq : 8 * S * (δ ^ 2 / (8 * S)) = δ ^ 2 := by field_simp
    rw [hsq] at h1
    have hReduceBox : dist (w.A.restrictValue P (y' ⊞₂ z')) (w.A.restrictValue P y' ⊞₂ w.A.restrictValue P z') ≤ δ := by
      nlinarith [dist_nonneg (x := w.A.restrictValue P (y' ⊞₂ z')) (y := w.A.restrictValue P y' ⊞₂ w.A.restrictValue P z')]
    have r1 := lipschitz_reduce P (y' ⊞₂ z').center2 (y' ⊞₂ z')
    have r2 := lipschitz_reduce P y' p
    have hReduceZ := lipschitz_reduce P z' u
    have hReducedBoxDist := MetricCone.dist_box_eq_of_compatible (w.A.restrictValue P y') (w.A.restrictValue P z') (w.A.restrictValue P p) (w.A.restrictValue P u)
    linarith [dist_triangle4 (w.A.restrictValue P (y' ⊞₂ z').center2) (w.A.restrictValue P (y' ⊞₂ z'))
      (w.A.restrictValue P y' ⊞₂ w.A.restrictValue P z') (w.A.restrictValue P p ⊞₂ w.A.restrictValue P u)]

private theorem partial_sum_rational_approx (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {N : ℕ} {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ∀ j ≤ N, ∃ p, IsRat w.d p (j * (R + 8 * δ)) (j * (R + 2000 * S * (2 * S / δ))) ∧
      dist p (PrimeCoordinates.boxSum u j) ≤ j * (8 * δ) ∧
      ω.ForMostGoodPrimes (j * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
        dist (w.A.restrictValue P p) (PrimeCoordinates.boxSum (fun i => w.A.restrictValue P (u i)) j) ≤ j * (9 * δ) := by
  have hm := mass_sub_eq_one w.A
  have hDeltaNonneg : 0 ≤ δ := hδ.le
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨0, ?_, ?_, ?_⟩
    · simpa using IsRat.topPath w.additionLawsExistIff
    · simp [PrimeCoordinates.boxSum]
    · simpa [PrimeCoordinates.boxSum] using
        PrimeWeights2.for_most_good_primes_of_forall_mem ω (Q := fun P => dist (w.A.restrictValue P 0) 0 ≤ 0) fun P _ => dist_reduceFiltration_zero_le P
  | succ j ih =>
    intro hj
    obtain ⟨p, hp, hd, hmo⟩ := ih (by omega)
    have hjLtN : j < N := by omega
    have hSizeNonneg : 0 ≤ R := (hu j hjLtN).range.radius_nonneg2 hm
    have hSuccLeN : ((j : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hjLtN
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hS1 : j * (R + 8 * δ) + 2 * δ ≤ S := by nlinarith
    have hS2 : R + 2 * δ ≤ S := by nlinarith
    have hS0 : 0 < S := by linarith
    obtain ⟨v, hWitness, hvAux, hvm⟩ := exists_rat_approx_box_add2 w ω hp (hu j hjLtN) hδ hS1 hS2
    set H := R + 2000 * S * (2 * S / δ) with hH
    have hHNonneg : 0 ≤ H := by positivity
    have hRatePos : 0 < δ ^ 2 / (8 * S) * ω.Λ := mul_pos (by positivity) ω.lambda_pos2
    refine ⟨v, hWitness.mono (by push_cast; nlinarith) (by push_cast; nlinarith), ?_, ?_⟩
    · have e : PrimeCoordinates.boxSum u (j + 1) = PrimeCoordinates.boxSum u j ⊞₂ u j := rfl
      rw [e]
      have := MetricCone.dist_box_eq_of_compatible p (u j) (PrimeCoordinates.boxSum u j) (u j)
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle v (p ⊞₂ u j) (PrimeCoordinates.boxSum u j ⊞₂ u j)]
    · have hShiftLift2 : j * H + R + 2000 * S * (2 * S / δ) ≤ N * H := by nlinarith
      have hStepBound : (j * H + R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ) ≤
          N * H / (δ ^ 2 / (8 * S) * ω.Λ) := div_le_div_of_nonneg_right hShiftLift2 hRatePos.le
      refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω hmo hvm) (by push_cast; nlinarith) ?_
      rintro P - ⟨h1, h2⟩
      have e : PrimeCoordinates.boxSum (fun i => w.A.restrictValue P (u i)) (j + 1)  =
          PrimeCoordinates.boxSum (fun i => w.A.restrictValue P (u i)) j ⊞₂ w.A.restrictValue P (u j) := rfl
      rw [e]
      have := MetricCone.dist_box_eq_of_compatible (w.A.restrictValue P p) (w.A.restrictValue P (u j)) (PrimeCoordinates.boxSum (fun i => w.A.restrictValue P (u i)) j)
        (w.A.restrictValue P (u j))
      rw [dist_self] at this
      push_cast
      linarith [dist_triangle (w.A.restrictValue P v) (w.A.restrictValue P p ⊞₂ w.A.restrictValue P (u j))
        (PrimeCoordinates.boxSum (fun i => w.A.restrictValue P (u i)) j ⊞₂ w.A.restrictValue P (u j))]

private theorem average_norm_reduction_most_primes (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {N : ℕ} (hN : 0 < N) {u : ℕ → w.A.M.F} {R δ S : ℝ}
    (hu : ∀ i < N, IsRat w.d (u i) R R) (hδ : 0 < δ) (hS : N * (R + 8 * δ) + R + 2 * δ ≤ S) :
    ω.ForMostGoodPrimes (N * (N * (R + 2000 * S * (2 * S / δ)) / (δ ^ 2 / (8 * S) * ω.Λ))) fun P =>
      norm2 (boxAverage (fun i => w.A.restrictValue P (u i)) N) ≤ norm2 (boxAverage u N) + 17 * δ := by
  obtain ⟨p, -, hpd, hpAux⟩ := partial_sum_rational_approx w ω hu hδ hS N le_rfl
  refine PrimeWeights2.ForMostGoodPrimes.mono ω hpAux le_rfl ?_
  rintro P - h
  have hNPos2 : (0 : ℝ) < N := by exact_mod_cast hN
  have e1 : norm2 (boxAverage (fun i => w.A.restrictValue P (u i)) N) =
      (N : ℝ)⁻¹ * norm2 (PrimeCoordinates.boxSum (fun i => w.A.restrictValue P (u i)) N) := by
    unfold boxAverage; rw [normOf_smul]; simp
  have e2 : norm2 (boxAverage u N) = (N : ℝ)⁻¹ * norm2 (PrimeCoordinates.boxSum u N) := by
    unfold boxAverage; rw [normOf_smul]; simp
  have a1 := norm_from_zero_le_add_dist (PrimeCoordinates.boxSum (fun i => w.A.restrictValue P (u i)) N) (w.A.restrictValue P p)
  have a2 := norm_from_zero_le_add_dist p (PrimeCoordinates.boxSum u N)
  rw [(degree_reduce P p).2] at a1
  rw [dist_comm] at a1
  have hb : norm2 (PrimeCoordinates.boxSum (fun i => w.A.restrictValue P (u i)) N) ≤ norm2 (PrimeCoordinates.boxSum u N) + N * (17 * δ) := by
    linarith
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left hb (inv_nonneg.2 hNPos2.le)
  rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hNPos2.ne', one_mul] at this
  exact this

private theorem exists_rat_box_average_approx_fixed_proj (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {v : w.A.M.F} {R B : ℝ} (hWitness : IsRat w.d v R B)
    {N : ℕ} (hN : 0 < N) {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ u : ℕ → w.A.M.F, (∀ i < N, IsRat w.d (u i) R B) ∧ dist (boxAverage u N) (fixedProj v) ≤ ε + 2 * R / Real.sqrt N ∧
      ω.ForMostGoodPrimes σ fun P => dist (boxAverage (fun i => w.A.restrictValue P (u i)) N) (fixedProj (w.A.restrictValue P v)) ≤
        ε + 2 * R / Real.sqrt (N * σ) := by
  classical
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b ha hb h => by nlinarith
  set Z : SampleDomain → ℕ := fun _ => 0 with hZProp2
  have emptyLoc : Loc Z := ⟨∅, by intro x y _; rfl⟩
  have hNormLeR : norm2 v ≤ R := (hWitness.range.norm_le_of_boundedBy (mass_sub_eq_one _)).1
  have hSizeNonneg : 0 ≤ R := hWitness.range.radius_nonneg2 (mass_sub_eq_one _)
  have hNPos : (0 : ℝ) < N := by exact_mod_cast hN
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨I, hI₀, hIP⟩ := ((Lift.eventually_dist_stabilizerProj_le emptyLoc v hε2).and
    ((Filter.eventually_all_finset ω.S).2 fun P _ => Lift.eventually_dist_stabilizerProj_le emptyLoc (w.A.restrictValue P v) hε2)).exists
  have : Finite (Lift.finiteStabilizer Z I) := Lift.finite_finiteStabilizer Z I
  let : Fintype (Lift.finiteStabilizer Z I) := Fintype.ofFinite _
  let f₀ : (Fin N → Lift.finiteStabilizer Z I) → ℝ := fun θ =>
    dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ v) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) v) ^ 2
  let f : Nat.Primes → (Fin N → Lift.finiteStabilizer Z I) → ℝ := fun P θ =>
    dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ (w.A.restrictValue P v)) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) (w.A.restrictValue P v)) ^ 2
  have e₀ : (𝔼 θ, f₀ θ) ≤ R ^ 2 / N := Lift.expected_sq_dist_orbit_average_le _ hNormLeR hN
  have hExpBound : ∀ P, (𝔼 θ, f P θ) ≤ R ^ 2 / N := fun P =>
    Lift.expected_sq_dist_orbit_average_le _ (by rw [(degree_reduce P v).2]; exact hNormLeR) hN
  have hE : (𝔼 θ, (f₀ θ + ∑ P ∈ ω.S, ω.w P * f P θ)) ≤ 2 * (R ^ 2 / N) := by
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm]
    have h : ∑ P ∈ ω.S, (𝔼 θ, ω.w P * f P θ) ≤ ∑ P ∈ ω.S, ω.w P * (R ^ 2 / N) := by
      refine Finset.sum_le_sum fun P _ => ?_
      rw [← Finset.mul_expect]
      exact mul_le_mul_of_nonneg_left (hExpBound P) (ω.nonneg P)
    rw [← Finset.sum_mul, ω.weightSum3, one_mul] at h
    linarith
  obtain ⟨θ, -, hθ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hE
  have hf₀ : f₀ θ ≤ 2 * (R ^ 2 / N) :=
    le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (sq_nonneg _))) hθ
  have hfP : ∑ P ∈ ω.S, ω.w P * f P θ ≤ 2 * (R ^ 2 / N) := le_trans (le_add_of_nonneg_left (sq_nonneg _)) hθ
  have hRatioNonneg : 0 ≤ R ^ 2 / N := by positivity
  have hu : ∀ i < N, IsRat w.d (Lift.orbitSample θ v i) R B := fun i hi => by
    unfold Lift.orbitSample
    simp only [hi, ↓reduceDIte]
    exact hWitness.g w.additionLawsExistIff _
  have hpr : ∀ u : w.A.M.F, stabilizerProj Z u = fixedProj u := fun u => stabilizer_proj_const 0 u
  have hEmptyProj : ∀ P : Nat.Primes, ∀ u : (w.A.res P).M.F, stabilizerProj Z u = fixedProj u := fun P u => stabilizer_proj_const 0 u
  refine ⟨Lift.orbitSample θ v, hu, ?_, ?_⟩
  · have hsq : (2 * R / Real.sqrt N) ^ 2 = 4 * (R ^ 2 / N) := by rw [div_pow, Real.sq_sqrt hNPos.le]; ring
    have h₁ : dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ v) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) v) ≤ 2 * R / Real.sqrt N :=
      key _ _ dist_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _)) (by rw [hsq]; show f₀ θ ≤ _; linarith)
    have h₂ := hI₀
    rw [hpr] at h₂
    linarith [dist_triangle (PrimeCoordinates.boxAverage (Lift.orbitSample θ v) N) (Lift.subgroupProj (Lift.finiteStabilizer Z I) v) (fixedProj v)]
  · set t : ℝ := 2 * (R ^ 2 / N) / σ + (ε / 2) ^ 2 with htDef
    have hQuotNonneg : 0 ≤ 2 * (R ^ 2 / N) / σ := div_nonneg (by positivity) hσ.le
    have ht : 0 < t := add_pos_of_nonneg_of_pos hQuotNonneg (by positivity)
    have hMk := markov_most_good_primes ω (f := fun P => f P θ) (fun P => sq_nonneg _) ht hfP
    have hQuotLeSigma : 2 * (R ^ 2 / N) / t ≤ σ := by
      rw [div_le_iff₀ ht, htDef, mul_add, mul_comm σ (2 * (R ^ 2 / N) / σ), div_mul_cancel₀ _ hσ.ne']
      have : 0 ≤ (ε / 2) ^ 2 * σ := by positivity
      linarith
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hMk hQuotLeSigma fun P hP hQ => ?_
    have e : (fun i => w.A.restrictValue P (Lift.orbitSample θ v i)) = Lift.orbitSample θ (w.A.restrictValue P v) :=
      funext fun i => Lift.reduce_orbitSample P θ v i
    rw [e]
    have hNSigmaNonneg : 0 ≤ (N : ℝ) * σ := mul_nonneg hNPos.le hσ.le
    have hx : (2 * R / Real.sqrt (N * σ)) ^ 2 = 4 * (R ^ 2 / N) / σ := by
      rw [div_pow, Real.sq_sqrt hNSigmaNonneg]; ring
    have hx0 : 0 ≤ 2 * R / Real.sqrt (N * σ) := div_nonneg (by linarith) (Real.sqrt_nonneg _)
    have h₄ : dist (PrimeCoordinates.boxAverage (Lift.orbitSample θ (w.A.restrictValue P v)) N)
        (Lift.subgroupProj (Lift.finiteStabilizer Z I) (w.A.restrictValue P v)) ≤ 2 * R / Real.sqrt (N * σ) + ε / 2 := by
      refine key _ _ dist_nonneg (by positivity) ?_
      have h₅ : f P θ ≤ t := hQ
      have : 4 * (R ^ 2 / N) / σ = 2 * (2 * (R ^ 2 / N) / σ) := by ring
      nlinarith [mul_nonneg hx0 hε2.le]
    have h₆ := hIP P hP
    rw [hEmptyProj P] at h₆
    linarith [dist_triangle (PrimeCoordinates.boxAverage (Lift.orbitSample θ (w.A.restrictValue P v)) N)
      (Lift.subgroupProj (Lift.finiteStabilizer Z I) (w.A.restrictValue P v)) (fixedProj (w.A.restrictValue P v))]

theorem proj_norm_reduction_most_primes (hT : PrimePowerApproximation.isAdmissible2 sc) (hΛ : (sc.G * sc.T) ^ 280 ≤ sc.ω.Λ) {Γ : Type} [Fintype Γ] {X : SampleDomain → Γ} (hX : Uniform2 X) {x : w.A.M.F}
    (hx0 : x.mean2 = 0) (hXFixed : Invariant2 X x) {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hxR : w.PathApproximation x sc.G sc.G o) :
    sc.ω.ForMostGoodPrimes (PrimePowerApproximation.lowDigitSum sc 1) fun P => norm2 (fixedProj (w.A.restrictValue P x)) ≤ 4 * o + PrimePowerApproximation.lowDigitSum sc 1 := by
  obtain ⟨y, hy, hyx⟩ := hxR
  obtain ⟨hδ, hN, hShiftLift2, hAuxCond⟩ := ZetaTheory.FiberTransferBounds.scaling_error_budget_holds hT
  set ε := PrimePowerApproximation.lowDigitSum sc 1 with hCoeffDvd
  set δ := ε / 100 with hDeltaDiv
  set N := ⌈sc.G ^ 2 * sc.T ^ 2⌉₊ with hNBound2
  set S := N * (sc.G + 8 * δ) + sc.G + 2 * δ with hSd
  have hε0 : 0 < ε / 2 := by linarith
  have hONonneg : 0 ≤ o := dist_nonneg.trans hyx
  have hProjNormZero : norm2 (fixedProj x) ≤ 0 := by
    have := ForwardStep.norm_global_proj_le_add_dist x
    rw [hx0, abs_zero] at this
    exact this
  have hy0 : norm2 (fixedProj y) ≤ o := by
    have := EquivariantPartitions.norm_global_proj_le_add_dist y x
    linarith
  obtain ⟨u, hu, hud, hum⟩ := exists_rat_box_average_approx_fixed_proj w sc.ω hy hN hε0 hδ
  have hMostGood := average_norm_reduction_most_primes w sc.ω hN hu hδ le_rfl
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hum hMostGood) hShiftLift2 ?_
  rintro P - ⟨h1, h2⟩
  have a1 := EquivariantPartitions.norm_global_proj_le_add_dist (w.A.restrictValue P x) (w.A.restrictValue P y)
  have a2 := lipschitz_reduce P x y
  have a3 := norm_from_zero_le_add_dist (fixedProj (w.A.restrictValue P y)) (boxAverage (fun i => w.A.restrictValue P (u i)) N)
  have hAvgDist := norm_from_zero_le_add_dist (boxAverage u N) (fixedProj y)
  rw [dist_comm] at a3
  rw [dist_comm y x] at hyx
  linarith

end ZetaTheory.Full2.ProjectionNormReduction
