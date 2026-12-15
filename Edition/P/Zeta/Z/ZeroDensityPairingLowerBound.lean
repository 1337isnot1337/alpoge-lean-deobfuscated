/- Reading edition
Combines admissible weight data, bounds on flattened sequences, and parameter estimates
into a lower bound for a pairing in a refined zero-density setup. The bound is conditional
on a band approximation hypothesis.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.S.SquareRootErrorProduct
public import P.Zeta.W.WeightedCoverEnergyBounds
public import P.Zeta.B.BandApproximationProfileEstimates
public import P.Zeta.S.SchemeFamilySumAndSizeBounds
public import P.Zeta.F.FixedSiteProfileQuadraticIdentity
public import P.Zeta.S.SpectatorTupleCardinalityBound
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityPairing

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalSequenceLemmas

theorem mul_local_weight_le_of_uniform_bound (E : ZeroDensityData2 L) {v : ZeroDensityData2.WeightProfile L} {s : ℝ} (hs : 0 < s)
    (hWitness : ∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    (E.A : ℝ) * (E.weight3 v τ k μ : ℝ) ≤ s := by
  set v' : ZeroDensityData2.WeightProfile L := fun τ j d => E.A * v τ j d / s.toNNReal with hv'
  have hs' : (0 : ℝ≥0) < s.toNNReal := Real.toNNReal_pos.mpr hs
  have h1 : ∀ τ j d, v' τ j d ≤ 1 := by
    intro τ j d
    rw [hv', div_le_one hs', ← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hs.le]
    exact hWitness τ j d
  have h2 : (E.weight3 v' τ k μ : ℝ) ≤ 1 := by
    exact_mod_cast ZeroDensityData2.FixedSiteApproximation.ProfileQuadraticForm.weight_le_one E h1 τ k μ
  have h3 : (E.weight3 v' τ k μ : ℝ) = (E.A : ℝ) / s * (E.weight3 v τ k μ : ℝ) := by
    simp only [ZeroDensityData2.weight3, hv']
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.coe_toNNReal _ hs.le]
    ring
  rw [h3] at h2
  calc (E.A : ℝ) * (E.weight3 v τ k μ : ℝ) = s * ((E.A : ℝ) / s * (E.weight3 v τ k μ : ℝ)) := by
        field_simp
    _ ≤ s * 1 := mul_le_mul_of_nonneg_left h2 hs.le
    _ = s := mul_one s

theorem comparison_of_pointwise_bound (E : ZeroDensityData2 L) {a₀ : ℝ} {f : (L ≃ₐ[ℚ] L) → ℝ → ℝ} {M : ℕ} (h0 : ∀ τ u, 0 ≤ f τ u)
    (hM : ∀ τ u, f τ u ≤ M) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.flat a₀ f τ j ≤ M := by
  unfold ZeroDensityData2.flat
  apply Nat.floor_le_of_le
  by_cases hNonzero : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j).Nonempty
  · obtain ⟨y, hy⟩ := hNonzero
    have hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨μ, _, rfl⟩
      exact h0 _ _
    refine (csInf_le hb hy).trans ?_
    obtain ⟨μ, _, rfl⟩ := hy
    exact hM _ _
  · rw [Set.not_nonempty_iff_eq_empty.mp hNonzero, Real.sInf_empty]
    positivity

theorem flat_eq_zero_of_disjoint_support (E : ZeroDensityData2 L) {a₀ : ℝ} {f g : (L ≃ₐ[ℚ] L) → ℝ → ℝ} (hg0 : ∀ τ u, 0 ≤ g τ u)
    (hd : ∀ τ u, f τ u = 0 ∨ g τ u = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hf : E.flat a₀ f τ j ≠ 0) :
    E.flat a₀ g τ j = 0 := by
  unfold ZeroDensityData2.flat at hf ⊢
  have h1 : 1 ≤ sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j) :=
    Nat.floor_pos.mp (Nat.pos_of_ne_zero hf)
  have hNonzero : ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Real.sInf_empty] at h1
    norm_num at h1
  obtain ⟨_, μ₀, hμ₀, rfl⟩ := hNonzero
  have hFNonzero : f τ (Real.log (a₀ / μ₀)) ≠ 0 := by
    intro h0
    have hle : sInf ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j) ≤ f τ (Real.log (a₀ / μ₀)) := by
      by_cases hb : BddBelow ((fun μ => f τ (Real.log (a₀ / μ))) '' E.bandSet j)
      · exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
      · rw [Real.sInf_of_not_bddBelow hb, h0]
    rw [h0] at hle
    linarith
  have hg : g τ (Real.log (a₀ / μ₀)) = 0 := (hd τ _).resolve_left hFNonzero
  have hb : BddBelow ((fun μ => g τ (Real.log (a₀ / μ))) '' E.bandSet j) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, _, rfl⟩
    exact hg0 _ _
  have hle : sInf ((fun μ => g τ (Real.log (a₀ / μ))) '' E.bandSet j) ≤ 0 := by
    rw [← hg]
    exact csInf_le hb ⟨μ₀, hμ₀, rfl⟩
  exact Nat.floor_of_nonpos hle

theorem half_condition_of_full (E : ZeroDensityData2 L) {m q : ℕ} (h : E.IsAdmissibleModulus3 m m q) : E.AdmissibleModulus m (m / 2) q := by
  apply ZeroDensityData2.height_approx_of_strong_double (E := E)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, le_trans ?_ h2, h3⟩
  have hP : 1 ≤ E.P := le_trans (by norm_num) E.primeBound
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hP (Nat.mul_div_le m 2))


theorem local_cover_scale_bounds {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}
    (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent) (hx : 3 ≤ Support2.x) (p : R.supp) (hp : p ∈ R.attachedLargePrimeSupport) :
    1 ≤ Support2.exponentBound ∧ (Support2.exponentBound : ℝ) ≤ R.Z ∧ (Support2.I : ℝ) ≤ R.Z ∧ ((p.1.1.P : ℕ) : ℝ) ≤ R.Z ∧ 0 < Support2.scaledWeightPerPrime p.1 ∧
      Support2.scaledWeightPerPrime p.1 ≤ ((R.L' p).A : ℝ) ∧ (R.L' p).g.β ≤ Support2.scaledWeightPerPrime p.1 ∧
      (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤ Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) := by
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hDataZ : (100 : ℝ) ≤ R.Z := R.hundred_le
  have hZPos : (0 : ℝ) < R.Z := by linarith
  have hG : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hq : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.two_le
  have hQ0Pos : (0 : ℝ) < R.q₀ := by linarith
  have ha : 0 ≤ a := R.ha0_2
  have hQ0CubeLe : (R.q₀ : ℝ) ^ 3 * Support2.x ^ (8 : ℕ) ≤ R.Z := by
    refine le_trans ?_ R.hZLower
    refine mul_le_mul (pow_le_pow_right₀ (by linarith) (by omega)) ?_ (by positivity) (by positivity)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have hXPowLeZ : Support2.x ^ (8 : ℕ) ≤ R.Z :=
    le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))) hQ0CubeLe
  have hLogXPos : 0 < Real.log Support2.x := Real.log_pos (by linarith)
  have hLogXLe : Real.log Support2.x ≤ Support2.x := Real.log_le_self hx0.le
  have hm1 : 1 ≤ Support2.exponentBound := Nat.ceil_pos.mpr (by positivity)
  have hOneLeMReal : (1 : ℝ) ≤ Support2.exponentBound := by exact_mod_cast hm1
  have hqMemLe : (Support2.exponentBound : ℝ) ≤ Support2.x ^ (8 : ℕ) := by
    have h1 : (Support2.exponentBound : ℝ) < Support2.x * Real.log Support2.x ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : Real.log Support2.x ^ 2 ≤ Support2.x ^ 2 := pow_le_pow_left₀ hLogXPos.le hLogXLe 2
    have h3 : Support2.x * Real.log Support2.x ^ 2 ≤ Support2.x * Support2.x ^ 2 := mul_le_mul_of_nonneg_left h2 hx0.le
    have h5 : (1 : ℝ) ≤ Support2.x ^ 3 := one_le_pow₀ hx1
    have h6 : (2 : ℝ) ≤ Support2.x ^ 5 := le_trans (by linarith) (le_self_pow₀ hx1 (by norm_num))
    have hMulPowLe : Support2.x ^ 3 * 2 ≤ Support2.x ^ 3 * Support2.x ^ 5 := mul_le_mul_of_nonneg_left h6 (by positivity)
    have h7 : Support2.x ^ 8 = Support2.x ^ 3 * Support2.x ^ 5 := by ring
    have hPowEq : Support2.x * Support2.x ^ 2 = Support2.x ^ 3 := by ring
    rw [h7]
    linarith
  have hPc : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.mp hp).2
  have hPLeSq : (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    rcases (R.mem_supp p.1).mp p.2 with h | h
    · exact h.2
    · exfalso
      have := R.hQK0
      omega
  have hFiveLeP : (5 : ℝ) ≤ ((p.1.1.P : ℕ) : ℝ) := by exact_mod_cast (R.pl p.1 p.2).primeBound
  have hP0 : (0 : ℝ) < ((p.1.1.P : ℕ) : ℝ) := by linarith
  have hPLeQZeroCube : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
    have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast hPLeSq
    exact this.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hq3 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := one_le_pow₀ (by linarith)
  have hh : 0 < Support2.h := lt_of_lt_of_le (by positivity) R.hZPowLeH
  have ha0 : 0 < Support2.a₀ := mul_pos hh hx0
  have hβ : (R.L' p).g.β = Support2.a₀ / (R.q₀ : ℝ) ^ 3 := (R.hPlanBetaEq p.1 p.2).trans R.β_eq
  have hWidthLower3 : Support2.scaledWeightPerPrime p.1 = Support2.exponentBound * Support2.a₀ / ((p.1.1.P : ℕ) : ℝ) := rfl
  have hWeightPos3 : 0 < Support2.scaledWeightPerPrime p.1 := by rw [hWidthLower3]; exact div_pos (mul_pos (by linarith) ha0) hP0
  have hqm : (R.q₀ : ℝ) ^ 3 * Support2.exponentBound ≤ R.Z :=
    le_trans (mul_le_mul_of_nonneg_left hqMemLe (by positivity)) hQ0CubeLe
  refine ⟨hm1, ?_, ?_, ?_, hWeightPos3, ?_, ?_, ?_⟩
  · linarith [le_mul_of_one_le_left (by positivity : (0 : ℝ) ≤ Support2.x ^ (8 : ℕ)) hq3]
  · refine le_trans Support2.index_le_pow (le_trans ?_ R.hZLower)
    refine le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : a ≤ 4 * (a + 30))) ?_
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))
  · linarith [le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ 3) (one_le_pow₀ hx1 : (1 : ℝ) ≤ Support2.x ^ (8 : ℕ))]
  · have hA : ((R.L' p).A : ℝ) = (R.L' p).g.β * R.Z :=
      Real.coe_toNNReal _ (by rw [hβ]; exact mul_nonneg (div_nonneg ha0.le (by positivity)) hZPos.le)
    rw [hA, hβ, hWidthLower3, div_mul_eq_mul_div, div_le_div_iff₀ hP0 (by positivity)]
    have h1 : Support2.exponentBound * Support2.a₀ * (R.q₀ : ℝ) ^ 3 ≤ Support2.a₀ * R.Z := by nlinarith
    have h2 : Support2.a₀ * R.Z ≤ Support2.a₀ * R.Z * ((p.1.1.P : ℕ) : ℝ) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  · rw [hβ, hWidthLower3, div_le_div_iff₀ (by positivity) hP0]
    have h1 : Support2.a₀ * ((p.1.1.P : ℕ) : ℝ) ≤ Support2.a₀ * (R.q₀ : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hPLeQZeroCube ha0.le
    have h3 : 0 ≤ Support2.a₀ * (R.q₀ : ℝ) ^ 3 := by positivity
    linarith [mul_le_mul_of_nonneg_right hOneLeMReal h3]
  · have hr : Support2.x ^ (-8 : ℝ) = (Support2.x ^ (8 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hx0.le]
      congr 1
      exact_mod_cast Real.rpow_natCast Support2.x 8
    rw [hr, hβ, hWidthLower3, pow_one]
    show Support2.a₀ / (R.q₀ : ℝ) ^ 3 * R.Z⁻¹ ≤ Support2.exponentBound * Support2.a₀ / ((p.1.1.P : ℕ) : ℝ) * (Support2.x ^ (8 : ℕ))⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((p.1.1.P : ℕ) : ℝ) * Support2.x ^ (8 : ℕ) ≤ (R.q₀ : ℝ) ^ 3 * R.Z :=
      mul_le_mul hPLeQZeroCube hXPowLeZ (by positivity) (by positivity)
    have h2 : Support2.a₀ * (((p.1.1.P : ℕ) : ℝ) * Support2.x ^ (8 : ℕ)) ≤ Support2.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) :=
      mul_le_mul_of_nonneg_left h1 ha0.le
    have h3 : 0 ≤ Support2.a₀ * ((R.q₀ : ℝ) ^ 3 * R.Z) := by positivity
    nlinarith

end LocalSequenceLemmas

theorem pairing_lower_bound_of_band (hH : ZeroEstimates.Field.Quantitative2.BandApproximantExists L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ v : R.supp → Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ p b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v p b)) →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      ∀ p ∈ R.attachedLargePrimeSupport,
        (R.chain2 p.1).b (R.gatheredBoxSum X ⊞₂ R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) ≤
            ∑ b, ((R.L' p).A : ℝ) * totalWeightSum Support2.exponentBound ((R.L' p).weight3 (v p b)) + Support2.scaledWeightPerPrime p.1 * R.entropyBudget2 +
              (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ∧
          Support2.scaledWeightPerPrime p.1 * R.entropyBudget2 - (Support2.I + 1) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) ≤
            (R.chain2 p.1).b (R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  obtain ⟨cL, hL⟩ := PairingErrorEstimates.eventually_chain_pairing_bound hH β₀ A a K₀ Q cH
  obtain ⟨k', hkBound, hC⟩ := ZeroDensityData2.weighted_cover_energy_bounds hH 9 1
  obtain ⟨cU, hU⟩ := ZeroDensityData2.weight_stability_of_level_bound hH k'
  refine ⟨max (max cF cL) (max hkBound cU), fun bound5 hc windowProfileFamily2 upperExponent c B => ?_⟩
  have hcF : cF ≤ bound5 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hCBoundLe : cL ≤ bound5 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hUBoundLe : hkBound ≤ bound5 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hcU : cU ≤ bound5 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨x₁, hx₁⟩ := hF bound5 hcF windowProfileFamily2 upperExponent c B
  obtain ⟨x₂, hx₂⟩ := hL bound5 hCBoundLe windowProfileFamily2 upperExponent c B
  refine ⟨max (max x₁ x₂) 3, fun Support2 R hx v hWitness X blockPoints hXSpec p hp => ?_⟩
  have hx1 : x₁ ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : x₂ ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : (3 : ℝ) ≤ Support2.x := le_trans (le_max_right _ _) hx
  obtain ⟨hFlat, hConjugates, -, -, hadm, hAdmissibleBound, hMBounds, -, -, hqAux, hcard, hSizeEstimate⟩ := hx₁ Support2 R hx1
  have hflatten := hx₂ Support2 R hx2 v hWitness X blockPoints hXSpec p hp
  obtain ⟨hm1, hMoment, hZSpec, hPCast, hWidthLower3, hsA, hDegAux, hSumLe⟩ := LocalSequenceLemmas.local_cover_scale_bounds R hx3 p hp
  haveI := Support2.qNeZero
  have hDataZ : (100 : ℝ) ≤ R.Z := R.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ R.Z := by linarith
  have hFiveLeP : 5 ≤ (R.L' p).P := (R.pl p.1 p.2).primeBound
  have hUpsilonPos : 0 < (R.L' p).Υ := pow_pos (by omega) _
  have hmn : Support2.exponentBound ≤ (R.L' p).sc.n := by
    show Support2.exponentBound ≤ R.sc'.n
    rw [R.n'_eq]
    exact Nat.cast_le.mp (hMoment.trans (Nat.le_ceil _))
  have hr : ((Support2.exponentBound / 2 : ℕ) : ℝ) ≤ (R.L' p).Z ^ 3 :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (hMoment.trans (le_self_pow₀ hOneLeZ (by norm_num)))
  have hQLeTop : R.q' ≤ (R.L' p).top := le_trans (Nat.le_mul_of_pos_right _ hUpsilonPos) (hMBounds p).2.2.1
  have hLogQLe : Real.log R.q' ≤ 2 * R.Z ^ 6 := by
    have hQPos : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
    have h1 : Real.log R.q' ≤ Real.log ((R.L' p).top : ℝ) :=
      Real.log_le_log hQPos (by exact_mod_cast hQLeTop)
    have h2 : Real.log ((R.L' p).top : ℝ) = (⌈R.Z ^ 5⌉₊ : ℝ) * Real.log ((R.L' p).P : ℝ) := by
      show Real.log (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
      push_cast
      rw [Real.log_pow]
    have h3 : (⌈R.Z ^ 5⌉₊ : ℝ) ≤ 2 * R.Z ^ 5 := by
      have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ R.Z ^ 5)
      have : (1 : ℝ) ≤ R.Z ^ 5 := one_le_pow₀ hOneLeZ
      linarith
    have hP1 : (1 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast (le_trans (by norm_num) hFiveLeP)
    have h4 : Real.log ((R.L' p).P : ℝ) ≤ R.Z := (Real.log_le_self (by positivity)).trans hPCast
    have h5 := mul_le_mul h3 h4 (Real.log_nonneg hP1) (by positivity)
    have h6 : 2 * R.Z ^ 5 * R.Z = 2 * R.Z ^ 6 := by ring
    linarith
  have hQUpsilonLe : Support2.q * (R.L' p).Υ ≤ (R.L' p).top := by
    have h1 := (hMBounds p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ ((R.L' p).top : ℝ) := by
      show Real.exp (R.Z ^ 2) ≤ (((R.L' p).P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ)
      push_cast
      have e1 : R.Z ^ 2 ≤ (⌈R.Z ^ 5⌉₊ : ℝ) :=
        (pow_le_pow_right₀ hOneLeZ (by norm_num)).trans (Nat.le_ceil _)
      have e2 : Real.exp 1 ≤ ((R.L' p).P : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (5 : ℝ) ≤ ((R.L' p).P : ℝ) := by exact_mod_cast hFiveLeP
        linarith
      calc Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) := Real.exp_le_exp.mpr e1
        _ = Real.exp 1 ^ ⌈R.Z ^ 5⌉₊ := (Real.exp_one_pow _).symm
        _ ≤ ((R.L' p).P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := pow_le_pow_left₀ (Real.exp_pos 1).le e2 _
    exact_mod_cast h1.trans h2
  have hComplexityLeZPow : (R.L' p).entropyBudget (Fin Support2.I) R.q' ≤ (R.L' p).Z ^ 9 := by
    unfold ZeroDensityData2.entropyBudget
    rw [Fintype.card_fin]
    have hd : (Fintype.card (R.L' p).w.D : ℝ) ≤ R.Z := ZeroDensityData2.Auxiliary28.AdjacentStep.card_d_le_z (R.L' p)
    have hlq : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
    have h1 : (Support2.I : ℝ) * Fintype.card (R.L' p).w.D ≤ R.Z * R.Z :=
      mul_le_mul hZSpec hd (by positivity) (by positivity)
    have h2 := mul_le_mul h1 hLogQLe hlq (by positivity)
    have h3 : R.Z * R.Z * (2 * R.Z ^ 6) = 2 * R.Z ^ 8 := by ring
    have h4 : R.Z ^ 9 = R.Z * R.Z ^ 8 := by ring
    have h5 : 2 * R.Z ^ 8 ≤ R.Z * R.Z ^ 8 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    show (Support2.I : ℝ) * Fintype.card (R.L' p).w.D * Real.log R.q' ≤ R.Z ^ 9
    linarith
  have hframe : (R.L' p).HasPairedSetup 9 R.pieceBlock Support2.exponentBound Support2.q R.q' X blockPoints := by
    refine ⟨hm1, hMoment, hXSpec, ?_, ?_, ?_, hComplexityLeZPow, hadm, hAdmissibleBound, hqAux, hQUpsilonLe, (hMBounds p).2.2.1⟩
    · rw [Fintype.card_fin]
      exact hZSpec.trans (le_self_pow₀ hOneLeZ (by norm_num))
    · exact hcard.trans (le_self_pow₀ hOneLeZ (by norm_num))
    · exact hSizeEstimate.trans (le_self_pow₀ hOneLeZ (by norm_num))
  have hWeightProp : ∀ b, GaloisWeightFamily.On2 (R.L' p).g Support2.exponentBound ((R.L' p).weight3 (v p b)) := fun b => (hWitness p b).2.2.2.1
  have hWeightBound : ∀ b, (R.L' p).liftStable Support2.exponentBound (Support2.exponentBound / 2) ((R.L' p).Z ^ k')⁻¹ ((R.L' p).weight3 (v p b)) := by
    intro b
    obtain ⟨f, hf1, hf2, hfSpec⟩ := (hWitness p b).2.2.2.2
    exact hU (R.L' p) (ZeroDensityData2.withinBounds.mono hcU (R.hPlanWithinBounds p.1 p.2)) Support2.exponentBound (Support2.exponentBound / 2) (v p b) f hm1 hMoment hmn hr
      hf1 (hWitness p b).2.2.2.1 hf2 hfSpec
  have hWeightLe : ∀ b τ j μ, ((R.L' p).A : ℝ) * ((R.L' p).weight3 (v p b) τ j μ : ℝ) ≤ Support2.scaledWeightPerPrime p.1 :=
    fun b τ j μ => LocalSequenceLemmas.mul_local_weight_le_of_uniform_bound _ hWidthLower3 (hWitness p b).2.2.1 τ j μ
  have hSNonneg : ∀ k τ u, 0 ≤ R.S k τ u := fun k τ u => (hFlat p (R.pieceBlock k)).nonneg ⟨k, rfl⟩ τ u
  have hSLeHalf : ∀ k τ u, R.S k τ u ≤ (Support2.exponentBound : ℝ) / 2 := by
    intro k τ u
    have hsum := hConjugates p (R.pieceBlock k) τ u
    have hkMem : k ∈ Finset.univ.filter (fun k' => R.pieceBlock k' = R.pieceBlock k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hnn : ∀ i : ℕ, ∀ k' ∈ Finset.univ.filter (fun k' => R.pieceBlock k' = R.pieceBlock k),
        0 ≤ R.S k' ((R.L' p).Frame2 ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)) :=
      fun i k' hk' => (hFlat p (R.pieceBlock k)).nonneg ⟨k', (Finset.mem_filter.mp hk').2⟩ _ _
    have h1 := Finset.single_le_sum
      (f := fun k' => R.S k' ((R.L' p).Frame2 ^ (0 : ℕ) * τ) (u + ((0 : ℕ) : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (hnn 0) hkMem
    have h2 := Finset.single_le_sum
      (f := fun i : ℕ => ∑ k' ∈ Finset.univ.filter (fun k' => R.pieceBlock k' = R.pieceBlock k),
        R.S k' ((R.L' p).Frame2 ^ i * τ) (u + (i : ℝ) * Real.log ((R.L' p).P : ℝ)))
      (fun i _ => Finset.sum_nonneg (hnn i))
      (Finset.mem_range.mpr (Nat.succ_pos _) : 0 ∈ Finset.range ((R.L' p).index7 + 1))
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, add_zero] at h1 h2
    linarith
  have hFlatLe : ∀ k τ j, (R.L' p).flat Support2.a₀ (R.S k) τ j ≤ Support2.exponentBound := fun k τ j =>
    LocalSequenceLemmas.comparison_of_pointwise_bound _ (hSNonneg k)
      (fun τ u => (hSLeHalf k τ u).trans (by linarith [(Nat.cast_nonneg Support2.exponentBound : (0 : ℝ) ≤ Support2.exponentBound)])) τ j
  have hfdisj : ∀ k k', k ≠ k' → R.pieceBlock k = R.pieceBlock k' → ∀ τ j,
      (R.L' p).flat Support2.a₀ (R.S k) τ j ≠ 0 → (R.L' p).flat Support2.a₀ (R.S k') τ j = 0 :=
    fun k k' hNonzero hb τ j hf => LocalSequenceLemmas.flat_eq_zero_of_disjoint_support _ (hSNonneg k')
      (fun τ u => (hFlat p (R.pieceBlock k)).hDisjoint7 ⟨k, rfl⟩ ⟨k', hb.symm⟩ τ u
        (fun h => hNonzero (congrArg Subtype.val h))) τ j hf
  have hFrameEst := hC (R.L' p) (ZeroDensityData2.withinBounds.mono hUBoundLe (R.hPlanWithinBounds p.1 p.2)) R.pieceBlock Support2.exponentBound Support2.q R.q' X blockPoints hframe
    (Support2.exponentBound / 2) (fun b => (R.L' p).weight3 (v p b)) (Support2.scaledWeightPerPrime p.1) hWeightProp hWeightBound
    (LocalSequenceLemmas.half_condition_of_full _ (hMBounds p).1) (hMBounds p).2.1 hr hWeightLe hsA hDegAux
    (fun k => (R.L' p).flat Support2.a₀ (R.S k)) hFlatLe hfdisj
  have hI0 : 0 ≤ (Support2.I : ℝ) * Support2.scaledWeightPerPrime p.1 * Support2.x ^ (-8 : ℝ) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hWidthLower3.le) (Real.rpow_nonneg (by linarith) _)
  refine ⟨?_, ?_⟩
  · have hbEq : (R.chain2 p.1).b
        ((haveI := Support2.qNeZero
          coneSum Finset.univ fun k => R.ℛ.evalOrZero ((R.L' p).weightLevelSet ((R.L' p).flat Support2.a₀ (R.S k))) Support2.q (X k)) ⊞₂
          R.coordinatePartition X blockPoints)
        ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) ≤
        ∑ b, ((R.L' p).A : ℝ) * totalWeightSum Support2.exponentBound ((R.L' p).weight3 (v p b)) + Support2.scaledWeightPerPrime p.1 * R.entropyBudget2 +
          (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ := hFrameEst.1
    linarith
  · have hDiffLe : Support2.scaledWeightPerPrime p.1 * R.entropyBudget2 - (R.L' p).g.β * ((R.L' p).Z ^ 1)⁻¹ ≤
        (R.chain2 p.1).b (R.coordinatePartition X blockPoints) ((R.chain2 p.1).nu2 (R.boxWithWeightedPartition p.1 p.2 (v p) X blockPoints)) := hFrameEst.2
    linarith

end ZetaTheory.ZeroDensityPairing

end
