/- Reading edition
Establishes elementary scale and logarithmic dimension bounds to lower-bound the Gram
inner product between the descent base element and the complementary box sum by a negative
inverse-power error.
-/

module
public import P.Zeta.D.DescentStepConeElements
public import P.Zeta.M.ModularCascadeMainProperties
public import P.Zeta.G.GatheredProfileGeometry
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DescentStepComparison.AdjointBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ErrorEstimates2

theorem neg_mul_le_mul_of_le {a s x ε : ℝ} (ha0 : 0 ≤ a) (has_transfer : a ≤ s) (hx : -ε ≤ x) (hε : 0 ≤ ε) :
    -(s * ε) ≤ a * x := by
  nlinarith [mul_le_mul_of_nonneg_left hx ha0, mul_le_mul_of_nonneg_right has_transfer hε]

theorem scale_N_le_zero (S : Local2.ModularCascade.ScaleConditions) (j : ℕ) : S.N j ≤ S.N 0 := by
  unfold Local2.ModularCascade.ScaleConditions.N
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne S.P))
  have := Nat.mul_le_mul_right (S.υ + 1) (Nat.sub_le S.r j)
  simp only [Nat.sub_zero]
  omega

theorem dim_mul_log_le_z_pow_six (E : ZeroDensityData2 L) {q : ℕ} (hQNonneg2 : 0 < q) (hq : q ≤ E.top) :
    (Fintype.card E.w.D : ℝ) * Real.log q ≤ E.Z ^ 6 := by
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.primeBound
  have hCardMulLogPLeLogZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hLogZLeSubOne : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos hZPos
  have hLogZNonneg : 0 ≤ Real.log E.Z := Real.log_nonneg hOneLeZ
  have hQCastPos : (0 : ℝ) < q := by exact_mod_cast hQNonneg2
  have hqt : (q : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hq
  have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
    rw [ZeroDensityData2.top, Nat.cast_pow, Real.log_pow]
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hl : Real.log q ≤ Real.log (E.top : ℝ) := Real.log_le_log hQCastPos hqt
  have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z := mul_le_mul hceil hCardMulLogPLeLogZ (mul_nonneg hD0 hLogPNonneg) (by positivity)
    _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left hLogZLeSubOne (by positivity)
    _ ≤ E.Z ^ 6 := by
        have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ hOneLeZ (by norm_num)
        have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
        rw [e]; linarith

theorem weight_test_cost_bound {r β Z T e : ℝ} (k : ℕ) (hβ : 0 < β) (hDataZ : 1 ≤ Z) (hr : r ≤ Z) (hT : 100 ≤ T)
    (he0 : 0 ≤ e) (he : e * T ^ (k + 8) ≤ 1) (hZT : Z ^ (k + 8) ≤ T) :
    (r + 1) * (β * Z * (e * T ^ 2)) ≤ β * (Z ^ k)⁻¹ := by
  have hZPos : 0 < Z := by linarith
  have hTPos4 : 0 < T := by linarith
  have hZPowPos : 0 < Z ^ k := pow_pos hZPos k
  have hZ2 : Z ^ (k + 2) ≤ T := le_trans (pow_le_pow_right₀ hDataZ (by omega)) hZT
  have hECubeHundredLeOne : e * T ^ 3 * 100 ≤ 1 := by
    have h1 : T ^ 3 * 100 ≤ T ^ (k + 8) := by
      calc T ^ 3 * 100 ≤ T ^ 3 * T := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = T ^ 4 := by ring
        _ ≤ T ^ (k + 8) := pow_le_pow_right₀ (by linarith) (by omega)
    calc e * T ^ 3 * 100 = e * (T ^ 3 * 100) := by ring
      _ ≤ e * T ^ (k + 8) := mul_le_mul_of_nonneg_left h1 he0
      _ ≤ 1 := he
  have hScaledZPowLeOne : (r + 1) * (Z * (e * T ^ 2)) * Z ^ k ≤ 1 := by
    have hr1 : r + 1 ≤ 2 * Z := by linarith
    have hA : 0 ≤ Z * (e * T ^ 2) * Z ^ k := by positivity
    calc (r + 1) * (Z * (e * T ^ 2)) * Z ^ k = (r + 1) * (Z * (e * T ^ 2) * Z ^ k) := by ring
      _ ≤ 2 * Z * (Z * (e * T ^ 2) * Z ^ k) := mul_le_mul_of_nonneg_right hr1 hA
      _ = 2 * Z ^ (k + 2) * (e * T ^ 2) := by ring
      _ ≤ 2 * T * (e * T ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith
      _ = 2 * (e * T ^ 3) := by ring
      _ ≤ 1 := by linarith
  have e1 : (r + 1) * (β * Z * (e * T ^ 2)) = β * ((r + 1) * (Z * (e * T ^ 2))) := by ring
  rw [e1]
  apply mul_le_mul_of_nonneg_left _ hβ.le
  have e2 : (r + 1) * (Z * (e * T ^ 2)) = (r + 1) * (Z * (e * T ^ 2)) * Z ^ k * (Z ^ k)⁻¹ := by
    rw [mul_assoc _ (Z ^ k), mul_inv_cancel₀ hZPowPos.ne', mul_one]
  rw [e2]
  exact mul_le_of_le_one_left (inv_nonneg.2 hZPowPos.le) hScaledZPowLeOne

end ErrorEstimates2

theorem gram_B_complement_ge_neg_err (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      ∀ {m : ℕ} (C : SampleDomain → Fin m), Uniform2 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      determinedBy C (fun ω => (F.X.V ω, F.X.A ω)) →
      determinedBy (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ pairing2 F.B (complementTowerSum F C) := by
  intro k
  refine ⟨0, k + 8, ?_⟩
  intro E hE F _ m C hU hC _
  have hDataZ := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := by linarith
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hcR : k + 8 ≤ E.depth6 := hE.1
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have hHundredLeT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := by linarith
  have hTPos4 : (0 : ℝ) < E.sc.T := by linarith
  have he0 : 0 ≤ E.sc.e := E.sc.tPowInvPos.le
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hETPowLeOne : E.sc.e * E.sc.T ^ (k + 8) ≤ 1 := by
    have h1 : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
      E.width_params_exist.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hcR))
    calc E.sc.e * E.sc.T ^ (k + 8) ≤ (E.sc.T ^ (k + 8))⁻¹ * E.sc.T ^ (k + 8) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hZFourLeT : E.Z ^ 4 ≤ E.sc.T := le_trans (pow_le_pow_right₀ hOneLeZ (by omega)) hZT
  have hZPowEightLeTSq : E.Z ^ 8 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 8 = (E.Z ^ 4) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (by positivity) hZFourLeT 2
  have hZSixLeEight : E.Z ^ 6 ≤ E.Z ^ 8 := pow_le_pow_right₀ hOneLeZ (by norm_num)
  have hRLeZ : (F.S.r : ℝ) ≤ E.Z := by
    have h1 : F.S.r ≤ F.m' := F.r_eq ▸ F.r_le
    exact le_trans (by exact_mod_cast h1) F.hMPrimeLeZ
  have hTopPos : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
  have hNZeroLeTop : F.S.N 0 ≤ E.top :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.top_le
  have hNondegX : Uniform2 (F.X.X 0) := by
    have h := F.X.nondegenerate_prefix_suffix 0 (Nat.zero_le _)
    let g : ((i : Fin 0) → ResidueVector E.w.D (F.S.N i)) ×
        ((i : Fin (F.S.r + 1 - 0)) → ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) × (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+
        ResidueVector E.w.D (F.S.N 0) :=
      (Pi.evalAddMonoidHom (fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩).comp
        ((AddMonoidHom.fst _ _).comp (AddMonoidHom.snd _ _))
    have hg : Function.Surjective g := fun y =>
      ⟨(0, Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y, 0),
        by
          show Pi.single (M := fun i : Fin (F.S.r + 1 - 0) => ResidueVector E.w.D (F.S.N (0 + (i : ℕ)))) ⟨0, by omega⟩ y ⟨0, by omega⟩ = y
          exact Pi.single_eq_same _ _⟩
    exact Uniform2.comp h (uniform_fibers_surjective_add_hom g hg)
  obtain ⟨hFamilyNondeg, hSecondNondeg, -⟩ := nondegenerate_pair_iff.mp hU
  have hComponentsNondeg : ∀ j : Fin F.S.r, Uniform2 (F.X.H j) := fun j => (nondegenerate_family_iff.mp hFamilyNondeg).1 j
  have hEntropyHBound : ∀ j : Fin F.S.r, H (F.X.H j) ≤ E.sc.T ^ 2 := by
    intro j
    rw [(hComponentsNondeg j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    have hThetaHeightLeTop : F.S.carryModulus j ≤ E.top := by
      have h1 : F.S.carryModulus j ≤ F.S.N j := by
        rw [Local2.ModularCascade.ScaleConditions.N_eq_P_mul_quot]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans ((ErrorEstimates2.scale_N_le_zero F.S j).trans hNZeroLeTop)
    have := ErrorEstimates2.dim_mul_log_le_z_pow_six E (Nat.pos_of_ne_zero (NeZero.ne _)) hThetaHeightLeTop
    linarith
  have hVANondeg : Uniform2 (fun ω => (F.X.V ω, F.X.A ω)) := by
    let f : ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+ ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1))) :=
      ((AddMonoidHom.id _).prodMap (AddMonoidHom.fst _ _)).comp (AddMonoidHom.snd _ _)
    have hf : Function.Surjective f := by
      rintro ⟨v, a⟩
      exact ⟨(0, v, a, 0), rfl⟩
    exact Uniform2.comp F.X.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom f hf)
  have hEntropyVABound : H (fun ω => (F.X.V ω, F.X.A ω)) ≤ E.sc.T ^ 2 := by
    have hTotalVGramLeTop : F.S.totalVGram ≤ E.top := by
      have h1 : F.S.totalVGram ≤ F.S.N 0 := by
        rw [Local2.ModularCascade.ScaleConditions.level_zero_eq]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))
      exact h1.trans hNZeroLeTop
    have hcard : Fintype.card (ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1)))) ≤
        E.top ^ Fintype.card E.w.D * (E.top ^ Fintype.card E.w.D) ^ F.S.r := by
      simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ]
      refine Nat.mul_le_mul (Nat.pow_le_pow_left hTotalVGramLeTop _) ((Finset.prod_le_prod' fun j _ =>
        Nat.pow_le_pow_left ((ErrorEstimates2.scale_N_le_zero F.S _).trans hNZeroLeTop) _).trans (le_of_eq ?_))
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hVANondeg.H]
    have hpos : (0 : ℝ) < Fintype.card (ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1)))) := by
      exact_mod_cast Fintype.card_pos
    have hTopEstimate := ErrorEstimates2.dim_mul_log_le_z_pow_six E hTopPos le_rfl
    have hOneLeTopReal : (1 : ℝ) ≤ E.top := by exact_mod_cast hTopPos
    have hlt : 0 ≤ Real.log (E.top : ℝ) := Real.log_nonneg hOneLeTopReal
    refine (Real.log_le_log hpos (Nat.cast_le.mpr hcard)).trans ?_
    push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    have h1 : (F.S.r : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ)) ≤ E.Z * E.Z ^ 6 :=
      mul_le_mul hRLeZ hTopEstimate (mul_nonneg (Nat.cast_nonneg _) hlt) (by linarith)
    have h7 : E.Z ^ 7 * 2 ≤ E.Z ^ 8 := by
      have hZEighthEq : E.Z ^ 8 = E.Z ^ 7 * E.Z := by ring
      rw [hZEighthEq]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hZSixLeSeven : E.Z ^ 6 ≤ E.Z ^ 7 := pow_le_pow_right₀ hOneLeZ (by norm_num)
    have hZMulSixEqSeven : E.Z * E.Z ^ 6 = E.Z ^ 7 := by ring
    nlinarith [hTopEstimate, h1, h7, hZSixLeSeven, hZPowEightLeTSq]
  have hHCLeTSq : H C ≤ E.sc.T ^ 2 := (entropy_le_of_measurable hVANondeg.1 hC).trans hEntropyVABound
  have hc1 : 1 ≤ E.depth6 := by omega
  have hZeroSpec : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hGramHLower : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 F.B (partitionValue E.w.W (F.X.H j)) := fun j =>
    ZetaTheory.RealizationSystem.gram_partition_lower_bound E.ℛ hc1 hZeroSpec F.initialSizeParams.2.2.2.2 hNondegX (hComponentsNondeg j).1 (hEntropyHBound j)
  have hPartitionGramLower : -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 F.B (partitionValue E.w.W C) :=
    ZetaTheory.RealizationSystem.gram_partition_lower_bound E.ℛ hc1 hZeroSpec F.initialSizeParams.2.2.2.2 hNondegX hSecondNondeg.1 hHCLeTSq
  have hε0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by positivity
  have hSigmaREqZero : F.σ F.r = 0 := F.shift_zero6 F.r le_rfl
  have hSigmaZeroNonneg : 0 ≤ F.σ 0 := hSigmaREqZero ▸ F.hAnti2 (Nat.zero_le F.r)
  have hSigmaZeroLeBetaZ : F.σ 0 ≤ E.g.β * E.Z := F.sigma_le 0
  have hComponentLower : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤
      pairing2 F.B ((F.σ 0 - F.σ j).toNNReal • partitionValue E.w.W (F.X.H j)) := by
    intro j
    have hj : (j : ℕ) ≤ F.r := by have := j.2; have h2 := F.r_eq; omega
    have hSigmaNonneg : 0 ≤ F.σ j := hSigmaREqZero ▸ F.hAnti2 hj
    rw [AuxiliaryTheory.MetricCone.inner_smul_right2, Real.coe_toNNReal _ (sub_nonneg.mpr (F.hAnti2 (Nat.zero_le _)))]
    exact ErrorEstimates2.neg_mul_le_mul_of_le (sub_nonneg.mpr (F.hAnti2 (Nat.zero_le _))) (by linarith) (hGramHLower j) hε0
  have hGramScaledLower : -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ pairing2 F.B ((F.σ 0).toNNReal • partitionValue E.w.W C) := by
    rw [AuxiliaryTheory.MetricCone.inner_smul_right2, Real.coe_toNNReal _ hSigmaZeroNonneg]
    exact ErrorEstimates2.neg_mul_le_mul_of_le hSigmaZeroNonneg hSigmaZeroLeBetaZ hPartitionGramLower hε0
  have hsum : -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤
      pairing2 F.B (coneSum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • partitionValue E.w.W (F.X.H j)) := by
    refine le_trans ?_ (AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum F.B Finset.univ _)
    calc -((F.S.r : ℝ) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)))
        = ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum fun j _ => hComponentLower j
  have hWeightedSumGram := AuxiliaryTheory.MetricCone.inner_box_left_of_compatible F.B
    (coneSum Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • partitionValue E.w.W (F.X.H j))
    ((F.σ 0).toNNReal • partitionValue E.w.W C)
  have hZTEstimate := ErrorEstimates2.weight_test_cost_bound k hBetaPos hOneLeZ hRLeZ hHundredLeT he0 hETPowLeOne hZT
  have hGramLower : -(((F.S.r : ℝ) + 1) * (E.g.β * E.Z * (E.sc.e * E.sc.T ^ 2))) ≤ pairing2 F.B (complementTowerSum F C) :=
    le_trans (by linarith) hWeightedSumGram
  linarith

end ZetaTheory.ZeroDensityData2.DescentStepComparison.AdjointBounds

end
