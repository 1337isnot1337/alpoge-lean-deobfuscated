/- Reading edition
Under band approximation and weight stability, bounds the Gram pairing of B with the
weighted U partition sum below by −β/Zᵏ.
-/

module

public import P.Zeta.D.DiscretizationPartitionSums
public import P.Zeta.F.FinsetBoxSumBasics
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.N.NegativeLiftNondegeneracyAndCarryError
public import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DiscretizationSteps.UPartitionInsertion
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gram_base_u_partitions_ge (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ F : E.DescentStepData, E.liftStable F.m F.r (E.Z ^ k')⁻¹ (E.weight3 F.v) →
      -(E.g.β * (E.Z ^ k)⁻¹) ≤ pairing2 F.B (DiscretizationSteps.auxPartitionSum F) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := ZetaTheory.ZeroDensityData2.ProfileTranslationEstimates.PerturbationTransfer.error_mul_T_sq_le_inv_pow (L := L) (k + 2)
  refine ⟨0, max c₀ 3, fun E hE F _ => ?_⟩
  have hEReg : E.withinBounds c₀ := hE.mono (le_max_left _ _)
  have hcR : 3 ≤ E.depth6 := (le_max_right _ _).trans hE.1
  have hZLower := E.hundred_le
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZLower
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hZT : E.Z ^ 3 ≤ E.sc.T := (pow_le_pow_right₀ hOneLeZ (le_max_right c₀ 3)).trans hE.2.1
  have hBetaPos : 0 < E.g.β := E.g.betaPos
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
  have hU : ∀ j : Fin F.S.r, Uniform2 (fun ω => F.X.U ω j) := by
    intro j
    let f : ResidueVector E.w.D F.S.Ω × ResidueVector E.w.D F.S.totalVGram × ((j : Fin F.S.r) → ResidueVector E.w.D (F.S.N (j + 1))) ×
        (Fin F.S.r → ResidueVector E.w.D F.S.sizeBound3) →+ ResidueVector E.w.D F.S.sizeBound3 :=
      (Pi.evalAddMonoidHom (fun _ : Fin F.S.r => ResidueVector E.w.D F.S.sizeBound3) j).comp
        ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)))
    have hf : Function.Surjective f := fun y => ⟨(0, 0, 0, fun _ => y), rfl⟩
    exact Uniform2.comp F.X.exists_uniform_multiplier_of_lifts (uniform_fibers_surjective_add_hom f hf)
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast le_trans (by norm_num) E.primeBound
  have hCardMulLogPLeLogZ : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hLogZLeSubOne : Real.log E.Z ≤ E.Z - 1 := Real.log_le_sub_one_of_pos hZPos
  have hFrameBoundLeTop : (F.S.sizeBound3 : ℝ) ≤ (E.top : ℝ) := by
    have h1 : F.S.sizeBound3 ≤ F.S.N F.r :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne _))) F.hUpsilonMulLeN
    have h2 : F.S.N F.r ≤ E.top := by
      rcases (F.side F.r le_rfl).2.2 with h | h
      · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
      · exact h.le
    exact_mod_cast h1.trans h2
  have hCardLog2 : (Fintype.card E.w.D : ℝ) * Real.log F.S.sizeBound3 ≤ E.Z ^ 6 := by
    have hSPos2 : (0 : ℝ) < F.S.sizeBound3 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have htop : Real.log (E.top : ℝ) = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
      rw [ZeroDensityData2.top, Nat.cast_pow, Real.log_pow]
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hl : Real.log F.S.sizeBound3 ≤ Real.log (E.top : ℝ) := Real.log_le_log hSPos2 hFrameBoundLeTop
    have hD0 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    have hLogPNonneg : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg hP1
    calc (Fintype.card E.w.D : ℝ) * Real.log F.S.sizeBound3
        ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left hl hD0
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
      _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
          mul_le_mul hceil hCardMulLogPLeLogZ (mul_nonneg hD0 hLogPNonneg) (by positivity)
      _ ≤ (E.Z ^ 5 + 1) * (E.Z - 1) := mul_le_mul_of_nonneg_left hLogZLeSubOne (by positivity)
      _ ≤ E.Z ^ 6 := by
          have h5 : E.Z ≤ E.Z ^ 5 := le_self_pow₀ hOneLeZ (by norm_num)
          have e : (E.Z ^ 5 + 1) * (E.Z - 1) = E.Z ^ 6 - E.Z ^ 5 + E.Z - 1 := by ring
          rw [e]; linarith
  have hZSixLeTSq : E.Z ^ 6 ≤ E.sc.T ^ 2 := by
    have e : E.Z ^ 6 = (E.Z ^ 3) ^ 2 := by ring
    rw [e]; exact pow_le_pow_left₀ (pow_nonneg hZPos.le 3) hZT 2
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hcR
  have hZeroSpec : ZetaTheory.ShiftChainCondition E.w E.sc E.depth6 E.B F.m (E.weight3 F.v) :=
    ⟨F.initialSizeParams.1, F.initialSizeParams.2.1, E.g, E.width_params_exist, E.hAdmit, F.initialSizeParams.2.2.2.1⟩
  have hip : ∀ j : Fin F.S.r, -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 F.B (partitionValue E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hEntropyCoordLeTSq : H (fun ω => F.X.U ω j) ≤ E.sc.T ^ 2 := by
      rw [(hU j).H, Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      linarith
    exact ZetaTheory.RealizationSystem.gram_partition_lower_bound E.ℛ hc1 hZeroSpec F.initialSizeParams.2.2.2.2 hNondegX (hU j).1 hEntropyCoordLeTSq
  have hETSqLe : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 2))⁻¹ := hc₀ E hEReg
  have hy0 : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ := by positivity
  have hLowerAll : ∀ j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) ≤
      ((F.σ j).toNNReal : ℝ) * pairing2 F.B (partitionValue E.w.W (fun ω => F.X.U ω j)) := by
    intro j
    have hs0 : (0 : ℝ) ≤ (F.σ j).toNNReal := NNReal.coe_nonneg _
    have hs1 : ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
      rw [Real.coe_toNNReal']
      exact max_le (F.sigma_le j) (by positivity)
    have hi := hip j
    have p1 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ pairing2 F.B (partitionValue E.w.W (fun ω => F.X.U ω j)) + E.sc.e * E.sc.T ^ 2)
    have p2 := mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ (E.Z ^ (k + 2))⁻¹ - E.sc.e * E.sc.T ^ 2)
    have hProdNonneg := mul_nonneg (by linarith : (0 : ℝ) ≤ E.g.β * E.Z - (F.σ j).toNNReal) hy0
    nlinarith
  unfold ZetaTheory.ZeroDensityData2.DiscretizationSteps.auxPartitionSum
  refine le_trans ?_ (ZetaTheory.ZeroDensityData2.HasVanishingBaseTail.sum_gram_le_gram_total Finset.univ _ F.B)
  simp only [AuxiliaryTheory.MetricCone.inner_smul_right2]
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.hMPrimeLeZ
  have hq : 0 ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ := by positivity
  have e1 : E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z = E.g.β * (E.Z ^ k)⁻¹ := by
    rw [pow_add]
    field_simp
    try ring
  have hqr := mul_le_mul_of_nonneg_left hr hq
  calc -(E.g.β * (E.Z ^ k)⁻¹) ≤ ∑ _j : Fin F.S.r, -(E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, neg_le_neg_iff]
        calc (F.S.r : ℝ) * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹)
            = E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * F.S.r := mul_comm _ _
          _ ≤ E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹ * E.Z := hqr
          _ = E.g.β * (E.Z ^ k)⁻¹ := e1
    _ ≤ _ := Finset.sum_le_sum fun j _ => hLowerAll j

end ZetaTheory.ZeroDensityData2.DiscretizationSteps.UPartitionInsertion

end
