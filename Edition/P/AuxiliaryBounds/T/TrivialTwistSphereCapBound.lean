/- Reading edition
Under the band approximant hypothesis, gives constants c2 ≤ cF and a threshold beyond
which sphere cap inputs with trivial Galois twist σ = 1 satisfy a cap bound for every
prime stage context.
-/

module
public import P.AuxiliaryBounds.C.CapPairingAndErrorBudget
public import P.AuxiliaryBounds.Q.QuantitativeApproximantExistenceStatements
public import P.AuxiliaryBounds.B.BoxSumClosureAndCoverAssembly
public import P.AuxiliaryBounds.M.MixedLiftBusemannComparison
public import P.AuxiliaryBounds.F.FrobeniusResidueCardinality
public import P.AuxiliaryBounds.I.IdentityAutomorphismStageCase
public import P.AuxiliaryBounds.S.StabilizerCoverPrimeStage
public import P.AuxiliaryBounds.B.BalancedMapsAndIndependence
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem trivial_twist_cap_bound (hH : BandApproximantExists L) : ∃ cMin2 : ℕ, 10 ≤ cMin2 ∧ ∀ c₂ : ℕ, cMin2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA tA : κ → ℕ) (S : κ → RectangleRepresentation g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.VanishingWeightsFamily sc (q α) (fun τ' => (twoConjugateRectangles σ (g.intervalRect (iA α) (tA α)) (S α) τ').toBoundedStep))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, SampleDomain → ResidueVector w.D (q α)) (V : ∀ α, SampleDomain → Θ α) (Ps : Finset (Place2 L)) (s : κ → Place2 L → ℝ),
      SphereCapInput w c sc g σ iA tA S q X V Ps s →
      σ = 1 →
    ∀ U : PrimeStageContext w c c₂ cF sc g σ iA tA S q J X V Ps, letI := U.lv.modulusNeZero; ∀ p (hp : p ∈ Ps),
      capPairingValue w J X V U.lv.basePoint6 s p ≤ capErrorBudget sc g iA Θ s p := by
  obtain ⟨cMin2, hBaseSpec, hG⟩ := StabilizerCover.exists_stabilizer_cover_constants hH
  refine ⟨cMin2, hBaseSpec, fun c₂ hc₂ cF hcF => ?_⟩
  obtain ⟨gThreshold, hG'⟩ := hG c₂ hc₂ cF hcF
  clear hG
  obtain ⟨nThreshold, hN⟩ := StabilizerCover.identity_automorphism_case (L := L) c₂ cF
  refine ⟨max (max gThreshold nThreshold) 10, fun c hc => ?_⟩
  have hcg : gThreshold ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hNThresholdLeC : nThreshold ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hTenLeC : 10 ≤ c := le_trans (le_max_right _ _) hc
  intro w sc g σ κ _ _ iA tA S q _ J Θ _ _ _ X V Ps s hC hσ U p hp
  letI := U.lv.modulusNeZero
  have hOneLeT2 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hPointNormBound : norm2 (U.lv.Λ.point2 U.lv.copyPoints) ≤ sc.T ^ 3 := by
    have h2 := hN c hNThresholdLeC w sc g σ κ iA tA S q J Θ X V Ps s hC hσ U
    have h0 : 0 ≤ norm2 (U.lv.Λ.point2 U.lv.copyPoints) := normOf_nonneg _
    by_contra hcon
    push_neg at hcon
    have : (sc.T ^ 3) ^ 2 < norm2 (U.lv.Λ.point2 U.lv.copyPoints) ^ 2 := by
      have h3 : 0 ≤ sc.T ^ 3 := by positivity
      nlinarith
    nlinarith
  clear hN
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hTPowLeBeta : sc.T ^ c ≤ g.β := hC.hGood14.1.2.2.2.1
  have hβ : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT hTenLeC) hTPowLeBeta
  have hBetaPos : (0 : ℝ) < g.β := lt_of_lt_of_le (by positivity) hβ
  have hInnerTEq : U.sc₂.T = sc.T ^ 30 := U.inner.1.2.2.2.2
  have hXVFamily := (nondegenerate_family_iff (E := fun α o => (X α o, V α o))).1 hC.exists_uniform_multiplier_of_lifts
  have hXNondeg : ∀ α, Uniform2 (X α) := fun α => Uniform2.of_pair_left (hXVFamily.1 α)
  have hXIndep : mutuallyIndep X := ZeroEstimates.mutuallyIndep_comp hXVFamily.2 (fun α (x : ResidueVector w.D (q α) × Θ α) => x.1)
  have hX : Uniform2 fun o α => X α o := nondegenerate_family_iff.2 ⟨hXNondeg, hXIndep⟩
  obtain ⟨s', hs'⟩ : ∃ s' : κ → ℝ≥0, s' = fun α => (s α p).toNNReal := ⟨_, rfl⟩
  have hWeightCoe : ∀ α, (s' α : ℝ) = s α p := fun α => by
    rw [hs']; exact Real.coe_toNNReal _ (hC.weights α p).1
  obtain ⟨supWeight, hSupWeightEq⟩ : ∃ m : ℝ≥0, m = Finset.univ.sup s' := ⟨_, rfl⟩
  have hle : ∀ α, s' α ≤ supWeight := fun α => hSupWeightEq ▸ Finset.le_sup (Finset.mem_univ α)
  obtain ⟨t, ht⟩ : ∃ t : κ → ℝ≥0, t = fun α => s' α / supWeight := ⟨_, rfl⟩
  have hst : s' = supWeight • t := by
    funext α
    rw [ht, Pi.smul_apply, smul_eq_mul]
    by_cases h0 : supWeight = 0
    · have : s' α = 0 := le_antisymm (h0 ▸ hle α) (by positivity)
      rw [this, h0, zero_mul]
    · exact (mul_div_cancel₀ _ h0).symm
  have hTLeOne : ∀ α, t α ≤ 1 := fun α => by rw [ht]; exact div_le_one_of_le₀ (hle α) (by positivity)
  have hSupWeightLe : (supWeight : ℝ) ≤ g.β * sc.T := by
    have : supWeight ≤ (g.β * sc.T).toNNReal :=
      hSupWeightEq ▸ Finset.sup_le fun α _ => by rw [hs']; exact Real.toNNReal_le_toNNReal (hC.weights α p).2
    have h' := NNReal.coe_le_coe.2 this
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  have hLocalEstimate := StabilizerCover.cover_local_estimate w sc g σ κ iA tA S q J Θ X V Ps s hC U p
  have hWeightRescale := StabilizerCover.busemann_mixed_lift_le_scaled_gram w p X hX (U.lv.Λ.point2 U.lv.copyPoints) s' t supWeight hst
  have hGEstimate := hG' c hcg w sc g σ κ iA tA S q J Θ X V Ps s hC hσ U p hp t hTLeOne
  clear hG'
  have hInlEq : reducedResidueMixture w p U.lv.copyPoints Sum.inl t = mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (X α)) t := by
    have hE : ∀ α, residueLiftMap p (U.lv.copyPoints (Sum.inl α)) = residueLiftMap p (X α) := fun α => by rw [U.lv.pointMap_inl]; rfl
    unfold reducedResidueMixture
    exact congrArg (fun F => mixRows (w.A.res p.1.P) F t) (funext hE)
  rw [hInlEq] at hGEstimate
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) :=
    StabilizerCover.card_residue_eq_prime_of_frob p fun a => by
      have := (hC.primeDivisors p hp).1 a
      rwa [hσ, one_smul] at this
  rw [hcard] at hGEstimate
  have hPointComponentNormBound : norm2 (U.lv.Λ.point2 U.lv.copyPoints).center2 ≤ sc.T ^ 3 := le_trans (Filtration2.norm_truncation_le (FiniteRankModel.lattice_unitDim_eq.trans w.W.mass) _) hPointNormBound
  have hNegPowLeInvSq : U.sc₂.T ^ (-10 : ℤ) ≤ ((sc.T ^ 4)⁻¹) ^ 2 := by
    rw [hInnerTEq, show ((sc.T ^ 30) ^ (-10 : ℤ)) = (sc.T ^ 300)⁻¹ by rw [zpow_neg, zpow_ofNat, ← pow_mul], inv_pow, ← pow_mul]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by norm_num))
  have hNegPowNonneg : 0 ≤ U.sc₂.T ^ (-10 : ℤ) := by rw [hInnerTEq]; positivity
  have hsq : √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 4)⁻¹ := by
    calc √(U.sc₂.T ^ (-10 : ℤ)) ≤ √(((sc.T ^ 4)⁻¹) ^ 2) := Real.sqrt_le_sqrt hNegPowLeInvSq
      _ = (sc.T ^ 4)⁻¹ := Real.sqrt_sq (by positivity)
  have hNegPowLeInvEight : U.sc₂.T ^ (-10 : ℤ) ≤ (sc.T ^ 8)⁻¹ := by
    calc _ ≤ ((sc.T ^ 4)⁻¹) ^ 2 := hNegPowLeInvSq
      _ = (sc.T ^ 8)⁻¹ := by rw [inv_pow, ← pow_mul]
  have hErrorLeInvCube : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) ≤ 2 * (sc.T ^ 3)⁻¹ := by
    have h1 : sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ (sc.T ^ 3)⁻¹ := by
      calc sc.T * √(U.sc₂.T ^ (-10 : ℤ)) ≤ sc.T * (sc.T ^ 4)⁻¹ := by gcongr
        _ = (sc.T ^ 3)⁻¹ := by field_simp
    have h2 : (sc.T ^ 8)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by norm_num))
    linarith
  have hErrorNonneg : 0 ≤ sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ) := by positivity
  have hsum : (supWeight : ℝ) * ∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hWeightCoe α, hst, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  have hs0 : (0 : ℝ) ≤ supWeight := supWeight.2
  have hb : (w.stageFactor p).b (U.lv.Λ.point2 U.lv.copyPoints) ((w.stageFactor p).nu2 (mixedLiftPoint w p X s')) ≤
      ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) + g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * sc.T ^ 3 := by
    refine hWeightRescale.trans ?_
    have hm : (supWeight : ℝ) * pairing2 (w.restrictValue p (U.lv.Λ.point2 U.lv.copyPoints)) (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (X α)) t) ≤
        (supWeight : ℝ) * (∑ α, (t α : ℝ) * Real.log ((p.1.P : ℕ) : ℝ) +
          (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ))) := by
      refine mul_le_mul_of_nonneg_left ?_ hs0
      linarith [hGEstimate]
    have hWeightedErrorLe : (supWeight : ℝ) * (sc.T * √(U.sc₂.T ^ (-10 : ℤ)) + U.sc₂.T ^ (-10 : ℤ)) ≤ g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) :=
      mul_le_mul hSupWeightLe hErrorLeInvCube hErrorNonneg (by positivity)
    rw [mul_add, hsum] at hm
    linarith
  have hWeightEq : s' = fun α => (s α p).toNNReal := hs'
  rw [hWeightEq] at hb
  have hR : capErrorBudget sc g iA Θ s p = ∑ α, s α p * Real.log ((p.1.P : ℕ) : ℝ) +
      ∑ α, s α p * Real.log (Fintype.card (Θ α)) +
      ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) +
      g.β / sc.T := by
    simp only [capErrorBudget, mul_add, Finset.sum_add_distrib]
    ring
  have hη : 0 ≤ g.η := le_trans (by positivity) hC.eta
  have hLogBetaTNonneg : 0 ≤ Real.log (g.β * sc.T) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le (le_trans (one_le_pow₀ hOneLeT) hβ) hOneLeT)
  have hErrorSumNonneg : 0 ≤ ∑ α, (s α p * (3 * g.η) + 200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) := by
    refine Finset.sum_nonneg fun α _ => ?_
    have := (hC.weights α p).1
    positivity
  have hTotalLeBetaDivT : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) + 2 * (2 * sc.T ^ 3) ≤ g.β / sc.T := by
    have e1 : g.β * sc.T * (2 * (sc.T ^ 3)⁻¹) = 2 * g.β / sc.T ^ 2 := by field_simp
    have a1 : 2 * g.β / sc.T ^ 2 ≤ g.β / (2 * sc.T) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 0 ≤ g.β * sc.T * (sc.T - 4) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    have hEightLeTSix : (8 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    have hEightTFourLeTTen : 8 * sc.T ^ 4 ≤ sc.T ^ 10 := by
      calc 8 * sc.T ^ 4 ≤ sc.T ^ 6 * sc.T ^ 4 := mul_le_mul_of_nonneg_right hEightLeTSix (by positivity)
        _ = sc.T ^ 10 := by ring
    have a2 : 2 * (2 * sc.T ^ 3) ≤ g.β / (2 * sc.T) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have a3 : g.β / (2 * sc.T) + g.β / (2 * sc.T) = g.β / sc.T := by field_simp; ring
    rw [e1]
    linarith
  have hTCubeNonneg : 0 ≤ sc.T ^ 3 := by positivity
  rw [hR]
  linarith [hLocalEstimate, hb, hTotalLeBetaDivT, hErrorSumNonneg]

end ZeroEstimates.Field.Quantitative2.LowerBound
