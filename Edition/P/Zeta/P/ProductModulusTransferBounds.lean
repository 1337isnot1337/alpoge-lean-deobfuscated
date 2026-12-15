/- Reading edition
Controls the growth of Witt input parameters under a product modulus transformation and
relates independent modular coordinates to stacks indexed by a disjoint sum.
-/

module

public import P.Zeta.T.ThresholdModulusLift
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.R.RestrictionAndModulusTransferBounds
public import P.Zeta.R.RationalPerturbationPathEstimates
public import P.Zeta.B.BalancedScalePathApproximations
public import P.ZeroEstimates.M.ModularCouplingsAndConeDistanceFormula
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFamilyTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

theorem three_le_log_of_billion_le {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

theorem log_31622_le : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

theorem sqrt_log_cost_le_and_le_half {c z S₁ deltaR θ : ℝ} (hcz : 1 ≤ c * z) (hCZLeS : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ deltaR) (hThetaNonneg7 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / deltaR)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / deltaR)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have hDeltaLower3 : 0 < deltaR := lt_of_lt_of_le (by positivity) hδ
  have hThreeLeLogS : 3 ≤ Real.log S₁ := three_le_log_of_billion_le hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have hOneLeT : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have hTPos : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have hSqrtTwoLe : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have hSqrtTwoPos : 0 < √2 := by positivity
  have hLogSqrtTwoLe : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hCZLeS
  have hLogTLe : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log hTPos htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / deltaR ≤ S₁ := by
    rw [div_le_iff₀ hDeltaLower3]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / deltaR) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / deltaR ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / deltaR) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul hSqrtTwoPos.ne' hTPos.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) hSqrtTwoLe hSqrtTwoPos.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have hMainBound : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / deltaR)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg hTPos.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have hLEq : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have hLogULe : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := log_31622_le
      linarith
    have hLNonneg : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu hLNonneg
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [hLEq]; have := mul_le_mul_of_nonneg_left hLogULe (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have hQuadNonneg : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have hS1Eq : S₁ = u ^ 2 := hu.symm
    nlinarith


variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem witt_inputs_product_transform {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) (θ : ℝ≥0) (hThetaLeOne : (θ : ℝ) ≤ 1) {s : ℝ} (hs : 1 ≤ s)
    (hs₁ : s ≤ S₁) (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s ^ 2) {y : StructuralData w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 200 * s * (1 + Real.log (s / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (PrimePowerApproximation.thresholdLift θ q' y) (R + 200 * s * (1 + Real.log (s / δ)) + 10)
      (D + 20 * S₁ ^ 6 * Real.log S) (o + 30 * δ) := by
  have hθ : (θ : ℝ) ≤ S₁ := by linarith [hr.hBase3]
  have hro : ModulusTransfer.ScaleConditions2 S S₁ δ := ⟨hr.hBase3, hr.hPowMulLe2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hBase3]) (by linarith [hr.hBase3])) hr.lo_le2, hr.hInvLeOne, hr.output⟩
  intro V hV
  obtain ⟨h1, hGeneratedAux, hS, hDeltaLower3, hinv, hLamBound, -⟩ := hro.exists_generated_comparable
  have hδ := hr.lo_le2
  have hδ1 := hr.hInvLeOne
  have hComparableAux := hro.four_mul_pow_six_mul_log_le_half
  have h4 := hro.scaled_quartic_log_le_sixth
  have hS₁ := hr.hBase3
  have hPairNondeg := nondegenerate_comp_balanced (ModulusTransfer.balanced_residue_add (q := q) q') V hV
  have hV1 : Uniform2 fun o => (V o).1 := nondegenerate_comp_balanced fst_isBalanced V hV
  have hV2 : Uniform2 fun o => (V o).2 := nondegenerate_comp_balanced snd_isBalanced V hV
  have hOneLeProdQ := ModulusTransfer.one_le_prod_moduli q
  have hOneLeProdQPrime := ModulusTransfer.one_le_prod_moduli q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have hLogProdQNonneg : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg hOneLeProdQ
  have hLogProdQPrimeNonneg : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg hOneLeProdQPrime
  have hFstLoc : Loc fun o => (V o).1 := hV.1.comp Prod.fst
  have hZ2 : Loc fun o => (V o).2 := hV.1.comp Prod.snd
  have hHFstLeSSq : H (fun o => (V o).1) ≤ s ^ 2 := by
    rw [Uniform2.H hV1, ModulusTransfer.card_pi_zmod_eq_prod]
    linarith
  have hHSndLeSSq : H (fun o => (V o).2) ≤ s ^ 2 := by
    rw [Uniform2.H hV2, ModulusTransfer.card_pi_zmod_eq_prod]
    linarith
  have hLogCardProdLeSSq : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ s ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, ModulusTransfer.card_pi_zmod_eq_prod, ModulusTransfer.card_pi_zmod_eq_prod]
    exact hH
  have hLogSOverDeltaNonneg : 0 ≤ Real.log (s / δ) := Real.log_nonneg (by rw [le_div_iff₀ hDeltaLower3]; linarith)
  have hThetaNonneg7 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hThetaSNonneg : 0 ≤ (θ : ℝ) * s := mul_nonneg hThetaNonneg7 (by linarith)
  have hThetaSLogNonneg : 0 ≤ (θ : ℝ) * s * Real.log (s / δ) := mul_nonneg hThetaSNonneg hLogSOverDeltaNonneg
  have hSLogNonneg : 0 ≤ s * Real.log (s / δ) := mul_nonneg (by linarith) hLogSOverDeltaNonneg
  have hThetaDeltaNonneg : 0 ≤ (θ : ℝ) * δ := mul_nonneg hThetaNonneg7 hDeltaLower3.le
  have hThetaSLe : (θ : ℝ) * s ≤ s := by nlinarith
  have hThetaSLogLe : (θ : ℝ) * s * Real.log (s / δ) ≤ s * Real.log (s / δ) := mul_le_mul_of_nonneg_right hThetaSLe hLogSOverDeltaNonneg
  have hThetaDeltaLe : (θ : ℝ) * δ ≤ δ := by nlinarith
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hDeltaEighthLeOne : δ / 8 ≤ 1 := by linarith
  have hInvSLeDeltaEighth : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) hGeneratedAux) hη
  have hS1PowLogNonneg : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hTwoLeS1 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := ModulusTransfer.approx_add_smul_partition hro (h _ hPairNondeg) hR (by linarith) θ hθ hZ2 hs hs₁ hHSndLeSSq hInvSLeDeltaEighth hDeltaEighthLeOne
  have hA2 := ModulusTransfer.approx_add_smul_partition hro hA1 (by linarith) (by linarith) 2 hTwoLeS1 hFstLoc hs hs₁ hHFstLeSSq hInvSLeDeltaEighth hDeltaEighthLeOne
  rw [h2] at hA2
  have hMainAtTwo := ModulusTransfer.approx_add_smul_partition hro hA2 (by linarith) (by linarith) 2 hTwoLeS1 hZ2 hs hs₁ hHSndLeSSq hInvSLeDeltaEighth hDeltaEighthLeOne
  rw [h2] at hMainAtTwo
  have hfix := (reweight 2 Prod.snd (reweight 2 Prod.fst (liftModulusFamily θ q' y))).fix V hV
  have hAuxAtTwo := ModulusTransfer.approx_cut_out_in_weight hro hη hDeltaEighthLeOne hV hfix 2 hTwoLeS1 hs hs₁ hLogCardProdLeSSq hMainAtTwo (by rw [h2]; linarith) (by linarith)
  rw [h2] at hAuxAtTwo
  have hMainAtTheta := ModulusTransfer.approx_add_smul_partition hro hAuxAtTwo (by linarith) (by linarith) θ hθ hFstLoc hs hs₁ hHFstLeSSq hInvSLeDeltaEighth hDeltaEighthLeOne
  have hFixV := (reweight θ Prod.fst (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y))).fix V hV
  have hAuxAtTheta := ModulusTransfer.approx_cut_out_in_weight hro hη hDeltaEighthLeOne hV hFixV θ hθ hs hs₁ hLogCardProdLeSSq hMainAtTheta (by linarith) (by linarith)
  exact Setup2.PathApproximation.mono _ hAuxAtTheta (by linarith) (by linarith) (by linarith)

theorem mutuallyIndep_of_nondegenerate_box {κ : Type} [Fintype κ] [DecidableEq κ] {m : κ → ℕ} [∀ k, NeZero (m k)]
    {X : SampleDomain → ∀ k, ZMod (m k)} (hX : Uniform2 X) : mutuallyIndep fun k o => X o k := by
  refine ⟨fun k => (ZeroEstimates.nondegenerate_component3 (X := fun k o => X o k) hX k).1, fun c => ?_⟩
  have h1 : prob (fun ω => ∀ k, X ω k = c k) = 1 / Fintype.card (∀ k, ZMod (m k)) := by
    rw [← hX.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ k, prob (fun ω => X ω k = c k) = 1 / (m k : ℝ) := by
    intro k
    rw [(ZeroEstimates.nondegenerate_component3 (X := fun k o => X o k) hX k).2 (c k), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun k _ => h2 k, Fintype.card_pi]
  simp [ZMod.card]

theorem controlled_box_of_stacks_sum (A : ∀ α, StructuralData w (ZMod (q α))) (B : ∀ α, StructuralData w (ZMod (q' α))) :
    ControlledApprox (comap2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeCoordinates.uniform_fibers_equiv _)
        (StructuralData.box (StructuralData.stack A) (StructuralData.stack B)))
      (StructuralData.stack fun s => Sum.rec (motive := fun s => StructuralData w (ZMod (Sum.elim q q' s))) A B s) 0 := by
  intro X hX
  have hEachNondegenerate : ∀ s, Uniform2 fun o => X o s := fun s => ZeroEstimates.nondegenerate_component3 (X := fun s o => X o s) hX s
  obtain ⟨𝒦, hKSpec, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel) (mutuallyIndep_of_nondegenerate_box hX)
    (x := fun s => (Sum.rec (motive := fun s => StructuralData w (ZMod (Sum.elim q q' s))) A B s).Y fun o => X o s)
    (fun s => ⟨polar_of_firstMoment_eq_zero ((Sum.rec (motive := fun s => StructuralData w (ZMod (Sum.elim q q' s))) A B s).mean _ (hEachNondegenerate s)),
      (Sum.rec (motive := fun s => StructuralData w (ZMod (Sum.elim q q' s))) A B s).fix _ (hEachNondegenerate s)⟩)
  have huniv : (Finset.univ : Finset (σ ⊕ σ)) =
      Finset.univ.map Function.Embedding.inl ∪ Finset.univ.map Function.Embedding.inr := by
    ext x
    cases x <;> simp
  have key : (StructuralData.stack fun s => Sum.rec (motive := fun s => StructuralData w (ZMod (Sum.elim q q' s))) A B s).Y X =
      (comap2 (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (PrimeCoordinates.uniform_fibers_equiv _)
        (StructuralData.box (StructuralData.stack A) (StructuralData.stack B))).Y X := by
    change coneSum Finset.univ (fun s => (Sum.rec (motive := fun s => StructuralData w (ZMod (Sum.elim q q' s))) A B s).Y
        fun o => X o s) =
      coneSum Finset.univ (fun α => (A α).Y fun o => X o (Sum.inl α)) ⊞₂
        coneSum Finset.univ (fun α => (B α).Y fun o => X o (Sum.inr α))
    rw [huniv, MetricCone.FlatSubcone.cone_sum_union hKSpec (Finset.disjoint_map_inl_map_inr _ _) (fun i _ => hmem i),
      MetricCone.FlatSubcone.cone_sum_map hKSpec _ (fun i _ => hmem (Function.Embedding.inl i)),
      MetricCone.FlatSubcone.cone_sum_map hKSpec _ (fun i _ => hmem (Function.Embedding.inr i))]
    rfl
  rw [← key, dist_self]

end ZetaTheory.GradedFamilyTransfer
