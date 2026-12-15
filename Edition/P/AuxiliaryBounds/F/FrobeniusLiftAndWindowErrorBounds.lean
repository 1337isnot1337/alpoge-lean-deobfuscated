/- Reading edition
Combines Frobenius lift compatibility, a Gram lower bound and quadratic error estimates to
control a framed window comparison outside a finite exceptional set.
-/

module
public import P.AuxiliaryBounds.C.CombinedTestFamilyEstimates
public import P.AuxiliaryBounds.G.GroupAveragedLocalPairings
public import P.AuxiliaryBounds.L.LayeredDigitSumNormBounds
public import P.AuxiliaryBounds.P.ProfileStepInterlacingAndExcess
public import P.AuxiliaryBounds.L.LayeredDigitSumIdentities
public import P.AuxiliaryBounds.F.FrameGramBoundsForLayeredDigits
public import P.AuxiliaryBounds.S.ShearPairShiftedSteps
public import P.AuxiliaryBounds.P.PairedConeSquaredDistance
public import P.AuxiliaryBounds.F.FrameAtPrimeNondegeneracy
public import P.AuxiliaryBounds.C.ConeProfileExcessEstimates
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (system : Scheme2 D)

theorem frobenius_constantLift_box (x y : W.M.F) :
    ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (x ⊞₂ y) = ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) x ⊞₂ ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) y := by
  have hiso : Isometry (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) : W.M.F → FrobeniusProjectiveFiltration p W.M) := by
    refine Isometry.of_dist_eq fun a b => ?_
    have h1 := dist_sq_eq_norm_sq_sub_inner (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) a) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) b)
    have h2 := dist_sq_eq_norm_sq_sub_inner a b
    rw [← inner_self, ← inner_self, ProjectiveFiltration.gram_constantLift, ProjectiveFiltration.gram_constantLift, ProjectiveFiltration.gram_constantLift] at h1
    rw [← inner_self, ← inner_self] at h2
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 (h1.trans h2.symm)
  exact map_box_of_dist_eq hiso.lipschitz (fun a z => ProjectiveFiltration.constantLift_smul z a) (hiso.dist_eq x y)

theorem norm_box_le_add (x y : W.M.F) : norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := dist_box_eq_of_compatible x y 0 0
  rw [box_zero] at h
  exact h

theorem quadratic_error_le {R P ε₁ η θ δ M : ℝ} (hRSq2 : R ^ 2 = P) (hSizePos2 : 0 ≤ R) (hR : R ≤ 12 * M ^ 2) (hε0 : 0 ≤ ε₁)
    (hη : 0 ≤ η) (hErrorLeOne6 : η + ε₁ ≤ 1) (hThetaNonneg22 : 0 ≤ θ) (hThetaLeOne : θ ≤ 1) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) :
    (R + ε₁) ^ 2 - P + 2 * (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ +
      2 * η * (R + ε₁)) ≤ 200 * M ^ 2 * (η + ε₁) := by
  have hMNonneg20 : 0 ≤ M := by linarith
  have hEpsLeOne : ε₁ ≤ 1 := by linarith
  have hM2 : 1 ≤ M ^ 2 := by nlinarith
  have hMLeSq : M ≤ M ^ 2 := by nlinarith
  have hREps : R * ε₁ ≤ 12 * M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hR hε0
  have hEtaR : η * R ≤ η * (12 * M ^ 2) := mul_le_mul_of_nonneg_left hR hη
  have hEpsSq : ε₁ * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right (by linarith) hε0
  have hThetaDelta : θ * δ ≤ θ * ε₁ := mul_le_mul_of_nonneg_left hδ hThetaNonneg22
  have hThetaEps : θ * ε₁ ≤ 1 * ε₁ := mul_le_mul_of_nonneg_right hThetaLeOne hε0
  have hThetaEta : θ * (η * M ^ 2) ≤ 1 * (η * M ^ 2) := mul_le_mul_of_nonneg_right hThetaLeOne (mul_nonneg hη (sq_nonneg M))
  have hThetaM : θ * (M * ε₁) ≤ 1 * (M * ε₁) := mul_le_mul_of_nonneg_right hThetaLeOne (mul_nonneg hMNonneg20 hε0)
  have hMEps : M * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hMLeSq hε0
  have hEtaEps2 : η * ε₁ ≤ η * M ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hη
  have hEpsMSq : 1 * ε₁ ≤ M ^ 2 * ε₁ := mul_le_mul_of_nonneg_right hM2 hε0
  have hEtaMSq : 1 * η ≤ M ^ 2 * η := mul_le_mul_of_nonneg_right hM2 hη
  linarith

theorem scaled_quadratic_gap_le {t d b c c' P R ε E B : ℝ} (ht : 0 ≤ t) (h1 : d ^ 2 ≤ P) (h2 : b ^ 2 ≤ (R + ε) ^ 2)
    (h3 : t * (P - E) ≤ c' - c) (h4 : (R + ε) ^ 2 - P + 2 * E ≤ B) :
    (t * d) ^ 2 + (t * b) ^ 2 - 2 * (t * c' - t * c) ≤ t ^ 2 * B := by
  have t2 : 0 ≤ t ^ 2 := sq_nonneg t
  have r1 := mul_le_mul_of_nonneg_left h1 t2
  have r2 := mul_le_mul_of_nonneg_left h2 t2
  have hMulThree := mul_le_mul_of_nonneg_left h3 ht
  have hMulFour := mul_le_mul_of_nonneg_left h4 t2
  nlinarith

theorem neg_mass_sub_error_le_lift_gram {n : ℕ} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {ε δ : ℝ}
    (β : FrobeniusFiltrationApproximation system n E₁ E₂ A C ε δ) (I₀ : Finset CoordSlot) (g : RenamingGroup) {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    -mass2 p n A - mass2 p n C - δ ≤ pairing2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (g • indexElement W I₀)) β.η := by
  obtain ⟨B, u, -, hu, hg⟩ := exists_signed_digit_decomposition (W := W) (I₀ := I₀) (g := g) hDataZ
  rw [hg, frobenius_constantLift_box, inner_comm]
  have h1 := inner_box_left_of_compatible β.η (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) u) (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (B.neg2 W))
  have h2 := β.pos u hu
  have h3 := β.neg B
  rw [inner_comm] at h2 h3
  linarith

theorem framed_window_comparison_bound (hw : StandardWindowConventions) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : ProfileHypotheses t lam e S k i₀ n om) {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)} {N' : Finset (OnePoint (ZMod p))} {ε₁ δ M η : ℝ}
    (T : CombinedTestEstimate system n firstCoord secondCoord t lam e k om N' ε₁ δ) (hδ : δ ≤ ε₁) (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M)
    (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) (hη : 0 ≤ η) (hErrorLeOne6 : η + ε₁ ≤ 1)
    {s : OnePoint (ZMod p)} (hs : s ∉ N') {L L' : SampleDomain → ZMod (p ^ n)} (hF : IsAdaptedProjectiveBasis firstCoord secondCoord s L L')
    {Δ : Type} [Fintype Δ] {Z : SampleDomain → Δ} (hDataZ : Uniform2 (pair2 (pair2 firstCoord secondCoord) Z))
    {I₀ : Finset CoordSlot} {G : Subgroup RenamingGroup} [Fintype G] (hG : ∀ g ∈ G, rename2 g (restrictTo I₀) = restrictTo I₀) (w : FrobeniusProjectiveFiltration p W.M)
    (hz : nearFixed I₀ η ((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z))
    (hNormBound23 : norm2 (partitionValue W (restrictTo I₀)) ≤ M) (hNormLeM : norm2 (partitionValue W Z) ≤ M)
    (hNormLe21 : ∀ s' : OnePoint (ZMod p), mass2 p n (pS t lam e om n) + mass2 p n (qStep t lam e om n) - 6 * η * M ^ 2 ≤
      pairing2 (partitionValue W (restrictTo I₀)) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s')) {θ : ℝ≥0} (hθ : θ ≤ 1) :
    shiftedAveragedPairing I₀ G s t.toNNReal w θ ((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ≤
      shiftedAveragedPairing I₀ G s t.toNNReal w θ
          ((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) -
        t * pairing2 T.β.η w + t * norm2 w * √(200 * M ^ 2 * (η + ε₁)) := by
  classical
  obtain ⟨hE, hZNondeg, hIndep⟩ := nondegenerate_pair_iff.1 hDataZ
  have hPairNondeg : Uniform2 (pair2 L L') := Invariance2.IsAdaptedProjectiveBasis.exists_uniform_multiplier_of_lifts hF hE
  obtain ⟨hL₁, hL₂, hIndepL⟩ := nondegenerate_pair_iff.1 hPairNondeg
  have hTNonneg : 0 ≤ t := by linarith
  have hCoeT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t hTNonneg
  have hMNonneg20 : 0 ≤ M := by linarith
  have hThetaNonneg22 : (0 : ℝ) ≤ θ := θ.2
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hε0 : 0 ≤ ε₁ := dist_nonneg.trans (T.β.dist_le4 s)
  have hi₀ : i₀ ≤ n := by
    have h1 := h.hNBound5
    have h2 : (0 : ℝ) ≤ 1 / (2 * e) := by have := h.tPowInvPos; positivity
    exact_mod_cast (show (i₀ : ℝ) ≤ n by linarith)
  have hom : IsDecreasingProfile n om :=
    ⟨h.toBoundedStep.1, h.toBoundedStep.2.1, h.toBoundedStep.2.2.1, fun m hm => h.toBoundedStep.2.2.2 m (hi₀.trans hm)⟩
  obtain ⟨-, -, hAN, haN⟩ := profiles_isDecreasing h
  have hAux := (second_profiles_decreasing h).2.2.1
  obtain ⟨hpS, hQSpec, -, -⟩ := first_profiles_decreasing h
  have hqp : ∀ m, ∀ μ ∈ admissibleInterval p, qStep t lam e om n m μ ≤ pS t lam e om n m μ ∧
      pS t lam e om n (m + 1) μ ≤ qStep t lam e om n m μ := fun m μ hμ =>
    (profile_monotone_bounds h m (ProfileExcess.pos_of_mem_admissible_window hμ)).1
  have hca : ∀ m, ∀ μ ∈ admissibleInterval p, om m μ ≤ truncatedProfile om n m μ := fun m μ _ => by
    unfold truncatedProfile
    split_ifs with hm
    · exact le_self_add
    · simp [hom.2.2.2 m (not_lt.1 hm)]
  have hBounds : ∀ i μ, (truncatedProfile om n i μ : ℝ) ≤ 4 * M ∧ (om i μ : ℝ) ≤ 4 * M ∧
      (scaleProfile t lam e om n i μ : ℝ) ≤ 4 * M ∧ (lowerStageProfile t lam e om n i μ : ℝ) ≤ 4 * M := by
    intro i μ
    have hb := profiles_le_add h i μ
    have ho := h.omega_le i μ
    have hB : S + n + 2 ≤ 4 * M := by linarith
    refine ⟨?_, by linarith, ?_, hb.2.2.2.2.2.2.2.1.trans hB⟩
    · unfold truncatedProfile
      split_ifs
      · push_cast; linarith
      · simp; linarith
    · unfold scaleProfile
      split_ifs
      · exact hb.2.2.2.2.2.2.1.trans hB
      · simp; linarith
  have hny : norm2 (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ≤ 6 * M ^ 2 :=
    norm_layeredSum_pair_le system hw hM hn hnp hAN hom (fun i μ => (hBounds i μ).1) (fun i μ => (hBounds i μ).2.1) hPairNondeg
  have hNormLe : norm2 (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ≤ 6 * M ^ 2 :=
    norm_layeredSum_pair_le system hw hM hn hnp haN hAux (fun i μ => (hBounds i μ).2.2.1) (fun i μ => (hBounds i μ).2.2.2) hPairNondeg
  have hFixL : ∀ {a : ℕ → ℝ → ℝ≥0}, IsDecreasingProfile n a → Invariant2 L (layeredDigitSum system n a L) := fun ha =>
    ((system.generator_cone_flat_polar_and_fixed hL₁).2 _ (layered_digit_sum_mem_cone system ha)).2
  have hFixLPrime : ∀ {a : ℕ → ℝ → ℝ≥0}, IsDecreasingProfile n a → Invariant2 L' (layeredDigitSum system n a L') := fun ha =>
    ((system.generator_cone_flat_polar_and_fixed hL₂).2 _ (layered_digit_sum_mem_cone system ha)).2
  have hsum : InFixedPolar (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n (scaleProfile t lam e om n) L) := by
    rw [← weighted_sum_add system hAN haN hL₁]
    exact (equivariant_polar_layered_digit_sum system (WindowPartition.isDecreasingProfile_add2 hAN haN)).outputNode _ hL₁
  obtain ⟨hd, -, -⟩ := indep_product_formulas hIndepL ((equivariant_polar_layered_digit_sum system hAN).outputNode _ hL₁) ((equivariant_polar_layered_digit_sum system haN).outputNode _ hL₁) hsum
    (hFixL hAN) (hFixL haN) (hFixLPrime hom) (hFixLPrime hAux)
  have hdc : ∀ {a b : ℕ → ℝ → ℝ≥0}, IsDecreasingProfile n a → IsDecreasingProfile n b → logDistanceSq2 p n a b = logDistanceSq2 p n b a := fun ha hb => by
    rw [← dist_sq_layered_digit_sum system ha hb hL₁, ← dist_sq_layered_digit_sum system hb ha hL₁, dist_comm]
  obtain ⟨hPMem, hp2, hPSpec⟩ := LogIntegration.upperRay (p := p) hw h
  have hD : dist (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ^ 2 = (blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n)) := by
    rw [hd, dist_sq_layered_digit_sum system hAN haN hL₁, dist_sq_layered_digit_sum system hom hAux hL₂, hp2, hPSpec, hdc hAux hom, hdc haN hAN]
    ring
  obtain ⟨s', hs'⟩ : ∃ v : OnePoint (ZMod p), v ≠ s := by
    by_cases hWitness : s = OnePoint.infty
    · exact ⟨((0 : ZMod p) : OnePoint (ZMod p)), by rw [hWitness]; exact OnePoint.coe_ne_infty 0⟩
    · exact ⟨OnePoint.infty, fun h => hWitness h.symm⟩
  have hEmbNe : embed2 (K := PrimeFieldClosure p) p s ≠ embed2 (K := PrimeFieldClosure p) p s' := fun h =>
    hs' ((embed2 (K := PrimeFieldClosure p) p).injective h).symm
  have hX2 : norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') ^ 2 = (blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n)) := by
    rw [← inner_self, gram_projectiveForm_same system hpS hpS hQSpec hQSpec (fun m μ hμ => (hqp m μ hμ).1) (fun m μ hμ => (hqp m μ hμ).1) hE s']
  have hR : norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') ≤ 12 * M ^ 2 := by
    have h1 : dist (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ≤ norm2 (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') + norm2 (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') := by
      have h0 := dist_triangle (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') 0 (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L')
      rw [dist_comm (0 : W.M.F)] at h0
      exact h0
    have h2 : norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') = dist (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') :=
      (pow_left_inj₀ (normOf_nonneg _) dist_nonneg two_ne_zero).1 (hX2.trans hD.symm)
    linarith
  have hProps : InFixedPolar (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') ∧ Invariant2 (pair2 firstCoord secondCoord) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') := SaturatedFiltration.shiftedStep_polar_and_fixed system hpS hQSpec hE s'
  have hYX : pairing2 (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') = shiftedProfile p t lam e om n (truncatedProfile om n) om := by
    rw [frame_gram_eq_of_ne system hAN hom hpS hQSpec hca hqp hE hF hs']
    unfold shiftedProfile
    have e2 : ∑ m ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (truncatedProfile om n m ⊓ om m))
        (ZeroEstimates.cut2 p (pS t lam e om n m - qStep t lam e om n m)) =
        ∑ i ∈ Finset.range n, weightInner p (ZeroEstimates.cut2 p (om i)) (ZeroEstimates.cut2 p (tauProfile t lam e om n i)) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have h1 : truncatedProfile om n m ⊓ om m = om m := by
        funext μ
        simp only [Pi.inf_apply, truncatedProfile, if_pos (Finset.mem_range.1 hm)]
        exact inf_eq_right.2 le_self_add
      rw [h1]
      rfl
    rw [e2]
    rfl
  have hDetLL : determinedBy L (pair2 firstCoord secondCoord) ∧ determinedBy L' (pair2 firstCoord secondCoord) := by
    rcases id hF with ⟨g, -, hL, hL', -⟩
    refine ⟨fun ω ω' hω => ?_, fun ω ω' hω => ?_⟩ <;>
    · obtain ⟨h1, h2⟩ := Prod.mk.inj hω
      simp only [hL, hL', ratio_scalar_descends, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, h1, h2]
  have hFixedSum : Invariant2 (pair2 firstCoord secondCoord) (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') :=
    (stabilizer_fixed_closed_subcone (pair2 firstCoord secondCoord)).1.box _ (Invariant2.mono (hFixL hAN) hDetLL.1) _ (Invariant2.mono (hFixLPrime hom) hDetLL.2)
  have hGramEq : pairing2 ((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') = pairing2 (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') := by
    have h0 := (indep_product_formulas hIndep.symm (polar_partitionElement hZNondeg.1) DigitPartitionGeometry.zero_inFixedPolar
      (by rw [box_zero]; exact polar_partitionElement hZNondeg.1) (partitionElement_fixedByStabilizer hZNondeg.1) ((stabilizer_fixed_closed_subcone Z).1.zero) hFixedSum hProps.2).2.1
    rw [inner_zero_right2, zero_add, zero_box] at h0
    rw [box_comm (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') (partitionValue W Z), h0]
  have hPairingAll : ∀ g : G, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) T.β.η - T.β.η.degree4 ≤ t * (shiftedProfile p t lam e om n (truncatedProfile om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((mass2 p n (pS t lam e om n) + mass2 p n (qStep t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') + ε₁)) := by
    intro g
    have h2 := local_pairing_pair_sub_degree_le_gram p hEmbNe (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) 0 T.β.hasFiniteDegree
    rw [ProjectiveFiltration.local_pairing_zero_left, box_zero, add_zero] at h2
    have h3 := ProjectiveFiltration.gram_le_gram_genericFiber T.β.η (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀)))) (embed2 (K := PrimeFieldClosure p) p s')
    rw [ProjectiveFiltration.genericFiber_constantLift, inner_comm (T.β.η.eval2 _), inner_smul_left2, hCoeT] at h3
    have h4 := gram_add_rotated_index_le (hG g g.2) hz θ (y := (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')))
    have hfX : dist (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') ≤ ε₁ := T.β.dist_le4 s'
    have h5 := (abs_le.1 (abs_inner_sub_le_norm_mul_dist ((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s'))).2
    have hAbsBound := (abs_le.1 (abs_inner_sub_le_norm_mul_dist (partitionValue W (restrictTo I₀)) (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s'))).1
    have hnz : norm2 ((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ≤ 6 * M ^ 2 + M := (norm_box_le_add _ _).trans (by linarith)
    have hNormLeDist2 : norm2 (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) ≤ dist (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') + norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') := dist_triangle _ _ _
    have e1 : norm2 ((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) * dist (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') ≤ (6 * M ^ 2 + M) * ε₁ :=
      mul_le_mul hnz hfX dist_nonneg (by positivity)
    have e2 : norm2 (partitionValue W (restrictTo I₀)) * dist (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') ≤ M * ε₁ := mul_le_mul hNormBound23 hfX dist_nonneg hMNonneg20
    have hSPrime := hNormLe21 s'
    rw [hGramEq, hYX] at h5
    have hGramBound : pairing2 (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀)) (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) ≤ (shiftedProfile p t lam e om n (truncatedProfile om n) om + (6 * M ^ 2 + M) * ε₁ - θ * ((mass2 p n (pS t lam e om n) + mass2 p n (qStep t lam e om n)) - 6 * η * M ^ 2) + θ * M * ε₁ + 2 * η * (norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') + ε₁)) := by
      have m1 := mul_le_mul_of_nonneg_left
        (show (mass2 p n (pS t lam e om n) + mass2 p n (qStep t lam e om n)) - 6 * η * M ^ 2 - M * ε₁ ≤ pairing2 (partitionValue W (restrictTo I₀)) (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) by linarith) hThetaNonneg22
      have hMulNorm := mul_le_mul_of_nonneg_left (show norm2 (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) ≤ norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') + ε₁ by linarith)
        (show (0 : ℝ) ≤ 2 * η by linarith)
      linarith
    have hMulT := mul_le_mul_of_nonneg_left hGramBound hTNonneg
    linarith
  have hAllG : ∀ g : G, t * (shiftedProfile p t lam e om n (scaleProfile t lam e om n) (lowerStageProfile t lam e om n) - ε₁) + t * θ * (-mass2 p n (pS t lam e om n) - mass2 p n (qStep t lam e om n) - δ) ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) T.β.η - T.β.η.degree4 := by
    intro g
    have hr := T.upperRay s hs L L' hF
    simp only [ProjectiveFiltration.filtrationScore, Finset.sum_singleton] at hr
    rw [smul_box, smul_box]
    have c1 := ProjectiveFiltration.local_pairing_add_limit_le T.β.η (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ t.toNNReal • partitionValue W Z)
      (t.toNNReal • (θ • ((g : RenamingGroup) • indexElement W I₀)))
    have c2 := ProjectiveFiltration.local_pairing_add_limit_le T.β.η (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L')) (t.toNNReal • partitionValue W Z)
    have hGramNonneg : 0 ≤ pairing2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (t.toNNReal • partitionValue W Z)) T.β.η := by
      rw [ProjectiveFiltration.constantLift_smul, inner_smul_left2]
      exact mul_nonneg (NNReal.coe_nonneg _) (T.β.pos _ (Invariant2.fixed_by_finite_coord_stabilizer (partitionElement_fixedByStabilizer hZNondeg.1) hZNondeg.1))
    have hng : pairing2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) (t.toNNReal • (θ • ((g : RenamingGroup) • indexElement W I₀)))) T.β.η =
        t * θ * pairing2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) ((g : RenamingGroup) • indexElement W I₀)) T.β.η := by
      rw [ProjectiveFiltration.constantLift_smul, ProjectiveFiltration.constantLift_smul, inner_smul_left2, inner_smul_left2, hCoeT]
      ring
    have hn := neg_mass_sub_error_le_lift_gram system T.β I₀ (g : RenamingGroup) hZNondeg.1
    have hn' := mul_le_mul_of_nonneg_left hn (mul_nonneg hTNonneg hThetaNonneg22)
    linarith
  have hLemma := quadratic_error_le hX2 (normOf_nonneg _) hR hε0 hη hErrorLeOne6 hThetaNonneg22 hThetaLeOne hδ hM
  have hgb : ∀ g : G, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) w ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) w +
        (-(t * pairing2 T.β.η w) + t * norm2 w * √(200 * M ^ 2 * (η + ε₁))) := by
    intro g
    have hu := hPairingAll g
    have hl := hAllG g
    have hPairing := ProjectiveFiltration.local_pairing_diff_lower_bound2 (t.toNNReal • T.β.η) w (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀)))
      (t.toNNReal • (((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀)))
    rw [ProjectiveFiltration.local_pairing_smul_right, ProjectiveFiltration.local_pairing_smul_right, inner_smul_left2, normOf_smul, MetricCone.dist_smul_smul, hCoeT] at hPairing
    have hDistLe2 : dist (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀)) (((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀)) ≤ dist (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') := by
      have a1 := dist_box_eq_of_compatible ((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) (θ • ((g : RenamingGroup) • indexElement W I₀)) ((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) (θ • ((g : RenamingGroup) • indexElement W I₀))
      have a2 := dist_box_eq_of_compatible (layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') (partitionValue W Z) (layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') (partitionValue W Z)
      rw [dist_self, add_zero] at a1 a2
      exact a1.trans a2
    have hnb : norm2 T.β.η ≤ norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') + ε₁ := by
      have hPairingEq := ProjectiveFiltration.gram_le_gram_genericFiber T.β.η T.β.η (embed2 (K := PrimeFieldClosure p) p s')
      rw [inner_self, inner_self] at hPairingEq
      have hNormLe2 : norm2 T.β.η ≤ norm2 (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) := (pow_le_pow_iff_left₀ (normOf_nonneg _) (normOf_nonneg _) two_ne_zero).1 hPairingEq
      have hNormLeDist : norm2 (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) ≤ dist (T.β.η.eval2 (embed2 (K := PrimeFieldClosure p) p s')) (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') + norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') := dist_triangle _ _ _
      linarith [T.β.dist_le4 s']
    have hDistLe : dist (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀)) (((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀)) ^ 2 ≤ (blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n)) := hD ▸ pow_le_pow_left₀ dist_nonneg hDistLe2 2
    have hNormSqLe : norm2 T.β.η ^ 2 ≤ (norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') + ε₁) ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) hnb 2
    have hDiffEq : t * (shiftedProfile p t lam e om n (scaleProfile t lam e om n) (lowerStageProfile t lam e om n) - shiftedProfile p t lam e om n (truncatedProfile om n) om) = t * (blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n)) := by rw [hPMem]
    have hLowerEq : t * ((blockMinGram p n (pS t lam e om n) (pS t lam e om n) + blockMinGram p n (qStep t lam e om n) (qStep t lam e om n)) - (ε₁ + θ * δ + (6 * M ^ 2 + M) * ε₁ + 6 * θ * η * M ^ 2 + θ * M * ε₁ + 2 * η * (norm2 (pairedCone system n (pS t lam e om n) (qStep t lam e om n) firstCoord secondCoord s') + ε₁))) ≤ ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) T.β.η -
        ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) T.β.η := by
      linarith
    have t2 : 0 ≤ t ^ 2 := sq_nonneg t
    have hQ := scaled_quadratic_gap_le hTNonneg hDistLe hNormSqLe hLowerEq hLemma
    have hs1 := (Real.sqrt_le_sqrt hQ).trans_eq
      (show √(t ^ 2 * (200 * M ^ 2 * (η + ε₁))) = t * √(200 * M ^ 2 * (η + ε₁)) by rw [Real.sqrt_mul t2, Real.sqrt_sq hTNonneg])
    have hMulS := mul_le_mul_of_nonneg_right hs1 (normOf_nonneg w)
    linarith
  unfold shiftedAveragedPairing
  calc (𝔼 g : G, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (truncatedProfile om n) L ⊞₂ layeredDigitSum system n om L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) w)
      ≤ 𝔼 g : G, (ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p s) (t.toNNReal • (((layeredDigitSum system n (scaleProfile t lam e om n) L ⊞₂ layeredDigitSum system n (lowerStageProfile t lam e om n) L') ⊞₂ partitionValue W Z) ⊞₂ θ • ((g : RenamingGroup) • indexElement W I₀))) w +
          (-(t * pairing2 T.β.η w) + t * norm2 w * √(200 * M ^ 2 * (η + ε₁)))) :=
        Finset.expect_le_expect fun g _ => hgb g
    _ = _ := by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
      ring

end ZeroEstimates
