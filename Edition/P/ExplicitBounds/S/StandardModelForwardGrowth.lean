/- Reading edition
Enlarges the complexity allowance for a standard model, bounds two degree and growth
expressions by the next growth function, and constructs the constant coefficient and
correction polynomial for the forward step, with weight bounds, nonvanishing of the
constant coefficient, and the evaluation identity at every frame realization.
Warning: `third_joint_of_generation_and_bounds` states only that the degree is at most
the complexity bound. `hThetaLe5` defines the coordinate difference and `hDNe` defines
the pulled delta power. None states a joint bound, a theta bound, or a disequality.
-/

import P.ExplicitBounds.L.LaurentFramesAndWittEliminationConditions
import P.ExplicitBounds.G.GenericWittSolutionWeights

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.OrderedLevels
open ArithmeticCore ArithmeticCore.V AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Vojta
  ProjectiveEstimates.OrderedLevels.baseMultipleFromRootExpansion
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

section Main

private theorem isStandard_mono {g g' : ℕ} (hg : g ≤ g') {γ Φ : Type} [Fintype γ] [Fintype Φ] {s : ℕ}
    {𝓜 : Construction6.FrameSpecialization γ s Φ Unit} {I : Ideal (MvPolynomial γ ℤ)} (h : IsStandard g 𝓜 I) : IsStandard
        g' 𝓜 I := by
  unfold IsStandard EffectiveChain.frameSpecializationBounded UnivariateCoefficientBound Bounded2 at *
  obtain ⟨h1, h2, hb1, hb2, ⟨hBBound, hProductEstimate⟩, hMulLe, hLeMul⟩ := h
  have hp : 2 ^ g ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg
  exact ⟨h1, h2, hb1.trans hg, ⟨hb2.1.trans hg, hb2.2.trans hp⟩,
    ⟨hBBound.trans hg, fun k => ⟨(hProductEstimate k).1.trans hg, (hProductEstimate k).2.trans hp⟩⟩,
    fun f => ⟨(hMulLe f).1.trans hg, fun k => ⟨((hMulLe f).2 k).1.trans hg, ((hMulLe f).2 k).2.trans hp⟩⟩,
    fun β => ⟨(hLeMul β).1.trans hg, (hLeMul β).2.trans hp⟩⟩

private theorem add_two_pow_four_le_growth {a : ℕ} {G : ℕ → ℕ} (hG : AdmissibleGrowth a G) (x : ℕ) :
    (x + 2) ^ 4 ≤ G x := by
  refine le_trans ?_ (hG.2 x)
  unfold baseGrowth
  have h4 : 4 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ a + 10) 2)
  calc (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4

private theorem model_degree_terms_le_next_growth {a : ℕ} {G G' : ℕ → ℕ} (hForwardStep : ForwardStep a G G') {g d E : ℕ}
    (third_joint_of_generation_and_bounds : d ≤ g) (hE : E ≤ G (2 * g)) :
    d * G (2 * g) ≤ G' g ∧ E * g + d * G (2 * g) + d * (E * g + g) ≤ G' g := by
  have hG := hForwardStep.1
  have hLeShiftedFourthPow : ∀ x, x ≤ (x + 2) ^ 4 := fun x =>
    le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by norm_num) _)
  have hle : ∀ x, x ≤ G x := fun x => (hLeShiftedFourthPow x).trans (add_two_pow_four_le_growth hG x)
  have h2g : 2 * g ≤ G g := by
    refine le_trans ?_ (add_two_pow_four_le_growth hG g)
    calc 2 * g ≤ (g + 2) * (g + 2) := by nlinarith
      _ = (g + 2) ^ 2 := by ring
      _ ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hby : G (2 * g) ≤ G (G g) := hG.1 h2g
  have hgy : g ≤ G (G g) := (hle g).trans (hle _)
  have hF : G (G (G g)) ≤ G' g := by
    have hmono : Monotone fun k => G^[k] g := monotone_nat_of_le_succ fun k => by
      simp only [Function.iterate_succ_apply']
      exact hle _
    have h3 : G^[3] g = G (G (G g)) := rfl
    rw [← h3]
    exact (hmono (by norm_num : 3 ≤ 9)).trans (hForwardStep.2 g)
  generalize G (G g) = y at hby hgy hF
  generalize G (2 * g) = b at hby hE ⊢
  have hSumLeShiftedFourthPow : y * y + y * y + y * (y * y + y) ≤ (y + 2) ^ 4 := by
    have : (y + 2) ^ 4 = y * y * y * y + 8 * (y * y * y) + 24 * (y * y) + 32 * y + 16 := by ring
    rw [this]
    nlinarith [Nat.zero_le (y * y * y * y)]
  have hGAtY := add_two_pow_four_le_growth hG y
  have h1 : E * g ≤ y * y := Nat.mul_le_mul (hE.trans hby) hgy
  have h2 : d * b ≤ y * y := Nat.mul_le_mul (third_joint_of_generation_and_bounds.trans hgy) hby
  have h3 : d * (E * g + g) ≤ y * (y * y + y) :=
    Nat.mul_le_mul (third_joint_of_generation_and_bounds.trans hgy) (Nat.add_le_add h1 hgy)
  constructor <;> omega

theorem standard_model_forward_bound : baseMultipleFromRootExpansion := by
  intro a G G' hForwardStep hJC γ Φ _ _ s 𝓜 I n g hV hn hna p _ c hc P hP hgen
  classical
  have hV2 : IsStandard (2 * g) 𝓜 I := isStandard_mono (by omega) hV
  obtain ⟨hM, hVAux, hB⟩ := hV
  unfold EffectiveChain.frameSpecializationBounded UnivariateCoefficientBound Bounded2 at hB
  obtain ⟨E, hE, hESpec⟩ := hJC γ Φ s 𝓜 I n (2 * g) hV2 hn hna
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  set d := 𝓜.W.natDegree with hd
  have third_joint_of_generation_and_bounds : d ≤ g := hB.2.2.1.1
  have hdl : 𝓜.dl.totalDegree ≤ g := hB.2.1.1
  obtain ⟨hPAux, hPb⟩ := model_degree_terms_le_next_growth hForwardStep third_joint_of_generation_and_bounds hE
  set b := G (2 * g) with hb
  set w : ℝ := (p : ℝ) / (p : ℝ) ^ (m + 1) with hw
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hw0 : 0 ≤ w := by positivity
  have hw1 : w ≤ 1 := by
    rw [hw, div_le_one (by positivity)]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (m + 1) := pow_le_pow_right₀ hp1 (by omega)
  have hX : ∀ {ι : Type} (i : ι),
      (X (baseMultipleFromRootExpansion.zerothCoordIdx hm1 i) : CoordPolynomial (PrimeFieldClosure p) fun _ : ι => m + 1) ∈ weightAtMost p _ _ 1 w :=
    fun i => by
      rw [hw, ← baseMultipleFromRootExpansion.coordWeight_baseCoordinate (p := p) hm1 i]
      exact baseMultipleFromRootExpansion.var_mem_weight_at_most _
  obtain ⟨a₁, a₂, b₁, e₁, hK⟩ := hVAux
  set coordDiff : CoordPolynomial (PrimeFieldClosure p) (fun _ : Φ => m + 1) :=
    X (baseMultipleFromRootExpansion.zerothCoordIdx hm1 a₁) - X (baseMultipleFromRootExpansion.zerothCoordIdx hm1 a₂) with hThetaLe5
  have hCoordDiffWeight : coordDiff ∈ weightAtMost p _ _ 1 w := Submodule.sub_mem _ (hX a₁) (hX a₂)
  have hQ : ∀ i : Fin d,
      P * coordDiff ^ (i : ℕ) ∈ weightAtMost p (fun _ : Φ => m + 1) (PrimeFieldClosure p) 1 ((2 * g : ℕ) : ℝ) := fun i => by
    refine baseMultipleFromRootExpansion.mem_weight_at_most_of_le7 ?_ (mul_mem_weightAtMost hP (pow_mem_weight_le hCoordDiffWeight i))
    have hi : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast (i.2.le.trans third_joint_of_generation_and_bounds)
    have : ((i : ℕ) : ℝ) * w ≤ g := (mul_le_of_le_one_right (by positivity) hw1).trans hi
    push_cast
    linarith
  choose M hEntryMem hMatrixSpec using fun i : Fin d => hESpec p c hc (P * coordDiff ^ (i : ℕ)) (hQ i)
  simp only [Nat.add_sub_cancel] at hMatrixSpec
  obtain ⟨coordMatrix, hCoordMatrixSpec⟩ : ∃ coordMatrix : Matrix (Fin d) (Fin d) (CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => m + 1),
      ∀ i j, M i j = coordMatrix i j :=
    ⟨Matrix.of M, fun _ _ => rfl⟩
  simp only [hCoordMatrixSpec] at hEntryMem hMatrixSpec
  let pull : (CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => m + 1) →ₐ[PrimeFieldClosure p] CoordPolynomial (PrimeFieldClosure p) fun _ : Φ => m + 1 :=
    aeval fun u => X (baseMultipleFromRootExpansion.relabelCoord (𝓜.fr 𝓜.root) u)
  have hWittFamilySpec : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S)
      (Θ : WittVector p S) (v : CoordinateFamily p Φ S), isWittFrameRealization 𝓜 p c T Θ v →
      (∀ Q, ev (PrimeFieldClosure p) _ v (pull Q) = ev (PrimeFieldClosure p) _ T Q) ∧ ev (PrimeFieldClosure p) _ v coordDiff = Θ.coeff 0 := by
    intro S _ _ T Θ v hSpecData
    have hMappedCoeffs : vanishesOnIdeal I fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g) :=
      baseMultipleFromRootExpansion.vanishesOnIdeal_map (WittVector.map (algebraMap (PrimeFieldClosure p) S)) hc
    have hH := hM (WittVector p S) _ T Θ v hMappedCoeffs hSpecData.1 hSpecData.2.1 hSpecData.2.2
    have hK' := hK (WittVector p S) _ T Θ v hMappedCoeffs hSpecData.1 hSpecData.2.1 hSpecData.2.2
    refine ⟨fun Q => ?_, ?_⟩
    · have h : (ev (PrimeFieldClosure p) (fun _ : Φ => m + 1) v).comp pull = ev (PrimeFieldClosure p) _ T :=
        MvPolynomial.algHom_ext fun u => by
          simp only [AlgHom.comp_apply, pull, aeval_X]
          rw [ev_X, ev_X]
          exact congrArg (fun z => WittVector.coeff z u.1.2) (hH.2.2.1 u.1.1)
      exact DFunLike.congr_fun h Q
    · rw [hThetaLe5, map_sub, ev_X, ev_X, ← hK'.1, ← WittVector.constantCoeff_apply, map_sub]
      rfl
  set δ := baseMultipleFromRootExpansion.zerothCoordHom p (m + 1) hm1 c 𝓜.dl with hδ
  have hThetaFamilySpec : ∀ (S : Type) [CommRing S] [Algebra (PrimeFieldClosure p) S] (T : CoordinateFamily p (Fin s) S) (Θ : WittVector p S)
      (v : CoordinateFamily p Φ S), isWittFrameRealization 𝓜 p c T Θ v → IsUnit (ev (PrimeFieldClosure p) _ T δ) := fun S _ _ T Θ v hSpecData => by
    rw [hδ, baseMultipleFromRootExpansion.ev_zeroth_coord_hom_eq_coeff_zero]
    exact hSpecData.1.map (WittVector.constantCoeff (p := p) (R := S))
  by_cases hDeltaZero : δ = 0
  · refine ⟨1, baseMultipleFromRootExpansion.mem_weight_at_most_of_le7
      (by positivity) baseMultipleFromRootExpansion.one_mem_weight_at_most3, 0, Submodule.zero_mem _, one_ne_zero, ?_⟩
    intro S _ _ T Θ v hSpecData
    have hu := hThetaFamilySpec S T Θ v hSpecData
    rw [hDeltaZero, map_zero] at hu
    have : Subsingleton S := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 hu)
    exact Subsingleton.elim _ _
  set χ := coordMatrix.charpoly with hχ
  have hChiCoeffWeight : ∀ k, χ.coeff k ∈ weightAtMost p _ _ 1 ((d : ℝ) * b) :=
    baseMultipleFromRootExpansion.charpoly_coeff_mem_weightAtMost coordMatrix (Nat.cast_nonneg _) fun i j => hEntryMem i j
  have hDeltaWeight : δ ∈ weightAtMost p _ _ 1 ((g : ℝ) * w) := by
    have hDeltaEval : δ = eval₂ (Int.castRingHom _)
        (Sum.elim
            (fun g => C ((c g).coeff 0)) fun i => X (baseMultipleFromRootExpansion.zerothCoordIdx hm1 i)) 𝓜.dl := rfl
    have h := baseMultipleFromRootExpansion.eval_int_poly_mem_weightAtMost (p := p) 𝓜.dl
      (Sum.elim
          (fun g => C ((c g).coeff 0)) fun i => X (baseMultipleFromRootExpansion.zerothCoordIdx hm1 i)) hw0 fun i => by
        cases i with
        | inl g => exact baseMultipleFromRootExpansion.mem_weight_at_most_of_le7 hw0 (baseMultipleFromRootExpansion.constant_mem_weight_at_most _)
        | inr i => exact hX i
    rw [hDeltaEval]
    exact baseMultipleFromRootExpansion.mem_weight_at_most_of_le7 (mul_le_mul_of_nonneg_right (by exact_mod_cast hdl) hw0) h
  have hpd : ∀ {x : ℝ} {Q : CoordPolynomial (PrimeFieldClosure p) fun _ : Fin s => m + 1}, Q ∈ weightAtMost p _ _ 1 x →
      pull Q ∈ weightAtMost p (fun _ : Φ => m + 1) (PrimeFieldClosure p) 1 x := fun hQ =>
    baseMultipleFromRootExpansion.aeval_mem_weight_at_most _
        (fun u => by rw [← baseMultipleFromRootExpansion.coordWeight_relabelCoord (𝓜.fr 𝓜.root) u]; exact baseMultipleFromRootExpansion.var_mem_weight_at_most _) hQ
  set pulledDeltaPow := pull δ ^ (E * p ^ m) with hDNe
  have hPulledDeltaPowWeight : pulledDeltaPow ∈ weightAtMost p _ _ 1 ((E : ℝ) * g) := by
    refine baseMultipleFromRootExpansion.mem_weight_at_most_of_le7 (le_of_eq ?_) (pow_mem_weight_le (hpd hDeltaWeight) (E * p ^ m))
    have hp0 : (p : ℝ) ≠ 0 := by positivity
    rw [hw]
    field_simp
    push_cast
    ring
  set P' := -(pulledDeltaPow * ∑ k ∈ Finset.range d, pull (χ.coeff (k + 1)) * (pulledDeltaPow * P) ^ k) with hP'
  have hPPrimeWeight : P' ∈ weightAtMost p _ _ 1 ((E : ℝ) * g + ((d : ℝ) * b + d * (E * g + g))) := by
    refine Submodule.neg_mem _ (mul_mem_weightAtMost hPulledDeltaPowWeight (Submodule.sum_mem _ fun k hk => ?_))
    have hk : (k : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.1 hk).le
    refine baseMultipleFromRootExpansion.mem_weight_at_most_of_le7 ?_ (mul_mem_weightAtMost (hpd (hChiCoeffWeight (k + 1))) (pow_mem_weight_le (mul_mem_weightAtMost hPulledDeltaPowWeight hP) k))
    have : (0 : ℝ) ≤ E * g + g := by positivity
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hk this)
  refine ⟨χ.coeff 0, baseMultipleFromRootExpansion.mem_weight_at_most_of_le7 (by exact_mod_cast hPAux) (hChiCoeffWeight 0), P',
    baseMultipleFromRootExpansion.mem_weight_at_most_of_le7 (by exact_mod_cast (le_of_eq_of_le (by ring) hPb)) hPPrimeWeight, ?_, ?_⟩
  · have hMatrixDetNeZero : coordMatrix.det ≠ 0 := by
      obtain ⟨theta, hThetaLe, hThetaSpec, hThetaSpecTwo, hTPow, hThetaLeU⟩ := baseMultipleFromRootExpansion.exists_generic_witt_solution 𝓜 hm1 c hM hc
      have : IsDomain (Localization.Away δ) :=
        IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hDeltaZero)
      have hpu := hWittFamilySpec _ theta hThetaLe hThetaSpec hThetaSpecTwo
      have hCoordEq : ∀ i : Fin d, ((evalParamsAndVars (fun g => WittVector.map
          (algebraMap (PrimeFieldClosure p) (AdjoinRoot (baseMultipleFromRootExpansion.localizedZerothCoordPolynomial 𝓜 hm1 c))) (c g)) theta 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (PrimeFieldClosure p) _ hThetaSpec P) * AdjoinRoot.root _ ^ (i : ℕ) =
          ∑ j : Fin d, algebraMap (Localization.Away δ) _ (algebraMap _ _ (coordMatrix i j)) *
            AdjoinRoot.root _ ^ (j : ℕ) := fun i => by
        have h := hMatrixSpec i _ theta hThetaLe hThetaSpec hThetaSpecTwo
        rw [map_mul, map_pow, hpu.2, hThetaLeU] at h
        simp only [hTPow] at h
        rw [mul_assoc]
        exact h
      generalize hCoeffDef : ((evalParamsAndVars (fun g => WittVector.map
          (algebraMap (PrimeFieldClosure p) (AdjoinRoot (baseMultipleFromRootExpansion.localizedZerothCoordPolynomial 𝓜 hm1 c))) (c g)) theta 𝓜.dl).coeff 0
              ^
            (E * p ^ m) *
            ev (PrimeFieldClosure p) _ hThetaSpec P) = thetaUnit at hCoordEq
      have hDefiningPolyMonic := baseMultipleFromRootExpansion.localizedEquation_monic 𝓜 hm1 c
      have hdim : (AdjoinRoot.powerBasis' hDefiningPolyMonic).dim = d := by
        rw [AdjoinRoot.powerBasis'_dim, baseMultipleFromRootExpansion.localizedZerothCoordPolynomial, (𝓜.monic.1.map _).natDegree_map,
          𝓜.monic.1.natDegree_map]
      let bs := (AdjoinRoot.powerBasis' hDefiningPolyMonic).basis.reindex (finCongr hdim)
      have hbs : ∀ k : Fin d, bs k = AdjoinRoot.root _ ^ (k : ℕ) := fun k => by
        simp [bs, Module.Basis.reindex_apply, PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
      have hLeftMulMatrixEq : Algebra.leftMulMatrix bs thetaUnit =
          (coordMatrix.map (algebraMap _ (Localization.Away δ))).transpose := by
        ext k j
        rw [Algebra.leftMulMatrix_eq_repr_mul, hbs j, hCoordEq j]
        have : ∑ l : Fin d, algebraMap (Localization.Away δ) (AdjoinRoot (baseMultipleFromRootExpansion.localizedZerothCoordPolynomial 𝓜
            hm1 c))
              (algebraMap _ _ (coordMatrix j l)) * AdjoinRoot.root _ ^ (l : ℕ) =
            ∑ l, (algebraMap _ (Localization.Away δ) (coordMatrix j l)) • bs l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hbs l, Algebra.smul_def]
        rw [this, Module.Basis.repr_sum_self]
        rfl
      have hnorm :
          Algebra.norm (Localization.Away δ) thetaUnit = algebraMap _ (Localization.Away δ) coordMatrix.det := by
        rw [Algebra.norm_eq_matrix_det bs, hLeftMulMatrixEq, Matrix.det_transpose, RingHom.map_det]
        rfl
      have hThetaAux := baseMultipleFromRootExpansion.norm_ne_zero_of_nonvanishing 𝓜 hm1 c hDeltaZero theta hTPow thetaUnit fun Ω _ _ ψ hinj => by
        have hMappedThetaSpec := baseMultipleFromRootExpansion.frameIdentities_map 𝓜 (WittVector.map (ψ : _ →+* Ω)) hThetaSpecTwo
        have hc' : (fun g => WittVector.map (ψ : _ →+* Ω)
            (WittVector.map (algebraMap (PrimeFieldClosure p) (AdjoinRoot (baseMultipleFromRootExpansion.localizedZerothCoordPolynomial 𝓜 hm1 c))) (c
                g))) =
            fun g => WittVector.map (algebraMap (PrimeFieldClosure p) Ω) (c g) := by
          funext g
          ext j
          simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes]
        rw [hc'] at hMappedThetaSpec
        have hP0 := hgen Ω _ _ _ hMappedThetaSpec hinj
        have h1 : ψ (ev (PrimeFieldClosure p) _ theta δ) =
            ev (PrimeFieldClosure p) _ (fun i => WittVector.map (ψ : _ →+* Ω) (theta i)) δ :=
          ev_map_eq ψ theta δ
        rw [hδ, baseMultipleFromRootExpansion.ev_zeroth_coord_hom_eq_coeff_zero, baseMultipleFromRootExpansion.ev_zeroth_coord_hom_eq_coeff_zero] at h1
        rw [← hCoeffDef, map_mul, map_pow, h1, ev_map_eq]
        have hu := hMappedThetaSpec.1.map (WittVector.constantCoeff (p := p) (R := Ω))
        exact mul_ne_zero (pow_ne_zero _ hu.ne_zero) hP0
      intro h0
      apply hThetaAux
      rw [hnorm, h0, map_zero]
    intro h0
    apply hMatrixDetNeZero
    rw [Matrix.det_eq_sign_charpoly_coeff, ← hχ, h0, mul_zero]
  · intro S _ _ T Θ v hSpecData
    obtain ⟨hScaleFirst, hScaleSecond⟩ := hWittFamilySpec S T Θ v hSpecData
    have hPulledDeltaPowEval : ev (PrimeFieldClosure p) _ v pulledDeltaPow =
        (evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) := by
      rw [hDNe, map_pow, hScaleFirst, hδ, baseMultipleFromRootExpansion.ev_zeroth_coord_hom_eq_coeff_zero]
    have hCoordEq : ∀ i : Fin d, ∑ j, ev (PrimeFieldClosure p) _ T (coordMatrix i j) * Θ.coeff 0 ^ (j : ℕ) =
        ((evalParamsAndVars (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^
          (E * p ^ m) *
          ev (PrimeFieldClosure p) _ v P) * Θ.coeff 0 ^ (i : ℕ) := fun i => by
      rw [← hMatrixSpec i S T Θ v hSpecData, map_mul, map_pow, hScaleSecond]
      ring
    generalize (evalParamsAndVars
        (fun g => WittVector.map (algebraMap (PrimeFieldClosure p) S) (c g)) T 𝓜.dl).coeff 0 ^
        (E * p ^ m) = D
      at hCoordEq hPulledDeltaPowEval
    rcases Nat.eq_zero_or_pos d with hDZero | hdPos
    · have hWOne : 𝓜.W = 1 := (Polynomial.Monic.natDegree_eq_zero 𝓜.monic.1).1 hDZero
      have h1 := congrArg (fun z : WittVector p S => z.coeff 0) hSpecData.2.1
      simp only [hWOne, evalAtRoot, Polynomial.eval₂_one, WittVector.one_coeff_zero,
        WittVector.zero_coeff] at h1
      have : Subsingleton S := subsingleton_of_zero_eq_one h1.symm
      exact Subsingleton.elim _ _
    set w' : Fin d → S := fun j => Θ.coeff 0 ^ (j : ℕ) with hw'
    have hEvalMatrixMulVec : (coordMatrix.map (ev (PrimeFieldClosure p) (fun _ : Fin s => m + 1) T).toRingHom).mulVec w' =
        (D * ev (PrimeFieldClosure p) _ v P) • w' := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hw']
      exact hCoordEq i
    have hCharpolyAtVec := baseMultipleFromRootExpansion.aeval_mulVec_eigenvector _ w' _ hEvalMatrixMulVec
      (coordMatrix.map (ev (PrimeFieldClosure p) (fun _ : Fin s => m + 1) T).toRingHom).charpoly
    rw [Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Matrix.charpoly_map] at hCharpolyAtVec
    have h0 := congrFun hCharpolyAtVec ⟨0, hdPos⟩
    have hlt : (χ.map (ev (PrimeFieldClosure p) (fun _ : Fin s => m + 1) T).toRingHom).natDegree < d + 1 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le
        (by rw [hχ, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega)
    rw [← hχ] at h0
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, hw', pow_zero, mul_one] at h0
    rw [Polynomial.eval_eq_sum_range' hlt, Finset.sum_range_succ'] at h0
    simp only [Polynomial.coeff_map, pow_zero, mul_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h0
    have hs : ∑ k ∈ Finset.range d,
        ev (PrimeFieldClosure p) _ T (χ.coeff (k + 1)) * (D * ev (PrimeFieldClosure p) _ v P) ^ (k + 1) =
        (D * ev (PrimeFieldClosure p) _ v P) *
          ∑ k ∈ Finset.range d, ev (PrimeFieldClosure p) _ T (χ.coeff (k + 1)) * (D * ev (PrimeFieldClosure p) _ v P) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hP']
    simp only [map_neg, map_mul, map_sum, map_pow, hScaleFirst, hPulledDeltaPowEval]
    linear_combination (-1 : S) * h0 - hs

end Main

end ArithBounds.ProjectiveEstimates.OrderedLevels
