/- Reading edition
Uses band approximants and hypotheses on two stage chains to obtain an inverse-power error
bound for a comparison involving transvections at adjacent stages.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates
public import P.Analytic.Z.ZerosLibraryPublicUmbrella
public import P.Zeta.S.StarSubtractionEstimate
public import P.Zeta.F.FrobeniusPowersAndReductionKernels
public import P.Zeta.B.BoundedCongruentShiftSeparation
public import P.Zeta.I.IndexSwapConstructionAndCertificate
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.G.GaloisTwistedPrimePoints
public import P.Zeta.C.CapApproximationAtShiftedPoints
public import P.Zeta.S.SchemeFamilySumAndSizeBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainComparisons
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem dist_combinedOutput_shiftByIntegralVector_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, SampleDomain → ResidueVector E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r₁ F → E.IsBoundedIncrementSequence m r₂ F' → E.disjointSupports (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AdmissibleModulus m (r₁ + r₂) Q →
      E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, IsAdmissibleExtension E.w E.sc m (q z)) → E.jointlyNondegenerate X → j₁ < E.index7 → j₂ < E.index7 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      ¬ RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
    ∀ v : 𝓞 L, E.p.1.ι (τ • v) = 0 → E.p.1.ι (τ' • v) = 1 → NumberField.house (v : L) ≤ E.sc.T ^ 62 →
      dist (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => v * E.w.galoisIntegerLift 1 (X y) o))))
          (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F (t z).1)) q X)) ≤ (E.Z ^ k)⁻¹ ∧
      dist (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => v * E.w.galoisIntegerLift 1 (X y) o))))
          (E.S.reduce2 (E.combinedOutput (fun z => E.weightLevelSet (F' (t z).2)) q (Function.update X x (E.w.shiftByIntegralVector 1 (X x) fun o => (1 : 𝓞 L) * E.w.galoisIntegerLift 1 (X y) o)))) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cR, hR⟩ := exists_swap_certificate hH κ
  obtain ⟨cC, hC⟩ := exists_labelled_coset_system (L := L)
  refine ⟨cR + cC + (k + 1) + 1, fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 hMoment hmn hr hF hF' hT hxy htx hTy hle hQ hS1
    hS2 hFourthPower2 hCoordCondition5 hqz hLevelAux7 hIndexJ hj₁ hj₂ hFi hStepCondition hKernelEq v hNz2 hv1 hVMem5
  have hEMono : ∀ c' : ℕ, c' ≤ cR + cC + (k + 1) + 1 → E.withinBounds c' := fun _ h => hE.mono h
  have hHundredLeZ : (100 : ℝ) ≤ E.Z := E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := by linarith
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  obtain ⟨C, _, _, c₀, v₁, ul, hUlSpec, hUnitLaSubOne, hCard, hCAux, hinj, -, hneg, -, hHouseBound⟩ :=
    hC E (hEMono cC (by omega)) τ τ rfl
  obtain ⟨C', _, _, baseY, v₁', ulUpdated, hBaseSpec3, hUpdateSpec, hUpdateAux, hUpdateExtra, hInjective, -, hUpdatedNeg, -, hUpdatedHouseBound⟩ :=
    hC E (hEMono cC (by omega)) τ' τ' rfl
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have hFPrimeLeM : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have hBoundedFamily : ∀ (f : DepthProfile L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.SizeParams m (E.weightLevelSet f) (q z) :=
    fun f z hf => E.size_params_of_level_bound f hf hm1 hmn hMoment (hLevelAux7 z)
  have hQCondition : E.AdmissibleModulus m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, -, -, -, -, -, hDSpec, -, -, -, hDEq, hDF, -, -, -, hDExists, -⟩ :=
    hR E (hEMono cR (by omega)) m i F (fun z => E.weightLevelSet (F (t z).1)) x y Q q X τ j₁ C c₀ ul {τ • v} hcard hm1 hMoment hmn
      hxy hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [hTy]) hQ hCoordCondition5 hqz hQCondition
      (fun z => hBoundedFamily _ z (hbF _ (hle z).1)) (by simp only [hTy]; exact hBoundedFamily _ x (hbF i (by omega)))
      (by simp only [htx]; exact hBoundedFamily _ y (hbF (i + 1) hi)) hIndexJ (by simp) hUlSpec hCard hCAux hinj hneg hHouseBound
  obtain ⟨G, -, -, -, -, -, hGSpec, -, -, -, hGEq, hGBound, -, -, -, hGExists, -⟩ :=
    hR E (hEMono cR (by omega)) m j F' (fun z => E.weightLevelSet (F' (t z).2)) x y Q q X τ' j₂ C' baseY ulUpdated {τ' • v} hcard hm1
      hMoment hmn hxy hj₂ hStepCondition (hFPrimeLeM (j + 1) hj) (by simp only [htx]) (by simp only [hTy]) hQ hCoordCondition5 hqz hQCondition
      (fun z => hBoundedFamily _ z (hFPrimeLeM _ (hle z).2)) (by simp only [hTy]; exact hBoundedFamily _ x (hFPrimeLeM j (by omega)))
      (by simp only [htx]; exact hBoundedFamily _ y (hFPrimeLeM (j + 1) hj)) hIndexJ (by simp) hBaseSpec3 hUpdateAux hUpdateExtra hInjective hUpdatedNeg hUpdatedHouseBound
  have hHouseSmall : ∀ u : 𝓞 L, NumberField.house (u : L) ≤ E.sc.T ^ 62 →
      Real.log (1 + NumberField.house (u : L)) ≤ (InfiniteDepthScaling.depth E.sc m).T ^ 2 := by
    intro u hu
    change Real.log (1 + NumberField.house (u : L)) ≤ E.sc.T ^ 2
    have hHundredLeT : (100 : ℝ) ≤ E.sc.T := le_trans hHundredLeZ (le_trans (le_self_pow₀ (by linarith) (by omega))
      (hEMono (k + 1) (by omega)).2.1)
    have h0 : 0 ≤ NumberField.house (u : L) := NumberField.house_nonneg _
    have hpos : 0 < 1 + NumberField.house (u : L) := by linarith
    have hOneLeTPow : (1 : ℝ) ≤ E.sc.T ^ 62 := one_le_pow₀ hOneLeT
    calc Real.log (1 + NumberField.house (u : L)) ≤ Real.log (E.sc.T ^ 63) := by
          apply Real.log_le_log hpos
          have : E.sc.T ^ 63 = E.sc.T * E.sc.T ^ 62 := by ring
          rw [this]; nlinarith
      _ = 63 * Real.log E.sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * E.sc.T := by have := Real.log_le_sub_one_of_pos (by linarith : 0 < E.sc.T); linarith
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have hThirdSumLe : 4 * E.sc.T ^ (-9 : ℤ) + 4 * E.sc.T ^ (-9 : ℤ) ≤ (E.Z ^ k)⁻¹ := by
    have hZPowLeT : E.Z ^ (k + 1) ≤ E.sc.T := (hEMono (k + 1) (by omega)).2.1
    have hTLeTPow : E.sc.T ≤ E.sc.T ^ 9 := by simpa using pow_le_pow_right₀ hOneLeT (show 1 ≤ 9 by norm_num)
    have hpos : 0 < E.sc.T ^ 9 := by positivity
    have hZPowPos : 0 < E.Z ^ k := pow_pos hZPos k
    rw [zpow_neg, zpow_ofNat, show 4 * (E.sc.T ^ 9)⁻¹ + 4 * (E.sc.T ^ 9)⁻¹ = 8 / E.sc.T ^ 9 by ring,
      div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ hZPowPos]
    calc 8 * E.Z ^ k ≤ E.Z * E.Z ^ k := by nlinarith
      _ = E.Z ^ (k + 1) := by ring
      _ ≤ E.sc.T := hZPowLeT
      _ ≤ E.sc.T ^ 9 := hTLeTPow
  have hDThird : D.hThirdOpposite = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have hGThird : G.hThirdOpposite = 4 * E.sc.T ^ (-9 : ℤ) := rfl
  have hDAvoid : ∀ v', D.transfer16.τ • v ≠ (D.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply D.cur.cN_not_mem v'
    rw [← h, hDF, hDSpec]
    exact Finset.mem_singleton_self _
  obtain ⟨V₁, hV₁, hVOneEq, hx₁⟩ := hDExists v hVMem5
  have h1 := SmallDigitFold.SphereCapData.dist_generic_fiber_reduce_le_approx_error (D := D) v hDAvoid (hHouseSmall v hVMem5) c₀
    (by rw [hDSpec, hDEq, hUlSpec, _root_.smul_zero, map_zero]; exact hNz2) V₁ hV₁ hVOneEq _ hx₁
  obtain ⟨V₂, hV₂, hVTwoEq, hx₂⟩ := hDExists (ul c₀) (hHouseBound c₀)
  have h2 := SmallDigitFold.SphereCapData.dist_generic_fiber_reduce_le_approx_error (D := D) (ul c₀) (by rw [← hDEq]; exact D.off c₀)
    (hHouseSmall _ (hHouseBound c₀)) c₀ (by rw [hDEq]) V₂ hV₂ hVTwoEq _ hx₂
  rw [hUlSpec, (show (E.w.shiftByIntegralVector 1 (X x) fun o => (0 : 𝓞 L) * E.w.galoisIntegerLift 1 (X y) o) = X x by
    funext o j; simp [shiftByElement, coordReduce]), Function.update_eq_self] at h2
  have hGAvoid : ∀ v', G.transfer16.τ • v ≠ (G.cur.cN v' : 𝓞 L) := by
    intro v' h
    apply G.cur.cN_not_mem v'
    rw [← h, hGBound, hGSpec]
    exact Finset.mem_singleton_self _
  obtain ⟨V₃, hV₃, hThirdSpec, hx₃⟩ := hGExists v hVMem5
  have h3 := SmallDigitFold.SphereCapData.dist_generic_fiber_reduce_le_approx_error (D := G) v hGAvoid (hHouseSmall v hVMem5) v₁'
    (by rw [hGSpec, hGEq, hUpdateSpec, MulSemiringAction.smul_one, map_one]; exact hv1) V₃ hV₃ hThirdSpec _ hx₃
  obtain ⟨V₄, hFourthMem, hFourthSpec, hxFour⟩ := hGExists (ulUpdated v₁') (hUpdatedHouseBound v₁')
  have h4 := SmallDigitFold.SphereCapData.dist_generic_fiber_reduce_le_approx_error (D := G) (ulUpdated v₁') (by rw [← hGEq]; exact G.off v₁')
    (hHouseSmall _ (hUpdatedHouseBound v₁')) v₁' (by rw [hGEq]) V₄ hFourthMem hFourthSpec _ hxFour
  rw [hUpdateSpec] at h4
  refine ⟨?_, ?_⟩
  · calc _ ≤ _ := dist_triangle _ (D.projectiveFiltration.eval2 (D.point2 c₀)) _
      _ ≤ D.hThirdOpposite + D.hThirdOpposite := add_le_add (by rw [dist_comm]; exact h1) h2
      _ ≤ (E.Z ^ k)⁻¹ := by rw [hDThird]; exact hThirdSumLe
  · calc _ ≤ _ := dist_triangle _ (G.projectiveFiltration.eval2 (G.point2 v₁')) _
      _ ≤ G.hThirdOpposite + G.hThirdOpposite := add_le_add (by rw [dist_comm]; exact h3) h4
      _ ≤ (E.Z ^ k)⁻¹ := by rw [hGThird]; exact hThirdSumLe

end ZetaTheory.ZeroDensityData2.StageChainComparisons

end
