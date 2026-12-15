/- Reading edition
Combines involutive kernel closure, closed logarithmic forms, and hypotheses on tangent
minor ratios to establish the height tail condition over an algebraic closure.
-/

module
public import P.Consequences.R.RationalDerivationsAndLogFormIdentities
public import P.Consequences.C.CommutingDerivationsInRatioKernel
public import P.Consequences.F.FormalCotangentHeightTailCriterion
public import P.Consequences.H.HeightLeftTailFromInvolutiveKernel

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Height Module MvPolynomial GeneratedCotangent2

theorem importedLogForms.heightLeftTail_of_involutive_kernel (hMain36 : InvolutiveKernelClosure)
    {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {Rel2 : Type}
    {ρ : Rel2 → MvPolynomial (Fin (r + 1)) k} (ω : importedLogForms ρ) (hω : ω.Closed2)
    (hD : GeneratedCotangent2.DataOfSize2 g θ _ ω.Interface)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1))
    (hzOne4 : z o = 1) (hΛ : ω.Λ o = ∅) {ι : Type} [Fintype ι] (T : Finset ι)
    (polys5 : ι → MvPolynomial ι ℤ) (x : ι → F) (hx : ArithmeticCore.V.Vojta.IsRegularSystemAt T polys5 x) (m : ℕ)
    (hm : ∀ i ∉ T, ArithmeticCore.V.Vojta.Bounded2 m (polys5 i)) (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m)
    (indexedWittVariables : Fin (r + 1) → ι) (baseIndex12 : ι) (hxc : ∀ l, x (indexedWittVariables l) = z l) (hxTheta : x baseIndex12 = algebraMap k F θ)
    (hcov : ∀ i, i = baseIndex12 ∨ ∃ l, i = indexedWittVariables l)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (hShiftX3 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (polys5 i) = 0) (hwBase : w baseIndex12 = algebraMap F (MvPowerSeries T F) (x baseIndex12))
    (Z : NormalizedFunctionField k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (hoEq3 : Z.o = o) (heXi : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (indexedWittVariables l)))
    (hDerivCompat5 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (hRhoVanish2 : ∀ i, aeval Z.ξ (ρ i) = 0) (I₀ : Fin Z.n → Fin ω.g)
    (hI₀ : Z.selectedRowDet (fun a i => Z.tripleForm ω.Interface a (Z.D i)) I₀ ≠ 0)
    (hnew : ∀ h : MvPolynomial ι ℤ, ArithmeticCore.V.Vojta.Bounded2 (Vojta.shiftedPowerTower m) h →
      aeval (fun i => algebraMap _ (FractionRing (MvPowerSeries T F)) (w i)) h ≠ 0 →
        aeval x h ≠ 0)
    (hnot : ¬ (∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.selectedRowDet (fun a i => Z.tripleForm ω.Interface a (Z.D i)) I / Z.selectedRowDet (fun a i => Z.tripleForm ω.Interface a (Z.D i)) I₀))
        (Z.ξ l))) :
    ω.HasFullRankDifferentialModel fun l => algebraMap F (AlgebraicClosure F) (z l) := by
  classical
  have hinj : Function.Injective
      (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) :=
    IsFractionRing.injective _ _
  have he : Function.Injective e := (e : Z.K →+* FractionRing (MvPowerSeries T F)).injective
  have hOmegaZ : ω.InChart2 Z.o Z.ξ := ⟨by rw [hoEq3]; exact hΛ, Z.one, hRhoVanish2⟩
  have hnot' : ¬ ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Z.ratio_const_of_sq_eq ω.Interface I₀))) (Z.ξ l) :=
    hnot
  obtain ⟨c, d, R, C, hd, hμK, hRC, hRCSpec⟩ :=
    exists_ratio_minor_and_kernel_control (ω := ω.Interface) (Z := Z) hMain36 (ω.tripleForm_lie_bracket hω Z hOmegaZ) I₀ hI₀ hnot'
  have hNuSpec := map_triple_form_eq_formal_entry ω.Interface o Z T w indexedWittVariables e hoEq3 heXi ν hDerivCompat5
  have hf₀ : formalCotangentMinor ω.Interface o w indexedWittVariables ν I₀ ≠ 0 := by
    intro h
    apply hI₀
    apply he
    rw [map_minor_eq_formal_minor ω.Interface o Z T w indexedWittVariables e hoEq3 heXi ν hDerivCompat5, h, map_zero, map_zero]
  have h₀ := formal_minor_constant_coeff_ne_zero ω.Interface hD o T polys5 x hx m hm hcard hgm indexedWittVariables baseIndex12 hxTheta w hw0
    hShiftX3 hw hwBase hnew ν I₀ hf₀
  have hAllI := fun I => map_minor_ratio_eq_formal_ratio ω.Interface o Z T w indexedWittVariables e hoEq3 heXi ν hDerivCompat5 I₀ I h₀
  have hμ0 : (Matrix.of fun i j =>
      MvPowerSeries.pderiv (ν (C (.inl j))) (formalMinorRatio ω.Interface o w indexedWittVariables ν I₀ (R i))).det ≠ 0 := by
    intro h
    apply hμK
    apply he
    rw [map_zero, AlgHom.map_det]
    have hM : e.mapMatrix (Matrix.of fun i j => Z.D (C (.inl j)) (Z.ratio_const_of_sq_eq ω.Interface I₀ (R i))) =
        (algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))).mapMatrix
          (Matrix.of fun i j =>
            MvPowerSeries.pderiv (ν (C (.inl j))) (formalMinorRatio ω.Interface o w indexedWittVariables ν I₀ (R i))) := by
      ext i j
      exact hDerivCompat5 _ _ _ (hAllI _)
    rw [hM, ← RingHom.map_det, h, map_zero]
  have hμ := ratio_jacobian_constant_coeff_ne_zero ω.Interface hD o T polys5 x hx m hm hcard hgm indexedWittVariables baseIndex12
    hxTheta w hw0 hShiftX3 hw hwBase hnew ν I₀ h₀ R (fun j => ν (C (.inl j))) hμ0
  obtain ⟨P, V, derivCoeff, hcU, hV, hPVSpec, hDerivKill⟩ :=
    exists_dual_derivations_killing_ratios ω.Interface o Z T polys5 x hx w hw0 hShiftX3 hw indexedWittVariables e ν hDerivCompat5 I₀ hNuSpec hAllI h₀ R C hRC hμ
  obtain ⟨hcomm, hconst⟩ := hRCSpec P V hPVSpec hDerivKill
  have hVSpec := lift_coeff_identity_of_commuting Z T w indexedWittVariables e heXi baseIndex12 hcov x hShiftX3 hwBase V derivCoeff hV hcomm
  let U : Fin d → Derivation F (MvPowerSeries T F) (MvPowerSeries T F) :=
    fun j => ∑ t, derivCoeff j t • MvPowerSeries.pderiv t
  have hU (j : Fin d) (f : MvPowerSeries T F) : U j f = ∑ t, derivCoeff j t * MvPowerSeries.pderiv t f := by
    simp [U]
  have hUc : ∀ i j f, U i (U j f) = U j (U i f) := sum_smul_pderiv_comm derivCoeff hVSpec
  let ε : MvPowerSeries T F →ₐ[F] AlgebraicClosure F :=
    { (algebraMap F (AlgebraicClosure F)).comp MvPowerSeries.constantCoeff with
      commutes' := fun a => by simp [MvPowerSeries.algebraMap_apply] }
  obtain ⟨Φ, hPhiSpec, hPhiCond⟩ := exists_taylor_map_of_commuting U hUc ε
  have hSumPderivZero : ∀ i j, ∑ t, derivCoeff j t * MvPowerSeries.pderiv t (formalMinorRatio ω.Interface o w indexedWittVariables ν I₀ (R i)) = 0 := by
    intro i j
    apply hinj
    rw [← hV j _ _ (hAllI _), hPVSpec, map_zero, map_zero]
  have hP : ∀ i j, ∑ t, derivCoeff j t * formalCotangentEntry ω.Interface o w indexedWittVariables (P i) t = if i = j then 1 else 0 := by
    intro i j
    apply hinj
    rw [← map_triple_form_eq_sum_formal_entries ω.Interface o Z T w indexedWittVariables e hoEq3 heXi (V j) (derivCoeff j) (hV j), hDerivKill]
    split_ifs <;> simp
  have hκ : ∀ i j a,
      ∑ t, derivCoeff i t * MvPowerSeries.pderiv t (∑ t', derivCoeff j t' * formalCotangentEntry ω.Interface o w indexedWittVariables a t') = 0 := by
    intro i j a
    apply hinj
    rw [← hV i _ _ (map_triple_form_eq_sum_formal_entries ω.Interface o Z T w indexedWittVariables e hoEq3 heXi (V j) (derivCoeff j) (hV j) a), hconst,
      map_zero, map_zero]
  have hAevalRhoZero : ∀ i, aeval (fun l => w (indexedWittVariables l)) (ρ i) = 0 := by
    intro i
    apply hinj
    have h1 := MvPolynomial.comp_aeval_apply (fun l => w (indexedWittVariables l))
      (IsScalarTower.toAlgHom k (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))) (ρ i)
    have h2 := MvPolynomial.comp_aeval_apply Z.ξ e (ρ i)
    rw [IsScalarTower.coe_toAlgHom'] at h1
    rw [map_zero, h1, ← map_zero e, ← hRhoVanish2 i, h2]
    simp only [heXi]
  have hwo : w (indexedWittVariables o) = 1 := by
    apply hinj
    rw [map_one, ← heXi, ← hoEq3, Z.one, map_one]
  exact ω.heightLeftTail_of_formal_cotangent z o hzOne4 hΛ T polys5 x hx indexedWittVariables baseIndex12 hxc hcov w hw0 hShiftX3 hw hwBase hwo hAevalRhoZero hd (C.trans ν)
    derivCoeff hcU Φ (fun f => hPhiSpec f) (fun j f => by rw [hPhiCond, hU])
    (fun i => formalMinorRatio ω.Interface o w indexedWittVariables ν I₀ (R i))
    (fun i => isRegularAt_formalMinorRatio ω.Interface o hx hw0 hShiftX3 hw indexedWittVariables ν I₀ (R i) h₀) hSumPderivZero hμ P hP hκ

end ArithmeticResults.LogCotangent2
