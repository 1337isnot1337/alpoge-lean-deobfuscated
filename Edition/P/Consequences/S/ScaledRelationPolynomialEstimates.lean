/- Reading edition
Shows that nonzero natural scaling preserves Bézout identities against Xʲ − 1 and controls
polynomial size, then combines auxiliary estimates for the main bound.
-/

module
public import P.Consequences.G.GaloisDisplacementInSubgroup
public import P.Consequences.G.GenericPointLocusMembership
public import P.Consequences.S.StabilizerMembershipOfTranslates
public import P.Consequences.E.ExceptionalElementDegreeBounds
public import P.Consequences.T.TorsionDifferenceReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open NumberField Module MvPolynomial ArithmeticCore.V.Vojta

namespace ArithmeticDifferencePolyStatement

theorem bezout_x_pow_sub_one_nsmul {Φ : Polynomial ℤ} (h : coprimeToCyclotomic Φ) {c : ℕ} (hc : c ≠ 0) :
    coprimeToCyclotomic (c • Φ) := by
  intro j hj
  obtain ⟨a, b, r, hr, hab⟩ := h j hj
  refine ⟨a, (c : Polynomial ℤ) * b, c * r, mul_ne_zero (by exact_mod_cast hc) hr, ?_⟩
  rw [nsmul_eq_mul, Polynomial.C_mul, ← hab, Polynomial.C_eq_natCast]
  ring

theorem polynomial_size_nsmul {Φ : Polynomial ℤ} {e e' c : ℕ} (h : BoundedIntPolynomial e Φ) (he : e ≤ e')
    (hc : c * e ≤ e') :
    BoundedIntPolynomial e' (c • Φ) := by
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans (h.1.trans he), fun i => ?_⟩
  rw [Polynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  exact (Nat.mul_le_mul_left _ (h.2 i)).trans hc

end ArithmeticDifferencePolyStatement

theorem scaled_relation_bound_of_estimates : ArithmeticDifferencePolyStatement := by
  intro hRG hPairNondeg hMainApp G G' hTorusMulJ hT hFBound hTS hGinW hPBound hRpowLe hSpanAux S g θ hA Ω _ _ _ _ _ _ P o ξ T Ψ F hFinDim
      hFinrankLe12
  classical
  have hG : Good G := hTorusMulJ.1
  have hL : Lift G G' := hTorusMulJ.lift
  have hΛ : ∀ b, S.ω.Λ b = ∅ := hA.2.1
  have hS : S.DataAndLawsOfSize g θ := hA.1
  obtain ⟨V₁, hV₁, hV1Gen⟩ := hGinW S g θ hA
  obtain ⟨o', b', T', hδ⟩ := Ψ.chartExists
  obtain ⟨normRep, e, he, hRepEq⟩ := importedLogForms.RationalPoint2.exists_normalized_rep S.homogeneous (0 : S.G.RationalPoint2 S.E)
  obtain ⟨n, f, V₂, hn, hng, hV₂, hVTwoSpec, hfe, hf⟩ := hSpanAux S g θ hA Ω
      (P - Ψ.Q) o' b' T' Ψ.H hδ Ψ.hHyp3 normRep e he hRepEq
  set doubleG := G g + G g with hDoubleGEq
  obtain ⟨p, O, hp, hgp, hpBound, hvAux, hMemIff, hPl⟩ := hPBound doubleG S.k S.E (V₁ ∪ V₂) (hV₁.union2 hV₂)
  have hOValid : S.IntegralGroupLaw O := hV1Gen O fun t ht => hMemIff t (Finset.mem_union_left _ ht)
  have hVTwoMemO : ∀ t ∈ V₂, t ∈ O := fun t ht => hMemIff t (Finset.mem_union_right _ ht)
  set g₃ := G doubleG ^ 2 with hgThreeDef
  have hgLeThree2 : g ≤ g₃ := by
    have h1 := hG.lowerTail g
    have h2 := hG.lowerTail doubleG
    have h3 : G doubleG ≤ G doubleG ^ 2 := Nat.le_self_pow two_ne_zero _
    omega
  have hpSqLe : p ^ 2 ≤ g₃ := Nat.pow_le_pow_left hpBound 2
  obtain ⟨V₃, hV₃, hVThreeSpec⟩ := hTS S g₃ θ (hA.mono hgLeThree2)
  set V : Finset S.E := Ψ.V ∪ (V₁ ∪ V₂) ∪ V₃ with hVDef
  set totalBound := g + doubleG + G g₃ with hTotalBoundEq
  have hV : BoundedExceptionalSet totalBound V := (Ψ.constants.1.union2 (hV₁.union2 hV₂)).union2 hV₃
  obtain ⟨hAdjoinFinite2, hPolyStmt⟩ := ArithmeticDifferencePolyStatement.adjoin_finrank_le_pow (k := S.k) hV
  have := hFinDim
  let F₁ : IntermediateField S.k S.E := F ⊔ IntermediateField.adjoin S.k (V : Set S.E)
  obtain ⟨hSupFinite, hSupFinrankLe⟩ := ArithmeticDifferencePolyStatement.sup_finrank_le_mul F (IntermediateField.adjoin S.k
      (V : Set S.E))
  obtain ⟨⟨σ, hSigmaMem5, q, hqMem, hqp, hSigmaMap⟩, hCount⟩ := hPl F₁ hSupFinite
  set d := finrank ℚ S.k * finrank S.k F₁ with hdDef2
  obtain ⟨Φ₀, hPhiZeroMem2, hPhiZeroBound, hPhiBound⟩ := hFBound S (g + p ^ d) θ (hA.mono
      (Nat.le_add_right _ _)) O hOValid q σ hqMem
    (hqp.trans (Nat.le_add_left _ _)) hSigmaMap
  have hFixingSubgroupLe : F₁.fixingSubgroup ≤ F.fixingSubgroup :=
      IntermediateField.fixingSubgroup_le le_sup_left
  have hFixV : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ V, τ t = t := by
    intro τ hτ t ht
    have h := (mem_fixingSubgroup_iff _).1 hτ t
      ((le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
        (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 ht)))
    rwa [AlgEquiv.smul_def] at h
  have hFixPsiV : ∀ τ ∈ F₁.fixingSubgroup, ∀ t ∈ Ψ.V, τ t = t := fun τ hτ t ht =>
    hFixV τ hτ t (Finset.mem_union_left _ (Finset.mem_union_left _ ht))
  have hp2 : ∀ τ ∈ F₁.fixingSubgroup, ∀ u : S.G.RationalPoint2 S.E, p ^ 2 • u = 0 → S.act2 τ u = u := by
    intro τ hτ u hu
    refine kernelFrobeniusAssembly.arithmetic_action_eq_of_fixing S F₁ (fun y c hy hc l => ?_) hτ
    exact (le_sup_right : IntermediateField.adjoin S.k (V : Set S.E) ≤ F₁)
      (IntermediateField.subset_adjoin S.k _ (Finset.mem_coe.2 (Finset.mem_union_right _
        (hVThreeSpec (p ^ 2) u y c (pow_ne_zero 2 hp.ne_zero) hpSqLe hu hy hc l))))
  set A : Set (S.G.RationalPoint2 S.E) := {z | ∃ w, z.Has2 w ∧ ImportedGeneralCase (G' g) ξ T w ∧
    ∃ m : ℕ, m ≠ 0 ∧ ∀ τ ∈ F.fixingSubgroup, S.act2 τ (m • z) = m • z} with hADef
  have hActionMem3 : ∀ τ ∈ F.fixingSubgroup, (∀ t ∈ Ψ.V, τ t = t) → ∀ z ∈ A, S.act2 τ z ∈ A := by
    rintro τ hτ hTauFix7 z ⟨w, hw, hgen, m, hm, hNsmulZero4⟩
    obtain ⟨h1, h2⟩ := ArithmeticDifferencePolyStatement.automorph_preserves_generic S Ψ.sized (fun x =>
        (Ψ.has_finite_field_model τ hTauFix7 x).1) hw hgen
    refine ⟨_, h1, h2, m, hm, fun τ' hτ' => ?_⟩
    rw [← map_nsmul, hNsmulZero4 τ hτ]
    exact hNsmulZero4 τ' hτ'
  have hDiffTorsion : ∀ τ ∈ F.fixingSubgroup, ∀ z ∈ A, IsOfFinAddOrder (S.act2 τ z - z) := by
    rintro τ hτ z ⟨-, -, -, m, hm, hNsmulZero4⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, Nat.pos_of_ne_zero hm, by
      rw [smul_sub, ← map_nsmul, hNsmulZero4 τ hτ, sub_self]⟩
  have hG6G3Le : G^[6] (G g₃) ≤ G' g := by
    have h1 : doubleG ≤ G^[2] g := hG.val_add_le (i := 1) le_rfl le_rfl
    have h2 : G g₃ ≤ G^[5] g := hG.growth_le_step (hG.twice_pow_le (i := 3) (hG.growth_le_step h1)
      ((hG.thousand_le_iterate g).trans' (by norm_num) |>.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)))
    exact hL.le (hG.iterate_mono_step 6 h2) (by norm_num)
  have hsep : ∀ x ∈ A, ∀ x' ∈ A, ∀ u : S.G.RationalPoint2 S.E, p • u = 0 → x' - x - u ∈ Ψ.H → u ∈ Ψ.H := by
    rintro x ⟨w, hw, hgen, -⟩ x' ⟨w', hw', hGen2, -⟩ u hpu hxu
    have hSizeBound38 := ArithmeticDifferencePolyStatement.mem_locus_of_generic S Ψ.sized hw' hGen2
    have hloc : x + u ∈ S.specialisations P := by
      have h := (S.mem_stabilizer_iff2 P _).1 (Ψ.le (neg_mem hxu)) x' hSizeBound38
      convert h using 1
      abel
    obtain ⟨degBound, -, hChart⟩ := (importedLogForms.RationalPoint2.has_rep u).has_open_chart
    have hc := (importedLogForms.RationalPoint2.has_rep u).smul (inv_ne_zero hChart)
    have hcb : ((u.1.rep degBound)⁻¹ • u.1.rep) degBound = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hChart]
    have hpg : p ≤ g₃ := (Nat.le_self_pow two_ne_zero p).trans hpSqLe
    have hApp := hVThreeSpec p u _ degBound hp.ne_zero hpg hpu hc hcb
    have hstab := ArithmeticDifferencePolyStatement.mem_stabilizer_of_translate_mem_locus S hG hT hRpowLe hS
      (hgLeThree2.trans (hG.lowerTail g₃).le) Ψ.sized hw (hgen.mono hG6G3Le) hc (fun l => hV₃.2 _ (hApp l)) hloc
    obtain ⟨indexN, hIndexPos3, hIndexBound16⟩ := Ψ.index
    have hcop : Nat.Coprime p Ψ.n := by
      have := hG.lowerTail g
      exact (Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt indexN (by omega))
    obtain ⟨a, c, hac⟩ := Nat.isCoprime_iff_coprime.2 hcop
    have key : u = a • (p • u) + c • (Ψ.n • u) := by
      conv_lhs => rw [← one_smul ℤ u, ← hac]
      rw [add_smul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul]
    rw [key, hpu, smul_zero, zero_add]
    exact Ψ.H.zsmul_mem (hIndexBound16 u hstab) c
  set I : Set (S.E ≃ₐ[S.k] S.E) := {τ | τ ∈ F₁.fixingSubgroup ∧ isFrobeniusLift O 1 τ} with hI3
  have hActSub : ∀ τ ∈ I, ∀ z ∈ A, S.act2 τ z - z ∈ Ψ.H := by
    rintro τ ⟨hTauMem13, hInertia10⟩
    exact ArithmeticDifferencePolyStatement.galois_displacement_mem_subgroup S hRG hPairNondeg hMainApp hΛ hOValid hp hvAux
        Ψ.generated4 hInertia10
      (fun b => (Ψ.has_finite_field_model τ (hFixPsiV τ hTauMem13) b).2) (hp2 τ hTauMem13) (hActionMem3 τ (hFixingSubgroupLe hTauMem13) (hFixPsiV τ hTauMem13))
      (hDiffTorsion τ (hFixingSubgroupLe hTauMem13)) hsep
  have hGammaSet : {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I,
      τ a = a) ∧ O.valuation a = γ} =
      {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ F₁.fixingSubgroup,
          isFrobeniusLift O 1 τ → τ a = a) ∧
        O.valuation a = γ} := by
    ext γ
    constructor
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ hInertia10 => ha τ ⟨hτ, hInertia10⟩, h3⟩
    · rintro ⟨h1, h2, a, ha, h3⟩
      exact ⟨h1, h2, a, fun τ hτ => ha τ hτ.1 hτ.2, h3⟩
  have hSegment : finiteValueGroupSegment O p I := by
    unfold finiteValueGroupSegment
    rw [hGammaSet]
    exact Set.finite_of_encard_le_coe hCount
  have hFewCard : hSegment.toFinset.card ≤ d + 1 :=
    ArithmeticDifferencePolyStatement.card_toFinset_le_of_encard_le hSegment (by rw [hGammaSet]; exact hCount)
  have heMem : ∀ l, e l ∈ O := fun l => hVTwoMemO _ (hVTwoSpec l).1
  let C : ReductionTorsionBoundReduction.GaussianRayAgreement S O :=
    { o := normRep, e, inChart := he, zeroEval := hRepEq, integral := heMem, add :=
        (hPairNondeg S O hOValid).1 normRep e he hRepEq heMem }
  let R : ReductionTorsionBoundReduction.PolynomialRetraction S O :=
    ⟨C, n, f, Ψ.H, ⊤, hn, hfe, fun l α => hVTwoMemO _ ((hVTwoSpec l).2 α), le_top, fun p' _ => hf p'⟩
  have hnp : n < p := by have := hG.lowerTail g; omega
  have hunit : O.valuation (R.n : S.E) = 1 :=
    kernelFrobeniusAssembly.valuation_natCast_eq_one_of_not_dvd O hp hvAux (Nat.not_dvd_of_pos_of_lt
        (Nat.pos_of_ne_zero hn) hnp)
  have hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l := by
    rintro τ ⟨hτ, -⟩
    have hVTwoSubset : ∀ t ∈ V₂, t ∈ V := fun t ht => Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_union_right _ ht))
    exact ⟨fun l m => hFixV τ hτ _ (hVTwoSubset _ ((hVTwoSpec l).2 m)), fun l => hFixV τ hτ _ (hVTwoSubset _
        (hVTwoSpec l).1)⟩
  have hFinrankFOne : finrank S.k F₁ ≤ g * totalBound ^ totalBound := hSupFinrankLe.trans (Nat.mul_le_mul hFinrankLe12 hPolyStmt)
  have hdLe : d ≤ g * (g * totalBound ^ totalBound) :=
    Nat.mul_le_mul (ArithmeticDifferencePolyStatement.finrank_rat_le_of_bounded hS) hFinrankFOne
  have hBoxLeG2 : doubleG ≤ G^[2] g := hG.val_add_le (i := 1) le_rfl le_rfl
  have hGBoxLeG3 : G doubleG ≤ G^[3] g := hG.growth_le_step hBoxLeG2
  have hg3LeG4 : g₃ ≤ G^[4] g := hG.twice_pow_le (i := 3) hGBoxLeG3
    ((hG.thousand_le_iterate g).trans' (by norm_num) |>.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl))
  have hGg3LeG5 : G g₃ ≤ G^[5] g := hG.growth_le_step hg3LeG4
  have hSumLeG5 : g + doubleG ≤ G^[5] g := hG.up (hG.val_add_le (i := 2) (hG.le_growth_iterate 2 g) hBoxLeG2) (by norm_num)
  have hRangeLeG6 : totalBound ≤ G^[6] g := hG.val_add_le hSumLeG5 hGg3LeG5
  have hPowLeG7 : totalBound ^ totalBound ≤ G^[7] g := hG.twice_pow_le hRangeLeG6 hRangeLeG6
  have hMulLeG8 : g * totalBound ^ totalBound ≤ G^[8] g := hG.val_prod_le_add (hG.up (hG.le_growth_iterate 7 g) le_rfl) hPowLeG7
  have hdLeG9 : d ≤ G^[9] g := hdLe.trans (hG.val_prod_le_add (hG.le_growth_iterate 8 g) hMulLeG8)
  have hpPowLeG10 : p ^ d ≤ G^[10] g := hG.twice_pow_le (hG.up (hpBound.trans hGBoxLeG3) (by norm_num)) hdLeG9
  have hGPowLeG12 : G (g + p ^ d) ≤ G^[12] g := hG.growth_le_step (hG.val_add_le (hG.le_growth_iterate 10 g) hpPowLeG10)
  have hpCardLeG11 : p ^ hSegment.toFinset.card ≤ G^[11] g := by
    have h1 : 1 ≤ G^[9] g := by have := hG.add_le_iterate 9 g; omega
    exact (Nat.pow_le_pow_right hp.pos hFewCard).trans
      (hG.twice_pow_le (i := 10) (hG.up (hpBound.trans hGBoxLeG3) (by norm_num)) (hG.val_add_le hdLeG9 h1))
  have hnpCardLeG12 : n * p ^ hSegment.toFinset.card ≤ G^[12] g :=
    hG.val_prod_le_add (hG.up (show n ≤ G^[1] g from hng) (by norm_num)) (hG.up hpCardLeG11 (by norm_num))
  refine ⟨V, σ, (R.n * p ^ hSegment.toFinset.card) • Φ₀, hV.mono (hL.le hRangeLeG6 (by norm_num)),
    fun t ht => Finset.mem_union_left _ (Finset.mem_union_left _ ht), hFixingSubgroupLe hSigmaMem5, hFixV σ hSigmaMem5, ?_,
        ?_, ?_⟩
  · exact ArithmeticDifferencePolyStatement.bezout_x_pow_sub_one_nsmul hPhiZeroMem2 (mul_ne_zero hn
      (pow_ne_zero _ hp.ne_zero))
  · exact ArithmeticDifferencePolyStatement.polynomial_size_nsmul hPhiZeroBound (hL.le hGPowLeG12 (by norm_num)) (hL.le
      (hG.val_prod_le_add hnpCardLeG12 hGPowLeG12) (by norm_num))
  · intro x w m hxw hgen hm hfix τ hTauMem hTauFix7
    have hx : x ∈ A := ⟨w, hxw, hgen, m, hm, hfix⟩
    have hTauFixPsiV : ∀ t ∈ Ψ.V, τ t = t := fun t ht => hTauFix7 t (Finset.mem_union_left _
        (Finset.mem_union_left _ ht))
    exact ArithmeticDifferencePolyStatement.torsion_diff_poly_mem_subgroup S hRG hPairNondeg hOValid hp hvAux R rfl hunit I hI hSegment σ Φ₀
        hPhiBound
      (hActionMem3 σ (hFixingSubgroupLe hSigmaMem5) (hFixPsiV σ hSigmaMem5)) hActSub hx (hActionMem3 τ hTauMem hTauFixPsiV x hx) (hDiffTorsion τ hTauMem x hx)

end ArithmeticResults.LogCotangent2
