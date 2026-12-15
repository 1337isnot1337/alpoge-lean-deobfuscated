/- Reading edition
Constructs integral basis changes for specialization sets with finitely many coordinate
values, and combines analytic, arithmetic, and computability inputs to prove the period
representation statement for chart bounds.
-/

import P.PureShimura.T.ThetaCoordinateCongruenceRules
import P.PureShimura.D.DoubledSheetCoverConstruction
import P.Siegel.L.LevelFourChartsAndClosedFieldMaps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace.I (AlgebraicBranchCover specializationData4 isClosed_chartFieldMaps coord_mem_integralClosure norm_eval_coord_le filtrationScore_le_genericInner eventually_coeff_bound_pow_two rename6 size eval_reindexed_poly)
open Siegel2.AnalyticUniformization (DefiningMatrices polyEvalAt)
open Siegel2.FrobeniusProjectiveFiltration (ResiduePowerLifting val_mul52 valuation_pow2 val_prod val_aeval6 val_zero2 aeval_mem)

theorem right_independent_of_basis_change {L : Type} [Field L] [CharZero L] [IsAlgClosed L] {m n X Z N : ℕ} {S : Fin m → ℂ} {T : Fin (n + 1) → L}
    {ξ : Fin m → L} {ev : integralClosureSubring T →+* ℂ} (guardedPhi : ResiduePowerLifting) (op : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall) (h : ImportedModel S X Z T ξ ev N) {Q : DefiningMatrices (Option (Fin n)) (Fin m)}
    (hQ : ∀ (φ : integralClosureSubring T →+* ℂ) k, polyEvalAt (Q.P k) (netParams fun i => val φ (T i)) (val φ (ξ k)) = 0) {i} {F : Set ℂ} (hF : F.Finite)
    (hi : ∀ φ : integralClosureSubring T →+* ℂ, val φ (ξ i) ∈ F) : AlgebraicBranchCover Q ({x | x.2 i = S i} ∩ specializationData4 T ξ) := by
  classical
  have a1 := coord_mem_integralClosure h
  refine ⟨(isClosed_eq (by fun_prop) continuous_const).inter (isClosed_chartFieldMaps guardedPhi h), ?_, ?_, fun w₀ =>
    ⟨_, isCompact_closedBall 0 (2 ^ X * (‖w₀‖ + 1) ^ X), mem_of_superset (Metric.closedBall_mem_nhds w₀
      one_pos) ?_⟩⟩
  · rintro p ⟨-, φ, h1, h2⟩ k
    rw [h1, h2, hQ]
  · rintro ⟨w, s⟩ ⟨h0, φ, rfl, h2⟩ W hW
    obtain rfl : s = _ := funext h2
    filter_upwards [((by fun_prop : Continuous fun (w : Option (Fin n) → ℂ) k => w (finSuccEquiv n k)).tendsto'
      _ _ (by simp [netParams])).eventually (op _ _ L T h.basis ξ φ a1 _ (inter_mem hW
        ((continuous_apply i).continuousAt.preimage_mem_nhds ((hF.diff (t := {S i})).isClosed.isOpen_compl.mem_nhds
          fun h => h.2 h0))))]
      with w ⟨ψ, p1, p2, hStep16⟩
    exact ⟨_, p2, by_contra fun h => hStep16 ⟨hi ψ, h⟩, ψ, funext fun o => by simp [netParams, p1], fun _ => rfl⟩
  · rintro w hw s ⟨-, φ, h1, h2⟩
    refine mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k =>
      (congrArg norm (h2 k)).trans_le (norm_eval_coord_le h φ (le_add_of_nonneg_left (norm_nonneg _))
        (fun l => le_trans ?_ (norm_le_of_mem_closedBall hw)) k))
    simpa [show w = _ from h1, netParams] using norm_le_pi_norm w (finSuccEquiv n l)

theorem cast_val_of_dvd (chartBound_scale : FunctionalTranscendence.PeriodCoordinateTopology) (ub : FunctionalTranscendence.UniformBounds2) (c0 : Siegel2.AnalyticUniformization.ArithmeticComputability) (hInjective30 : FunctionalTranscendence.PointMapInjective) (c2 : FunctionalTranscendence.LevelFourPeriodicVectorsFixed) (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (guardedPhi : ResiduePowerLifting) (eqn : ThetaEquations)
    (re : Siegel2.uniformHeightOrSubspace.BoundedSeminormKernelGenerators) (frameEquations : Siegel2.uniformHeightOrSubspace.BoundedDefiningMatrices) (op : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall) : PeriodRepresentationOfChartBounds := fun D C ζ weightedSections m n _ => by
  classical
  choose 𝓔 hKPow using eqn D C ζ weightedSections
  obtain ⟨P, hMulBound6, hPProp⟩ := weightedSections.1
  obtain ⟨reductionConstant, R⟩ := re m
  obtain ⟨c, Eq⟩ := frameEquations n m
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((eventually_coeff_bound_pow_two (P.aeval (.X (none : Option (Fin (C.r 3)))))).and
    (eventually_all.2 fun c₀ => (𝓔 c₀).eventually_all.2 fun f _ => eventually_coeff_bound_pow_two f))
  obtain ⟨ch, hc⟩ := chartBound_scale D
  obtain ⟨a₀, ρ, hWeightControlled, hAdmissible, hIsSetImage, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → SquareMatrix D.n (ZMod 4))ˣ = K
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * reductionConstant), fun L _ _ _ I T ξ x S X Z ev N dt hDtProp => ?_⟩
  have hTwo := dt.two
  have hPowMonoLe : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * reductionConstant) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := coord_mem_integralClosure dt.mod
  obtain ⟨hOneLeY, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self hTwo).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (hTwo.trans xl) xl
    (pow_mul X _ reductionConstant ▸ (hPowMonoLe (by omega)).trans hDtProp) _ (rename6 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, hPredsDefinable, hScalarsFormula, hEvalAdNeg, hFourCoord, hQSpec, hQBound⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le hTwo fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      filtrationScore_le_genericInner dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have hOneAddPowLe : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have hProductBound := fun Y (h : X ^ (c + 1) ≤ Y) => ((HasPermutationExpansion.X 0).mul hScalarsFormula).mono (hOneAddPowLe.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := right_independent_of_basis_change guardedPhi op dt.mod (Q := Q) (fun φ i => hQSpec φ i _ (by
    simp [val_mul52 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ hOneLeY ((e S).trans (dt.loc.1 ▸ hPProp)))
      rw [val_aeval6 φ a1, e, val_zero2] at this
      exact hMulBound6.mem_rootSet.2 this
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, hLeMul, hUSpec, u4, -⟩ := ub D ch 3 a₀ ρ hWeightControlled hAdmissible h₁ h₂ hIsSetImage _ _ _ three_pos (standardProductBasis C) T₀ t1 _
    (Finset.subset_insert I.c₀ T₀) _ (Finset.mem_insert_self _ _)
  have n0 : ∀ p ∈ specializationData4 T ξ, eval p.1 (complexify2 (shiftedRenamedPoly J)) ≠ 0 → ∀ j, ∏ c ∈ T₀, p.2 (I.u j c) ≠ 0 := by
    rintro p ⟨φ, h1, h2⟩ h j
    obtain ⟨G, -, e⟩ := dt.div
    rw [h1, eval_reindexed_poly, map_mul, aeval_X, e, val_mul52 φ (a1 _) (aeval_mem _ a1 G)] at h
    have := pow_ne_zero A (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    rw [← valuation_pow2 φ (a1 _), ← t2 j, val_mul52 φ (a1 _) (prod_mem fun _ _ => a1 _), val_prod φ _ fun _ _ => a1 _] at this
    simpa only [h2] using right_ne_zero_of_mul this
  have om : ∀ y ∈ D.X, C.θ 3 y I.c₀ ≠ 0 → ∀ u, embed2 (C.θ 3) I.c₀ y = u → ∏ c ∈ T₀, u c ≠ 0 → ∏ c ∈ insert I.c₀ T₀, u c ≠ 0 ∧
      ch.cd y ∈ U.Ω ∧ U.x (ch.cd y) = fun o => o.elim (∏ c ∈ insert I.c₀ T₀, u c)⁻¹ u := by
    rintro y h h0 _ rfl e
    have z : ∀ c ∈ insert I.c₀ T₀, C.θ 3 y c ≠ 0 := (Finset.forall_mem_insert _ _ _).2
      ⟨h0, fun c a => left_ne_zero_of_mul (Finset.prod_ne_zero_iff.1 e c a)⟩
    refine ⟨Finset.prod_ne_zero_iff.2 fun c a => div_ne_zero (z c a) h0, hLeMul.ge ⟨(ch.bij.2 y h).1, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, (ch.bij.2 y h).2.1]; exact ⟨h, Finset.prod_ne_zero_iff.2 z⟩
    refine (congrFun hUSpec _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [MixedShimura2.AnalyticUniformization.ratioCoords2, embed2, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (netParams fun i => val ev (T i), S) ∈ specializationData4 T ξ := ⟨ev, rfl, fun i => (dt.mod.ev_eq_matrix_expression i).symm⟩
  have p1' : eval (netParams fun i => val ev (T i)) (complexify2 (shiftedRenamedPoly J)) ≠ 0 := fun h => hPredsDefinable (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (hProductBound Z ((hPowMonoLe (by omega)).trans hDtProp)) ((eval_reindexed_poly _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.level2 3 →* SquareMatrix D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.level2 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, hComp, hGamma, hSigma, hFinal⟩ := exists_connected_doubled_sheet_cover c0 hInjective30 c2 b U u1 u4 (φ.compLeft Bool).toHomUnits hEvalAdNeg hFourCoord
    (fun s j o => o.elim (∏ c ∈ insert I.c₀ T₀, s (I.u j c))⁻¹ fun c => s (I.u j c)) (fun p hp h j => by
      have hCoordAnalytic : ∀ i, AnalyticAt ℂ (fun s : Fin m → ℂ => s i) p.2 := analyticAt_pi_iff.1 analyticAt_id
      obtain ⟨y, h1, h2, h3⟩ := (hKPow I.c₀ (fun c => p.2 (I.u j c)) ⟨T₀, t1, n0 p hp.2 h j⟩).1 fun f hf => by
        obtain ⟨h0, φ, -, h2⟩ := hp
        have := congrArg (val φ) (R (I.u j) f (y2 _ f hf) (by
          rw [aeval_rename, ← (hKPow I.c₀ _ ⟨T₀, t1, n0 _ p0 p1' j⟩).2 ⟨_, (dt.loc.2 j).1, (dt.loc.2 j).2.1,
            (funext (dt.loc.2 j).2.2).symm⟩ f hf, ← dt.loc.1]
          exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)))
        rw [val_aeval6 φ a1, ← funext h2, val_zero2, aeval_rename] at this
        rw [← this, ← dt.loc.1, ← show p.2 I.ζ = S I.ζ from h0]
        exact congrArg (aeval · f) (funext fun o => o.rec rfl fun _ => rfl)
      have := om y h1 h2 _ h3 (n0 p hp.2 h j)
      exact ⟨analyticAt_pi_iff.2 fun o => o.rec ((Finset.analyticAt_fun_prod _ fun c _ => hCoordAnalytic _).fun_inv this.1) fun c => hCoordAnalytic _,
        _, this.2⟩) (p := (_, fun q => ch.cd (x q.1) q.2, S)) p1' ⟨rfl, p0⟩ fun j => (om _ (dt.loc.2 j).1 (dt.loc.2 j).2.1 _
          (funext (dt.loc.2 j).2.2).symm (n0 _ p0 p1' j)).2
  refine ⟨exists_lattice_matrix_factorization ⟨_, _, _, _, a₀, ρ, hWeightControlled, hAdmissible, _, ch.op.1, h₁, h₂⟩, ⟨fun j v => ch.pt (v.curry j),
    Pi.evalMonoidHom _, fun j v h => ⟨(ch.bij.1 _ (h j)).1, fun γ => (congrArg ch.pt
    ((doubled_act_curry γ h j).trans ((FunctionalTranscendence.act_of_mem _ (h j)).trans (hIsSetImage.1 _ _).1))).trans (ch.bij.2 _ (congruence_act_mem_domain _ (ch.bij.1 _ (h j)).1)).2.1⟩,
    fun j v h => ((ch.B.mulVecLin.toContinuousLinearMap.analyticAt _).comp (analytic_at_curry_slice j v)).congr (((FunctionalTranscendence.ActionDatum.op _).eventually_mem
      h).mono fun w k => (congrArg _ (ch.bij.1 _ (k j)).2.symm).trans (ch.bij.2 _ (ch.bij.1 _ (k j)).1).2.2)⟩, J, 𝒮, Γ,
    ⟨⟨dt.mod.basis, a1⟩, ⟨hPredsDefinable, size p1 (rename6 (hProductBound _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hTwo).le) (hPowMonoLe (Nat.le_add_right _ _))), (p1 _ J _ _ hScalarsFormula).1.trans
        (hPowMonoLe (by omega))⟩, ⟨hComp, hGamma, fun w => (hSigma w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(hFinal p h).1.1.trans dt.loc.1, fun j => ?_⟩, (hFinal p h).1.2⟩, hQBound⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self hTwo).le).trans ((pow_add X m K).ge.trans (hPowMonoLe (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (hLeMul.le ((hFinal p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((hFinal p h).2 j).2.symm.trans (congrFun hUSpec _)) (some c)⟩

end PureShimura2.H.E
