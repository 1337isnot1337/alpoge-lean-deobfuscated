/- Reading edition
Gives explicit Ackermann-type bounds for the constants in period representation and source
bounds, a permutation expansion for univariate integer polynomials, and a count of mod
four matrix unit pairs.
-/

import P.SpecialPoints.A.AckermannTowerComparisons
import P.PureShimura.P.PeriodRepresentationConstruction
import P.PureShimura.S.SourceBoundsAssembly
import P.PureShimura.G.GeneratedFieldValuationTransfer
import P.Siegel.E.EffectiveExponentAssembly

set_option autoImplicit false
set_option linter.all false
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
attribute [local irreducible] PureShimuraBounds2.A
def periodRepresentationSchedule {D : Datum2} (C : D.ThetaFamilyData) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds2.Setup6.rowSchedule fun h : PeriodRepresentationOfChartBounds ∧ zFamily C ζ ∧ kernelLevelBound C => h.1 D C ζ h.2.1 m n h.2.2
def sourceBoundsSchedule {D : Datum2} (C : D.ThetaFamilyData) (ζ : ℂ) (m n : ℕ) := PureShimuraBounds2.Setup6.rowSchedule fun h : sourceThreeBounds ∧ zFamily C ζ ∧ kernelLevelBound C => h.1 D C ζ h.2.1 m n h.2.2
theorem univariate_poly_permutation_expansion {σ : Type} (i : σ) {P : Polynomial ℤ} {R : ℕ} (d : P.natDegree ≤ R) (c : ∀ i, |P.coeff i| ≤ R) :
    HasPermutationExpansion (P.aeval (X i : MvPolynomial σ ℤ)) (2 * R) (2 ^ (2 * R)) := fun t ρ r h => by
  rw [← Polynomial.aeval_algHom_apply, aeval_X, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  refine (norm_sum_le_of_le _ (n := fun _ => R * ρ ^ (2 * R)) fun j m => ?_).trans ?_
  · rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact mul_le_mul (by exact_mod_cast c j) ((pow_le_pow_left₀ (norm_nonneg _) (h i) j).trans
      (pow_le_pow_right₀ r (by have := Finset.mem_range.1 m; omega))) (by positivity) (by positivity)
  · have := @Nat.lt_two_pow_self R
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast (show (R + 1) * R ≤ 2 ^ (2 * R) by rw [two_mul, pow_add]; exact Nat.mul_le_mul this this.le)) (by positivity)
theorem card_units_mod_four_pairs_le (n : ℕ) : Nat.card (Bool → SquareMatrix n (ZMod 4))ˣ ≤ ((4 ^ n) ^ n) ^ 2 :=
  (Nat.card_le_card_of_injective _ Units.val_injective).trans_eq (by
    rw [Nat.card_fun, Nat.card_congr Matrix.of.symm, Nat.card_fun, Nat.card_fun]; simp)
theorem assemble_bounds {depth11 : ℕ} (chartBound_scale : FunctionalTranscendence.PeriodCoordinateTopology) (ub : FunctionalTranscendence.UniformBounds2) (c0 : Siegel2.AnalyticUniformization.ArithmeticComputability) (hInjective30 : FunctionalTranscendence.PointMapInjective) (c2 : FunctionalTranscendence.LevelFourPeriodicVectorsFixed) (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (guardedPhi : ResiduePowerLifting)
    (re : Siegel2.uniformHeightOrSubspace.SmallRelationTransfer) (frameEquations : Siegel2.uniformHeightOrSubspace.BoundedDefiningPolynomialsExist) (op : Siegel2.uniformHeightOrSubspace.boundedRationalInteriorBall) {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} (matrixCentralizer : PureShimuraBounds2.H.BoundedInputData depth11 C ζ) (m n : ℕ) (b1 : m ≤ depth11) (b2 : n ≤ depth11) :
    ∃ c ≤ PureShimuraBounds2.A 14 depth11, periodRepresentationSchedule C ζ m n c := by
  classical
  have hTraceBase := matrixCentralizer.hDist7.hundred_le_lam
  have seq2 := matrixCentralizer.seq2
  have q0 : depth11 ≤ depth11 := le_rfl
  have hSz := matrixCentralizer.hDist7.sz.1
  choose 𝓔 hOneLeE5 hKPow using matrixCentralizer.eqn
  obtain ⟨P, hMulBound6, hPSpec, hPDeg, hPBound⟩ := matrixCentralizer.matrixCentralizer.2.2.1
  obtain ⟨degBound, hHeight, R⟩ := PureShimuraBounds2.H.ofE (re m depth11 hTraceBase b1)
  obtain ⟨c, qc, Eq⟩ := PureShimuraBounds2.H.ofE (frameEquations n m depth11 hTraceBase b2 b1)
  obtain ⟨k, hkLe, hk⟩ : ∃ k ≤ PureShimuraBounds2.A 1 depth11, ∀ b ≥ k, HasPermutationExpansion (P.aeval (.X none : MvPolynomial (Option (Fin (C.r 3))) ℤ)) b (2 ^ b) ∧
      ∀ c₀, ∀ f ∈ 𝓔 c₀, HasPermutationExpansion f b (2 ^ b) := ⟨2 * depth11, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hTraceBase (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hTraceBase | apply PureShimuraBounds2.Setup6.segmentProfile hTraceBase | apply PureShimuraBounds2.Setup6.scale2 hTraceBase | apply PureShimuraBounds2.Setup6.toPoint2 hTraceBase,
    fun b h => ⟨GrowthBounds.permutation_expansion_mono (univariate_poly_permutation_expansion _ hPSpec hPDeg) h, fun c₀ f m => GrowthBounds.permutation_expansion_mono (hOneLeE5 c₀ f m) (by omega)⟩⟩
  obtain ⟨ch, hc⟩ := chartBound_scale D
  obtain ⟨a₀, ρ, hWeightControlled, hAdmissible, hIsSetImage, h₁, h₂⟩ := hc 3
  generalize eK : Fintype.card (Bool → SquareMatrix D.n (ZMod 4))ˣ = K
  have hKLe : K ≤ PureShimuraBounds2.A 3 depth11 := (eK ▸ Nat.card_eq_fintype_card.ge.trans (card_units_mod_four_pairs_le D.n)).trans (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hTraceBase (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hTraceBase | apply PureShimuraBounds2.Setup6.segmentProfile hTraceBase | apply PureShimuraBounds2.Setup6.scale2 hTraceBase | apply PureShimuraBounds2.Setup6.toPoint2 hTraceBase)
  refine ⟨n + 2 + (c + 1) + (m + K + (k + 1) * degBound), by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hTraceBase (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hTraceBase | apply PureShimuraBounds2.Setup6.segmentProfile hTraceBase | apply PureShimuraBounds2.Setup6.scale2 hTraceBase | apply PureShimuraBounds2.Setup6.toPoint2 hTraceBase,
    fun L _ _ _ I T ξ x S X Z ev N dt hDataZ => ?_⟩
  clear hKLe hkLe qc hHeight hSz q0 b1 b2 hPSpec
  have hTwo2 := dt.two
  have hPowMonoLe : ∀ {a}, a ≤ n + 2 + (c + 1) + (m + K + (k + 1) * degBound) → X ^ a ≤ X ^ _ :=
    Nat.pow_le_pow_right (by omega)
  have a1 := coord_mem_integralClosure dt.mod
  obtain ⟨hOneLeY, y2⟩ := hk (X ^ (k + 1)) ((Nat.le_succ k).trans (Nat.lt_pow_self hTwo2).le)
  have xl : X ≤ X ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero X
  replace R := fun (u : Fin (C.r 3) → Fin m) f h => R _ L S X _ Z T ξ ev N dt.mod (hTwo2.trans xl) xl
    (pow_mul X _ degBound ▸ (hPowMonoLe (by omega)).trans hDataZ) _ (rename6 (f := f) h fun o => Option.elim o I.ζ u)
  obtain ⟨J, a, Q, cartanForm_map_one, complement_mul_add, theta_structure_properties, hFourCoord, hQSpec, hQBound⟩ := Eq L T dt.mod.basis (Fin m) ξ (fun _ => N) (fun _ => 0) X
    (Fintype.card_fin m).le hTwo2 fun i => ⟨dt.mod.pos, by simpa using dt.mod.hs i,
      filtrationScore_le_genericInner dt.mod (IntermediateField.subset_adjoin _ _ (Set.mem_range_self i))⟩
  have hOneAddPowLe : 1 + X ^ c ≤ X ^ (c + 1) := by
    have := Nat.one_le_pow c X (by omega)
    rw [pow_succ]; nlinarith
  have hProductBound := fun Y (h : X ^ (c + 1) ≤ Y) => ((HasPermutationExpansion.X 0).mul complement_mul_add).mono (hOneAddPowLe.trans h) ((one_mul _).trans_le
    (pow_le_pow_right₀ one_le_two (show X ^ c ≤ Y by omega)))
  have b := right_independent_of_basis_change guardedPhi op dt.mod (Q := Q) (fun φ i => hQSpec φ i _ (by
    simp [val_mul52 φ (natCast_mem _ N) (a1 i)])) (i := I.ζ) (P.rootSet_finite ℂ) fun φ => by
      have e : ∀ s : Fin m → ℂ, aeval s (rename (fun o => Option.elim o I.ζ (I.u true))
          (P.aeval (.X none : MvPolynomial _ ℤ))) = P.aeval (s I.ζ) := fun s => by rw [aeval_rename, ← Polynomial.aeval_algHom_apply, aeval_X]; rfl
      have := congrArg (val φ) (R _ _ hOneLeY ((e S).trans (dt.loc.1 ▸ hPBound)))
      rw [val_aeval6 φ a1, e, val_zero2] at this
      exact Polynomial.mem_rootSet.2 ⟨hMulBound6, this⟩
  obtain ⟨T₀, t1, A, -, -, t2⟩ := dt.ty.1
  obtain ⟨U, u1, hLeMul, hUSpec2, u4, -⟩ := ub D ch 3 a₀ ρ hWeightControlled hAdmissible h₁ h₂ hIsSetImage _ _ _ three_pos (standardProductBasis C) T₀ t1 _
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
    refine (congrFun hUSpec2 _).trans ((congrArg _ (ch.bij.2 y h).2.1).trans (funext fun o => o.rec ?_ fun _ => rfl))
    simp only [MixedShimura2.AnalyticUniformization.ratioCoords2, embed2, Option.elim, Finset.prod_div_distrib, Finset.prod_const, inv_div]
  have p0 : (netParams fun i => val ev (T i), S) ∈ specializationData4 T ξ := ⟨ev, rfl, fun i => (dt.mod.ev_eq_matrix_expression i).symm⟩
  have p1' : eval (netParams fun i => val ev (T i)) (complexify2 (shiftedRenamedPoly J)) ≠ 0 := fun h => cartanForm_map_one (by
    rw [(mul_eq_zero.1 (dt.mod.indep _ (hProductBound Z ((hPowMonoLe (by omega)).trans hDataZ)) ((eval_reindexed_poly _ J).symm.trans
      h))).resolve_left (X_ne_zero 0)]
    exact dvd_zero _)
  let φ : D.level2 3 →* SquareMatrix D.n (ZMod 4) :=
    ((Int.castRingHom (ZMod 4)).mapMatrix.toMonoidHom.comp (Units.coeHom _)).comp (D.level2 3).subtype
  obtain ⟨𝒮, Γ, g1, g2, hComp, hGamma, hSigma, hFinal⟩ := exists_connected_doubled_sheet_cover c0 hInjective30 c2 b U u1 u4 (φ.compLeft Bool).toHomUnits theta_structure_properties hFourCoord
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
    ⟨⟨dt.mod.basis, a1⟩, ⟨cartanForm_map_one, size p1 (rename6 (hProductBound _ le_rfl) _) (le_trans (by
      rw [Fintype.card_option, Fintype.card_fin, pow_add _ (n + 2)]
      exact Nat.mul_le_mul_right _ (Nat.lt_pow_self hTwo2).le) (hPowMonoLe (Nat.le_add_right _ _))), (p1 _ J _ _ complement_mul_add).1.trans
        (hPowMonoLe (by omega))⟩, ⟨hComp, hGamma, fun w => (hSigma w).imp fun _ => And.imp_left fun l => le_trans l (Nat.cast_le.2 ?_), fun γ h j a b => ?_⟩,
      fun p h => ⟨⟨(hFinal p h).1.1.trans dt.loc.1, fun j => ?_⟩, (hFinal p h).1.2⟩, hQBound⟩, _, g2, rfl,
    funext fun j => (ch.bij.2 _ (dt.loc.2 j).1).2.1, rfl⟩
  · rw [Fintype.card_fin, eK]
    exact (Nat.mul_le_mul_left _ (Nat.lt_pow_self hTwo2).le).trans ((pow_add X m K).ge.trans (hPowMonoLe (by omega)))
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 (congrFun₂ ((map_sub (Int.castRingHom (ZMod 4)).mapMatrix _ 1).trans
      (sub_eq_zero.2 ((congrFun (congrArg Units.val (g1 h)) j).trans (map_one _).symm))) a b)
  have := (hLeMul.le ((hFinal p h).2 j).1).2
  exact ⟨this.1, Finset.prod_ne_zero_iff.1 this.2 _ (Finset.mem_insert_self _ _), fun c =>
    congrFun (((hFinal p h).2 j).2.symm.trans (congrFun hUSpec2 _)) (some c)⟩
end PureShimura2.H.E
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
open Siegel2.uniformHeightOrSubspace.R (exists_exponent_dominating_bounds filtrationScore_le_genericInner eval_specialization_eq_zero)
attribute [local irreducible] PureShimuraBounds2.A
theorem projective_bound {depth11 : ℕ} (p1 : Siegel2.FrobeniusProjectiveFiltration.hMulBound6) (h3 : Siegel2.FrobeniusProjectiveFiltration.MinpolyLiftBound) (f2 : ThetaMatrixArithmetic.BinaryField) {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} (matrixCentralizer : PureShimuraBounds2.H.BoundedInputData depth11 C ζ) (m n : ℕ) (b1 : m ≤ depth11) :
    ∃ c ≤ PureShimuraBounds2.A 14 depth11, sourceBoundsSchedule C ζ m n c := by
  have hTraceBase := matrixCentralizer.hDist7.hundred_le_lam
  have seq2 := matrixCentralizer.seq2
  obtain ⟨ce, hCe, exists_scheme_bound_of_orthogonality⟩ := matrixCentralizer.exists_scheme_bound_of_orthogonality
  obtain ⟨c, qc, hC⟩ : ∃ c : ℝ, ⌈|c| * (C.r 3 + 1)⌉₊ ≤ PureShimuraBounds2.A 2 depth11 ∧ PureShimuraBounds2.H.growthConst3 C c := by
    obtain ⟨b, q, h⟩ := matrixCentralizer.zero_add_shift_eq_mixed_add_zero
    have : C.r 3 ≤ depth11 := le_self_add.trans matrixCentralizer.matrixCentralizer.2.1
    refine ⟨b, (Nat.ceil_le.2 (show _ ≤ ((b * (C.r 3 + 1) : ℕ) : ℝ) by rw [Nat.abs_cast]; norm_cast)).trans ?_, h⟩
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hTraceBase (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hTraceBase | apply PureShimuraBounds2.Setup6.segmentProfile hTraceBase | apply PureShimuraBounds2.Setup6.scale2 hTraceBase | apply PureShimuraBounds2.Setup6.toPoint2 hTraceBase
  obtain ⟨e, qq, he⟩ := Siegel2.uniformHeightOrSubspace.R.exists_exponent_absorbing_bounds m ce (|c| * (C.r 3 + 1))
  refine ⟨e, by
    rw [qq]
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hTraceBase (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hTraceBase | apply PureShimuraBounds2.Setup6.segmentProfile hTraceBase | apply PureShimuraBounds2.Setup6.scale2 hTraceBase | apply PureShimuraBounds2.Setup6.toPoint2 hTraceBase,
    fun L _ _ _ I T ξ S X Z ev N Y J g R 𝒮 Γ hSpan hX hY hJSpec W hW p hp ⟨q, a, q0, cartanForm_map_one, ha⟩ => ?_⟩
  clear qq qc hCe b1
  obtain ⟨⟨hz, hr⟩, φ, f1, hPhiSpec⟩ := hJSpec.periodPoints2 p hp
  obtain ⟨hτ, h0, hr⟩ := hr false
  beta_reduce at hτ h0 hr
  generalize R.pt false p.2.1 = x at *
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, reindex_finSuccEquiv_apply]
  have hWitness : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [Siegel2.FrobeniusProjectiveFiltration.val_mul52 φ (natCast_mem _ N) (hJSpec.bas.2 i), Siegel2.FrobeniusProjectiveFiltration.val_natCast2, hPhiSpec]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, hPSpec2⟩ := h3 _ L T hSpan.basis _ (hSpan.hs i).1
      have hPhiBound := eval_specialization_eq_zero φ (hSpan.hs i).mem_adjoin (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hWitness] at hPhiBound
      have := Siegel2.GaloisActionOnDomainPoints.scaled_root_isIntegral_degree_le a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (hPSpec2 _ _ (one_le_pow₀ one_le_two) (hSpan.hs i) k)).1) _ hPhiBound
      exact ⟨this.1, this.2.trans (a2 ▸ filtrationScore_le_genericInner hSpan i)⟩
  obtain ⟨k, hKSub, hKFix, hKMem⟩ := Siegel2.GaloisActionOnDomainPoints.exists_finite_field_containing _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast hSpan.pos.ne')
  have hPMem : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (hKMem i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hCk : C.Support2 k x := ⟨hτ, hKSub, IntermediateField.adjoin_simple_le_iff.2 (hz ▸ hPMem _) seq2.2, fun c c₁ => by
    have := div_mem (hPMem (I.u false c)) (hPMem (I.u false c₁))
    rwa [hr c, hr c₁, embed2, embed2, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : C.HasIntegralHeightBound k x (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / C.θ 3 x I.c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← embed2, ← hr c, mul_assoc]
    refine ⟨hKMem _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have hValCompSigma : ∀ x ∈ integralClosureSubring T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [Siegel2.FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx, Siegel2.FrobeniusProjectiveFiltration.val_of_cleared_denominator _ hx]; rfl
    have b1 := (hSpan.hs (I.u false c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [hValCompSigma _ (Siegel2.FrobeniusProjectiveFiltration.var_mem_rational_hull T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [hValCompSigma _ (hSpan.hs _).mem_adjoin, hWitness] at b1
    have b2 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, hNOne⟩ := he X Y _ W hX hY hW (by simpa using hKFix)
  refine ⟨(exists_scheme_bound_of_orthogonality _ k _ hCk ho).imp fun _ => And.imp_right (·.trans n1), ?_⟩
  obtain ⟨hO2, s, s0, hs⟩ := ho
  generalize X + 2 * (X * W) = η at *
  obtain ⟨T₀, t1, t2⟩ := (standardProductBasis C).model.ratIndicator x hτ
  have x0 : (0 : ℝ) ≤ (Module.finrank ℚ k + 1) * η := by positivity
  refine (hC x hτ (C.r 3 * ((Module.finrank ℚ k + 1) * η)) (by positivity) (le_trans ?_ ((Finset.prod_le_prod₀
    (f := fun _ => Real.exp (-((Module.finrank ℚ k + 1) * η))) (fun _ _ => by positivity) fun i b => ?_).trans
      (theta_product_ratio_le_sum t1 x s0)))).imp fun γ => And.imp_right fun b => b.trans (le_trans ?_ (hNOne.trans
        (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])))
  · rw [Finset.prod_const, ← Real.exp_nat_mul, mul_neg]
    gcongr
    exact card_finset_fin_le T₀
  · rw [add_one_mul, neg_add', Real.exp_sub]
    exact div_le_div₀ (norm_nonneg _) (f2 k _ η (hs i).1 (mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 i b)) hO2 (hs i).2.1
      (hs i).2.2) (norm_pos_iff.2 (smul_ne_zero s0 ((standardProductBasis C).model.ne x hτ)))
      ((pi_norm_le_iff_of_nonneg (Real.exp_pos η).le).2 fun i => (hs i).2.2 (.refl ℂ))
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self c) (by linarith [(C.r 3).cast_nonneg (α := ℝ)]) (by positivity) (abs_nonneg c)
end PureShimura2.H.E
namespace PureShimura2.H.E
open Matrix Complex MvPolynomial PureShimura2.Datum2 Filter Topology
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval diagonalEqualizer HasPermutationExpansion ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (IsHeightBounded3 complexify2 upperRay netParams shiftedRenamedPoly isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint IsSpanQuotient upper_companion bracket2 reindex_finSuccEquiv_apply exists_finset_iff constant_one_admissible)
open Siegel2.AnalyticUniformization (upperHalf)
open Siegel2.F (embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum ParameterFiberPair StepFiber IsEquivariantSheetCover actFiber act5 SubFamily Point3)
attribute [local irreducible] PureShimuraBounds2.A
set_option maxHeartbeats 800000 in
theorem main_proof2 : PureShimuraBounds2.H.MainReduction10 := by
  intro chartBound_scale ub c0 hInjective30 hAnalyticInput hBase p1 h3 guardedPhi f2 re frameEquations op hSourceAux hHeightComparison2 hHeightAux6 hComparison41 hOptimalBound existsBinaryField existsSmallSol existsUnitLift hApproxOf hLogLe exists_remaining_witness D C ζ depth11 m n matrixCentralizer b1 b2
  classical
  have hTraceBase := matrixCentralizer.hDist7.hundred_le_lam
  have seq2 := matrixCentralizer.seq2
  have exists_scheme_bound_of_orthogonality : kernelLevelBound C := matrixCentralizer.exists_scheme_bound_of_orthogonality.imp fun _ h => h.2
  obtain ⟨c1, cartanForm_map_one, hcOneSpec⟩ := assemble_bounds chartBound_scale ub c0 hInjective30 hAnalyticInput p1 guardedPhi re frameEquations op matrixCentralizer m n b1 b2
  obtain ⟨c2, complement_mul_add, hcTwoSpec⟩ := projective_bound p1 h3 f2 matrixCentralizer m n b1
  obtain ⟨boundData, theta_structure_properties, exists_remaining_witness⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 214) (exists_remaining_witness D _ c2 (Fin n) (matrixCentralizer.hDist7.up (PureShimuraBounds2.Setup6.standardProductBasis le_rfl)) complement_mul_add)
  obtain ⟨_, hSourceAux⟩ := hSourceAux D C ζ seq2 m n exists_scheme_bound_of_orthogonality
  obtain ⟨_, hHeightComparison2⟩ := hHeightComparison2 D C ζ seq2 m n exists_scheme_bound_of_orthogonality
  obtain ⟨_, hHeightAux6⟩ := hHeightAux6 D C ζ seq2 m n exists_scheme_bound_of_orthogonality
  obtain ⟨_, hComparison41⟩ := hComparison41 D C ζ seq2 m n exists_scheme_bound_of_orthogonality
  obtain ⟨_, hOptimalBound⟩ := hOptimalBound D C ζ seq2 m n exists_scheme_bound_of_orthogonality
  refine ⟨(c1 + 1) * boundData + 1 + (c1 + 1) + boundData, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hTraceBase (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hTraceBase | apply PureShimuraBounds2.Setup6.segmentProfile hTraceBase | apply PureShimuraBounds2.Setup6.scale2 hTraceBase | apply PureShimuraBounds2.Setup6.toPoint2 hTraceBase, ?_⟩
  clear cartanForm_map_one complement_mul_add theta_structure_properties b1 b2 chartBound_scale ub c0 hInjective30 hAnalyticInput p1 h3 guardedPhi f2 re frameEquations op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD hDataZ hUBound hWitness hN
  have hTwo := hD.two
  have scale2 : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, hgSpec, 𝒮, Γ, hC, s, hs, s1, rfl, hFrame⟩ := hcOneSpec L I T ξ x S X Z ev N hD ((scale2 (by omega)).trans hDataZ)
  replace hC := restricts_with_diagonal_mono hC (scale2 (Nat.le_add_right c1 1))
  have hXLePow : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, remaining_condition, M, hP, hG⟩ := exists_remaining_witness g R (Fin m) (X ^ (c1 + 1) : ℕ) (shiftedRenamedPoly hgSpec) 𝒮 Γ (by exact_mod_cast hTwo.trans hXLePow)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) hgSpec, by simp [shiftedRenamedPoly]⟩ hC.cast_val_of_dvd.1 hC.cast_val_of_dvd.2.1 hC.cast_val_of_dvd.2.2.2 hC.cast_val_of_dvd.2.2.1
    (hcTwoSpec L I T ξ S X Z ev N _ hgSpec g R 𝒮 Γ hD.mod hTwo hXLePow hC)
  have hL := hComparison41 L I T ξ X _ hgSpec g R 𝒮 Γ r y k β remaining_condition M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) → I.t → HasCuspLimitPair I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, hBasis⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := reindex_finSuccEquiv_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, Siegel2.FrobeniusProjectiveFiltration.val_mul52 ev (hBasis _) (Siegel2.FrobeniusProjectiveFiltration.aeval_mem _ hBasis Q), hD.mod.ev_eq_matrix_expression, e, zero_mul]
    exact (hC.cast_val_of_dvd.1.mem s hs).1 (by simp [complexify2, shiftedRenamedPoly, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.ev_eq_matrix_expression, e, Siegel2.FrobeniusProjectiveFiltration.val_zero2])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) hXLePow)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  rcases hG s hs U N₀ v K κ hUBound hWitness hN' with hCase | ⟨levelPowerOperator, hLevelPow, hLevelSpec, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := hCase
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨hgSpec, levelPowerOperator, hC.nd.1, hC.nd.2.2.trans (scale2 (by omega)), hLevelPow, (Siegel2.uniformHeightOrSubspace.exp_bound_to_pow_two hTwo hLevelSpec).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp hLp hY2 => ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s) →
      IsSpanQuotient K boundData fun γ : Γ => lam R l (gatherAt l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl l lp hLp i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl l lp hLp i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.ev_eq_matrix_expression, a, Siegel2.FrobeniusProjectiveFiltration.val_sub19 ev (hBasis _) (hBasis _), hD.mod.ev_eq_matrix_expression, hD.mod.ev_eq_matrix_expression, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (congruence_act_preserves_theta_ratio _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, approxTranslates, forAllBounded, hO, hUSpec⟩ := existsUnitLift n r y hP.pos hP.ind
  have uH := hUSpec.1
  obtain ⟨q₀, hq₀⟩ := hBase _ _ _ _ 𝒮 Γ hC.cast_val_of_dvd.1 hC.cast_val_of_dvd.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, hGSpec, hφ, hσ, hGRest⟩ := hHeightComparison2 L I T ξ _ hgSpec g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ approxTranslates
  obtain ⟨evAlt, e1⟩ := hφ s hs
  have eT : (fun j => val evAlt (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_finSuccEquiv_apply (fun j => val evAlt (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_finSuccEquiv_apply])
  haveI := (hSourceAux L I T ξ S X Z ev N m₀ l Y Λ G hD.mod hTwo ok).2.1
  have hOver : Siegel2.FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) (forAllBounded.comap G.j) := fun x => by
    have e : G.j (intPolyEval T x) = intPolyEval (fun i => upperRay r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (intPolyEval T) = intPolyEval fun i => upperRay r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun hGSpec.1 (finSuccEquiv n i)
        rw [reindex_finSuccEquiv_apply] at this
        simpa [intPolyEval] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(sum_product_of_injective_placement (Λ := Λ) (m := m) G.j forAllBounded).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (upperRay r y u₀, actFiber γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.cast_val_of_dvd.1.exists_stabilize_of_monotone _ γ.2 _ ((hP.monoElt i).2 u₀ uH)
  choose σ σa hComp13 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), actFiber (x * a).1 (β i u₀) = actFiber x.1 (actFiber a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((FunctionalTranscendence.action_identities_hold g _).2 a.1 (point_mem_domain_of_mem hC ((hP.monoElt i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), upper_companion (G.K T ξ) (σ i a) = upper_companion (G.K T ξ) (σ i' b) →
      upper_companion (G.K T ξ) (σ i (x * a)) = upper_companion (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [upper_companion_eq_iff G T ξ (hComp13 _ _) (hComp13 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (theta_coordinates_monodromy_transform hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (theta_coordinates_monodromy_transform hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have hSigmaInv : ∀ i (a : Γ), ∀ h ∈ H, upper_companion (G.K T ξ) (σ i (h * a)) = upper_companion (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [upper_companion_eq_iff G T ξ (hComp13 _ _) (hComp13 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (theta_coordinates_monodromy_transform hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := exists_finset_iff fun ι : G.K T ξ →ₐ[baseKernel T] L =>
    ∃ σ : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = upper_companion _ σ
  have hI' : (⋃ i, Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := hGRest s' h1
      obtain rfl : upperRay r y u₀ = w := hGSpec.1.trans (by simpa only [Siegel2.FrobeniusProjectiveFiltration.alg_equiv_fixes_var] using up.1.symm)
      obtain ⟨β', b1, rfl⟩ := hP.existsUnique_lift2 u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' b1
      exact ⟨i, ⟨γ, hγ⟩, (upper_companion_eq_iff G T ξ (hComp13 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨hIBasis, BinaryField⟩ := existsBinaryField n L T hb (G.K T ξ) _ I₀ hOver hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (hComp13 i 1).2.1 I.z
    rw [this]; simpa using x0
  have hValLt : ∀ i, forAllBounded.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) s := fun i h => by
    have hLi := (hL i).1
    obtain ⟨s, -, h2⟩ := existsSmallSol _ r y _ hLi ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (hUSpec.2.2 _ _ _ _ (constant_one_admissible r y).1 hLi (constant_one_admissible r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have hBranch := fun i (γ : Γ) v' (h : forAllBounded.valuation ((β i u₀).2 I.z) < 1) =>
    hOptimalBound L I T ξ _ hgSpec g R 𝒮 Γ r y (β i) (remaining_condition i) (M i) γ (κ i) u₀ forAllBounded m₀ l Y Λ (gatherAt l v) v' hC (hP.monoElt i) hUSpec lp
      (hP.remaining_condition i).2.2 (hP.wittVariables i false) (hκ i (hValLt i h))
  refine ⟨G, evAlt, forAllBounded.comap G.j, { hD with mod := { hD.mod with
      ev_eq_matrix_expression := fun i => by rw [← e1.2.1 i, hFrame]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    hHeightAux6 L I T ξ _ S X Z ev N _ hgSpec g R 𝒮 Γ m₀ l Y Λ G hD hC hY2 ok, hOver, fun sArg s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := hIBasis (upper_companion _ s')
    have e : Place2 G T ξ (forAllBounded.comap G.j) (upper_companion _ s') = Place2 G T ξ (forAllBounded.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := transfer_iff I G T ξ (forAllBounded.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := comap_transfer_iff G T ξ forAllBounded (hComp13 i γ) 1 1
    rw [e] at a
    exact ((hBranch i γ 1 (b.1.1 (a.1.2 h))).1 sArg).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := exists_finset_iff fun ι : G.K T ξ →ₐ[baseKernel T] L =>
      (Place2 G T ξ (forAllBounded.comap G.j) ι).valuation (generator5 G T ξ I.z) < 1 ∧
        SubmoduleModel Λ (gatherAt l v) v' (generator5 G T ξ) (gaussianDeriv G T ξ) (Place2 G T ξ (forAllBounded.comap G.j) ι) I.t
    have sat : IsSaturated2 (forAllBounded.comap G.j) B := fun ι h ι' h2 => by
      have e : Place2 G T ξ (forAllBounded.comap G.j) ι = Place2 G T ξ (forAllBounded.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := hLogLe _ k K boundData (fun i => Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := BinaryField B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : boundData ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (baseKernel T) (G.K T ξ) := by rw [f]; ring
          _ ≤ boundData * I₀.card * Module.finrank (baseKernel T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : forAllBounded.valuation ((β i u₀).2 I.z) < 1
        · exact hApproxOf Γ _ (fun γ => upper_companion (G.K T ξ) (σ i γ)) (fun γ => lam R l (gatherAt l v) v' (κ i) (M i) γ I.t) B K boundData H (eqv i i)
            (hSigmaInv i) (fun a ha => (hBranch i a v' h).2
            ((comap_transfer_iff G T ξ forAllBounded (hComp13 i a) (gatherAt l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (hValLt i h))
        · have : ((B : Set _) ∩ Set.range fun γ => upper_companion (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((comap_transfer_iff G T ξ forAllBounded (hComp13 i a) (gatherAt l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := transfer_iff I G T ξ (forAllBounded.comap G.j) s' (gatherAt l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end PureShimura2.H.E
