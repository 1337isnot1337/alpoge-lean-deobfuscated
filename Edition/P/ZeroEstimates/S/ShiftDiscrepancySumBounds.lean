/- Reading edition
Combines congruence reduction of unipotent symmetric-power matrices, subadditivity of
relative measures on pullback powers, and base-power preservation under integer matrices
to bound summed local discrepancies over prime-multiple shifts.
-/

module
public import P.ZeroEstimates.S.ShearMatrixAndLocalFiberInfimum
public import P.ZeroEstimates.R.ReducedSaturatedFiltrationInvariants
public import P.ZeroEstimates.L.LocalEvaluationDefectBounds
public import P.ZeroEstimates.R.ReducedJetSpanConvergence
public import P.ZeroEstimates.R.ReductionJetDefectProperties
public import P.ZeroEstimates.A.ArithmeticVandermondeFactorization
public import P.ZeroEstimates.G.GridGeometryPadicValuationProperties
public import P.ZeroEstimates.C.ConstraintOperatorAlgebraicProperties
public import P.ZeroEstimates.C.ConstraintOperatorMapAndAdjunction
public import P.ZeroEstimates.C.ChartMatrixAndSymPowMapIdentities
public import P.Auxiliary.T.TwistedRelativeRankIdentities

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem map_eq_truncInvSymPow_of_dvd_sub {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* algClosureZMod P} (u : O) {q e : ℕ} {coeffMatrix13 : Matrix (Fin q) (Fin e) O}
    (hDimSpec : ∀ i j, ((P : ℕ) : O) ∣ coeffMatrix13 i j -
      (toCoordPolynomial (trunc ℤ q e) * symPowMatrix !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    coeffMatrix13.map ι = truncInvSymPow (chartMatrix ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P))) q e := by
  have hShearDetOne : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).det = 1 := by
    simp [Matrix.det_fin_two]
  rw [← unipotent_map_eq_chartMatrix ι u, truncInvSymPow_map ι hShearDetOne q e]
  have hadj : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have hTruncCast : (toCoordPolynomial (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext i j; simp [trunc]
  rw [hadj, ← hTruncCast]
  have hP : ι ((P : ℕ) : O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero (algClosureZMod P) (P : ℕ)
  ext i j
  simp only [Matrix.map_apply]
  obtain ⟨c, hc⟩ := hDimSpec i j
  have := congrArg ι hc
  rw [map_sub, map_mul, hP, zero_mul] at this
  exact sub_eq_zero.1 this

namespace IntegralModelData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓)

theorem rel_comap_pow_le_sum2 (T : Closed2) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (coeffMatrix15 : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).comap2 coeffMatrix15) ≤
      ∑ i : Fin q, T.rel S (U.comap2 (selectionMatrix ℤ (fun _ : Unit => i) * coeffMatrix15)) := by
  classical
  rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i => U.comap2 (selectionMatrix ℤ fun _ : Unit => i)).comap2 coeffMatrix15) ≤
      ∑ i ∈ s, T.rel S (U.comap2 (selectionMatrix ℤ (fun _ : Unit => i) * coeffMatrix15)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.inf_empty, SubmoduleModel.Sub.comap_top2, Finset.sum_empty]
      exact le_of_eq (T.rel_eq_zero_of_le le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, SubmoduleModel.Sub.comap_inf2, Finset.sum_insert ha, SubmoduleModel.Sub.comap_comap2]
      set pullbackA := U.comap2 (selectionMatrix ℤ (fun _ : Unit => a) * coeffMatrix15) with hXStep
      set pullbackInf := (s.inf fun i => U.comap2 (selectionMatrix ℤ fun _ : Unit => i)).comap2 coeffMatrix15 with hTotalBound
      refine (MeasuredSystem.rel_triangle T.toMeasuredSystem S (S ⊓ pullbackA) (pullbackA ⊓ pullbackInf)).trans ?_
      rw [T.rel_refl]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm pullbackA pullbackInf]
      exact MeasuredSystem.rel_inf_le T.toMeasuredSystem S pullbackInf pullbackA
  exact key Finset.univ

theorem map_le_o_pow (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
    (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ := by
  refine (SubmoduleModel.Sub.map_mono2 g ho).trans ?_
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  rw [SubmoduleModel.Sub.mem_map2] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [SubmoduleModel.Sub.mem_step_iff_fixed] at hx ⊢
  intro k
  have hsum : (∑ i, fun _ : Unit => g k i • x i) ∈ T.o.1 :=
    Submodule.sum_mem _ fun i _ => by
      have h1 := Submodule.smul_mem _ (g k i) (hx i)
      convert h1 using 1
      all_goals (try (funext u; exact (int_smul_eq_zsmul T.mod _ _).symm))
  convert hsum using 1
  funext u
  simp only [Finset.sum_apply, arithmeticAction_apply]
  exact Finset.sum_congr rfl fun c _ => by
    exact int_smul_eq_zsmul T.mod _ _

theorem sum_progression_le_growth_sub_dim {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)} (Z : ReductionData6 B ι R) (𝔟 : SaturatedFamily M)
    (u : O) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (hValuationLe2 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.frobeniusEvaluationDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.growthRate - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        FiniteRankModel.size2 (M := R) ((Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P))) q e)) := by
  classical
  obtain ⟨coeffMatrix13, V, L, hMatrixRelation, hVProperty, hDimSpec, -⟩ := arithVandermonde_factorization (P : ℕ) P.2 u hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := B.placeImage (𝔟.b e) with hSEq3
  have hSP : B.T.isIntegralSaturated S := (B.pure2 (𝔟.b e)).1
  set X := B.map25 coeffMatrix13 S with hXDef5
  have hOriginPowMem : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun κ _ => B.T.closure3 κ (B.T.base_mem_closed κ)
  set U : B.T.Sub Unit := B.T.scale2 (E : ℝ) (B.T.o.pow Unit) with hU
  have hConstraintRowEq : ∀ i : Fin q, B.map25 (evalRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S =
      X.map (selectionMatrix ℤ (fun _ : Unit => i) * V) := by
    intro i
    rw [← B.constraintOp_intCast_eq_map, B.constraint_op_comp]
    congr 1
    ext k j
    have hij := congrFun (congrFun hMatrixRelation i) j
    simp only [arithVandermonde] at hij
    simp only [evalRow, one_pow, mul_one]
    rw [hij]
    simp [Matrix.mul_apply, selectionMatrix]
    rfl
  have hRowSum : ∀ i : Fin q, B.frobeniusEvaluationDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      (B.T.rel (B.map25 (evalRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤ E * 𝔟.growthRate ∧
      B.T.rel (B.map25 (evalRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ := by
    intro i
    set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
    set I := B.placeImage (𝔟.eval2 (algebraMap O 𝔽 s, 1)) with hIDef
    have hIP : B.T.isIntegralSaturated I := (B.pure2 _).1
    have hGrowthRateEq : B.T.growthRate I = 𝔟.growthRate := by
      rw [hIDef, (B.pure2 _).2, 𝔟.dim_eval_eq_growthRate (p := (algebraMap O 𝔽 s, 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.growthRate := hGrowthRateEq ▸ ENNReal.toReal_nonneg
    have hY : B.map25 (evalRow (s, 1) e) S ≤ I := by
      refine (B.map_frobenius_lift2 (evalRow (s, 1) e) (𝔟.b e)).trans (B.placeImage.monotone ?_)
      have hRowEq4 : (toF (𝔽 := 𝔽) (evalRow (s, 1) e) : Matrix Unit (Fin e) 𝔽) = evalRow (algebraMap O 𝔽 s, 1) e := by
        rw [toF, map_evalRow, map_one]
      rw [hRowEq4]
      exact le_iSup (fun e => (𝔟.b e).map (evalRow (algebraMap O 𝔽 s, 1) e)) e
    have hsum := AuxiliaryTheory.EvaluationDefects.rel_add_rel_eq_mul_growth_rate (T := B.T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [hGrowthRateEq] at hsum
    have hRelJoinSum : B.T.rel I (B.map25 (evalRow (s, 1) e) S ⊔ B.T.scale2 (E : ℝ) I) +
        B.T.rel (B.map25 (evalRow (s, 1) e) S) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hRelJoinSum
    refine ⟨?_, h2⟩
    have hSumToReal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at hSumToReal
    have hle : B.frobeniusEvaluationDefect 𝔟 s E ≤ (B.T.rel I (B.map25 (evalRow (s, 1) e) S ⊔ B.T.scale2 (E : ℝ) I)).toReal := by
      unfold frobeniusEvaluationDefect
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have hRowEq4 : ∀ i : Fin q, B.T.rel (B.map25 (evalRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U =
      B.T.rel X (U.comap2 (selectionMatrix ℤ (fun _ : Unit => i) * V)) := by
    intro i
    rw [hConstraintRowEq i, MeasuredSystem.rel_map_eq_rel_comap B.T.toMeasuredSystem]
  set tensorBound := B.T.scale2 (E : ℝ) (B.T.o.pow (Fin q)) with hSumEq17
  set C' := B.T.scale2 ((E : ℝ) - w) (B.T.o.pow (Fin q)) with hTensorRewrite
  have hUPowEqTensorBound : U.pow (Fin q) = tensorBound := by
    rw [hU, hSumEq17, Closed2.pow_unit, Closed2.shift_pow (T := B.T) _ (by simpa [Closed2.pow_unit] using hOriginPowMem Unit)]
  have hBC : tensorBound ∈ B.T.C (Fin q) := B.T.tensorPow_mem _ _ (hOriginPowMem _)
  have hXC : X ∈ B.T.C (Fin q) := B.weight5 coeffMatrix13 S hSP.1
  have hInfComapLe : X ⊓ tensorBound.comap2 V ≤ C' := by
    set restrictedX := X ⊓ tensorBound.comap2 V with hZDef
    have hZC : restrictedX ∈ B.T.C (Fin q) := B.T.inf_comap V X hXC tensorBound hBC
    have hMapLeTensorBound : restrictedX.map V ≤ tensorBound := SubmoduleModel.Sub.map_le_iff_le_comap2.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have hPadicValEq : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have hPowFactEq : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [hPowFactEq, padicValInt.of_nat]
    have hell : SubmoduleModel.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        restrictedX = B.T.scale2 (w : ℝ) restrictedX := by
      rw [B.place_tree_compatible restrictedX hZC _ hc0, hPadicValEq]
    have hTensorPowLeBound : B.T.scale2 (w : ℝ) restrictedX ≤ tensorBound := by
      rw [← hell, ← hVProperty, ← SubmoduleModel.Sub.map_map2 L V restrictedX]
      refine (SubmoduleModel.Sub.map_mono2 L hMapLeTensorBound).trans ?_
      rw [hSumEq17, ← Closed2.shift_map (T := B.T) _ L (hOriginPowMem _)]
      exact (Closed2.shift_le_shift_iff (T := B.T) _ (B.T.mapMem L _ (hOriginPowMem _)) (hOriginPowMem _)).2
        (map_le_o_pow B.T L le_rfl)
    have h2 : B.T.scale2 (w : ℝ) C' = tensorBound := by
      rw [hTensorRewrite, hSumEq17, ← Closed2.shift_add5 (T := B.T) _ _ (hOriginPowMem _)]; congr 1; ring
    refine (Closed2.shift_le_shift_iff (T := B.T) (w : ℝ) hZC (B.T.tensorPow_mem _ _ (hOriginPowMem _))).1 ?_
    rw [h2]; exact hTensorPowLeBound
  have hrel : B.T.rel X C' ≤ B.T.rel X (tensorBound.comap2 V) := by
    rw [← B.T.rel_refl X (tensorBound.comap2 V)]
    exact MeasuredSystem.rel_anti_right B.T.toMeasuredSystem X hInfComapLe
  have hRelLeRowSum : B.T.rel X (tensorBound.comap2 V) ≤
      ∑ i : Fin q, B.T.rel (B.map25 (evalRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U := by
    rw [← hUPowEqTensorBound]
    refine (rel_comap_pow_le_sum2 B.T X U V).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (hRowEq4 i).symm
  have hfin : ∑ i : Fin q, B.T.rel (B.map25 (evalRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (hRowSum i).2
  have hXLeOriginPow : X ≤ B.T.o.pow (Fin q) :=
    ((B.iso (Fin q)).monotone (SubmoduleModel.Sub.map_mono2 coeffMatrix13 ((B.iso (Fin e)).symm.monotone hSP.2.1))).trans (B.lift8 coeffMatrix13)
  have hconv := Closed2.convexOn_growth (T := B.T) hXC hXLeOriginPow
  set t : ℝ := (E : ℝ) - w with htDef2
  have hOneLeT : 1 ≤ t := by rw [htDef2]; linarith
  have hShiftOverlapZero : B.T.shiftOverlap X 0 = 0 := by
    unfold Closed2.shiftOverlap
    rw [Closed2.shift_zero (T := B.T) (hOriginPowMem _), B.T.rel_eq_zero_of_le hXLeOriginPow]; rfl
  have hScaledOverlapLe : t * B.T.shiftOverlap X 1 ≤ B.T.shiftOverlap X t := by
    have htPos : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one htPos]; exact hOneLeT
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 htPos.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, hShiftOverlapZero] at this
    rw [one_div_mul_cancel htPos.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this htPos.le
    rw [← mul_assoc, mul_one_div_cancel htPos.ne', one_mul] at h3
    exact h3
  have hIndexJ : FiniteRankModel.size2 (M := R) ((Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P))) q e)) =
      B.T.shiftOverlap X 1 := by
    rw [← map_eq_truncInvSymPow_of_dvd_sub u hDimSpec]
    exact Z.mapPreimage coeffMatrix13 (𝔟.b e)
  have hScaledOverlapLeSum : t * B.T.shiftOverlap X 1 ≤
      ∑ i : Fin q, (B.T.rel (B.map25 (evalRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal := by
    refine hScaledOverlapLe.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (hRowSum i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans hRelLeRowSum)
  have hRowSumBound : ∑ i : Fin q, B.frobeniusEvaluationDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      ∑ i : Fin q, (B.T.rel (B.map25 (evalRow (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤
        q * E * 𝔟.growthRate := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (hRowSum i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [hIndexJ]
  linarith

theorem sum_frobenius_defect_le {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)} (Z : ReductionData6 B ι R) {𝔟 : SaturatedFamily M}
    (h : 𝔟.HasFiniteDegree) (u : O) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.frobeniusEvaluationDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.growthRate + E * Z.localDefect2 𝔟 ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := arithVandermonde_factorization (P : ℕ) P.2 u hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hwDef
  set x : OnePoint (algClosureZMod P) := ((ι u : algClosureZMod P) : OnePoint (algClosureZMod P)) with hx
  have hρ : 0 ≤ 𝔟.growthRate := by
    rw [← 𝔟.dim_eval_eq_growthRate (p := ((0 : 𝔽), (1 : 𝔽))) (by simp), ← (B.pure2 _).2]
    exact ENNReal.toReal_nonneg
  have hZValueNonneg : 0 ≤ Z.localDefect2 𝔟 x q := Z.local_defect_nonneg h x q
  have hIndexJ : FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q) ≤ q * 𝔟.growthRate := by
    have := hZValueNonneg; unfold ReductionData6.localDefect2 at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have hqNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with hValuationLe2 | hValuationLe2
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast hValuationLe2.trans hw
    have h2 : 0 ≤ (E : ℝ) * Z.localDefect2 𝔟 x q := mul_nonneg (Nat.cast_nonneg E) hZValueNonneg
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hqNonneg hρ)
    calc ∑ i : Fin q, B.frobeniusEvaluationDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.growthRate :=
          Finset.sum_le_sum fun i _ => B.local_error_le_mul_growth_rate 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.growthRate := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.growthRate + E * Z.localDefect2 𝔟 x q := by nlinarith
  · have hWAddOneLeE : (w : ℝ) + 1 ≤ E := by exact_mod_cast hValuationLe2
    have key := fun e => B.sum_progression_le_growth_sub_dim        Z 𝔟 u hq E e hWAddOneLeE
    have hlim := Z.tendsto_dim_reduced_jet_image 𝔟              x q
    have hle : ∑ i : Fin q, B.frobeniusEvaluationDefect 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
        q * E * 𝔟.growthRate - ((E : ℝ) - w) * FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.growthRate)) key
    have hWeightedDimBound : (w : ℝ) * FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q) ≤ 2 * q ^ 2 * 𝔟.growthRate := by
      rcases le_or_gt 0 (FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q)) with hJNonneg | hJNonneg
      · calc (w : ℝ) * FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q) ≤ (2 * q) * (q * 𝔟.growthRate) :=
              mul_le_mul hw' hIndexJ hJNonneg (by positivity)
          _ = 2 * q ^ 2 * 𝔟.growthRate := by ring
      · have : (w : ℝ) * FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) hJNonneg.le
        nlinarith [mul_nonneg (mul_nonneg hqNonneg hqNonneg) hρ]
    unfold ReductionData6.localDefect2
    nlinarith

end IntegralModelData
end ZeroEstimates.Field
