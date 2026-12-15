/- Reading edition
Collects matrix and selected-point identities modulo P, then bounds sums of Frobenius
evaluation defects over shifted points by growth rate terms plus a joint second-order
quantity.
-/

module

public import P.AuxiliaryBounds.F.FrobeniusEvaluationDefectAndPairing
public import P.ZeroEstimates.I.IntegralProgressionVandermondeFactorization
public import P.ZeroEstimates.F.FrobeniusLiftGrowthUnderIntegerMaps

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory MetricCone LocalModels

variable {A : ArithmeticModel} (P : Nat.Primes)

private theorem selection_mul_shift_eq_ev (v : ℤ) {q : ℕ} (e : ℕ) (i : Fin q) :
    selectionMatrix ℤ (fun _ : Unit => i) * progressionVandermonde (P : ℕ) v q e = EvaluationDefects.ev (v + (P : ℕ) * (i : ℕ)) e := by
  ext k j
  simp [Matrix.mul_apply, selectionMatrix, progressionVandermonde, EvaluationDefects.ev_apply]

private theorem rel_comap_pow_le_sum (T : Closed2) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (consistentBlockSum : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).comap2 consistentBlockSum) ≤
      ∑ i : Fin q, T.rel S (U.comap2 (selectionMatrix ℤ (fun _ : Unit => i) * consistentBlockSum)) := by
  classical
  rw [SubmoduleModel.Sub.pow_eq_finset_inf_comap]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i => U.comap2 (selectionMatrix ℤ fun _ : Unit => i)).comap2 consistentBlockSum) ≤
      ∑ i ∈ s, T.rel S (U.comap2 (selectionMatrix ℤ (fun _ : Unit => i) * consistentBlockSum)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.inf_empty, SubmoduleModel.Sub.comap_top2, Finset.sum_empty]
      exact le_of_eq (T.rel_eq_zero_of_le le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, SubmoduleModel.Sub.comap_inf2, Finset.sum_insert ha, SubmoduleModel.Sub.comap_comap2]
      set pullbackA := U.comap2 (selectionMatrix ℤ (fun _ : Unit => a) * consistentBlockSum) with hXStep
      set pullbackInf := (s.inf fun i => U.comap2 (selectionMatrix ℤ fun _ : Unit => i)).comap2 consistentBlockSum with hTwoYLe
      refine (MeasuredSystem.rel_triangle T.toMeasuredSystem S (S ⊓ pullbackA) (pullbackA ⊓ pullbackInf)).trans ?_
      rw [T.rel_refl]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm pullbackA pullbackInf]
      exact MeasuredSystem.rel_inf_le T.toMeasuredSystem S pullbackInf pullbackA
  exact key Finset.univ

private theorem selected_point_int_cast (v : ℤ) : zmodToAlgClosure P (v : ZMod P) = (v : algClosureZMod P) := by
  unfold zmodToAlgClosure
  rw [ZMod.natCast_val, ZMod.cast_intCast]
  exact dvd_refl _

private theorem trunc_sym_pow_chart_eq_cast (v : ℤ) (q e : ℕ) :
    truncInvSymPow (chartMatrix (selectedOnePoint P (v : ZMod P))) q e =
      intMatrixCast (algClosureZMod P) (trunc ℤ q e * symPowMatrix !![(1 : ℤ), v; 0, 1] e) := by
  have hg : (chartMatrix (selectedOnePoint P (v : ZMod P)) : Matrix (Fin 2) (Fin 2) (algClosureZMod P)) = !![1, -(v : algClosureZMod P); 0, 1] := by
    simp [chartMatrix, selectedOnePoint, selected_point_int_cast]
  have hinv : (symPowMatrix (chartMatrix (selectedOnePoint P (v : ZMod P))) e)⁻¹ = symPowMatrix !![(1 : algClosureZMod P), (v : algClosureZMod P); 0, 1] e := by
    apply Matrix.inv_eq_left_inv
    rw [← symPowMatrix_mul, hg, Matrix.mul_fin_two, ← symPowMatrix_one (A := algClosureZMod P) e]
    congr 1
    rw [Matrix.one_fin_two]
    simp
  unfold truncInvSymPow
  rw [hinv]
  show _ = (trunc ℤ q e * symPowMatrix !![(1 : ℤ), v; 0, 1] e).map (Int.castRingHom (algClosureZMod P))
  rw [Matrix.map_mul, map_symPowMatrix]
  congr 1
  · ext i j
    simp [trunc]
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem map_le_pow_of_le2 (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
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

private theorem int_matrix_cast_eq_of_dvd_sub {q e : ℕ} {coeffMatrix13 M : Matrix (Fin q) (Fin e) ℤ} (h : ∀ i j, ((P : ℕ) : ℤ) ∣ coeffMatrix13 i j - M i j) :
    intMatrixCast (algClosureZMod P) coeffMatrix13 = intMatrixCast (algClosureZMod P) M := by
  ext i j
  simp only [intMatrixCast, Matrix.map_apply]
  have := (CharP.intCast_eq_zero_iff (algClosureZMod P) (P : ℕ) _).2 (h i j)
  push_cast at this
  exact sub_eq_zero.1 this

private theorem sum_frobenius_defect_le_of_large (𝔟 : SaturatedFamily A.M) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (hValuationLe2 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, frobeniusEvaluationDefect P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
      q * E * 𝔟.growthRate - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        FiniteRankModel.size2 (M := (A.res P).M) ((reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P (v : ZMod P))) q e)) := by
  classical
  obtain ⟨coeffMatrix13, V, L, hEAux, hLocV, hLSpec, -⟩ := progression_vandermonde_factorization (P : ℕ) P.2 v hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := A.placeImage P (𝔟.b e) with hS4
  set consistentBlockSum := progressionVandermonde (P : ℕ) v q e with hMapEq14
  have hSP : (A.pl P).T.isIntegralSaturated S := (A.pure2 P (𝔟.b e)).1
  have hPowMemC : ∀ (ι : Type) [Fintype ι], (A.pl P).T.o.pow ι ∈ (A.pl P).T.C ι := fun ι _ => (A.pl P).T.closure3 ι ((A.pl P).T.base_mem_closed ι)
  set U : (A.pl P).T.Sub Unit := (A.pl P).T.scale2 (E : ℝ) ((A.pl P).T.o.pow Unit) with hU
  have hCoordStep : ∀ i : Fin q, frobeniusEvaluationDefect P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ((A.pl P).T.rel (S.map (EvaluationDefects.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ E * 𝔟.growthRate ∧
      (A.pl P).T.rel (S.map (EvaluationDefects.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ := by
    intro i
    set s : ℤ := v + (P : ℕ) * (i : ℕ) with hs
    set I := A.placeImage P (𝔟.eval2 ((s : ℚ), 1)) with hIntegralEq6
    have hIP : (A.pl P).T.isIntegralSaturated I := (A.pure2 P _).1
    have hGrowthRateEq : (A.pl P).T.growthRate I = 𝔟.growthRate := by
      rw [hIntegralEq6, (A.pure2 P _).2, 𝔟.dim_eval_eq_growthRate (p := ((s : ℚ), 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.growthRate := hGrowthRateEq ▸ ENNReal.toReal_nonneg
    have hY : S.map (EvaluationDefects.ev s e) ≤ I := by
      refine (A.map_frobenius_lift2 P (EvaluationDefects.ev s e) (𝔟.b e)).trans ((A.placeImage P).monotone ?_)
      rw [EvaluationDefects.cast_ev]
      exact le_iSup (fun e => (𝔟.b e).map (evalRow ((s : ℚ), 1) e)) e
    have hsum := EvaluationDefects.rel_add_rel_eq_mul_growth_rate (T := (A.pl P).T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [hGrowthRateEq] at hsum
    have hRelSumNeTop : (A.pl P).T.rel I (S.map (EvaluationDefects.ev s e) ⊔ (A.pl P).T.scale2 (E : ℝ) I) + (A.pl P).T.rel (S.map (EvaluationDefects.ev s e)) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 hRelSumNeTop
    refine ⟨?_, h2⟩
    have hSumToReal := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at hSumToReal
    have hle : frobeniusEvaluationDefect P 𝔟 s E ≤ ((A.pl P).T.rel I (S.map (EvaluationDefects.ev s e) ⊔ (A.pl P).T.scale2 (E : ℝ) I)).toReal := by
      unfold frobeniusEvaluationDefect
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have hRelEvEq : ∀ i : Fin q, (A.pl P).T.rel (S.map (EvaluationDefects.ev (v + (P : ℕ) * (i : ℕ)) e)) U =
      (A.pl P).T.rel S (U.comap2 (selectionMatrix ℤ (fun _ : Unit => i) * consistentBlockSum)) := by
    intro i
    rw [hMapEq14, selection_mul_shift_eq_ev, MeasuredSystem.rel_map_eq_rel_comap (A.pl P).T.toMeasuredSystem]
  set B := (A.pl P).T.scale2 (E : ℝ) ((A.pl P).T.o.pow (Fin q)) with hSumEq17
  set C' := (A.pl P).T.scale2 ((E : ℝ) - w) ((A.pl P).T.o.pow (Fin q)) with hCDef11
  have hUPowEqB : U.pow (Fin q) = B := by
    rw [hU, hSumEq17, Closed2.pow_unit, Closed2.shift_pow (T := (A.pl P).T) _ (by simpa [Closed2.pow_unit] using hPowMemC Unit)]
  have hBC : B ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.tensorPow_mem _ _ (hPowMemC _)
  have hInfComapLe : S ⊓ B.comap2 consistentBlockSum ≤ C'.comap2 coeffMatrix13 := by
    set Z := S ⊓ B.comap2 consistentBlockSum with blockMatrix
    have hZC : Z ∈ (A.pl P).T.C (Fin e) := (A.pl P).T.inf_comap consistentBlockSum S hSP.1 B hBC
    have hXC : Z.map coeffMatrix13 ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.mapMem coeffMatrix13 Z hZC
    have hZMapVLeB : (Z.map coeffMatrix13).map V ≤ B := by
      rw [SubmoduleModel.Sub.map_map2, ← hEAux]; exact SubmoduleModel.Sub.map_le_iff_le_comap2.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have hPadicValEq : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have hPowFactEq : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [hPowFactEq, padicValInt.of_nat]
    have hell : SubmoduleModel.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        (Z.map coeffMatrix13) = (A.pl P).T.scale2 (w : ℝ) (Z.map coeffMatrix13) := by
      rw [A.shiftOverlap P (Z.map coeffMatrix13) hXC _ hc0, hPadicValEq]
    have hTensorPowLeB : (A.pl P).T.scale2 (w : ℝ) (Z.map coeffMatrix13) ≤ B := by
      rw [← hell]
      calc SubmoduleModel.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
            (Z.map coeffMatrix13) = ((Z.map coeffMatrix13).map V).map L := by rw [SubmoduleModel.Sub.map_map2 L V (Z.map coeffMatrix13), hLocV]
        _ ≤ B.map L := SubmoduleModel.Sub.map_mono2 L hZMapVLeB
        _ ≤ B := by
          rw [hSumEq17, ← Closed2.shift_map (T := (A.pl P).T) _ L (hPowMemC _)]
          exact (Closed2.shift_le_shift_iff (T := (A.pl P).T) _ ((A.pl P).T.mapMem L _ (hPowMemC _)) (hPowMemC _)).2 (map_le_pow_of_le2 (A.pl P).T L le_rfl)
    have hX : Z.map coeffMatrix13 ≤ C' := by
      have h2 : (A.pl P).T.scale2 (w : ℝ) C' = B := by
        rw [hCDef11, hSumEq17, ← Closed2.shift_add5 (T := (A.pl P).T) _ _ (hPowMemC _)]; congr 1; ring
      refine (Closed2.shift_le_shift_iff (T := (A.pl P).T) (w : ℝ) hXC ((A.pl P).T.tensorPow_mem _ _ (hPowMemC _))).1 ?_
      rw [h2]; exact hTensorPowLeB
    exact SubmoduleModel.Sub.map_le_iff_le_comap2.1 hX
  have hrel : (A.pl P).T.rel (S.map coeffMatrix13) C' ≤ (A.pl P).T.rel S (B.comap2 consistentBlockSum) := by
    rw [MeasuredSystem.rel_map_eq_rel_comap (A.pl P).T.toMeasuredSystem, ← (A.pl P).T.rel_refl S (B.comap2 consistentBlockSum)]
    exact MeasuredSystem.rel_anti_right (A.pl P).T.toMeasuredSystem S hInfComapLe
  have hRelComapLeSum : (A.pl P).T.rel S (B.comap2 consistentBlockSum) ≤ ∑ i : Fin q, (A.pl P).T.rel (S.map (EvaluationDefects.ev (v + (P : ℕ) * (i : ℕ)) e)) U := by
    rw [← hUPowEqB]
    refine (rel_comap_pow_le_sum (A.pl P).T S U consistentBlockSum).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (hRelEvEq i).symm
  have hfin : ∑ i : Fin q, (A.pl P).T.rel (S.map (EvaluationDefects.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (hCoordStep i).2
  set X := S.map coeffMatrix13 with hXDef5
  have hXMemC : X ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.mapMem coeffMatrix13 S hSP.1
  have hXLeOPow : X ≤ (A.pl P).T.o.pow (Fin q) := map_le_pow_of_le2 (A.pl P).T coeffMatrix13 hSP.2.1
  have hconv := Closed2.convexOn_growth (T := (A.pl P).T) hXMemC hXLeOPow
  set t : ℝ := (E : ℝ) - w with htDef2
  have hOneLeT : 1 ≤ t := by rw [htDef2]; linarith
  have hOverlapZero : (A.pl P).T.shiftOverlap X 0 = 0 := by
    unfold Closed2.shiftOverlap
    rw [Closed2.shift_zero (T := (A.pl P).T) (hPowMemC _), (A.pl P).T.rel_eq_zero_of_le hXLeOPow]; rfl
  have hTMulOverlapLe : t * (A.pl P).T.shiftOverlap X 1 ≤ (A.pl P).T.shiftOverlap X t := by
    have htPos : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one htPos]; exact hOneLeT
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 htPos.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, hOverlapZero] at this
    rw [one_div_mul_cancel htPos.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this htPos.le
    rw [← mul_assoc, mul_one_div_cancel htPos.ne', one_mul] at h3
    exact h3
  have hIndexJ : FiniteRankModel.size2 (M := (A.res P).M) ((reducedGradedFamily P 𝔟 e).map (truncInvSymPow (chartMatrix (selectedOnePoint P (v : ZMod P))) q e)) =
      (A.pl P).T.shiftOverlap X 1 := by
    rw [trunc_sym_pow_chart_eq_cast, ← int_matrix_cast_eq_of_dvd_sub P hLSpec]
    exact dim_growth_frobenius_map_comparison P coeffMatrix13 (𝔟.b e)
  have hOverlapLeSumRel : t * (A.pl P).T.shiftOverlap X 1 ≤ ∑ i : Fin q, ((A.pl P).T.rel (S.map (EvaluationDefects.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal := by
    refine hTMulOverlapLe.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (hCoordStep i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans hRelComapLeSum)
  have hSumCoordStep : ∑ i : Fin q, frobeniusEvaluationDefect P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ∑ i : Fin q, ((A.pl P).T.rel (S.map (EvaluationDefects.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ q * E * 𝔟.growthRate := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (hCoordStep i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [hIndexJ]
  linarith

theorem sum_frobenius_defect_le {𝔟 : SaturatedFamily A.M} (h : 𝔟.HasFiniteDegree) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, frobeniusEvaluationDefect P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ 2 * q ^ 2 * 𝔟.growthRate + E * localDefect2 P 𝔟 (v : ZMod P) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := progression_vandermonde_factorization (P : ℕ) P.2 v hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hwDef
  have hρ : 0 ≤ 𝔟.growthRate := by
    rw [← 𝔟.dim_eval_eq_growthRate (p := ((0 : ℚ), (1 : ℚ))) (by simp), ← (A.pure2 P _).2]
    exact ENNReal.toReal_nonneg
  have hTermNonneg : 0 ≤ localDefect2 P 𝔟 (v : ZMod P) q := local_defect_nonneg P h _ q
  have hIndexJ : FiniteRankModel.size2 (jetSpanSup P 𝔟 (v : ZMod P) q) ≤ q * 𝔟.growthRate := by
    have := hTermNonneg; unfold localDefect2 at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have hqNonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with hValuationLe2 | hValuationLe2
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast hValuationLe2.trans hw
    have h2 : 0 ≤ (E : ℝ) * localDefect2 P 𝔟 (v : ZMod P) q := mul_nonneg (Nat.cast_nonneg E) hTermNonneg
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hqNonneg hρ)
    calc ∑ i : Fin q, frobeniusEvaluationDefect P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.growthRate :=
          Finset.sum_le_sum fun i _ => evaluationDefect_le_mul_growthRate P 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.growthRate := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.growthRate + E * localDefect2 P 𝔟 (v : ZMod P) q := by nlinarith
  · have hWAddOneLeE : (w : ℝ) + 1 ≤ E := by exact_mod_cast hValuationLe2
    have key := fun e => sum_frobenius_defect_le_of_large          P 𝔟 v hq E e hWAddOneLeE
    have hlim := tendsto_dim_mapped_jets P 𝔟              (v : ZMod P) q
    have hle : ∑ i : Fin q, frobeniusEvaluationDefect P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
        q * E * 𝔟.growthRate - ((E : ℝ) - w) * FiniteRankModel.size2 (jetSpanSup P 𝔟 (v : ZMod P) q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.growthRate)) key
    have hWMulLeGrowth : (w : ℝ) * FiniteRankModel.size2 (jetSpanSup P 𝔟 (v : ZMod P) q) ≤ 2 * q ^ 2 * 𝔟.growthRate := by
      rcases le_or_gt 0 (FiniteRankModel.size2 (jetSpanSup P 𝔟 (v : ZMod P) q)) with hJNonneg | hJNonneg
      · calc (w : ℝ) * FiniteRankModel.size2 (jetSpanSup P 𝔟 (v : ZMod P) q) ≤ (2 * q) * (q * 𝔟.growthRate) :=
              mul_le_mul hw' hIndexJ hJNonneg (by positivity)
          _ = 2 * q ^ 2 * 𝔟.growthRate := by ring
      · have : (w : ℝ) * FiniteRankModel.size2 (jetSpanSup P 𝔟 (v : ZMod P) q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) hJNonneg.le
        nlinarith [mul_nonneg (mul_nonneg hqNonneg hqNonneg) hρ]
    unfold localDefect2
    nlinarith

end ZeroEstimates
