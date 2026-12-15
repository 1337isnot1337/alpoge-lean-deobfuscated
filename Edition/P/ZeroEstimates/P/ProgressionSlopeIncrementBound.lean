/- Reading edition
Combines simultaneous evaluation bounds and finite intersection estimates to bound the sum
of slope defect increments along a prime step progression by scale times degree.
-/

module
public import P.ZeroEstimates.S.SectionInclusionsAndRemainderLowerBound
public import P.ZeroEstimates.R.RelativeIndexShiftMonotone
public import P.ZeroEstimates.V.VandermondeProgressionInverse
import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems
import P.Auxiliary.S.SaturatedShiftStepIndex
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

variable {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} {T : Closed2} (b : DimensionRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem progression_comap_le_eval_comap {T : Closed2} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (j : Fin J) :
    (U.pow (Fin J)).comap2 (progressionEvalMatrix v P J N) ≤ U.comap2 (evalRow ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_step_iff_fixed] at hx
  rw [SubmoduleModel.Sub.mem_comap2]
  convert hx j using 1
  funext _
  simp [arithmeticAction_apply, evalRow, progressionEvalMatrix]

theorem le_progression_comap_of_forall {T : Closed2} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (A : T.Sub (Fin N))
    (h : ∀ j : Fin J, A ≤ U.comap2 (evalRow ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N)) :
    A ≤ (U.pow (Fin J)).comap2 (progressionEvalMatrix v P J N) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro x hx
  rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_step_iff_fixed]
  intro j
  have hj := (SubmoduleModel.Sub.le_iff_pointwise.mp (h j)) hx
  rw [SubmoduleModel.Sub.mem_comap2] at hj
  convert hj using 1
  funext _
  simp [arithmeticAction_apply, evalRow, progressionEvalMatrix]

theorem rel_finset_inf_le_sum2 {T : Closed2} {ι K : Type} [Fintype ι] (A : T.Sub ι) (B : K → T.Sub ι) (s : Finset K) :
    T.rel A (s.inf B) ≤ ∑ j ∈ s, T.rel A (B j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, Finset.sum_empty, ← T.rel_refl A ⊤, inf_top_eq, AuxiliaryTheory.MeasuredSystem2.rel_self]
  · intro j s hj ih
    rw [Finset.inf_insert, Finset.sum_insert hj]
    calc T.rel A (B j ⊓ s.inf B) ≤ T.rel A (A ⊓ B j) + T.rel (A ⊓ B j) (B j ⊓ s.inf B) :=
          AuxiliaryTheory.MeasuredSystem2.rel_triangle _ _ _ _
      _ ≤ T.rel A (B j) + T.rel A (s.inf B) := by
          gcongr
          · rw [T.rel_refl]
          · have h := AuxiliaryTheory.MeasuredSystem2.rel_inf_le _ A (s.inf B) (B j)
            rwa [inf_comm (s.inf B)] at h
      _ ≤ T.rel A (B j) + ∑ i ∈ s, T.rel A (B i) := by gcongr

theorem sq_mul_rel_le_dist_sq {T : Closed2} {ι : Type} [Fintype ι] {n : T.Sub Unit} (hn : n ∈ T.L Unit)
    (e : Matrix Unit ι ℤ) {Γ Γ' : T.Sub ι} (hGammaBound9 : Γ' ≤ Γ) {s : ℝ} (hs : 0 ≤ s)
    (he : Γ' ≤ (T.scale2 s n).comap2 e) :
    T.rel (Γ.map e) (T.scale2 s n) + T.rel Γ' ((T.scale2 (2 * s) n).comap2 e) ≤ T.rel (Γ.map e) (T.scale2 (2 * s) n) := by
  have hBaseMem9 : n ∈ T.C Unit := T.closure3 Unit hn
  have hle : T.scale2 (2 * s) n ≤ T.scale2 s n := Closed2.shift_antitone (by linarith) hBaseMem9
  have hRelAdd := T.rel_add (A := Γ.map e) (B := Γ.map e ⊓ T.scale2 s n) (C := Γ.map e ⊓ T.scale2 (2 * s) n)
    (inf_le_inf_left _ hle) inf_le_left
  have hRelInfEq : T.rel (Γ.map e ⊓ T.scale2 s n) (Γ.map e ⊓ T.scale2 (2 * s) n) =
      T.rel (Γ.map e ⊓ T.scale2 s n) (T.scale2 (2 * s) n) := by
    rw [← T.rel_refl (Γ.map e ⊓ T.scale2 s n) (T.scale2 (2 * s) n), inf_assoc, inf_eq_right.2 hle]
  rw [T.rel_refl, T.rel_refl, hRelInfEq] at hRelAdd
  rw [hRelAdd, ← AuxiliaryTheory.MeasuredSystem2.rel_map_eq_rel_comap]
  gcongr
  exact AuxiliaryTheory.MeasuredSystem2.rel_mono_left _ (le_inf (SubmoduleModel.Sub.map_mono2 e hGammaBound9) (SubmoduleModel.Sub.map_le_iff_le_comap2.2 he)) _

theorem sum_tau_increment_le_scale_mul_degree {P : ℕ} (hP : P.Prime) (hPadicScaling : T.isPadicScaling P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (hNLeTensorPow : n ≤ T.scale2 (-E) T.o) (G : GradedSectionData M) (v : ℤ) (J k : ℕ) {s : ℝ}
    (hw : (padicValNat P (interpolationDenominator P J) : ℝ) ≤ s) :
    ∑ j : Fin J, (tau2 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - tau2 b n E G (k + J) (v + P * (j : ℕ)) s) ≤
      s * G.dg := by
  classical
  have hw0 : (0 : ℝ) ≤ (padicValNat P (interpolationDenominator P J) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := hw0.trans hw
  have hBaseMem9 : n ∈ T.C Unit := T.closure3 Unit hn
  have hPowMemC : n.pow (Fin J) ∈ T.C (Fin J) := Closed2.pow_mem_scaled_span hBaseMem9
  have hPowMemL : n.pow (Fin J) ∈ T.L (Fin J) := Closed2.pow_mem_lattice hn
  set Γ := cut2 b n E (G.S (k + J)) with hGammaDef
  have hΓ : Γ ∈ T.C (Fin (k + J)) := cut_out_in_weight_mem_class b hn _
  have hGammaLePow : Γ ≤ n.pow (Fin (k + J)) := inf_le_left
  set V := progressionEvalMatrix v P J J with hVDef
  set HasLowerDegreeWitnesses := remainderMatrix (progressionRootPolynomial v P J) J (k + J) with hShiftDef3
  have hShiftFactorization : progressionEvalMatrix v P J (k + J) = V * HasLowerDegreeWitnesses := progressionEval_eq_mul_remainder v P J k
  set Ps := T.scale2 s (n.pow (Fin J)) with hPsDef
  set doubleShiftPow := T.scale2 (2 * s) (n.pow (Fin J)) with hTensorEq
  have hPsMemC : Ps ∈ T.C (Fin J) := T.tensorPow_mem _ _ hPowMemC
  have hPolyMemC : doubleShiftPow ∈ T.C (Fin J) := T.tensorPow_mem _ _ hPowMemC
  have hPsEqPow : Ps = (T.scale2 s n).pow (Fin J) := Closed2.shift_pow s hBaseMem9
  have hDoubleShiftEqPow : doubleShiftPow = (T.scale2 (2 * s) n).pow (Fin J) := Closed2.shift_pow (2 * s) hBaseMem9
  set Γ' := Γ ⊓ Ps.comap2 (progressionEvalMatrix v P J (k + J)) with hSubEq2
  set R := Γ.map HasLowerDegreeWitnesses with hRDef
  have hR : R ∈ T.C (Fin J) := T.mapMem HasLowerDegreeWitnesses Γ hΓ
  have hRLePow : R ≤ n.pow (Fin J) := (SubmoduleModel.Sub.map_mono2 HasLowerDegreeWitnesses hGammaLePow).trans (SubmoduleModel.Sub.map_pow_le HasLowerDegreeWitnesses n)
  set B := n.pow (Fin J) ⊓ Ps.comap2 V with hBDef
  have hB : B ∈ T.C (Fin J) := T.inf_comap V _ hPowMemC Ps hPsMemC
  have hInfRBMem : R ⊓ B ∈ T.C (Fin J) := (T.C (Fin J)).inf_mem hR hB
  have hPsLeB : Ps ≤ B := le_inf (T.pow_le_pow_of_le s hs _ hPowMemC)
    (SubmoduleModel.Sub.map_le_iff_le_comap2.1 (by rw [hPsEqPow]; exact SubmoduleModel.Sub.map_pow_le V _))
  have hfin : T.rel (R ⊓ n.pow (Fin J)) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (AuxiliaryTheory.BaseLattice.rel_ne_top hPowMemC (Closed2.shift_mem_lattice s hPowMemL)) ?_
    exact AuxiliaryTheory.MeasuredSystem2.rel_mono_antitone _ inf_le_right hPsLeB
  set X := (R ⊓ B) ⊓ doubleShiftPow.comap2 V with hXDef5
  have hXC : X ∈ T.C (Fin J) := T.inf_comap V _ hInfRBMem doubleShiftPow hPolyMemC
  have hXLePs : X ≤ Ps := by
    obtain ⟨L, hL⟩ := exists_left_inverse_smul_vandermonde v hP.pos J
    have hc : ((interpolationDenominator P J : ℕ) : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _)
    have h1 : X.map (((interpolationDenominator P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ)) ≤ doubleShiftPow := by
      rw [← hL, ← SubmoduleModel.Sub.map_map2]
      refine (SubmoduleModel.Sub.map_mono2 L (SubmoduleModel.Sub.map_le_iff_le_comap2.2 inf_le_right)).trans ?_
      rw [hDoubleShiftEqPow]
      exact SubmoduleModel.Sub.map_pow_le L _
    rw [hPadicScaling X hXC _ hc] at h1
    have hPadicValCastEq : padicValInt P ((interpolationDenominator P J : ℕ) : ℤ) = padicValNat P (interpolationDenominator P J) :=
      padicValInt.of_nat
    rw [hPadicValCastEq] at h1
    have e2 : doubleShiftPow = T.scale2 (padicValNat P (interpolationDenominator P J) : ℝ)
        (T.scale2 (2 * s - padicValNat P (interpolationDenominator P J)) (n.pow (Fin J))) := by
      rw [hTensorEq, ← Closed2.shift_add5 _ _ hPowMemC]
      congr 1
      ring
    rw [e2, Closed2.shift_le_shift_iff _ hXC (T.tensorPow_mem _ _ hPowMemC)] at h1
    exact h1.trans (Closed2.shift_antitone (by linarith) hPowMemC)
  set ev : Fin J → Matrix Unit (Fin (k + J)) ℤ := fun j => evalRow ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) (k + J)
    with hXDoublePrimeDef
  have hsum : T.rel R Ps ≤ ∑ j : Fin J, T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j)) := by
    have hMapGammaEqInf : Γ'.map HasLowerDegreeWitnesses = R ⊓ B := by
      rw [hSubEq2, hShiftFactorization, ← SubmoduleModel.Sub.comap_comap2, SubmoduleModel.Sub.map_inf_comap, hBDef, ← inf_assoc, inf_eq_left.2 hRLePow]
    have hTensorBEq : T.scale2 s B = Ps ⊓ doubleShiftPow.comap2 V := by
      rw [hBDef, Closed2.shift_inf_comap s V hPowMemC hPsMemC, hPsDef, hTensorEq, ← Closed2.shift_add5 _ _ hPowMemC, two_mul]
    calc T.rel R Ps = T.rel (R ⊓ n.pow (Fin J)) (T.scale2 s (n.pow (Fin J))) := by rw [inf_eq_left.2 hRLePow]
      _ ≤ T.rel (R ⊓ B) (T.scale2 s B) := rel_shift_le_rel_shift_of_le hR hB hPowMemC inf_le_left hfin    hs
      _ = T.rel (R ⊓ B) (doubleShiftPow.comap2 V) := by
          refine AuxiliaryTheory.MeasuredSystem2.rel_eq_of_inf_eq _ ?_
          rw [hTensorBEq]
          exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (le_inf inf_le_left (le_inf hXLePs inf_le_right))
      _ = T.rel Γ' ((doubleShiftPow.comap2 V).comap2 HasLowerDegreeWitnesses) := by rw [← hMapGammaEqInf, AuxiliaryTheory.MeasuredSystem2.rel_map_eq_rel_comap]
      _ = T.rel Γ' (doubleShiftPow.comap2 (progressionEvalMatrix v P J (k + J))) := by rw [SubmoduleModel.Sub.comap_comap2, hShiftFactorization]
      _ ≤ T.rel Γ' (Finset.univ.inf fun j => (T.scale2 (2 * s) n).comap2 (ev j)) := by
          refine AuxiliaryTheory.MeasuredSystem2.rel_anti_right _ _ ?_
          rw [hDoubleShiftEqPow]
          exact le_progression_comap_of_forall _ v P J (k + J) _ (fun j => Finset.inf_le (Finset.mem_univ   j))
      _ ≤ ∑ j : Fin J, T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j)) := rel_finset_inf_le_sum2 _ _ _
  have hRelSumBound : ∀ j : Fin J, T.rel (Γ.map (ev j)) (T.scale2 s n) + T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j)) ≤
      T.rel (Γ.map (ev j)) (T.scale2 (2 * s) n) := fun j =>
    sq_mul_rel_le_dist_sq hn (ev j) inf_le_left hs
      (inf_le_right.trans (by rw [hPsEqPow]; exact progression_comap_le_eval_comap _ v P J (k + J) j))
  have hRelNeTop : ∀ j : Fin J, ∀ t : ℝ, T.rel (Γ.map (ev j)) (T.scale2 t n) ≠ ⊤ := fun j t =>
    AuxiliaryTheory.BaseLattice.rel_ne_top (T.mapMem _ _ hΓ) (Closed2.shift_mem_lattice t hn)
  have hRelComapNeTop : ∀ j : Fin J, T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (hRelNeTop j (2 * s)) (le_trans le_add_self (hRelSumBound j))
  have hRelRealSumBound : ∀ j : Fin J, (T.rel (Γ.map (ev j)) (T.scale2 s n)).toReal +
      (T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j))).toReal ≤ (T.rel (Γ.map (ev j)) (T.scale2 (2 * s) n)).toReal := by
    intro j
    rw [← ENNReal.toReal_add (hRelNeTop j s) (hRelComapNeTop j)]
    exact ENNReal.toReal_mono (hRelNeTop j _) (hRelSumBound j)
  have hRelRLeSum : (T.rel R Ps).toReal ≤ ∑ j : Fin J, (T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => hRelComapNeTop j)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => hRelComapNeTop j)) hsum
  have hTauEstimate := remainder_rel_lower_bound b hE hn hon hNLeTensorPow G v hP.pos J k hs
  have hTauDiffBound : ∀ j : Fin J, tau2 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - tau2 b n E G (k + J) (v + P * (j : ℕ)) s ≤
      s * G.rk - (T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j))).toReal := by
    intro j
    have h := hRelRealSumBound j
    simp only [tau2, lam]
    rw [← hGammaDef]
    change _ - (T.rel (Γ.map (ev j)) (T.scale2 (2 * s) n)).toReal - (s * G.rk - (T.rel (Γ.map (ev j)) (T.scale2 s n)).toReal) ≤ _
    linarith
  calc ∑ j : Fin J, (tau2 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - tau2 b n E G (k + J) (v + P * (j : ℕ)) s)
      ≤ ∑ j : Fin J, (s * G.rk - (T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j))).toReal) := Finset.sum_le_sum fun j _ => hTauDiffBound j
    _ = J * (s * G.rk) - ∑ j : Fin J, (T.rel Γ' ((T.scale2 (2 * s) n).comap2 (ev j))).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ s * G.dg := by
        have : s * (J * G.rk - G.dg) ≤ (T.rel R Ps).toReal := hTauEstimate
        nlinarith

end ZeroEstimates.Field.SlopeEstimates
