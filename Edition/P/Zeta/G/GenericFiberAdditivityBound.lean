/- Reading edition
Shows that normalized truncation preserves generated supported steps and bounds by 10k the
distance between generic fibers of graded integral-matrix data built from independent
stabilized integer-step families and their box sum.
-/

module

public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.S.SupportedStepApproximation
public import P.Auxiliary.G.GenericFiberAdditivityForDisjointSupports
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.PrimeCoordinates.A.AffineBinomialShiftErrorBound
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GenericFiberAdditivity

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem dist_normalize_trunc_le_dist_add_two (R : ℕ) (a b : w.A.M.F) :
    dist (LocalModels.normalizeTrunc R a) (LocalModels.normalizeTrunc R b) ≤ dist a b + 2 := by
  have hm : Real.sqrt (mass2 (w.A.M.Sub Unit)) = 1 := by rw [mass_sub_eq_one]; simp
  have ha := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (a.truncate2 (R : ℝ≥0))
  have hb := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (b.truncate2 (R : ℝ≥0))
  have hc : dist (a.truncate2 (R : ℝ≥0)) (b.truncate2 (R : ℝ≥0)) ≤ dist a b := by
    simpa using (Filtration2.lipschitz_truncate (L := w.A.M.Sub Unit) (R : ℝ≥0)).dist_le_mul a b
  rw [hm, mul_one] at ha hb
  unfold LocalModels.normalizeTrunc
  refine (dist_triangle4 _ (a.truncate2 (R : ℝ≥0)) (b.truncate2 (R : ℝ≥0)) _).trans ?_
  rw [dist_comm _ (a.truncate2 (R : ℝ≥0))]
  linarith

theorem generated_step_normalizeTrunc {J : Finset CoordSlot} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted w.A.F J) Unit (u.step t)) (t : ℝ) :
    SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted w.A.F J) Unit ((LocalModels.normalizeTrunc R u).step t) := by
  rw [(LocalModels.boundedBy_rounded_truncation R u).1 t, FiltrationSteps.normalize_trunc_step]
  split_ifs
  · exact SubmoduleModel.Generated.top Unit
  · exact hu _
  · exact SubmoduleModel.Generated.bot Unit

theorem dist_genericFiber_add_le {k : ℕ} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (hCoeffBound15 : admissiblePoint ν pt) {A : SampleDomain → Γ} {X : SampleDomain → Δ} (hAIdentity : Uniform2 (pair2 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hy' : ∀ v, LocalModels.IsIntegerStep (y' v) R')
    (hs : ∀ v, LocalModels.IsIntegerStep (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, Invariant2 A (y v)) (hX : ∀ v, Invariant2 X (y' v)) {I I' : Finset CoordSlot}
    (hAI : DependsOn A (I : Set CoordSlot)) (hXI : DependsOn X (I' : Set CoordSlot)) (hd : Disjoint I I') :
    dist ((gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
          (fun v => y v ⊞₂ y' v) (R + R') hs).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y R hy).supportFiltration.eval2
            ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y' R' hy').supportFiltration.eval2
            ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hyI : ∀ v, SupportedOn I (y v) := fun v => (hA v).supported_on_of_depends_on hAI
  have hYPrimeOnIPrime : ∀ v, SupportedOn I' (y' v) := fun v => (hX v).supported_on_of_depends_on hXI
  choose J u hu hIndexJ hw using fun v =>
    SupportApproximation.exists_approx_supported_disjoint (w := w) (A := I') (hyI v) (ε := 1 / 4) (by norm_num)
  set J₁ := Finset.univ.biUnion J with hJ₁
  choose J' u' hu' hJ' hw' using fun v =>
    SupportApproximation.exists_approx_supported_disjoint (w := w) (A := I ∪ J₁) (hYPrimeOnIPrime v) (ε := 1 / 4) (by norm_num)
  set J₂ := Finset.univ.biUnion J' with hNonempty
  have hJOneAvoidsIPrime : ∀ n ∈ J₁, n ∉ I' := by
    intro n hn hnMemIPrime
    obtain ⟨v, -, hWitness⟩ := Finset.mem_biUnion.1 hn
    exact Finset.disjoint_left.1 (hIndexJ v) hWitness (Finset.mem_sdiff.2 ⟨hnMemIPrime, Finset.disjoint_right.1 hd hnMemIPrime⟩)
  have hJDisjoint : Disjoint J₁ J₂ := by
    refine Finset.disjoint_left.2 fun n hn hn₂ => ?_
    obtain ⟨v, -, hWitness⟩ := Finset.mem_biUnion.1 hn₂
    exact Finset.disjoint_left.1 (hJ' v) hWitness
      (Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hn, hJOneAvoidsIPrime n hn⟩)
  have hw₁ : ∀ v t, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted w.A.F J₁) Unit ((u v).step t) := fun v t =>
    SubmoduleModel.Generated.mono (fun U hU => SubmoduleModel.Generated.gen (supported_steps_mono (Finset.subset_biUnion_of_mem J (Finset.mem_univ v)) hU))
      (hw v t)
  have hw₂ : ∀ v t, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted w.A.F J₂) Unit ((u' v).step t) := fun v t =>
    SubmoduleModel.Generated.mono (fun U hU => SubmoduleModel.Generated.gen (supported_steps_mono (Finset.subset_biUnion_of_mem J' (Finset.mem_univ v)) hU))
      (hw' v t)
  set z : Fin k → w.A.M.F := fun v => LocalModels.normalizeTrunc R (u v) with hzDef2
  set z' : Fin k → w.A.M.F := fun v => LocalModels.normalizeTrunc R' (u' v) with hZPrimeDef2
  have hz : ∀ v, LocalModels.IsIntegerStep (z v) R := fun v => LocalModels.boundedBy_rounded_truncation R (u v)
  have hz' : ∀ v, LocalModels.IsIntegerStep (z' v) R' := fun v => LocalModels.boundedBy_rounded_truncation R' (u' v)
  have hzs : ∀ v, LocalModels.IsIntegerStep (z v ⊞₂ z' v) (R + R') := fun v => (hz v).box (hz' v)
  have hDistYZ : ∀ v, dist (y v) (z v) ≤ 9 / 4 := fun v => by
    have h := dist_normalize_trunc_le_dist_add_two R (y v) (u v)
    rw [(hy v).normalizeTrunc] at h
    linarith [hu v]
  have hDistYPrimeZPrime : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := dist_normalize_trunc_le_dist_add_two R' (y' v) (u' v)
    rw [(hy' v).normalizeTrunc] at h
    linarith [hu' v]
  set p : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hPEq9
  have hp : p ≠ 0 := by
    intro h0
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h0
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h0
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have := hCoeffBound15.1
    rw [e1, e2] at this
    simp at this
  set E := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) z R hz with hE
  set E' := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) z' R' hz' with hRenamed
  set E'' := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
    (fun v => z v ⊞₂ z' v) (R + R') hzs with hEPrimeAux
  have hGenericFiberSum : E''.supportFiltration.eval2 p = E.supportFiltration.eval2 p ⊞₂ E'.supportFiltration.eval2 p :=
    ArithmeticModel.genericFiber_add_of_disjoint w.A E E' E'' J₁ J₂ hJDisjoint (fun v a => generated_step_normalizeTrunc R (hw₁ v) a)
      (fun v a => generated_step_normalizeTrunc R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
    (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set approxY := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y R hy with hDBound22
  set approxYPrime := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) y' R' hy' with hDy
  have h1 : dist (D.supportFiltration.eval2 p) (E''.supportFiltration.eval2 p) ≤ k * (9 / 2) := by
    refine (LocalModels.dist_supportFiltration_eval_le D E'' rfl p hp).trans ?_
    calc ∑ v, dist (D.z v) (E''.z v) ≤ ∑ _v : Fin k, (9 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (y v ⊞₂ y' v) (z v ⊞₂ z' v) ≤ 9 / 2
          linarith [MetricCone.dist_box_eq_of_compatible (y v) (y' v) (z v) (z' v), hDistYZ v, hDistYPrimeZPrime v]
      _ = k * (9 / 2) := by simp
  have h2 : dist (E.supportFiltration.eval2 p) (approxY.supportFiltration.eval2 p) ≤ k * (9 / 4) := by
    refine (LocalModels.dist_supportFiltration_eval_le E approxY rfl p hp).trans ?_
    calc ∑ v, dist (E.z v) (approxY.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z v) (y v) ≤ 9 / 4
          rw [dist_comm]; exact hDistYZ v
      _ = k * (9 / 4) := by simp
  have h3 : dist (E'.supportFiltration.eval2 p) (approxYPrime.supportFiltration.eval2 p) ≤ k * (9 / 4) := by
    refine (LocalModels.dist_supportFiltration_eval_le E' approxYPrime rfl p hp).trans ?_
    calc ∑ v, dist (E'.z v) (approxYPrime.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z' v) (y' v) ≤ 9 / 4
          rw [dist_comm]; exact hDistYPrimeZPrime v
      _ = k * (9 / 4) := by simp
  have h4 := MetricCone.dist_box_eq_of_compatible (E.supportFiltration.eval2 p) (E'.supportFiltration.eval2 p) (approxY.supportFiltration.eval2 p) (approxYPrime.supportFiltration.eval2 p)
  have h5 := dist_triangle (D.supportFiltration.eval2 p) (E''.supportFiltration.eval2 p) (approxY.supportFiltration.eval2 p ⊞₂ approxYPrime.supportFiltration.eval2 p)
  rw [hGenericFiberSum] at h1 h5
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  show dist (D.supportFiltration.eval2 p) (approxY.supportFiltration.eval2 p ⊞₂ approxYPrime.supportFiltration.eval2 p) ≤ 10 * k
  linarith

end ZetaTheory.GenericFiberAdditivity
