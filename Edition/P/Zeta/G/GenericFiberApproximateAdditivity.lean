/- Reading edition
Bounds the failure of generic fibers to preserve box addition by 10k for integral matrix
data evaluated at a suitable primitive integer pair.
-/

module
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.S.SupportedStepApproximation
public import P.Auxiliary.G.GenericFiberAdditivityForDisjointSupports
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.PrimeCoordinates.A.AffineBinomialShiftErrorBound
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
public import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.S.SupportFiltrationTransformationsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.TransferCertificate

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2} {k : ℕ}

private theorem dist_normalize_trunc_le (R : ℕ) (a b : w.A.M.F) :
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

private theorem generated_step_normalize_trunc {J : Finset CoordSlot} {u : w.A.M.F} (R : ℕ)
    (hu : ∀ t, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 w.A.F J) Unit (u.step t)) (t : ℝ) :
    SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 w.A.F J) Unit ((LocalModels.normalizeTrunc R u).step t) := by
  rw [(LocalModels.boundedBy_rounded_truncation R u).1 t, FiltrationSteps.normalize_trunc_step]
  split_ifs
  · exact SubmoduleModel.Generated.top Unit
  · exact hu _
  · exact SubmoduleModel.Generated.bot Unit

private theorem generic_fiber_add_bound_of_generated {Γ Δ : Type} [Fintype Γ] [Fintype Δ]
    (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0)
    {p : ℚ × ℚ} (hp : p ≠ 0) {A : SampleDomain → Γ} {X : SampleDomain → Δ}
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hy' : ∀ v, LocalModels.IsIntegerStep (y' v) R')
    (hs : ∀ v, LocalModels.IsIntegerStep (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, Invariant2 A (y v)) (hX : ∀ v, Invariant2 X (y' v))
    {I I' : Finset CoordSlot} (hAI : DependsOn A (I : Set CoordSlot)) (hXI : DependsOn X (I' : Set CoordSlot))
    (hd : Disjoint I I') :
    dist ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => y v ⊞₂ y' v) (R + R') hs).supportFiltration.eval2 p)
        ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy).supportFiltration.eval2 p ⊞₂ (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y' R' hy').supportFiltration.eval2 p) ≤ 10 * k := by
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
  have hw₁ : ∀ v t, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 w.A.F J₁) Unit ((u v).step t) := fun v t =>
    SubmoduleModel.Generated.mono (fun U hU => SubmoduleModel.Generated.gen (supported_steps_mono (Finset.subset_biUnion_of_mem J (Finset.mem_univ v)) hU))
      (hw v t)
  have hw₂ : ∀ v t, SubmoduleModel.Generated (supportedSteps PartitionPath.IsAdapted2 w.A.F J₂) Unit ((u' v).step t) := fun v t =>
    SubmoduleModel.Generated.mono (fun U hU => SubmoduleModel.Generated.gen (supported_steps_mono (Finset.subset_biUnion_of_mem J' (Finset.mem_univ v)) hU))
      (hw' v t)
  set z : Fin k → w.A.M.F := fun v => LocalModels.normalizeTrunc R (u v) with hzDef2
  set z' : Fin k → w.A.M.F := fun v => LocalModels.normalizeTrunc R' (u' v) with hZPrimeDef2
  have hz : ∀ v, LocalModels.IsIntegerStep (z v) R := fun v => LocalModels.boundedBy_rounded_truncation R (u v)
  have hz' : ∀ v, LocalModels.IsIntegerStep (z' v) R' := fun v => LocalModels.boundedBy_rounded_truncation R' (u' v)
  have hzs : ∀ v, LocalModels.IsIntegerStep (z v ⊞₂ z' v) (R + R') := fun v => (hz v).box (hz' v)
  have hDistYZ : ∀ v, dist (y v) (z v) ≤ 9 / 4 := fun v => by
    have h := dist_normalize_trunc_le R (y v) (u v)
    rw [(hy v).normalizeTrunc] at h
    linarith [hu v]
  have hDistYPrimeZPrime : ∀ v, dist (y' v) (z' v) ≤ 9 / 4 := fun v => by
    have h := dist_normalize_trunc_le R' (y' v) (u' v)
    rw [(hy' v).normalizeTrunc] at h
    linarith [hu' v]
  set E := gradedDataOfIntegralMatrices mappedLift hDetOne5 hap z R hz with hE
  set E' := gradedDataOfIntegralMatrices mappedLift hDetOne5 hap z' R' hz' with hRenamed
  set E'' := gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => z v ⊞₂ z' v) (R + R') hzs with hEPrimeAux
  have hGenericFiberSum : E''.supportFiltration.eval2 p = E.supportFiltration.eval2 p ⊞₂ E'.supportFiltration.eval2 p :=
    ArithmeticModel.genericFiber_add_of_disjoint w.A E E' E'' J₁ J₂ hJDisjoint (fun v a => generated_step_normalize_trunc R (hw₁ v) a)
      (fun v a => generated_step_normalize_trunc R' (hw₂ v) a) ⟨rfl, rfl⟩ (fun v => rfl) p hp
  set D := gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => y v ⊞₂ y' v) (R + R') hs with hD
  set liftY := gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy with hDBound22
  set liftYPrime := gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y' R' hy' with hDy
  have h1 : dist (D.supportFiltration.eval2 p) (E''.supportFiltration.eval2 p) ≤ k * (9 / 2) := by
    refine (LocalModels.dist_supportFiltration_eval_le D E'' rfl p hp).trans ?_
    calc ∑ v, dist (D.z v) (E''.z v) ≤ ∑ _v : Fin k, (9 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (y v ⊞₂ y' v) (z v ⊞₂ z' v) ≤ 9 / 2
          linarith [MetricCone.dist_box_eq_of_compatible (y v) (y' v) (z v) (z' v), hDistYZ v, hDistYPrimeZPrime v]
      _ = k * (9 / 2) := by simp
  have h2 : dist (E.supportFiltration.eval2 p) (liftY.supportFiltration.eval2 p) ≤ k * (9 / 4) := by
    refine (LocalModels.dist_supportFiltration_eval_le E liftY rfl p hp).trans ?_
    calc ∑ v, dist (E.z v) (liftY.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z v) (y v) ≤ 9 / 4
          rw [dist_comm]; exact hDistYZ v
      _ = k * (9 / 4) := by simp
  have h3 : dist (E'.supportFiltration.eval2 p) (liftYPrime.supportFiltration.eval2 p) ≤ k * (9 / 4) := by
    refine (LocalModels.dist_supportFiltration_eval_le E' liftYPrime rfl p hp).trans ?_
    calc ∑ v, dist (E'.z v) (liftYPrime.z v) ≤ ∑ _v : Fin k, (9 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          show dist (z' v) (y' v) ≤ 9 / 4
          rw [dist_comm]; exact hDistYPrimeZPrime v
      _ = k * (9 / 4) := by simp
  have h4 := MetricCone.dist_box_eq_of_compatible (E.supportFiltration.eval2 p) (E'.supportFiltration.eval2 p) (liftY.supportFiltration.eval2 p) (liftYPrime.supportFiltration.eval2 p)
  have h5 := dist_triangle (D.supportFiltration.eval2 p) (E''.supportFiltration.eval2 p) (liftY.supportFiltration.eval2 p ⊞₂ liftYPrime.supportFiltration.eval2 p)
  rw [hGenericFiberSum] at h1 h5
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  show dist (D.supportFiltration.eval2 p) (liftY.supportFiltration.eval2 p ⊞₂ liftYPrime.supportFiltration.eval2 p) ≤ 10 * k
  linarith

theorem generic_fiber_add_bound_of_primitive {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ)
    (hDetOne5 : ∀ v, (mappedLift v).det = 1) (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0)
    {pt : ℤ × ℤ} (hCoeffBound15 : Int.gcd pt.1 pt.2 = 1 ∧ ∀ v, mappedLift v 0 0 * pt.1 + mappedLift v 0 1 * pt.2 ≠ 0)
    {A : SampleDomain → Γ} {X : SampleDomain → Δ} (hAIdentity : Uniform2 (pair2 A X))
    {y y' : Fin k → w.A.M.F} {R R' : ℕ} (hy : ∀ v, LocalModels.IsIntegerStep (y v) R) (hy' : ∀ v, LocalModels.IsIntegerStep (y' v) R')
    (hs : ∀ v, LocalModels.IsIntegerStep (y v ⊞₂ y' v) (R + R')) (hA : ∀ v, Invariant2 A (y v)) (hX : ∀ v, Invariant2 X (y' v)) :
    dist ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => y v ⊞₂ y' v) (R + R') hs).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
        ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R hy).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) ⊞₂
          (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y' R' hy').supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ 10 * k := by
  classical
  have hp : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have h3 := hCoeffBound15.1
    rw [e1, e2] at h3
    simp at h3
  obtain ⟨J, hIndexJ⟩ := hAIdentity.1
  have hXDependsOnJ : DependsOn X (J : Set CoordSlot) := by
    intro ω ω' h
    exact congrArg Prod.snd (hIndexJ h)
  obtain ⟨g₀, I', hDisj, hex⟩ := exists_involutive_swap_disjoint J J
  have hRenamedXDependsOnIPrime : DependsOn (rename2 g₀ X) (I' : Set CoordSlot) := by
    have h := hex.depends_on_rename (J := ∅) (by simp) (Z := X) (by simpa using hXDependsOnJ)
    simpa using h
  have hADependsOnJ : DependsOn A (J : Set CoordSlot) := by
    intro ω ω' h
    exact congrArg Prod.fst (hIndexJ h)
  have hdisj : Disjoint J I' := (Finset.disjoint_union_right.1 hDisj).1.symm
  have hANondegenerate : Uniform2 A := Locality.nondegenerate_fst_of_pair hAIdentity
  have hUY : Uniform2 (rename2 g₀ X) := (Locality.nondegenerate_snd_of_pair hAIdentity).rename2 g₀
  have hPairNondegenerate : Uniform2 (pair2 A (rename2 g₀ X)) := nondegenerate_pair_iff.2 ⟨hANondegenerate, hUY, indep_of_disjoint_supports hADependsOnJ hRenamedXDependsOnIPrime hdisj⟩
  obtain ⟨g, hgA, hgX⟩ := Locality.conj_pair hAIdentity.1 hPairNondegenerate.1 (Locality.same_law_of_nondegenerate hAIdentity hPairNondegenerate)
  have hgy : ∀ v, g • y v = y v := fun v => hA v g hgA
  have hfix : ∀ v, Invariant2 (rename2 g₀ X) (g • y' v) := fun v => by
    rw [← hgX]
    exact (hX v).smul g
  have hint : ∀ v, LocalModels.IsIntegerStep (g • y v) R := fun v => EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction (hy v) g
  have hint' : ∀ v, LocalModels.IsIntegerStep (g • y' v) R' := fun v => EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction (hy' v) g
  have hints : ∀ v, LocalModels.IsIntegerStep (g • (y v ⊞₂ y' v)) (R + R') := fun v =>
    EffectiveMixedShimuraModelForm.FiltrationApproximation.isIntegerStep_modularAction (hs v) g
  have hSmulSum : ∀ v, g • (y v ⊞₂ y' v) = y v ⊞₂ g • y' v := fun v => by
    have h := w.A.toEquivariantModel.actOn_add g (y v) (y' v)
    calc g • (y v ⊞₂ y' v) = g • y v ⊞₂ g • y' v := h
      _ = y v ⊞₂ g • y' v := by rw [hgy v]
  have hs' : ∀ v, LocalModels.IsIntegerStep (y v ⊞₂ g • y' v) (R + R') := fun v => by
    rw [← hSmulSum v]
    exact hints v
  have key := generic_fiber_add_bound_of_generated mappedLift hDetOne5 hap hp (y := y) (y' := fun v => g • y' v) hy hint' hs'
    hA hfix hADependsOnJ hRenamedXDependsOnIPrime hdisj
  have hShiftedStep : ∀ (u₁ secondVolume : Fin k → w.A.M.F) (S : ℕ) (h₁ : ∀ v, LocalModels.IsIntegerStep (u₁ v) S)
      (h₂ : ∀ v, LocalModels.IsIntegerStep (secondVolume v) S), u₁ = secondVolume →
      (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap u₁ S h₁).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap secondVolume S h₂).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) := by
    intro u₁ secondVolume S h₁ h₂ e
    subst e
    rfl
  have hScaleChain : ∀ (u : Fin k → w.A.M.F) (S : ℕ) (hu : ∀ v, LocalModels.IsIntegerStep (u v) S)
      (hgu : ∀ v, LocalModels.IsIntegerStep (g • u v) S),
      (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => g • u v) S hgu).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) =
        g • (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap u S hu).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)) := fun u S hu hgu =>
    LocalModels.support_genericFiber_map_le (w.A.act.hom g) (w.A.hActDim g Unit) (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap u S hu)
      (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap (fun v => g • u v) S hgu) rfl (fun v => rfl) _
  have hSumScaleChain := hScaleChain (fun v => y v ⊞₂ y' v) (R + R') hs hints
  have E2 := hScaleChain y' R' hy' hint'
  have hYScaleChain := hScaleChain y R hy hint
  have L1 := hShiftedStep (fun v => y v ⊞₂ g • y' v) (fun v => g • (y v ⊞₂ y' v)) (R + R') hs' hints
    (funext fun v => (hSmulSum v).symm)
  have hYShiftedStep := hShiftedStep (fun v => g • y v) y R hint hy (funext hgy)
  rw [L1.trans hSumScaleChain, E2, hYShiftedStep.symm.trans hYScaleChain] at key
  have hb : ∀ a b : w.A.M.F, g • (a ⊞₂ b) = g • a ⊞₂ g • b := fun a b => w.A.toEquivariantModel.actOn_add g a b
  rw [← hb, _root_.dist_smul] at key
  exact key

end ZetaTheory.TransferCertificate
