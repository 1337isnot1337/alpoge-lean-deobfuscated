/- Reading edition
Proves equivariance and stabilizer-fixing for normalized truncation and scaling,
centering for box sums, vanishing of the generic fibre evaluation for the zero family,
and integer-step bounds for box sums and list folds. It also bounds normalization error
for scaled box sums. Iterating binary additivity bounds the generic fibre error of a
list fold by `10 * k * l.length`. Warning: `hRadiusLe7` carries two meanings, a degree
equality and a card bound. `nondegenerate_comp_balanced` proves uniformity. `topPath`
is the zero family. `ChartLift2` carries an archive suffix.
-/

module

public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.G.GenericFiberBinaryBoxAdditivity
public import P.ZeroEstimates.L.LinearFormJetHeightBounds
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
public import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
public import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
public import P.Auxiliary.F.FiltrationConstructionsAndMaps
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.F.FiltrationBoundsAndGaussianTruncation
public import P.PrimeCoordinates.B.BoundedFiltrationNormEstimates
public import P.PrimeCoordinates.R.RoundedFiltrationInterpolation
public import P.Auxiliary.E.EquivariantModelPermutationAction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ChartLift2.StackAux

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem smul_normalizeTrunc (g : RenamingGroup) (R : ℕ) (y : w.A.M.F) : g • LocalModels.normalizeTrunc R y = LocalModels.normalizeTrunc R (g • y) := by
  have e : ∀ u : w.A.M.F, g • u = w.A.modularAction g u := fun _ => rfl
  apply Filtration2.ext
  funext a
  rw [e, e, EquivariantModel.actOn_step]
  simp only [LocalModels.normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  split_ifs
  · exact (w.A.act.hom g).app_top
  · rw [EquivariantModel.actOn_step]
  · exact (w.A.act.hom g).app_bot

theorem fixedByStabilizer_normalizeTrunc2 {Γ : Type} {Z : SampleDomain → Γ} {y : w.A.M.F} (h : Invariant2 Z y) (R : ℕ) : Invariant2 Z (LocalModels.normalizeTrunc R y) :=
  fun g hg => by rw [smul_normalizeTrunc, h g hg]

theorem fixedByStabilizer_smul2 {Γ : Type} {Z : SampleDomain → Γ} {y : w.A.M.F} (h : Invariant2 Z y) (c : ℝ≥0) : Invariant2 Z (c • y) :=
  (stabilizer_fixed_closed_subcone Z).1.smul c y h

theorem centered_box_add2 (x y : w.A.M.F) : (x ⊞₂ y).center2 = x.center2 ⊞₂ y.center2 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  simp only [Filtration2.center2]
  rw [Filtration2.degree_box, neg_add, ← Filtration2.translate2_translate2, ← Filtration2.box_translate_left, box_comm, ← Filtration2.box_translate_left,
    box_comm]

theorem centered_finsetBoxSum {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) : (coneSum s u).center2 = coneSum s fun i => (u i).center2 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  unfold coneSum
  induction s.toList with
  | nil => simpa using Filtration2.truncation_zero
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, centered_box_add2, ih]

theorem genericFiber_zero {k : ℕ} {mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (hDetOne : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v w => mappedLift v 0 0 * mappedLift w 0 1 - mappedLift v 0 1 * mappedLift w 0 0 ≠ 0) (R : ℕ)
    (h : ∀ v, LocalModels.IsIntegerStep ((fun _ => (0 : w.A.M.F)) v) R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (gradedDataOfIntegralMatrices mappedLift hDetOne hap (fun _ => (0 : w.A.M.F)) R h).supportFiltration.eval2 p = 0 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  set zeroLift := gradedDataOfIntegralMatrices mappedLift hDetOne hap (fun _ => (0 : w.A.M.F)) 0 (fun _ => LocalModels.IsIntegerStep.topPath) with hD0
  have h1 := LocalModels.dist_supportFiltration_eval_le (gradedDataOfIntegralMatrices mappedLift hDetOne hap (fun _ => (0 : w.A.M.F)) R h) zeroLift rfl p hp
  have hFiberDistLeZero : dist ((gradedDataOfIntegralMatrices mappedLift hDetOne hap (fun _ => (0 : w.A.M.F)) R h).supportFiltration.eval2 p) (zeroLift.supportFiltration.eval2 p) ≤ 0 := by
    refine h1.trans (le_of_eq ?_)
    simp [hD0, gradedDataOfIntegralMatrices]
  have h2 := LocalModels.Data2.supportFiltration_eval_boundedBy zeroLift hp
  have hRadiusLe7 : zeroLift.degree2 = 0 := by simp [hD0, gradedDataOfIntegralMatrices, LocalModels.Data2.degree2]
  rw [hRadiusLe7] at h2
  have h2' := ZeroEstimates.bounded_of_integerStep2 h2
  rw [Nat.cast_zero] at h2'
  have h3 := GenericFiberSampling.norm_le_of_bounded2 hm le_rfl h2'
  have h4 : zeroLift.supportFiltration.eval2 p = 0 := by
    rw [← normOf_eq_zero]
    exact le_antisymm (by exact_mod_cast h3) (dist_nonneg)
  have h5 := dist_le_zero.1 hFiberDistLeZero
  rw [h5, h4]

theorem is_bounded_by_smul_of_div {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hu : IsBoundedBy u (R / t)) :
    IsBoundedBy (t • u) R := by
  have hTPos : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  refine ⟨?_, fun a ha => ?_⟩
  · rw [Filtration2.smul_step_of_ne_zero (ne_of_gt ht)]
    convert h1 using 2
    field_simp
  · rw [Filtration2.smul_step_of_ne_zero (ne_of_gt ht)]
    apply h2
    exact (lt_div_iff₀ hTPos).2 (by rw [div_mul_cancel₀ _ hTPos.ne']; exact ha)

theorem dist_smul_normalizeTrunc_le {a u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ} (hu : IsBoundedBy u (R / t))
    (hd : dist u a ≤ o) : dist (t • a) (LocalModels.normalizeTrunc R (t • a)) ≤ 2 * (t * o) + 1 := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  have hc : (t • u).truncate2 (R : ℝ≥0) = t • u := IsBoundedBy.truncate_eq_self (by exact_mod_cast is_bounded_by_smul_of_div ht hu)
  have h1 : dist (t • a) (t • u) ≤ t * o := by
    rw [AuxiliaryTheory.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hd t.2
  have h2 : dist (t • u) ((t • a).truncate2 (R : ℝ≥0)) ≤ t * o := by
    have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul (t • u) (t • a)
    rw [hc] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans (by rw [dist_comm]; exact h1)
  have h3 : dist ((t • a).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • a)) ≤ 1 := by
    have h := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos ((t • a).truncate2 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h
    exact h
  have := dist_triangle4 (t • a) (t • u) ((t • a).truncate2 (R : ℝ≥0)) (LocalModels.normalizeTrunc R (t • a))
  linarith

theorem isIntegerStep_finsetBoxSum {σ : Type} (s : Finset σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, LocalModels.IsIntegerStep (u α) R) :
    LocalModels.IsIntegerStep (coneSum s u) (s.card * R) := by
  unfold coneSum
  rw [← Finset.length_toList]
  induction s.toList with
  | nil => simpa using LocalModels.IsIntegerStep.topPath
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring


theorem dist_normalizeTrunc_finsetBoxSum_le {σ : Type} (s : Finset σ) {a u : σ → w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ}
    (hRadiusLe7 : s.card * R' ≤ R) {o : ℝ} (hu : ∀ α, IsBoundedBy (u α) (R' / t))
    (hd : ∀ α, dist (u α) (a α) ≤ o) :
    dist (LocalModels.normalizeTrunc R (t • coneSum s a)) (coneSum s fun α => LocalModels.normalizeTrunc R' (t • a α)) ≤
      s.card * (2 * (t * o) + 3) := by
  have hm : mass2 (w.A.M.Sub Unit) = 1 := mass_sub_eq_one w.A
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : LocalModels.normalizeTrunc R (0 : w.A.M.F) = 0 := (LocalModels.IsIntegerStep.topPath.mono (Nat.zero_le R)).normalizeTrunc
    simp [finsetBoxSum_empty, MetricCone.smul_zero2, h0]
  · set S := coneSum s fun α => LocalModels.normalizeTrunc R' (t • a α) with hSDef
    set X := t • coneSum s a with hX
    have hS : LocalModels.IsIntegerStep S R := (isIntegerStep_finsetBoxSum s fun α => LocalModels.boundedBy_rounded_truncation R' _).mono hRadiusLe7
    have hNormalizeTruncS : LocalModels.normalizeTrunc R S = S := hS.normalizeTrunc
    have e1 : dist (LocalModels.normalizeTrunc R X) (X.truncate2 (R : ℝ≥0)) ≤ 1 := by
      have h := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (X.truncate2 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      rw [dist_comm]
      exact h
    have e2 : dist (X.truncate2 (R : ℝ≥0)) (S.truncate2 (R : ℝ≥0)) ≤ dist X S := by
      have h := (Filtration2.lipschitz_truncate (R : ℝ≥0)).dist_le_mul X S
      simpa only [NNReal.coe_one, one_mul] using h
    have hTruncSDistLeOne : dist (S.truncate2 (R : ℝ≥0)) S ≤ 1 := by
      have h := Filtration2.dist_discretize_le (δ := 1) (θ := 0) one_pos (S.truncate2 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h
      have h' : (S.truncate2 (R : ℝ≥0)).discretize 1 0 one_pos = S := hNormalizeTruncS
      rw [h'] at h
      exact h
    have hDistXSLeSum : dist X S ≤ ∑ α ∈ s, dist (t • a α) (LocalModels.normalizeTrunc R' (t • a α)) := by
      rw [hX, smul_box_sum]
      exact dist_finset_box_sum_le_sum_dist s _ _
    have hDistSumLeCardMul : ∑ α ∈ s, dist (t • a α) (LocalModels.normalizeTrunc R' (t • a α)) ≤ s.card * (2 * (t * o) + 1) := by
      calc _ ≤ ∑ _α ∈ s, (2 * ((t : ℝ) * o) + 1) :=
            Finset.sum_le_sum fun α _ => dist_smul_normalizeTrunc_le ht (hu α) (hd α)
        _ = s.card * (2 * (t * o) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    have := dist_triangle4 (LocalModels.normalizeTrunc R X) (X.truncate2 (R : ℝ≥0)) (S.truncate2 (R : ℝ≥0)) S
    nlinarith

theorem isIntegerStep_foldr_box {σ : Type} (l : List σ) {u : σ → w.A.M.F} {R : ℕ} (hu : ∀ α, LocalModels.IsIntegerStep (u α) R) :
    LocalModels.IsIntegerStep ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using LocalModels.IsIntegerStep.topPath
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (hu a).box ih
    convert this using 1
    ring

theorem fixedByStabilizer_foldr_box {σ Γ : Type} (Z : SampleDomain → Γ) (l : List σ) {u : σ → w.A.M.F} (hu : ∀ α ∈ l, Invariant2 Z (u α)) :
    Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (stabilizer_fixed_closed_subcone Z).1.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (stabilizer_fixed_closed_subcone Z).1.box _ (hu a List.mem_cons_self) _ (ih fun α hα => hu α (List.mem_cons_of_mem a hα))

theorem dist_genericFiber_foldr_box_le {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (hAdmissiblePt : admissiblePoint ν pt)
    {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)] {X : SampleDomain → ∀ α, Γ' α}
    (hX : Uniform2 X) {component2 : Fin k → σ → w.A.M.F} {R' : ℕ} (hIntegerStep : ∀ v α, LocalModels.IsIntegerStep (component2 v α) R')
    (hfix : ∀ v α, Invariant2 (fun o => X o α) (component2 v α)) (l : List σ) (hl : l.Nodup) (foldStepBound : ℕ)
    (hR : ∀ v, LocalModels.IsIntegerStep ((l.map (component2 v)).foldr (· ⊞₂ ·) 0) foldStepBound) :
    dist ((gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
          (fun v => (l.map (component2 v)).foldr (· ⊞₂ ·) 0) foldStepBound hR).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((l.map fun α => (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
          (fun v => component2 v α) R' (fun v => hIntegerStep v α)).supportFiltration.eval2 ((pt.1 : ℚ), (pt.2 : ℚ))).foldr (· ⊞₂ ·) 0) ≤
      10 * k * l.length := by
  have hPtNeZero : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have hg := hAdmissiblePt.1
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  induction l generalizing foldStepBound with
  | nil =>
    have h0 := genericFiber_zero (w := w) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν) foldStepBound hR hPtNeZero
    simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, mul_zero]
    rw [h0, dist_self]
  | cons a l ih =>
    obtain ⟨hHeadNotMem, hl'⟩ := List.nodup_cons.1 hl
    have hy' : ∀ v, LocalModels.IsIntegerStep ((l.map (component2 v)).foldr (· ⊞₂ ·) 0) (l.length * R') :=
      fun v => isIntegerStep_foldr_box l (hIntegerStep v)
    have hs : ∀ v, LocalModels.IsIntegerStep (component2 v a ⊞₂ (l.map (component2 v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') :=
      fun v => (hIntegerStep v a).box (hy' v)
    have hUniformSplit : Uniform2 (pair2 (fun o => X o a) fun o => fun j : {j // j ≠ a} => X o j) := by
      have := nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.piSplitAt a Γ')) X hX
      exact this
    have hX' : ∀ v, Invariant2 (fun o => fun j : {j // j ≠ a} => X o j) ((l.map (component2 v)).foldr (· ⊞₂ ·) 0) := by
      intro v
      refine fixedByStabilizer_foldr_box _ l fun β hβ => (hfix v β).mono ?_
      have hBetaNeA : β ≠ a := fun h => hHeadNotMem (h ▸ hβ)
      intro o o' h
      exact congrFun h ⟨β, hBetaNeA⟩
    have hFoldEstimate := dist_genericFiber_box_le hν hAdmissiblePt hUniformSplit (fun v => hIntegerStep v a) hy' hs (fun v => hfix v a) hX'
    set q : ℚ × ℚ := ((pt.1 : ℚ), (pt.2 : ℚ)) with hq
    set F : σ → w.A.M.F := fun α => (gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v))
      (pairwise_chart_det_ne_zero hν) (fun v => component2 v α) R' (fun v => hIntegerStep v α)).supportFiltration.eval2 q with hF
    set D1 := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
      (fun v => ((a :: l).map (component2 v)).foldr (· ⊞₂ ·) 0) foldStepBound hR with hD1
    set D2 := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
      (fun v => component2 v a ⊞₂ (l.map (component2 v)).foldr (· ⊞₂ ·) 0) (R' + l.length * R') hs with hD2Def
    set tailData := gradedDataOfIntegralMatrices (fun v => chartMatrix (ν v)) (fun v => det_chart_matrix (ν v)) (pairwise_chart_det_ne_zero hν)
      (fun v => (l.map (component2 v)).foldr (· ⊞₂ ·) 0) (l.length * R') hy' with hDLower
    have hGEq4 : D1.g = D2.g := by rw [hD1, hD2Def]; rfl
    have hZEq : ∀ v, D1.z v = D2.z v := fun v => by rw [hD1, hD2Def]; rfl
    have e0 : dist (D1.supportFiltration.eval2 q) (D2.supportFiltration.eval2 q) ≤ 0 := by
      refine (LocalModels.dist_supportFiltration_eval_le D1 D2 hGEq4 q hPtNeZero).trans (le_of_eq ?_)
      simp only [hZEq, dist_self, Finset.sum_const_zero]
    have e1 : dist (tailData.supportFiltration.eval2 q) ((l.map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * l.length := ih hl' (l.length * R') hy'
    have e2 := MetricCone.dist_box_eq_of_compatible (F a) (tailData.supportFiltration.eval2 q) (F a) ((l.map F).foldr (· ⊞₂ ·) 0)
    rw [dist_self, zero_add] at e2
    have hFiberDistLeTenK : dist (D2.supportFiltration.eval2 q) (F a ⊞₂ tailData.supportFiltration.eval2 q) ≤ 10 * k := hFoldEstimate
    show dist (D1.supportFiltration.eval2 q) (((a :: l).map F).foldr (· ⊞₂ ·) 0) ≤ 10 * k * ((a :: l).length : ℕ)
    simp only [List.map_cons, List.foldr_cons, List.length_cons]
    have := (dist_triangle4 (D1.supportFiltration.eval2 q) (D2.supportFiltration.eval2 q) (F a ⊞₂ tailData.supportFiltration.eval2 q)
      (F a ⊞₂ (l.map F).foldr (· ⊞₂ ·) 0)).trans (add_le_add (add_le_add e0 hFiberDistLeTenK) (e2.trans e1))
    refine this.trans (le_of_eq ?_)
    push_cast
    ring

end ZetaTheory.ChartLift2.StackAux
