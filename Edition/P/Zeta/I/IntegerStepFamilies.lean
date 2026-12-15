/- Reading edition
Studies filtrations with integer steps and bounded radius. Normalization fixes them,
nondegeneracy passes to subfamilies, generic fibers are independent of the radius, and
scalar multiples commute with centered box sums.
-/

module

public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.G.GenericFiberBinaryBoxAdditivity
public import P.Zeta.I.IntegerStepConvolution
import P.ZeroEstimates.L.LinearFormJetHeightBounds
import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals
import P.Auxiliary.B.BoxSumAndMonotoneReparametrization
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.Auxiliary.C.ConeMetricInnerProductLemmas
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.R.RationalFiniteDegreeElements
import P.PrimeCoordinates.C.ChartFiberPointProperties
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.PrimeCoordinates.P.ProjectiveChartInterpolation
import P.Auxiliary.E.EquivariantModelPermutationAction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IntegerStepFamilies

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone Locality
open TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem is_integer_step_mono4 {K : Type} [Field K] {M : FiniteRankModel K} {y : M.F} {ρ R : ℕ} (h : LocalModels.IsIntegerStep y ρ)
    (hρ : ρ ≤ R) : LocalModels.IsIntegerStep y R := by
  obtain ⟨h1, h2, h3⟩ := h
  have hR : (ρ : ℝ) ≤ R := by exact_mod_cast hρ
  refine ⟨h1, ?_, ?_⟩
  · apply top_unique
    rw [← h2]
    exact y.anti (by linarith)
  · apply le_bot_iff.mp
    rw [← h3]
    exact y.anti (by linarith)

theorem normalizeTrunc_eq_self {K : Type} [Field K] {M : FiniteRankModel K} {y : M.F} {R : ℕ} (h : LocalModels.IsIntegerStep y R) :
    LocalModels.normalizeTrunc R y = y := by
  unfold LocalModels.normalizeTrunc
  rw [EffectiveMixedShimuraModelForm.FiltrationApproximation.truncate_eq_self h]
  apply Filtration2.ext
  funext a
  rw [Filtration2.step_discretize]
  simp only [zero_add, sub_zero, div_one, one_mul]
  exact (h.1 a).symm

theorem is_integer_step_foldr_box {K : Type} [Field K] {M : FiniteRankModel K} {ι : Type} (u : ι → M.F) {R : ℕ}
    (hu : ∀ i, LocalModels.IsIntegerStep (u i) R) (l : List ι) :
    LocalModels.IsIntegerStep ((l.map u).foldr (· ⊞₂ ·) 0) (l.length * R) := by
  induction l with
  | nil => simpa using GenericFiberSampling.isIntegerStep_zero
  | cons a l ih =>
    have h := is_integer_step_box (hu a) ih
    have e : (a :: l).length * R = R + l.length * R := by
      rw [List.length_cons]
      ring
    rw [e]
    exact h

theorem fixed_by_stabilizer_normalize_trunc_smul {Γ : Type} {Z : SampleDomain → Γ} {y : w.A.M.F} (h : Invariant2 Z y) (t : ℝ≥0) (R : ℕ) :
    Invariant2 Z (LocalModels.normalizeTrunc R (t • y)) := by
  intro g hg
  have e : g • LocalModels.normalizeTrunc R (t • y) = LocalModels.normalizeTrunc R (g • (t • y)) := by
    rw [EquivariantModel.smul_eq_actOn, EquivariantModel.smul_eq_actOn]
    exact FibreLimits.normalizeTrunc_hom_map (w.A.act.hom g) (w.A.hActDim g Unit) R (t • y)
  rw [e, smul_comm g t y, h g hg]

theorem fixed_by_stabilizer_foldr_box3 {ι Γ : Type} (Z : SampleDomain → Γ) (u : ι → w.A.M.F) (l : List ι) (h : ∀ i ∈ l, Invariant2 Z (u i)) :
    Invariant2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  intro g hg
  induction l with
  | nil => exact action_zero g
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [smul_box2, h a List.mem_cons_self g hg, ih fun i hi => h i (List.mem_cons_of_mem a hi)]

theorem nondegenerate_pair_subtype {σ : Type} [Fintype σ] [DecidableEq σ] {Γ' : σ → Type} [∀ α, Fintype (Γ' α)]
    (A : ∀ α, SampleDomain → Γ' α) (hA : Uniform2 fun ω α => A α ω) (p : σ → Prop) [DecidablePred p] [Fintype {β // p β}] (a : σ)
    (ha : ¬ p a) : Uniform2 (pair2 (A a) fun ω (β : {β // p β}) => A β ω) := by
  have hpi := (nondegenerate_family_iff (E := A)).mp hA
  have h2 := nondegenerate_comp_equiv hA (Equiv.piEquivPiSubtypeProd p Γ')
  have h3 : Uniform2 (pair2 (fun ω (β : {β // p β}) => A β ω) fun ω (β : {β // ¬ p β}) => A β ω) := h2
  obtain ⟨hMeas, -, hI⟩ := nondegenerate_pair_iff.mp h3
  have hI' : Indep (A a) fun ω (β : {β // p β}) => A β ω := by
    refine (hI.mono (factors_through_self _) ?_).symm
    intro ω ω' h
    exact congrFun h ⟨a, ha⟩
  exact nondegenerate_pair_iff.mpr ⟨hpi.1 a, hMeas, hI'⟩

theorem genericFiber_independent_of_radius {k : ℕ} (mappedLift : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (hDetOne5 : ∀ v, (mappedLift v).det = 1)
    (hap : Pairwise fun v v' => mappedLift v 0 0 * mappedLift v' 0 1 - mappedLift v 0 1 * mappedLift v' 0 0 ≠ 0) (y : Fin k → w.A.M.F)
    (R₁ R₂ : ℕ) (h₁ : ∀ v, LocalModels.IsIntegerStep (y v) R₁) (h₂ : ∀ v, LocalModels.IsIntegerStep (y v) R₂) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R₁ h₁).supportFiltration.eval2 p = (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R₂ h₂).supportFiltration.eval2 p := by
  have hd := LocalModels.dist_supportFiltration_eval_le (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R₁ h₁) (gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R₂ h₂) rfl p hp
  have h0 : ∑ v, dist ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R₁ h₁).z v) ((gradedDataOfIntegralMatrices mappedLift hDetOne5 hap y R₂ h₂).z v) = 0 :=
    Finset.sum_eq_zero fun v _ => by
      show dist (y v) (y v) = 0
      exact dist_self _
  exact dist_le_zero.mp (hd.trans h0.le)

theorem centered_box {L : Type*} [CompleteValuedLattice L] (x y : Filtration2 L) : (x ⊞₂ y).center2 = x.center2 ⊞₂ y.center2 := by
  unfold Filtration2.center2
  rw [Filtration2.box_translate_left, box_comm x (y.translate2 (-y.mean2)), Filtration2.box_translate_left, Filtration2.translate2_translate2,
    Filtration2.degree_box, box_comm y x]
  congr 1
  ring

theorem foldr_smul_centered {ι : Type} (c : ℝ≥0) (f : ι → w.A.M.F) (l : List ι) :
    (l.map fun i => c • (f i).center2).foldr (· ⊞₂ ·) 0 = c • ((l.map f).foldr (· ⊞₂ ·) 0).center2 := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.foldr_nil]
    rw [Filtration2.truncation_zero, MetricCone.smul_zero2]
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih, centered_box, MetricCone.smul_box]

end ZetaTheory.IntegerStepFamilies
