/- Reading edition
Defines per-index CAT(0) targets with fixed origin, projection and Busemann-type pairing,
then builds their rescaled ultralimit with induced group action, limiting projection and
limiting pairing to form a cone model.
-/

module

public import P.Auxiliary.P.PointSpaceCatZeroModelAxioms
public import P.Auxiliary.C.CenteredFiltrationDistanceSplitting
import P.Auxiliary.B.BoundedStepProfilesAndIntegrals
import P.Auxiliary.L.LambdaScaleAsymptotics

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.weightData2
open FiltrationApproximation

structure admissibleDefect (A : ArithmeticModel) : Type 1 where
  P : Type
  [metricSpace3 : MetricSpace P]
  [completeCAT : CompleteCATZeroSpace P]
  [action2 : MulAction finiteRenamingGroup P]
  [isometricSMul : IsIsometricSMul finiteRenamingGroup P]
  o : P
  smul_origin : ∀ g : finiteRenamingGroup, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] admissibleDefect.metricSpace3 admissibleDefect.completeCAT admissibleDefect.action2 admissibleDefect.isometricSMul

structure admissibleDefect.BoxEstimates {A : ArithmeticModel} (T : admissibleDefect A) : Prop where
  actOn : ∀ (g : finiteRenamingGroup) y, T.ν (g • y) = g • T.ν y
  dist_le3 : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  busemann : ∀ y, dist (T.ν y) T.o = MetricCone.norm2 y.center2
  busemann_regular : ∀ y, CompleteCATZeroSpace.isGeodesicConcave (T.b y)
  slopeAtBase : ∀ y, T.b y T.o = 0
  busemann_smul_shift : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  pairing3 : ∀ (g : finiteRenamingGroup) y p, T.b (g • y) (g • p) = T.b y p
  abs_pairing_sub_le_of_volume_zero : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  gramLe : ∀ y z, MetricCone.pairing2 y.center2 z.center2 ≤ T.b y (T.ν z)
  dist_sq_le : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + MetricCone.norm2 y ^ 2 - 2 * T.b y p

namespace admissibleDefect.BoxEstimates
variable {A : ArithmeticModel} {T : admissibleDefect A} (h : T.BoxEstimates)
include h

theorem proj_zero2 : T.ν 0 = T.o := by
  have e := h.dist_sq_le 0 T.o
  simp only [dist_self, h.slopeAtBase, MetricCone.normOf_zero] at e
  exact (dist_eq_zero.1 (by nlinarith [dist_nonneg (x := T.o) (y := T.ν 0)])).symm

theorem busemann_zero_left (p : T.P) : T.b 0 p = 0 := by
  simpa [MetricCone.zero_smul2] using h.busemann_smul_shift 0 0 p

theorem abs_pairing_sub_le (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have e₁ := h.abs_pairing_sub_le_of_volume_zero y y' p T.o
  have e₂ := h.abs_pairing_sub_le_of_volume_zero y' y p T.o
  have e₃ := h.abs_pairing_sub_le_of_volume_zero y' 0 p q
  have e₄ := h.abs_pairing_sub_le_of_volume_zero y' 0 q p
  simp only [h.slopeAtBase, h.busemann_zero_left, sub_zero, dist_comm y' y, dist_comm q p] at e₁ e₂ e₃ e₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem abs_busemann_le (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.busemann_zero_left] using h.abs_pairing_sub_le y 0 p p

end admissibleDefect.BoxEstimates

variable {R : GrowthScale} (S : FinitePlace2 R) (T : ℕ → admissibleDefect S.A)

abbrev ScaledSeqSpace := BoundedUltralimitFamily R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev FrameReduction := BoundedUltralimitFamily R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev HasTaggedMatrixLimit := MetricUltralimit R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}

theorem FrameReduction.smul_bounded (g : ProjectiveVarieties2) (p : FrameReduction S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := p.bdd
  refine ⟨C, hC.mono fun i hi => ?_⟩
  rwa [← (T i).smul_origin (g i), dist_smul]

def FrameReduction.modularAction (g : ProjectiveVarieties2) (p : FrameReduction S T) : FrameReduction S T := ⟨fun i => g i • p.val i, p.smul_bounded g⟩
def FrameReduction.base_proof : FrameReduction S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem exists_smul_lift (g : ProjectiveVarieties2) :
    ∃ F : HasTaggedMatrixLimit S T → HasTaggedMatrixLimit S T, ∀ p : FrameReduction S T, F (MetricUltralimit.mk p) = MetricUltralimit.mk (p.modularAction g) := by
  refine (MetricUltralimit.exists_hom_of_kernel_preserving (fun i (x : (T i).P) => g i • x) 1
    (fun i => (isometry_smul _ (g i)).lipschitzWith) ⟨0, .of_forall fun i => ?_⟩).imp
    fun F hF p => hF.2 p (p.modularAction g) fun _ => rfl
  simp [(T i).smul_origin]

def limitSmul (g : ProjectiveVarieties2) : HasTaggedMatrixLimit S T → HasTaggedMatrixLimit S T := (exists_smul_lift g).choose

theorem limitSmul_mk (g : ProjectiveVarieties2) (p : FrameReduction S T) : limitSmul g (MetricUltralimit.mk p) = MetricUltralimit.mk (p.modularAction g) :=
  (exists_smul_lift g).choose_spec p

theorem limitSmul_one (p : HasTaggedMatrixLimit S T) : limitSmul 1 p = p := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  rw [limitSmul_mk]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => one_smul _ (p.val i))

theorem limitSmul_mul (g h : ProjectiveVarieties2) (p : HasTaggedMatrixLimit S T) : limitSmul (g * h) p = limitSmul g (limitSmul h p) := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  rw [limitSmul_mk, limitSmul_mk, limitSmul_mk]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => mul_smul (g i) (h i) (p.val i))

theorem isometry_limitSmul (g : ProjectiveVarieties2) : Isometry (limitSmul g : HasTaggedMatrixLimit S T → HasTaggedMatrixLimit S T) := by
  refine Isometry.of_dist_eq fun p q => ?_
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 q
  rw [limitSmul_mk, limitSmul_mk, MetricUltralimit.dist_mk_mk, MetricUltralimit.dist_mk_mk]
  congr 1
  funext i
  exact congrArg _ (dist_smul (g i) (p.val i) (q.val i))

instance : MulAction ProjectiveVarieties2 (HasTaggedMatrixLimit S T) where
  smul := limitSmul
  one_smul := limitSmul_one
  mul_smul := limitSmul_mul
instance : IsIsometricSMul ProjectiveVarieties2 (HasTaggedMatrixLimit S T) := ⟨isometry_limitSmul⟩

theorem smul_mk2 (g : ProjectiveVarieties2) (p : FrameReduction S T) : g • MetricUltralimit.mk p = MetricUltralimit.mk (p.modularAction g) := limitSmul_mk g p

def limitPairing (x : S.ambientCone) (p : HasTaggedMatrixLimit S T) : ℝ := exists_ultrafilter_limit R.U fun i =>
  (T i).b ((MetricUltralimit.mk_surjective2 x).choose.val i) ((MetricUltralimit.mk_surjective2 p).choose.val i) /
    (S.lam i : ℝ) ^ 2

private theorem abs_inv_mul_mul_eq_div_sq (i : ℕ) (a c : ℝ) :
    |1 / (S.lam i : ℝ)| * a * (|1 / (S.lam i : ℝ)| * c) = a * c / (S.lam i : ℝ) ^ 2 := by
  rw [mul_mul_mul_comm, ← sq, sq_abs]
  ring

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).BoxEstimates)
include H

theorem exists_limitProj : ∃ F : S.ambientCone → HasTaggedMatrixLimit S T, LipschitzWith 1 F ∧
    (∀ y : ScaledSeqSpace S, ∃ p : FrameReduction S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : ScaledSeqSpace S) (p : FrameReduction S T),
      (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (MetricUltralimit.mk y) = MetricUltralimit.mk p := by
  refine MetricUltralimit.exists_lipschitz_map_of_scaled_bound (fun i => (T i).ν) 1 (H.mono fun i hi a b => ?_)
    ⟨0, H.mono fun i hi => ?_⟩
  · rw [NNReal.coe_one, one_mul]
    exact mul_le_mul_of_nonneg_left (hi.dist_le3 a b) (abs_nonneg _)
  · simp [hi.proj_zero2]

def limitProj : S.ambientCone → HasTaggedMatrixLimit S T := (exists_limitProj H).choose

theorem proj_seq_bounded (y : ScaledSeqSpace S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ),
      |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨C, hC⟩ := y.bdd
  refine ⟨C, (H.and hC).mono fun i hi => le_trans ?_ hi.2⟩
  gcongr
  simpa [hi.1.proj_zero2] using hi.1.dist_le3 (y.val i) 0

def projSeq (y : ScaledSeqSpace S) : FrameReduction S T := ⟨fun i => (T i).ν (y.val i), proj_seq_bounded H y⟩

theorem limitProj_mk (y : ScaledSeqSpace S) : limitProj H (MetricUltralimit.mk y) = MetricUltralimit.mk (projSeq H y) :=
  (exists_limitProj H).choose_spec.2.2 y (projSeq H y) (.of_forall fun _ => rfl)

theorem limitProj_zero : limitProj H 0 = MetricUltralimit.mk FrameReduction.base_proof := by
  rw [show (0 : S.ambientCone) = MetricUltralimit.mk (⟨fun _ => 0, 0, by simp⟩ : ScaledSeqSpace S) from rfl, limitProj_mk]
  exact MetricUltralimit.mk_eq_of_eventually_eq (H.mono fun i hi => hi.proj_zero2)

theorem tendsto_limitPairing (y : ScaledSeqSpace S) (q : FrameReduction S T) :
    Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (limitPairing (MetricUltralimit.mk y) (MetricUltralimit.mk q))) := by
  obtain ⟨hy, hq⟩ := And.intro (MetricUltralimit.mk_surjective2 (MetricUltralimit.mk y : S.ambientCone)).choose_spec
    (MetricUltralimit.mk_surjective2 (MetricUltralimit.mk q : HasTaggedMatrixLimit S T)).choose_spec
  unfold limitPairing
  generalize (MetricUltralimit.mk_surjective2 (MetricUltralimit.mk y : S.ambientCone)).choose = y' at hy ⊢
  generalize (MetricUltralimit.mk_surjective2 (MetricUltralimit.mk q : HasTaggedMatrixLimit S T)).choose = q' at hq ⊢
  let z : ScaledSeqSpace S := ⟨fun _ => 0, 0, by simp⟩
  have hP := ((MetricUltralimit.tendsto_dist_ultraproduct y' z).mul (MetricUltralimit.tendsto_dist_ultraproduct q' FrameReduction.base_proof)).eventually_le_const
    (lt_add_one _)
  have hlim := ((MetricUltralimit.mk_eq_iff_scaled_dist_tendsto_zero.1 hy).mul (MetricUltralimit.tendsto_dist_ultraproduct q' FrameReduction.base_proof)).add
    ((MetricUltralimit.tendsto_dist_ultraproduct y z).mul (MetricUltralimit.mk_eq_iff_scaled_dist_tendsto_zero.1 hq))
  rw [zero_mul, mul_zero, add_zero] at hlim
  refine tendsto_of_tendsto_of_dist
    (tendsto_ultrafilterLimit_of_bounded R.U ((H.and hP).mono fun i hi => le_trans ?_ hi.2))
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) hlim)
  · rw [abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), abs_inv_mul_mul_eq_div_sq]
    exact div_le_div_of_nonneg_right (hi.1.abs_busemann_le _ _) (sq_nonneg _)
  · rw [Real.dist_eq, ← sub_div, abs_div, abs_of_nonneg (sq_nonneg (S.lam i : ℝ)), abs_inv_mul_mul_eq_div_sq,
      abs_inv_mul_mul_eq_div_sq, ← add_div]
    exact div_le_div_of_nonneg_right (hi.abs_pairing_sub_le _ _ _ _) (sq_nonneg _)

def limitCone : S.CATZeroModel := { B := HasTaggedMatrixLimit S T, ν := fun x => limitProj H x.1, busemannSlope := fun x => limitPairing x.1 }

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.weightData2
