/- Reading edition
Forms the ultralimit of a sequence of target data rescaled by 1/λ, transporting the group
action isometrically and defining a 1-Lipschitz limit projection and a limit pairing as
ultralimits of normalised pairings.
-/

module

public import P.Auxiliary.C.ConeAndPrimeWeightedCATZeroModels
public import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.C.ConeNormalizationGrowthEstimates

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ProductConeConstruction
open FiltrationApproximation

structure admissibleDefect (A : ArithmeticModel) : Type 1 where
  P : Type
  [metricSpace3 : MetricSpace P]
  [completeCAT : CompleteCATZeroSpace P]
  [action2 : MulAction finiteRenamingGroup P]
  [isometricSMul : IsIsometricSMul finiteRenamingGroup P]
  o : P
  fixesBase : ∀ g : finiteRenamingGroup, g • o = o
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

theorem proj_zero2 : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.busemann, Filtration2.truncation_zero, MetricCone.normOf_zero])

theorem busemann_zero_left (p : T.P) : T.b 0 p = 0 := by simpa using h.busemann_smul_shift 0 0 p

theorem abs_pairing_sub_le (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.abs_pairing_sub_le_of_volume_zero y y' p T.o
  have h₂ := h.abs_pairing_sub_le_of_volume_zero y' y p T.o
  have h₃ := h.abs_pairing_sub_le_of_volume_zero y' 0 p q
  have h₄ := h.abs_pairing_sub_le_of_volume_zero y' 0 q p
  simp only [h.slopeAtBase, h.busemann_zero_left] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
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
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).fixesBase (g i), dist_smul]
def FrameReduction.modularAction (g : ProjectiveVarieties2) (p : FrameReduction S T) : FrameReduction S T := ⟨fun i => g i • p.val i, p.smul_bounded g⟩
def FrameReduction.base_proof : FrameReduction S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem exists_smul_lift (g : ProjectiveVarieties2) : ∃ F : HasTaggedMatrixLimit S T → HasTaggedMatrixLimit S T, ∀ p : FrameReduction S T, F (MetricUltralimit.mk p) = MetricUltralimit.mk (p.modularAction g) :=
  (MetricUltralimit.exists_hom_of_kernel_preserving (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (FrameReduction.base_proof.smul_bounded g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def limitSmul (g : ProjectiveVarieties2) : HasTaggedMatrixLimit S T → HasTaggedMatrixLimit S T := (exists_smul_lift g).choose
theorem limitSmul_mk (g : ProjectiveVarieties2) (p : FrameReduction S T) : limitSmul g (MetricUltralimit.mk p) = MetricUltralimit.mk (p.modularAction g) := (exists_smul_lift g).choose_spec p
theorem limitSmul_one (p : HasTaggedMatrixLimit S T) : limitSmul 1 p = p := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  exact (limitSmul_mk 1 p).trans (MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => one_smul _ (p.val i)))
theorem limitSmul_mul (g h : ProjectiveVarieties2) (p : HasTaggedMatrixLimit S T) : limitSmul (g * h) p = limitSmul g (limitSmul h p) := by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  rw [limitSmul_mk, limitSmul_mk, limitSmul_mk]
  exact MetricUltralimit.mk_eq_of_eventually_eq (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem isometry_limitSmul (g : ProjectiveVarieties2) : Isometry (limitSmul g : HasTaggedMatrixLimit S T → HasTaggedMatrixLimit S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := MetricUltralimit.mk_surjective2 p
  obtain ⟨q, rfl⟩ := MetricUltralimit.mk_surjective2 q
  rw [limitSmul_mk, limitSmul_mk, MetricUltralimit.dist_mk_mk, MetricUltralimit.dist_mk_mk]
  simp only [FrameReduction.modularAction, dist_smul]
instance : MulAction ProjectiveVarieties2 (HasTaggedMatrixLimit S T) where
  smul := limitSmul
  one_smul := limitSmul_one
  mul_smul := limitSmul_mul
instance : IsIsometricSMul ProjectiveVarieties2 (HasTaggedMatrixLimit S T) := ⟨isometry_limitSmul⟩
theorem smul_mk2 (g : ProjectiveVarieties2) (p : FrameReduction S T) : g • MetricUltralimit.mk p = MetricUltralimit.mk (p.modularAction g) := limitSmul_mk g p

def limitPairing (x : S.ambientCone) (p : HasTaggedMatrixLimit S T) : ℝ := exists_ultrafilter_limit R.U fun i =>
  (T i).b ((MetricUltralimit.mk_surjective2 x).choose.val i) ((MetricUltralimit.mk_surjective2 p).choose.val i) / (S.lam i : ℝ) ^ 2

private theorem div_lam_sq_le {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [abs_inv_lambda_mul, abs_inv_lambda_mul, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).BoxEstimates)
include H

theorem exists_limitProj : ∃ F : S.ambientCone → HasTaggedMatrixLimit S T, LipschitzWith 1 F ∧
    (∀ y : ScaledSeqSpace S, ∃ p : FrameReduction S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : ScaledSeqSpace S) (p : FrameReduction S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (MetricUltralimit.mk y) = MetricUltralimit.mk p :=
  MetricUltralimit.exists_lipschitz_map_of_scaled_bound (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.dist_le3 a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.proj_zero2, dist_self, mul_zero]⟩
def limitProj : S.ambientCone → HasTaggedMatrixLimit S T := (exists_limitProj H).choose
theorem proj_seq_bounded (y : ScaledSeqSpace S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (exists_limitProj H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def projSeq (y : ScaledSeqSpace S) : FrameReduction S T := ⟨fun i => (T i).ν (y.val i), proj_seq_bounded H y⟩
theorem limitProj_mk (y : ScaledSeqSpace S) : limitProj H (MetricUltralimit.mk y) = MetricUltralimit.mk (projSeq H y) :=
  (exists_limitProj H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem limitProj_zero : limitProj H 0 = MetricUltralimit.mk FrameReduction.base_proof :=
  (exists_limitProj H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.proj_zero2.symm)

theorem tendsto_limitPairing (y : ScaledSeqSpace S) (q : FrameReduction S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (limitPairing (MetricUltralimit.mk y) (MetricUltralimit.mk q))) := by
  set y' := (MetricUltralimit.mk_surjective2 (MetricUltralimit.mk y)).choose
  set q' := (MetricUltralimit.mk_surjective2 (MetricUltralimit.mk q)).choose
  have hMkEq : MetricUltralimit.mk y' = MetricUltralimit.mk y := (MetricUltralimit.mk_surjective2 (MetricUltralimit.mk y)).choose_spec
  have eq : MetricUltralimit.mk q' = MetricUltralimit.mk q := (MetricUltralimit.mk_surjective2 (MetricUltralimit.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (limitPairing (MetricUltralimit.mk y) (MetricUltralimit.mk q))) := by
    refine tendsto_ultrafilterLimit_of_bounded R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (div_lam_sq_le i (hi.abs_busemann_le _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((MetricUltralimit.mk_eq_iff_scaled_dist_tendsto_zero.1 hMkEq).mul (MetricUltralimit.tendsto_dist_ultraproduct q' FrameReduction.base_proof)).add
    ((MetricUltralimit.tendsto_scaled_norm y).mul (MetricUltralimit.mk_eq_iff_scaled_dist_tendsto_zero.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.abs_pairing_sub_le _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (div_lam_sq_le i le_rfl) (div_lam_sq_le i le_rfl)

def limitCone : S.CATZeroModel := { B := HasTaggedMatrixLimit S T, ν := fun x => limitProj H x.1, busemannSlope := fun x => limitPairing x.1 }

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ProductConeConstruction
