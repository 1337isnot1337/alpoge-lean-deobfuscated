/- Reading edition
Builds a graded family from the orbit of a fixed centered vector, shows Gram monotonicity
from distance comparisons along rays, and bounds the squared distance after projecting
onto fixed vectors.
-/

module
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PrimePowerApproximationConditions
import P.Zeta.R.RegularizedFamilyProperties
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {inducedMap : ExtendedGridPoint} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

def orbitGradedFamily {Γ : Type} [Fintype Γ] {V : SampleDomain → Γ} (hV : Uniform2 V) {u : w.A.M.F} (hu : Invariant2 V u)
    (hm : u.mean2 = 0) : StructuralData w Γ where
  Y := orbitExtension V u
  eqv := (orbit_extension_eqv_and_base hV hu).1
  mean := fun E hE => by
    obtain ⟨g, rfl⟩ := Uniform2.conj hV hE
    rw [orbit_extension_apply_smul hu g, (smul_preserves_law_moment (W := w.A.toEquivariantModel) g u).2]
    exact hm
  fix := fun E hE => (orbit_extension_eqv_and_base hV hu).1.perm_apply_eq_of_fixes_torsion hE

theorem gram_le_of_dist_ray_le {u s v : w.A.M.F}
    (h : ∀ t : ℝ≥0, 0 < t → dist s (t • v) ≤ dist u (t • v)) : pairing2 u v ≤ pairing2 s v := by
  by_contra hlt
  push_neg at hlt
  set d := pairing2 u v - pairing2 s v with hd
  have hDPos : 0 < d := by rw [hd]; linarith
  set t : ℝ≥0 := ⟨(norm2 u ^ 2 + 1) / (2 * d), div_nonneg (by positivity) (by linarith)⟩ with ht
  have hTPos : (0 : ℝ) < t := by simp only [ht, NNReal.coe_mk]; exact div_pos (by positivity) (by linarith)
  have h1 := h t (by exact_mod_cast hTPos)
  have h2 : dist s (t • v) ^ 2 ≤ dist u (t • v) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg h1 2
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.dist_sq_eq_norm_sq_sub_inner, MetricCone.inner_smul_right2, MetricCone.inner_smul_right2] at h2
  have h3 : (t : ℝ) * (2 * d) = norm2 u ^ 2 + 1 := by
    show (norm2 u ^ 2 + 1) / (2 * d) * (2 * d) = _
    exact div_mul_cancel₀ _ (mul_pos two_pos hDPos).ne'
  have h4 : 0 ≤ norm2 s ^ 2 := sq_nonneg _
  nlinarith

theorem dist_proj_sq_le3 {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'} (hIndep : Uniform2 fun o => (Z o, X' o))
    {y₀ : StructuralData w (ZMod q × ZMod q')} {y : StructuralData w (ZMod q)} {targetPoint : w.A.M.F} {ε ε' δ : ℝ}
    (hmid : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y fun o => (Z o, X' o)) targetPoint ≤ ε)
    (hy : ∀ v : w.A.M.F, Invariant2 Z v → v.mean2 = 0 → pairing2 targetPoint v ≤ pairing2 (y.Y Z) v + ε' * norm2 v)
    (hxl : norm2 (y.Y Z) ^ 2 - δ ≤ pairing2 (y₀.Y fun o => (Z o, X' o)) (y.Y Z)) :
    dist (stabilizerProj Z (y₀.Y fun o => (Z o, X' o))) (y.Y Z) ^ 2 ≤
      (ε + ε') * norm2 (stabilizerProj Z (y₀.Y fun o => (Z o, X' o))) + δ := by
  set V : SampleDomain → ZMod q × ZMod q' := fun o => (Z o, X' o) with hVDef
  have hV : Uniform2 V := hIndep
  have hp3 := nondegenerate_pair_iff.mp (show Uniform2 (pair2 Z X') from hIndep)
  have hZNondeg : Uniform2 Z := hp3.1
  have hI : Indep Z X' := hp3.2.2
  set x := y₀.Y V with hxDef
  set m := stabilizerProj Z x with hmDef
  set l := y.Y Z with hlDef
  have hx0 : x.mean2 = 0 := y₀.mean V hV
  have hp := subcone_projection_estimates (stabilizer_fixed_closed_subcone Z).1 (stabilizer_fixed_closed_subcone Z).2 x
  have hMFixedByZ : Invariant2 Z m := hp.1
  have hm0 : m.mean2 = 0 := ForwardStep.firstMoment_stabilizerProj_eq_zero (W := w.A.toEquivariantModel) Z hx0
  have hLFixedByZ : Invariant2 Z l := y.fix Z hZNondeg
  have hxm : pairing2 x m = norm2 m ^ 2 := hp.2.1
  have hGramLe2 : pairing2 x l ≤ pairing2 m l := hp.2.2.1 l hLFixedByZ
  have hMFixedByV : Invariant2 V m := hMFixedByZ.mono (fun ω ω' e => congrArg Prod.fst e)
  have htV : ∀ t : ℝ≥0, Invariant2 V (t • m) := fun t => (stabilizer_fixed_closed_subcone V).1.smul t _ hMFixedByV
  have htm : ∀ t : ℝ≥0, (t • m).mean2 = 0 := fun t => by rw [Filtration2.degree_smul, hm0, mul_zero]
  have hinj : Function.Injective fun a : ZMod q × ZMod q' => (a.1, a.2) := fun a b e => by
    simpa using e
  have hYEqSmul : ∀ t : ℝ≥0, (orbitGradedFamily hV (htV t) (htm t)).Y V = t • m := fun t =>
    (orbit_extension_eqv_and_base hV (htV t)).2
  have hMappedYEqSmul : ∀ t : ℝ≥0, (doubleReweightAndCut 2 Prod.fst Prod.snd (orbitGradedFamily hV (htV t) (htm t))).Y V = t • m := by
    intro t
    refine (regularize_Y_eq_of_split 2 hinj (orbitGradedFamily hV (htV t) (htm t)) V hV hI
      ((stabilizer_fixed_closed_subcone Z).1.smul t _ hMFixedByZ) ((stabilizer_fixed_closed_subcone X').1.zero) (htm t) zero_firstMoment ?_).trans (hYEqSmul t)
    rw [hYEqSmul t, MetricCone.box_zero]
  have hDistToSmulLe : ∀ t : ℝ≥0, dist ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V) (t • m) ≤ dist x (t • m) := by
    intro t
    have key : dist ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V)
        ((doubleReweightAndCut 2 Prod.fst Prod.snd (orbitGradedFamily hV (htV t) (htm t))).Y V) ≤
        dist x ((orbitGradedFamily hV (htV t) (htm t)).Y V) := by
      show dist (cut2 w.A.toEquivariantModel 2 ((reweight 2 Prod.snd (reweight 2 Prod.fst y₀)).Y V))
        (cut2 w.A.toEquivariantModel 2 ((reweight 2 Prod.snd (reweight 2 Prod.fst (orbitGradedFamily hV (htV t) (htm t)))).Y V)) ≤ _
      refine (dist_weight_cut_le (((reweight 2 Prod.snd (reweight 2 Prod.fst y₀)).fix V hV).fixed_by_finite_coord_stabilizer hV.1)
        (((reweight 2 Prod.snd (reweight 2 Prod.fst (orbitGradedFamily hV (htV t) (htm t)))).fix V hV).fixed_by_finite_coord_stabilizer hV.1) 2).trans ?_
      show dist ((x ⊞₂ _) ⊞₂ _) (((orbitGradedFamily hV (htV t) (htm t)).Y V ⊞₂ _) ⊞₂ _) ≤ _
      refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
      rw [dist_self, add_zero]
    rwa [hMappedYEqSmul t, hYEqSmul t] at key
  have hGramXLe : pairing2 x m ≤ pairing2 ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V) m :=
    gram_le_of_dist_ray_le (fun t _ => hDistToSmulLe t)
  have hlip : pairing2 m ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V) - pairing2 m targetPoint ≤
      norm2 m * dist ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V) targetPoint := MetricCone.inner_sub_le_norm_mul_dist _ _ _
  have hNormMulDistLe : norm2 m * dist ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V) targetPoint ≤ norm2 m * ε :=
    mul_le_mul_of_nonneg_left hmid (MetricCone.normOf_nonneg m)
  have hGramLeAddError : pairing2 targetPoint m ≤ pairing2 l m + ε' * norm2 m := hy m hMFixedByZ hm0
  have hd := MetricCone.dist_sq_eq_norm_sq_sub_inner m l
  rw [MetricCone.inner_comm m ((doubleReweightAndCut 2 Prod.fst Prod.snd y₀).Y V), MetricCone.inner_comm m targetPoint] at hlip
  rw [MetricCone.inner_comm l m] at hGramLeAddError
  nlinarith

end ZetaTheory.BlockIndex3.ProductInterpolation.MixingStep
