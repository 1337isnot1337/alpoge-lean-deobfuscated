/- Reading edition
Proves attainment, homogeneity, subadditivity, group invariance, and lower semicontinuity
of the infimal height functional, along with contraction, convergence, and bounded-union
density for the truncation operator.
-/

module

public import P.Auxiliary.C.ConeAndPrimeWeightedCATZeroModels
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.C.ConeNormalizationGrowthEstimates
import P.Auxiliary.U.UltralimitRepresentatives

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone UltralimitRepresentation
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)
private theorem ht_set_nonempty (x : S.X) : {r | ∃ y, S.DegreeCompatible y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.rep_spec2 x, rfl⟩
private theorem ht_set_nonneg (x : S.X) : ∀ r ∈ {r | ∃ y, S.DegreeCompatible y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (IsAdmissibleExtension.tendsto_height_and_nonneg h.1).2

theorem D_le_ht {x : S.X} {y} (h : S.DegreeCompatible y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.ht_set_nonneg x⟩ ⟨y, h, rfl⟩
theorem exists_rep_ht_eq_D (x : S.X) : ∃ y, S.DegreeCompatible y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := exists_rep_ht_le_of_approx (S.rep_spec2 x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.ht_set_nonempty x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.D_le_ht rep)⟩
theorem exists_integerStep_rep_ht_eq_D {a : ℝ≥0} {x : S.X} (hx : x ∈ S.boundedStepPoints a) :
    ∃ y, S.DegreeCompatible y x.1 ∧ S.ht y = S.D x ∧ ∀ i, LocalModels.IsIntegerStep (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨y', hStep18, le, hApproxEstimate⟩ := exists_truncated_rep rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (FiltrationApproximation.ceil_add_isBigO_J_tenth (fun i => by positivity) ((FiltrationApproximation.lambda_isBigO_J_tenth S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', hStep18, (le.trans_eq least).antisymm (S.D_le_ht hStep18), hApproxEstimate⟩
theorem D_nonneg (x : S.X) : 0 ≤ S.D x := le_csInf (S.ht_set_nonempty x) (S.ht_set_nonneg x)
private theorem D_smul_le (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨y', hStep18, le, -⟩ := rep.smul t
  exact (S.D_le_ht (x := t • x) hStep18).trans (least ▸ le)
theorem D_smul_translate (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.D_smul_le t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.D_nonneg _
  · have back := S.D_smul_le t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem D_act_le (g : ProjectiveVarieties2) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D x
  exact (S.D_le_ht (x := g • x) (rep.modularAction g).1).trans_eq ((rep.modularAction g).2.trans least)
theorem D_act_eq (g : ProjectiveVarieties2) (x : S.X) : S.D (g • x) = S.D x :=
  (S.D_act_le g x).antisymm (by simpa only [inv_smul_smul] using S.D_act_le g⁻¹ (g • x))
theorem height_box_le_add (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨y', hStep18, hRepValEq⟩ := S.exists_rep_ht_eq_D z
  exact (S.D_le_ht (x := x ⊞ z) (rep.box hStep18).1).trans (least ▸ hRepValEq ▸ (rep.box hStep18).2)
theorem lowerSemicontinuous_D : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := exists_rep_ht_le_of_approx (S.rep_spec2 x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.D_le_ht rep).trans le
theorem D_truncate_le2 (a : ℝ≥0) (x : S.X) : S.D (S.truncate2 a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨y', hStep18, le, -⟩ := rep.truncate2 a
  exact (S.D_le_ht (x := S.truncate2 a x) hStep18).trans (le.trans_eq least)
theorem norm_truncate_le (a : ℝ≥0) (x : S.X) : norm2 (S.truncate2 a x) ≤ norm2 x := by
  have short := (lipschitz_truncation_limit S a).dist_le_mul x.1 0
  rwa [truncation_limit_fixed zero_represents_zero (.of_forall fun _ => FiltrationApproximation.centered_truncate_zero_bounded _), NNReal.coe_one, one_mul] at short
theorem tendsto_truncate2 (x : S.X) : Tendsto (fun a => S.truncate2 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitz_truncation_limit S a').dist_le_mul x.1 x'
  rw [truncation_limit_fixed_of_le ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.truncateCone a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.truncateCone a' x.1) x.1 x']
theorem dense_iUnion_bounded : Dense (⋃ a, S.boundedStepPoints a) := fun x =>
  mem_closure_of_tendsto (S.tendsto_truncate2 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.truncate_mem_boundedStepSet a x.1 x.2⟩)
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
