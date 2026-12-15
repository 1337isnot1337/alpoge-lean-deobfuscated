/- Reading edition
Proves the height functional is attained by a representative, nonnegative, positively
homogeneous, invariant under the group action, subadditive, lower semicontinuous, and
approximated by its truncations, which are dense.
-/

module
public import P.Auxiliary.P.PointSpaceCatZeroModelAxioms
import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3
import P.Auxiliary.L.LambdaScaleAsymptotics
import P.Auxiliary.T.TruncationOfBoundedRepresentatives

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

open MetricCone UltralimitRepresentation
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

theorem D_le_ht {x : S.X} {y} (h : S.DegreeCompatible y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, fun _ ⟨_, h', hr⟩ => hr ▸ (IsAdmissibleExtension.tendsto_height_and_nonneg h'.1).2⟩ ⟨y, h, rfl⟩
theorem exists_rep_ht_eq_D (x : S.X) : ∃ y, S.DegreeCompatible y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, hy, le⟩ := exists_rep_ht_le_of_approx (S.rep_spec2 x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y', hy', rfl⟩, lt⟩ :=
      exists_lt_of_csInf_lt (s := {r | ∃ y, S.DegreeCompatible y x.1 ∧ r = S.ht y})
        ⟨_, S.rep x, S.rep_spec2 x, rfl⟩ (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y', hy', by rwa [dist_self], lt⟩
  exact ⟨y, hy, le_antisymm le (S.D_le_ht hy)⟩
theorem exists_integerStep_rep_ht_eq_D {a : ℝ≥0} {x : S.X} (hx : x ∈ S.boundedStepPoints a) :
    ∃ y, S.DegreeCompatible y x.1 ∧ S.ht y = S.D x ∧ ∀ i, LocalModels.IsIntegerStep (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, hy, hD⟩ := S.exists_rep_ht_eq_D x
  have range := FiltrationApproximation.ceil_add_isBigO_J_tenth (fun i => by positivity)
    ((FiltrationApproximation.lambda_isBigO_J_tenth S).const_mul_left (a : ℝ)) 0
  simp only [add_zero] at range
  obtain ⟨y', hy', le, hYPrimeSpec⟩ := exists_truncated_rep hy range fun ε hε =>
    ⟨a, x.1, hx, by rwa [dist_self], .of_forall fun _ => le_rfl⟩
  exact ⟨y', hy', le_antisymm (le.trans hD.le) (S.D_le_ht hy'), hYPrimeSpec⟩
theorem D_nonneg (x : S.X) : 0 ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.exists_rep_ht_eq_D x
  exact hD ▸ (IsAdmissibleExtension.tendsto_height_and_nonneg hy.1).2
private theorem D_smul_le (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, hy, hD⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨y', hy', le, -⟩ := DegreeCompatible.smul hy t
  exact (S.D_le_ht (x := t • x) hy').trans (le.trans_eq (by rw [hD]))
theorem D_smul_translate (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine le_antisymm (S.D_smul_le t x) ?_
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using S.D_nonneg (0 • x)
  · have back := S.D_smul_le t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    have tpos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    calc (t : ℝ) * S.D x ≤ t * ((t : ℝ)⁻¹ * S.D (t • x)) := by gcongr
      _ = S.D (t • x) := by rw [← mul_assoc, mul_inv_cancel₀ tpos.ne', one_mul]
private theorem D_act_le (g : ProjectiveVarieties2) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨hy', e⟩ := DegreeCompatible.modularAction hy g
  exact (S.D_le_ht (x := g • x) hy').trans (e.trans hD).le
theorem D_act_eq (g : ProjectiveVarieties2) (x : S.X) : S.D (g • x) = S.D x :=
  le_antisymm (S.D_act_le g x) (by simpa using S.D_act_le g⁻¹ (g • x))
theorem height_box_le_add (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, hy, hD⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨y', hy', hD'⟩ := S.exists_rep_ht_eq_D z
  obtain ⟨h, le⟩ := DegreeCompatible.box hy hy'
  exact (S.D_le_ht (x := x ⊞ z) h).trans (le.trans_eq (by rw [hD, hD']))
theorem lowerSemicontinuous_D : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c =>
    isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, hy, le⟩ := exists_rep_ht_le_of_approx (S.rep_spec2 x) (c := c) fun ε hε => by
    obtain ⟨x', hx', controlled_approx_of_same_point⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y', hy', hD⟩ := S.exists_rep_ht_eq_D x'
    exact ⟨x'.1, x'.2, y', hy', controlled_approx_of_same_point, hD.trans_lt (lt_add_of_le_of_pos hx' hε)⟩
  exact (S.D_le_ht hy).trans le
theorem D_truncate_le2 (a : ℝ≥0) (x : S.X) : S.D (S.truncate2 a x) ≤ S.D x := by
  obtain ⟨y, hy, hD⟩ := S.exists_rep_ht_eq_D x
  obtain ⟨y', hy', le, -⟩ := DegreeCompatible.truncate2 hy a
  exact (S.D_le_ht (x := S.truncate2 a x) hy').trans (le.trans hD.le)
theorem norm_truncate_le (a : ℝ≥0) (x : S.X) : norm2 (S.truncate2 a x) ≤ norm2 x := by
  have fix : S.truncateCone a 0 = 0 :=
    truncation_limit_fixed (zero_represents_zero (S := S)) (.of_forall fun _ => FiltrationApproximation.centered_truncate_zero_bounded _)
  have short := (lipschitz_truncation_limit S a).dist_le_mul x.1 0
  rw [fix, NNReal.coe_one, one_mul] at short
  exact short
theorem tendsto_truncate2 (x : S.X) : Tendsto (fun a => S.truncate2 a x) atTop (𝓝 x) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨x', hx', controlled_approx_of_same_point⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  refine ⟨a + 1, fun a' ha' => ?_⟩
  have short := (lipschitz_truncation_limit S a').dist_le_mul x.1 x'
  rw [truncation_limit_fixed_of_le ha ha', NNReal.coe_one, one_mul] at short
  exact (dist_triangle _ x' _).trans_lt
    ((add_lt_add (short.trans_lt controlled_approx_of_same_point) (dist_comm x.1 x' ▸ controlled_approx_of_same_point)).trans_eq (add_halves ε))
theorem dense_iUnion_bounded : Dense (⋃ a, S.boundedStepPoints a) := fun x =>
  mem_closure_of_tendsto (S.tendsto_truncate2 x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.truncate_mem_boundedStepSet a x.1 x.2⟩)
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
