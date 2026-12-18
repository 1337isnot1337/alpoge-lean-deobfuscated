/- Reading edition
Builds GradedSLTwoRepresentation from bounded SL2GradedModel via finite unipotent sums
and extends it to RatFuncSL2Representation when K is infinite. Computes 2n-scaled steps,
box-sum membership for invariant y.step a, and firstMoment = 0 on pointFiltration.
-/

module

public import P.PrimeCoordinates.R.RationalSLTwoSectionTransport
public import P.PrimeCoordinates.P.PolynomialTensorsAndSaturatedFamilies
public import P.PrimeCoordinates.G.GradedSLTwoProjectiveFiltrations
import P.Auxiliary.F.FiltrationBoxSumAndFirstMoments
import P.Auxiliary.F.FiltrationRelativeIntegralBounds

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RationalSections
open LocalModels MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {m : ℕ}

theorem stab_iff_unitSubmodule {f : M.toSubmoduleModel.endomorphismAlgebra} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ toSubmodule2 T, f.1 x ∈ toSubmodule2 T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h => by rintro _ ⟨x, hx, rfl⟩; exact h (x ()) hx⟩
theorem mem_to_submodule_map_iff {f : M.toSubmoduleModel.endomorphismAlgebra} {T : M.Sub Unit} {y : M.W} :
    y ∈ toSubmodule2 (T.mapEnd f) ↔ ∃ x ∈ toSubmodule2 T, f.1 x = y :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨fun _ => x, hx, funext fun _ => e⟩⟩

section Cells
variable {G : IntegerGrading M}
theorem proj_eq_zero_of_notMem_Ico (hG : G.boundedStepSet m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem diagComb_eq_sum_Ico (hG : G.boundedStepSet m) (f : ℤ → K) : G.diagonal f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i := by
  refine G.ext_mul_proj fun j => ?_
  rw [G.diagonal_mul_proj, Finset.sum_mul, Finset.sum_eq_single j, smul_mul_assoc, G.idem]
  · intro i _ hi
    rw [smul_mul_assoc, G.orthogonal_proj i j hi, _root_.smul_zero]
  · intro hj
    rw [proj_eq_zero_of_notMem_Ico hG hj, mul_zero]
theorem sum_Ico_proj_apply (hG : G.boundedStepSet m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  have h := congrArg (fun f : M.toSubmoduleModel.endomorphismAlgebra => f.1 x) ((diagComb_eq_sum_Ico hG 1).symm.trans G.diagonal_one2)
  simpa [LinearMap.sum_apply] using h
theorem proj_mem_upper_filtration (i : ℤ) (x : M.W) : (G.π i).1 x ∈ toSubmodule2 (G.upperTail i) :=
  toSubmodule_mono (le_iSup₂ (f := fun l (_ : l ≥ i) => endoRange (G.π l)) i le_rfl) (mem_to_submodule_map_iff.2 ⟨x, trivial, rfl⟩)
theorem proj_apply_eq_zero_of_mem_upperTail {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ toSubmodule2 (G.upperTail j)) : (G.π i).1 x = 0 := by
  have : (G.upperTail j).mapEnd (G.π i) ≤ ⊥ := by
    rw [G.endoMap_upperTail]
    refine iSup₂_le fun l hl => le_of_to_submodule_le fun y hy => ?_
    obtain ⟨y', -, rfl⟩ := mem_to_submodule_map_iff.1 hy
    rw [G.orthogonal_proj i l (by omega)]
    exact zero_mem _
  exact congrFun (show (fun _ : Unit => (G.π i).1 x) = 0 from toSubmodule_mono this (mem_to_submodule_map_iff.2 ⟨x, hx, rfl⟩)) ()
theorem two_mul_smul_filtration_step {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.filtration).step a = G.upperTail ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [Filtration2.smul_step_of_ne_zero (by positivity)]
  push_cast
  rfl
theorem proj_mem_scaled_filtration_step (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ toSubmodule2 ((((2 * n : ℕ) : ℝ≥0) • G.filtration).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Filtration2.zero_step, mem_to_submodule_iff_const_mem]
  · have : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [two_mul_smul_filtration_step hn, this, Int.ceil_intCast]
    exact proj_mem_upper_filtration i x
theorem le_of_mem_scaled_filtration_step {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ toSubmodule2 ((((2 * n : ℕ) : ℝ≥0) • G.filtration).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  by_contra! ha
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.cast_zero, zero_mul, mul_zero, MetricCone.zero_smul2] at ha hx
    rw [Filtration2.zero_step, ite_eq_right ha.not_ge] at hx
    exact hi (by rw [show x = 0 from congrFun (show (fun _ : Unit => x) = 0 from hx) (), map_zero])
  · rw [two_mul_smul_filtration_step hn] at hx
    refine hi (proj_apply_eq_zero_of_mem_upperTail (Int.lt_ceil.2 ?_) hx)
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
    linarith
end Cells

section Pre
variable {S : GradedSL2Data M} (hS : S.toIntegerGrading.boundedStepSet m)
include hS
theorem u_eq_sum_pow_smul (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toIntegerGrading.ext_mul_proj fun j => S.toIntegerGrading.ext_proj_mul fun i => ?_
  have off (l : ℕ) (h : i + l ≠ j) : S.π i * (α ^ l • S.U l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← mul_assoc, S.proj_mul_U, mul_assoc, S.orthogonal_proj _ _ h, mul_zero, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge j i with h | h
  · rw [S.proj_u_proj_zero_of_gt α i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.proj_u_proj_add, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← mul_assoc,
      S.proj_mul_U, mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul]
    · rw [hS (i + l) (.inr (by omega)), mul_zero, mul_zero]
theorem v_eq_sum_V (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toIntegerGrading.ext_mul_proj fun j => S.toIntegerGrading.ext_proj_mul fun i => ?_
  have off (l : ℕ) (h : i ≠ j + l) : S.π i * (β ^ l • S.V l * S.π j) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, ← S.proj_add_mul_V, ← mul_assoc, S.orthogonal_proj _ _ h, zero_mul, _root_.smul_zero]
  rw [Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rcases lt_or_ge i j with h | h
  · rw [S.proj_v_proj_zero_of_lt β i j h, Finset.sum_eq_zero fun l _ => off l (by omega)]
  · obtain ⟨l, rfl⟩ := Int.le.dest h
    rw [S.proj_add_v_proj, Finset.sum_eq_single l (fun l' _ hl => off l' (by omega)), smul_mul_assoc, mul_smul_comm, ← S.proj_add_mul_V,
      ← mul_assoc, S.idem]
    intro hl
    rw [Finset.mem_range] at hl
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero, mul_zero]
    · rw [hS (j + l) (.inr (by omega)), zero_mul]
end Pre

variable (S : SL2GradedModel M)
def toGradedSLTwoRep (hS : S.toIntegerGrading.boundedStepSet m) : GradedSLTwoRepresentation K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toSubmoduleModel.endomorphismAlgebra.val.toRingHom.toMonoidHom).comp S.ρ
  rho_lower_unipotent α := (congrArg Subtype.val ((S.rho_lower_unipotent α).trans (u_eq_sum_pow_smul hS α))).trans (by simp)
  rho_upper_unipotent β := (congrArg Subtype.val ((S.rho_upper_unipotent β).trans (v_eq_sum_V hS β))).trans (by simp)
  rho_diagonal_torus t := (congrArg Subtype.val ((S.rho_diagonal_torus t).trans (diagComb_eq_sum_Ico hS _))).trans (by simp)

theorem exists_ratFuncSL2Rep [Infinite K] (hS : S.toIntegerGrading.boundedStepSet m) : ∃ R : RatFuncSL2Representation K M.W m, R.toGradedSLTwoRepresentation = toGradedSLTwoRep S hS := by
  obtain ⟨ϱ, h₁, h₂, h₃, h₄, h₅⟩ := (toGradedSLTwoRep S hS).exists_baseChange_hom
  exact ⟨⟨toGradedSLTwoRep S hS, fun i => congrArg Subtype.val (S.idem i), fun i j h => congrArg Subtype.val (S.orthogonal_proj i j h),
    fun i hi => congrArg Subtype.val (proj_eq_zero_of_notMem_Ico hS hi), fun i l => congrArg Subtype.val (S.proj_add_mul_V i l),
    ϱ, h₁, h₂, h₃, h₄, h₅⟩, rfl⟩

theorem stable_to_submodule (hS : S.toIntegerGrading.boundedStepSet m) {T : M.Sub Unit} (hT : S.IsStableUnderGradedShifts T) : (toGradedSLTwoRep S hS).IsUnipotentInvariant (toSubmodule2 T) :=
  fun l => ⟨stab_iff_unitSubmodule.1 (hT.2 l).1, stab_iff_unitSubmodule.1 (hT.2 l).2⟩

theorem action_proj_mem_box_step (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.IsStableUnderGradedShifts (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ toSubmodule2 (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      toSubmodule2 ((((2 * n : ℕ) : ℝ≥0) • unitAction (S.ρ g) S.toIntegerGrading.filtration ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  refine toSubmodule_mono (Filtration2.inf_step_le_box_step_add _ _ _ _) ⟨?_, stab_iff_unitSubmodule.1 (S.stab_of_invariant hy g) _ (stab_iff_unitSubmodule.1 (hy.1 i) x hx)⟩
  rw [← unitAction_smul, unitAction_step]
  exact mem_to_submodule_map_iff.2 ⟨_, proj_mem_scaled_filtration_step n i x, rfl⟩

theorem firstMoment_unitAction (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.F) : (unitAction u x).firstMoment = x.firstMoment := by
  rw [unitAction, FiniteRankModel.mapFiltration, Filtration2.firstMoment_map2]
theorem firstMoment_pointFiltration (s : OnePoint K) : (S.pointFiltration s).firstMoment = 0 := by
  have h : S.toIntegerGrading.filtration.firstMoment + S.toIntegerGrading.w'.firstMoment = 0 := by rw [← Filtration2.firstMoment_box, S.toIntegerGrading.isOpposite_filtrations, Filtration2.first_moment_eq_zero2]
  rw [← S.projective_filtration_infty, SL2GradedModel.pointFiltration, firstMoment_unitAction] at h
  rw [SL2GradedModel.pointFiltration, firstMoment_unitAction]
  linarith

end AuxiliaryTheory.PrimeCoordinates.RationalSections
