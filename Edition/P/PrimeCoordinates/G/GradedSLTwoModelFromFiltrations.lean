/- Reading edition
Derives a graded SL2 representation from a bounded integer grading and shows weight
projections land in rescaled filtration steps, preserving first moments under unit
actions.
-/

module
public import P.PrimeCoordinates.D.DegreeCompatibleSLTwoActions
public import P.PrimeCoordinates.P.PolynomialCoordinateSectionsTensor
public import P.PrimeCoordinates.S.SL2ModelPointFiltrations
import P.Auxiliary.F.FiltrationAdditionAndFirstMoments
import P.Auxiliary.F.FiniteRangeFiltrationIntegrals

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiberBounds
open LocalModels MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {m : ℕ}

theorem stab_iff_unitSubmodule {f : M.toSubmoduleModel.endomorphismAlgebra} {T : M.Sub Unit} : Stab f T ↔ ∀ x ∈ toSubmodule2 T, f.1 x ∈ toSubmodule2 T := by
  simp only [Stab, SubmoduleModel.Sub.endoMap_le_iff, mem_to_submodule_iff_const_mem]
  exact ⟨fun h x hx => h _ hx, fun h x hx => h (x ()) hx⟩
theorem mem_to_submodule_map_iff {f : M.toSubmoduleModel.endomorphismAlgebra} {T : M.Sub Unit} {y : M.W} :
    y ∈ toSubmodule2 (T.mapEnd f) ↔ ∃ x ∈ toSubmodule2 T, f.1 x = y := by
  rw [mem_to_submodule_iff_const_mem]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨x (), mem_to_submodule_iff_const_mem.2 hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨_, mem_to_submodule_iff_const_mem.1 hx, funext fun _ => e⟩⟩

private theorem apply_mem_range_submodule (f : M.toSubmoduleModel.endomorphismAlgebra) (x : M.W) : f.1 x ∈ toSubmodule2 (endoRange f) :=
  mem_to_submodule_iff_const_mem.2 ⟨fun _ => x, Submodule.mem_top, rfl⟩

section Cells
variable {G : IntegerGrading M}
theorem proj_eq_zero_of_notMem_Ico (hG : G.boundedStepSet m) {i : ℤ} (hi : i ∉ Finset.Ico (-(m : ℤ)) m) : G.π i = 0 :=
  hG i (by rw [Finset.mem_Ico] at hi; omega)
theorem diagComb_eq_sum_Ico (hG : G.boundedStepSet m) (f : ℤ → K) : G.subst_computed_inputs f = ∑ i ∈ Finset.Ico (-(m : ℤ)) m, f i • G.π i :=
  G.ext_mul_proj fun j => by
    simp only [IntegerGrading.diagonal_mul_proj, Finset.sum_mul, smul_mul_assoc, IntegerGrading.proj_mul_proj, smul_ite, _root_.smul_zero,
      Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [proj_eq_zero_of_notMem_Ico hG h, _root_.smul_zero]
theorem sum_Ico_proj_apply (hG : G.boundedStepSet m) (x : M.W) : ∑ i ∈ Finset.Ico (-(m : ℤ)) m, (G.π i).1 x = x := by
  simpa using congrArg (fun f : M.toSubmoduleModel.endomorphismAlgebra => f.1 x) ((diagComb_eq_sum_Ico hG 1).symm.trans G.diagonal_one2)
theorem proj_mem_upper_filtration (i : ℤ) (x : M.W) : (G.π i).1 x ∈ toSubmodule2 (G.upperTail i) := toSubmodule_mono (G.range_proj_le_upperTail le_rfl) (apply_mem_range_submodule _ x)
theorem proj_apply_eq_zero_of_mem_upperTail {i j : ℤ} (h : i < j) {x : M.W} (hx : x ∈ toSubmodule2 (G.upperTail j)) : (G.π i).1 x = 0 := by
  rw [IntegerGrading.upperTail_eq_range_setProj, mem_to_submodule_iff_const_mem] at hx
  obtain ⟨y, -, hy⟩ := hx
  have e : G.π i * G.prob (Set.Ici j) = 0 := by
    rw [IntegerGrading.prob, IntegerGrading.proj_mul_diagonal, Set.indicator_of_notMem (fun h' => absurd (Set.mem_Ici.1 h') (not_le.2 h)), zero_smul]
  rw [← congrFun hy ()]
  simpa using congrArg (fun z : M.toSubmoduleModel.endomorphismAlgebra => z.1 (y ())) e
theorem two_mul_smul_filtration_step {n : ℕ} (hn : n ≠ 0) (a : ℝ) :
    (((2 * n : ℕ) : ℝ≥0) • G.filtration).step a = G.upperTail ⌈a / (2 * n) - 1 / 2⌉ := by
  rw [Filtration2.smul_step_of_ne_zero (by exact_mod_cast Nat.mul_ne_zero two_ne_zero hn), IntegerGrading.filtration_step2]
  simp
private theorem zero_nsmul_filtration : (((2 * 0 : ℕ) : ℝ≥0) • G.filtration) = 0 := by simp
theorem proj_mem_scaled_filtration_step (n : ℕ) (i : ℤ) (x : M.W) :
    (G.π i).1 x ∈ toSubmodule2 ((((2 * n : ℕ) : ℝ≥0) • G.filtration).step (n * (2 * i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_nsmul_filtration, Filtration2.zero_step]
    split_ifs with h
    · exact mem_to_submodule_iff_const_mem.2 Submodule.mem_top
    · simp at h
  · have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have e : (n : ℝ) * (2 * i + 1) / (2 * n) - 1 / 2 = i := by field_simp; ring
    rw [two_mul_smul_filtration_step hn, e, Int.ceil_intCast]
    exact proj_mem_upper_filtration i x
theorem le_of_mem_scaled_filtration_step {n : ℕ} {a : ℝ} {x : M.W} (hx : x ∈ toSubmodule2 ((((2 * n : ℕ) : ℝ≥0) • G.filtration).step a)) {i : ℤ}
    (hi : (G.π i).1 x ≠ 0) : a ≤ n * (2 * i + 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [zero_nsmul_filtration, Filtration2.zero_step] at hx
    split_ifs at hx with h
    · simpa using h
    · exact absurd (by rw [congrFun ((Submodule.mem_bot _).1 (mem_to_submodule_iff_const_mem.1 hx)) (), Pi.zero_apply, map_zero]) hi
  · rw [two_mul_smul_filtration_step hn] at hx
    have hc : ⌈a / (2 * n) - 1 / 2⌉ ≤ i := not_lt.1 fun h => hi (proj_apply_eq_zero_of_mem_upperTail h hx)
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    rw [Int.ceil_le, sub_le_iff_le_add, div_le_iff₀ (by linarith)] at hc
    linarith
end Cells

section Pre
variable {S : GradedSL2Data M} (hS : S.toIntegerGrading.boundedStepSet m)
include hS
theorem u_def (α : K) : S.u α = ∑ l ∈ Finset.range (2 * m + 1), α ^ l • S.U l := by
  refine S.toIntegerGrading.ext_mul_proj fun j => S.toIntegerGrading.ext_proj_mul fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge j i with h | h
  · rw [S.u_block_zero_of_gt α i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, S.proj_mul_U2, mul_assoc, S.trace_zero_on_real_span _ _ (by omega), mul_zero, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.proj_u_proj_add, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, S.proj_mul_U2, mul_assoc, S.trace_zero_on_real_span _ _ (by omega), mul_zero, _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, S.proj_mul_U2, mul_assoc, S.idem]
    rcases lt_or_ge i (-m) with hi | hi
    · rw [hS i (.inl hi), zero_mul, zero_mul]
    · rw [hS (i + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), mul_zero]
theorem v_eq_sum_V (β : K) : S.v β = ∑ l ∈ Finset.range (2 * m + 1), β ^ l • S.V l := by
  refine S.toIntegerGrading.ext_mul_proj fun j => S.toIntegerGrading.ext_proj_mul fun i => ?_
  rw [← mul_assoc, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
  rcases lt_or_ge i j with h | h
  · rw [S.v_block_zero_of_lt β i j h]
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.proj_shift_mul_V, ← mul_assoc, S.trace_zero_on_real_span _ _ (by omega), zero_mul, _root_.smul_zero]
  · obtain ⟨l₀, rfl⟩ := Int.le.dest h
    rw [S.proj_add_v_proj, Finset.sum_eq_single l₀ (fun l _ hl => by
        rw [mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.proj_shift_mul_V, ← mul_assoc, S.trace_zero_on_real_span _ _ (by omega), zero_mul,
          _root_.smul_zero])
      (fun hl => ?_), mul_smul_comm, smul_mul_assoc, mul_assoc, ← S.proj_shift_mul_V, ← mul_assoc, S.idem, S.proj_shift_mul_V]
    rcases lt_or_ge j (-m) with hj | hj
    · rw [hS j (.inl hj), mul_zero]
    · rw [hS (j + l₀) (.inr (by rw [Finset.mem_range] at hl; omega)), zero_mul, zero_mul]
end Pre

variable (S : SL2GradedModel M)
def toGradedSLTwoRep (hS : S.toIntegerGrading.boundedStepSet m) : GradedSLTwoRepresentation K M.W m where
  π i := (S.π i).1
  U l := (S.U l).1
  V l := (S.V l).1
  ρ := (Units.map M.toSubmoduleModel.endomorphismAlgebra.val.toRingHom.toMonoidHom).comp S.ρ
  rho_lower_unipotent α := (congrArg Subtype.val ((S.rho_lower_unipotent α).trans (u_def hS α))).trans (by simp)
  rho_upper_unipotent β := (congrArg Subtype.val ((S.rho_upper_unipotent β).trans (v_eq_sum_V hS β))).trans (by simp)
  rho_diagonal_torus t := (congrArg Subtype.val ((S.rho_diagonal_torus t).trans (diagComb_eq_sum_Ico hS _))).trans (by simp)

theorem exists_measurable_rep [Infinite K] (hS : S.toIntegerGrading.boundedStepSet m) : ∃ R : DegreeCompatible K M.W m, R.toGradedSLTwoRepresentation = toGradedSLTwoRep S hS := by
  obtain ⟨ϱ, hc, hExtensionV, hd, hl, hExtensionVal⟩ := (toGradedSLTwoRep S hS).exists_base_change_representation
  exact ⟨{ toGradedSLTwoRep S hS with
    idem := fun i => congrArg Subtype.val (S.idem i)
    trace_zero_on_real_span := fun i j h => congrArg Subtype.val (S.trace_zero_on_real_span i j h)
    out := fun i hi => congrArg Subtype.val (proj_eq_zero_of_notMem_Ico hS hi)
    proj_shift_mul_V := fun i l => congrArg Subtype.val (S.proj_shift_mul_V i l)
    ϱ := ϱ, map_baseChange2 := hc, map_unipotent := hExtensionV, map_diag := hd
    preserves_regular := fun s g hg => hl s g fun i j => mem_regularSubalgebra_iff.1 (hg i j)
    smul_compat := hExtensionVal }, rfl⟩

theorem stable_to_submodule (hS : S.toIntegerGrading.boundedStepSet m) {T : M.Sub Unit} (hT : S.BoundedTensorSublattice T) : (toGradedSLTwoRep S hS).BoundedTensorSublattice (toSubmodule2 T) :=
  fun l => ⟨stab_iff_unitSubmodule.1 (hT.2 l).1, stab_iff_unitSubmodule.1 (hT.2 l).2⟩

theorem action_proj_mem_box_step (g : SpecialLinearGroup (Fin 2) K) (n : ℕ) {y : M.F} {a : ℝ} (hy : S.BoundedTensorSublattice (y.step a)) (i : ℤ)
    {x : M.W} (hx : x ∈ toSubmodule2 (y.step a)) : (S.ρ g).1.1 ((S.π i).1 x) ∈
      toSubmodule2 ((((2 * n : ℕ) : ℝ≥0) • unitAction (S.ρ g) S.toIntegerGrading.filtration ⊞₂ y).step (n * (2 * i + 1) + a)) := by
  have h₁ : (S.ρ g).1.1 ((S.π i).1 x) ∈ toSubmodule2 ((((2 * n : ℕ) : ℝ≥0) • unitAction (S.ρ g) S.toIntegerGrading.filtration).step (n * (2 * i + 1))) := by
    rw [← unitAction_smul, unitAction_step]
    exact mem_to_submodule_map_iff.2 ⟨_, proj_mem_scaled_filtration_step n i x, rfl⟩
  have h₂ : (S.ρ g).1.1 ((S.π i).1 x) ∈ toSubmodule2 (y.step a) := stab_iff_unitSubmodule.1 (S.stab_of_invariant hy g) _ (stab_iff_unitSubmodule.1 (hy.1 i) x hx)
  exact toSubmodule_mono (Filtration2.inf_step_le_box_step_add _ _ _ _) (mem_to_submodule_iff_const_mem.2 ⟨mem_to_submodule_iff_const_mem.1 h₁, mem_to_submodule_iff_const_mem.1 h₂⟩)

theorem firstMoment_unitAction (u : M.toSubmoduleModel.endomorphismAlgebraˣ) (x : M.F) : (unitAction u x).mean2 = x.mean2 := by
  unfold unitAction FiniteRankModel.mapFiltration
  exact Filtration2.degree_map2 _ _ _ x
theorem firstMoment_pointFiltration (s : OnePoint K) : (S.pointFiltration s).mean2 = 0 := by
  have h := S.toIntegerGrading.isOpposite_filtrations.mean2
  rw [← S.projective_filtration_infty, SL2GradedModel.pointFiltration, firstMoment_unitAction] at h
  rw [SL2GradedModel.pointFiltration, firstMoment_unitAction]
  linarith

end AuxiliaryTheory.PrimeCoordinates.FiberBounds
