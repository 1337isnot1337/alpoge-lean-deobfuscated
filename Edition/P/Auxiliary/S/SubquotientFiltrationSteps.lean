/- Reading edition
Describes the upper companion map into a subquotient by membership, proves it sends top to
top and bottom to bottom, computes steps and support of the induced filtration, and
analyses graded maps via coordinate insertions.
-/

module
public import P.Auxiliary.S.SubquotientMapsFromMatrices
public import P.Auxiliary.F.FiltrationOrderLimitsAndTruncationBounds
public import P.Auxiliary.F.FiltrationAdditionAndFirstMoments

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.LocalModels
open MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Res
variable (A B : M.Sub Unit) (h : B ≤ A)

theorem mem_quotientLift_subquotientMap_iff (S : M.Sub Unit) (x : Unit × Unit → M.W) :
    x ∈ SubmoduleModel.quotientLift A B (upper_companion A B h Unit S).1 ↔ (fun i => x (i, ())) ∈ (S ⊓ A ⊔ B).1 :=
  ((exists_subquotient_orderHom A B h).choose_spec Unit S x).trans (by rw [constPow_unit_eq, constPow_unit_eq])
theorem subquotientMap_inf_left (S : M.Sub Unit) : upper_companion A B h Unit (S ⊓ A) = upper_companion A B h Unit S :=
  StrictMeasuredSystem.lift_injective2 (SubmoduleModel.Sub.ext fun x => ((mem_quotientLift_subquotientMap_iff A B h _ x).trans
    (by rw [inf_assoc, inf_idem])).trans (mem_quotientLift_subquotientMap_iff A B h S x).symm)
theorem subquotientMap_top : upper_companion A B h Unit ⊤ = ⊤ := by rw [upper_companion_eq]; exact FiniteRankModel.interval_map_top h Unit
theorem subquotientMap_bot : upper_companion A B h Unit ⊥ = ⊥ := by rw [upper_companion_eq]; exact FiniteRankModel.interval_map_bot h Unit
theorem subquotientFiltration_step (x : M.F) (a : ℝ) : (subquotientFiltration A B h x).step a = upper_companion A B h Unit (x.step a) := IsFiltration.toFiltration_step _ a
theorem subquotientFiltration_bounded {x : M.F} {R : ℝ} (hx : x.SupportedIn R) : (subquotientFiltration A B h x).SupportedIn R :=
  ⟨fun a ha => by rw [subquotientFiltration_step, hx.low a ha, subquotientMap_top],
    fun a ha => by rw [subquotientFiltration_step, hx.high a ha, subquotientMap_bot]⟩
end Res

section Chain
variable (C : M.DescendingFlag)

theorem mem_quotientLift_gradedMap_iff (S : M.Sub Unit) (x : Unit × Unit × Fin C.n → M.W) :
    x ∈ SubmoduleModel.quotientLift _ _ (C.gradedMap Unit S).1 ↔
      ∀ j, (fun i => x (i, (), j)) ∈ (S ⊓ C.c j.castSucc ⊔ C.c j.succ).1 :=
  ((C.exists_graded_map Unit).choose_spec.2.2 S x).trans (by simp only [SubmoduleModel.Sub.pow_unit])
def coordinateInsertion (K : Type) [Field K] {n : ℕ} (j : Fin n) : Matrix (Unit × Fin n) Unit K :=
  fun q _ => if q.2 = j then 1 else 0
theorem coordinateInsertion_action {n : ℕ} (j : Fin n) (y : Unit → M.W) (q : Unit × Fin n) :
    act2 M.W (coordinateInsertion K j) y q = if q.2 = j then y () else 0 := by
  by_cases hq : q.2 = j <;> simp [arithmeticAction_apply, coordinateInsertion, hq]
theorem exists_gradedMap_component_maps : ∃ ρ : ∀ j : Fin C.n, ContractiveSupHom (exists_lattice_matrix_factorization (C.c j.castSucc) ⊥ bot_le) C.inducedMap, ∀ S H,
    C.gradedMap Unit S ≤ H ↔ ∀ j, (ρ j).app Unit (upper_companion (C.c j.castSucc) ⊥ bot_le Unit S) ≤ H := by
  have hA : ∀ j : Fin C.n, (C.c j.castSucc).map (coordinateInsertion K j) ≤ SubmoduleModel.Sub.stack fun j => C.c j.castSucc := by
    rintro j _ ⟨y, hy, rfl⟩; refine SubmoduleModel.Sub.mem_pi2.2 fun j' => ?_
    by_cases hj : j' = j
    · subst hj; simpa [coordinateInsertion_action] using hy
    · simp only [coordinateInsertion_action, hj, ↓reduceIte]; exact Submodule.zero_mem _
  have hB : ∀ j : Fin C.n, (⊥ : M.Sub Unit).map (coordinateInsertion K j) ≤ SubmoduleModel.Sub.stack fun j => C.c j.succ := by
    rintro j _ ⟨y, hy, rfl⟩; obtain rfl : y = 0 := (Submodule.mem_bot K).1 hy
    rw [map_zero]; exact Submodule.zero_mem _
  choose ρ hρ using fun j => exists_subquotient_contractive_map bot_le C.product_succ_le_product_castSucc (coordinateInsertion K j) (hA j) (hB j)
  refine ⟨ρ, fun S H => ⟨fun hSupLe j => le_trans (quotientLift_le_iff2.1 fun x hx => ?_) hSupLe, fun hH => ?_⟩⟩
  · obtain ⟨y, hy, hxy⟩ := (hρ j _ x).1 hx
    have hy' := sup_bot_eq (S ⊓ _) ▸ (mem_quotientLift_subquotientMap_iff _ _ _ S y).1 hy
    refine (mem_quotientLift_gradedMap_iff C S x).2 fun j' => ?_
    have hd := SubmoduleModel.Sub.mem_pi2.1 hxy j'
    by_cases hj : j' = j
    · subst hj
      have e : (fun i => x (i, (), j')) = (fun i => y (i, ())) + fun i =>
          ((fun k => x ((), k)) - act2 M.W (coordinateInsertion K j') fun k => y ((), k)) (i, j') := by
        funext i; simp [coordinateInsertion_action]
      exact e ▸ Submodule.add_mem_sup hy' hd
    · exact Submodule.mem_sup_right (by simpa [coordinateInsertion_action, hj] using hd)
  · refine quotientLift_le_iff2.1 fun x hx => ?_
    choose a ha b hb e using fun j => Submodule.mem_sup.1 ((mem_quotientLift_gradedMap_iff C S x).1 hx j)
    have hCoordinateMem : ∀ j, (fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0) ∈
        SubmoduleModel.quotientLift _ _ H.1 := by
      intro j; refine quotientLift_le_iff2.2 (hH j) ((hρ j _ _).2 ⟨fun p => a j p.1,
        (mem_quotientLift_subquotientMap_iff _ _ _ S _).2 (Submodule.mem_sup_left (ha j)), SubmoduleModel.Sub.mem_pi2.2 fun j' => ?_⟩)
      by_cases hj : j' = j
      · subst hj
        convert hb j' using 1
        funext i; simp only [coordinateInsertion_action, Pi.sub_apply, ↓reduceIte]
        rw [← congrFun (e j') i, Pi.add_apply]; abel
      · simp only [coordinateInsertion_action, hj, ↓reduceIte, Pi.sub_apply, sub_zero]; exact Submodule.zero_mem _
    have hsum : x = ∑ j, fun q : Unit × Unit × Fin C.n => if q.2.2 = j then x q else 0 := by
      funext q; simp [Finset.sum_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ => hCoordinateMem j
end Chain

end AuxiliaryTheory.LocalModels
