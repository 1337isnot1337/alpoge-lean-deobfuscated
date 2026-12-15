/- Reading edition
Gives explicit membership criteria for images, preimages, block sums, stacks,
permutations, projections and inclusions of subobjects via the arithmetic matrix action on
vectors.
-/

module
public import P.Auxiliary.C.ConeInputHeightAxiomsPart2

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
namespace ConeFamilies
variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sub_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := SubmoduleModel.Sub.ext h

omit [Fintype κ] in
theorem arithmeticAction_apply (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : act2 A.M.W t x k = ∑ i, t k i • x i := rfl

theorem mem_map2 (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (SubmoduleModel.Sub.map t S).1 ↔ ∃ y ∈ S.1, act2 A.M.W t y = x := Iff.rfl

theorem mem_comap2 (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (SubmoduleModel.Sub.comap2 t S).1 ↔ act2 A.M.W t x ∈ S.1 := Iff.rfl

theorem mem_blockSum (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (blockSum2 S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem mem_pi2 {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  SubmoduleModel.Sub.mem_pi2

theorem mem_bot2 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem mem_inf2 (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem arithmeticAction_permMatrix (e : ι ≃ κ) (x : ι → A.M.W) : act2 A.M.W (equivMatrix ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [arithmeticAction_apply, Finset.sum_eq_single (e.symm k)]
  · simp [equivMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [equivMatrix, this]
  · simp

theorem arithmeticAction_fstProjection (x : ι ⊕ κ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [arithmeticAction_apply, intMatrixCast, projLeft]

omit [Fintype ι] in
theorem arithmeticAction_sndInclusion (x : κ → A.M.W) : act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  cases j with
  | inl i => simp [arithmeticAction_apply, intMatrixCast, inclRight]
  | inr k =>
    rw [arithmeticAction_apply, Finset.sum_eq_single k]
    · simp [intMatrixCast, inclRight]
    · intro i _ hik
      have : (Sum.inr k : ι ⊕ κ) ≠ .inr i := fun h => hik (Sum.inr_injective h).symm
      simp [intMatrixCast, inclRight, this]
    · simp

theorem mem_reindex (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (perm_matrix e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  change (∃ y ∈ S.1, act2 A.M.W (equivMatrix ℚ e) y = x) ↔ _
  simp only [arithmeticAction_permMatrix]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, funext fun k => by simp⟩

theorem mem_fstProjection (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (sharp_inequalities_and_all_degrees S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  change (∃ y ∈ S.1, act2 A.M.W (intMatrixCast ℚ (projLeft ι κ)) y = x) ↔ _
  simp only [arithmeticAction_fstProjection]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    funext j; cases j <;> rfl
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, rfl⟩

theorem mem_flat (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  change act2 A.M.W (intMatrixCast ℚ (inclRight ι κ)) x ∈ S.1 ↔ _
  rw [arithmeticAction_sndInclusion]

open Classical in
theorem arithmeticAction_coordinateRow (j : ι) (x : ι → A.M.W) :
    act2 A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  funext u
  show (∑ i, (if i = j then (1 : ℚ) else 0) • x i) = x j
  simp

theorem sigmaTensor_eq_perm_stack (U : ι → A.M.Sub Unit) : LocalModels.productSub U = perm_matrix (Equiv.uniqueProd ι Unit) (SubmoduleModel.Sub.stack U) := by
  refine le_antisymm (SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_) ?_
  · rw [mem_reindex, mem_pi2]
    intro j
    have hle : LocalModels.productSub U ≤ _ := iInf_le _ j
    have hj := SubmoduleModel.Sub.le_iff_pointwise.1 hle hx
    change act2 A.M.W _ x ∈ (U j).1 at hj
    rw [arithmeticAction_coordinateRow] at hj
    simpa using hj
  · unfold LocalModels.productSub
    refine le_iInf fun j => SubmoduleModel.Sub.le_iff_pointwise.2 fun x hx => ?_
    change act2 A.M.W _ x ∈ (U j).1
    rw [arithmeticAction_coordinateRow]
    rw [mem_reindex, mem_pi2] at hx
    simpa using hx j

theorem mem_sigmaTensor_iff (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (LocalModels.productSub U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [sigmaTensor_eq_perm_stack, mem_reindex, mem_pi2]
  simp

end ConeFamilies
end ArithmeticModel
end AuxiliaryTheory
