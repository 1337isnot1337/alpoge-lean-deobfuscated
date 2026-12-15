/- Reading edition
Establishes lattice inequalities for relative submodule distance, shows scalar invariance
is closed under joins, meets, and bottom, and proves the transfer embedding preserves
lattice operations, finiteness, and convergence.
-/

module
public import P.ZeroEstimates.S.ScalarInvariantTransferPackage
public import P.ZeroEstimates.I.IdempotentFamilySplittingProperties

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section LocalFiltration
variable {R : Type} [CommRing R] {M : MeasuredSystem.{0} R} {ι : Type} [Fintype ι]

theorem rel_sup_right2 (A B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  simpa only [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] using h

theorem rel_mono_left2 {A A' : M.toSubmoduleModel.Sub ι} (h : A ≤ A') (B : M.toSubmoduleModel.Sub ι) : M.rel A B ≤ M.rel A' B := by
  calc M.rel A B ≤ M.rel A A' + M.rel A' B := M.rel_triangle A A' B
    _ = M.rel A' B := by rw [M.rel_eq_zero_of_le h, zero_add]

theorem rel_anti_right2 (A : M.toSubmoduleModel.Sub ι) {B B' : M.toSubmoduleModel.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  calc M.rel A B' ≤ M.rel A B + M.rel B B' := M.rel_triangle A B B'
    _ = M.rel A B := by rw [M.rel_eq_zero_of_le h, add_zero]

theorem rel_sup_left_le3 (A A' B : M.toSubmoduleModel.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  rw [← rel_sup_right2 (A ⊔ A') B, sup_assoc, M.rel_add (le_sup_right : B ≤ A' ⊔ B) le_sup_right,
    rel_sup_right2, rel_sup_right2]
  exact add_le_add (rel_anti_right2 A le_sup_right) le_rfl

theorem rel_inf_right_le3 (A B B' : M.toSubmoduleModel.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  rw [← M.rel_refl A (B ⊓ B')]
  calc M.rel A (A ⊓ (B ⊓ B')) ≤ M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ (B ⊓ B')) := M.rel_triangle _ _ _
    _ = M.rel A B + M.rel (A ⊓ B) B' := by rw [M.rel_refl, ← inf_assoc, M.rel_refl]
    _ ≤ M.rel A B + M.rel A B' := add_le_add le_rfl (rel_mono_left2 inf_le_left B')

theorem rel_sup_eq_of_le (A : M.toSubmoduleModel.Sub ι) {B C : M.toSubmoduleModel.Sub ι} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← rel_sup_right2 (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, rel_sup_right2]

end LocalFiltration

theorem sub_sup_inf_assoc_of_le {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι : Type} [Fintype ι] {a c : M.Sub ι} (b : M.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := by
  apply Subtype.ext
  simp only [SubmoduleModel.Sub.val_inf, SubmoduleModel.Sub.val_sup]
  exact sup_inf_assoc_of_le _ (SubmoduleModel.Sub.le_iff_pointwise.1 h)

section Stable
variable (T : Closed2) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem isScalarInvariant_sup {S S' : T.Sub (κ × D)} (h : IsScalarInvariant T ω S) (h' : IsScalarInvariant T ω S') :
    IsScalarInvariant T ω (S ⊔ S') := fun a => by
  unfold regSmul regMap at *
  rw [SubmoduleModel.Sub.map_sup2]
  exact sup_le_sup (h a) (h' a)

theorem isScalarInvariant_inf {S S' : T.Sub (κ × D)} (h : IsScalarInvariant T ω S) (h' : IsScalarInvariant T ω S') :
    IsScalarInvariant T ω (S ⊓ S') := fun a => by
  unfold regSmul regMap at *
  exact le_inf ((SubmoduleModel.Sub.map_mono2 _ inf_le_left).trans (h a)) ((SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (h' a))

theorem isScalarInvariant_bot : IsScalarInvariant T ω (⊥ : T.Sub (κ × D)) := fun a => by
  unfold regSmul regMap; rw [SubmoduleModel.Sub.map_bot2]

end Stable

namespace ScalarInvariantTransfer
variable {T : Closed2} {ω : Module.Basis D ℤ O} {f : ℕ} (actionData2 : ScalarInvariantTransfer T ω f) {κ : Type} [Fintype κ]

theorem isScalarInvariant_J [DecidableEq κ] (A : actionData2.Q.toSubmoduleModel.Sub κ) : IsScalarInvariant T ω (actionData2.J κ A) :=
  (actionData2.transfer6 (actionData2.J κ A)).1 ⟨A, rfl⟩

theorem exists_J_eq_of_isScalarInvariant [DecidableEq κ] {S : T.Sub (κ × D)} (h : IsScalarInvariant T ω S) : ∃ A, actionData2.J κ A = S :=
  (actionData2.transfer6 S).2 h

theorem J_sup (A B : actionData2.Q.toSubmoduleModel.Sub κ) : actionData2.J κ (A ⊔ B) = actionData2.J κ A ⊔ actionData2.J κ B := by
  classical
  obtain ⟨X, hX⟩ := actionData2.exists_J_eq_of_isScalarInvariant (isScalarInvariant_sup T ω (actionData2.isScalarInvariant_J A) (actionData2.isScalarInvariant_J B))
  apply le_antisymm
  · rw [← hX]
    refine (actionData2.J κ).le_iff_le.2 (sup_le ((actionData2.J κ).le_iff_le.1 ?_) ((actionData2.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [le_sup_left, le_sup_right]
  · exact sup_le ((actionData2.J κ).monotone le_sup_left) ((actionData2.J κ).monotone le_sup_right)

theorem J_inf (A B : actionData2.Q.toSubmoduleModel.Sub κ) : actionData2.J κ (A ⊓ B) = actionData2.J κ A ⊓ actionData2.J κ B := by
  classical
  obtain ⟨X, hX⟩ := actionData2.exists_J_eq_of_isScalarInvariant (isScalarInvariant_inf T ω (actionData2.isScalarInvariant_J A) (actionData2.isScalarInvariant_J B))
  apply le_antisymm
  · exact le_inf ((actionData2.J κ).monotone inf_le_left) ((actionData2.J κ).monotone inf_le_right)
  · rw [← hX]
    refine (actionData2.J κ).le_iff_le.2 (le_inf ((actionData2.J κ).le_iff_le.1 ?_) ((actionData2.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem J_bot : actionData2.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := actionData2.exists_J_eq_of_isScalarInvariant (isScalarInvariant_bot T ω (κ := κ))
  exact le_antisymm (((actionData2.J κ).monotone bot_le).trans hX.le) bot_le

open Classical in
def invJ (S : T.Sub (κ × D)) : actionData2.Q.toSubmoduleModel.Sub κ := if h : ∃ A, actionData2.J κ A = S then h.choose else ⊥

theorem J_invJ [DecidableEq κ] {S : T.Sub (κ × D)} (h : IsScalarInvariant T ω S) : actionData2.J κ (actionData2.invJ S) = S := by
  have h' := actionData2.exists_J_eq_of_isScalarInvariant h
  unfold invJ
  rw [dif_pos h']
  exact h'.choose_spec

theorem rel_eq_scaled_rel (hf : 0 < f) (A B : actionData2.Q.toSubmoduleModel.Sub κ) :
    actionData2.Q.rel A B = (f : ℝ≥0∞)⁻¹ * T.rel (actionData2.J κ A) (actionData2.J κ B) := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [actionData2.mapInter, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

theorem rel_ne_top_iff (hf : 0 < f) (A B : actionData2.Q.toSubmoduleModel.Sub κ) :
    actionData2.Q.rel A B ≠ ∞ ↔ T.rel (actionData2.J κ A) (actionData2.J κ B) ≠ ∞ := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [actionData2.mapInter]
  constructor
  · intro h
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) h
  · intro h h'
    exact h (by rw [h', ENNReal.mul_top h0])

theorem tendsto_rel {α : Type} {l : Filter α} (hf : 0 < f) (A B : α → actionData2.Q.toSubmoduleModel.Sub κ)
    (h : Tendsto (fun a => T.rel (actionData2.J κ (A a)) (actionData2.J κ (B a))) l (𝓝 0)) :
    Tendsto (fun a => actionData2.Q.rel (A a) (B a)) l (𝓝 0) := by
  simp_rw [actionData2.rel_eq_scaled_rel hf]
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')))
  simpa using this

end ScalarInvariantTransfer

end ZeroEstimates.Field
