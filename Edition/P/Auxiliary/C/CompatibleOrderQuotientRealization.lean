/- Reading edition
Constructs a presentation from derivable linear substitutions and uses its quotient to
realize a compatible order through a surjective submodule system homomorphism.
-/

module

public import P.Auxiliary.R.RecursiveCoordinateConstraintElimination
public import P.Auxiliary.Q.QuotientSubmoduleSystemHomomorphism

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.SubmoduleOrderRealization
open SubmoduleModel Function Set
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {c : M.CompatibleOrder} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem exists_generator_for_constraint {n : ℕ} (x : Fin n → CoordIndex M) (T : M.Sub (Fin n ⊕ ι)) : ∃ (g : CoordinateGenerator M) (y : ι → CoordIndex M),
    g.n = n ∧ Injective y ∧ range y ⊆ range g.output ∧ g.tripleForm = pull (Sum.elim x y) T ∧
      g.pre = pull x (T.map (selectionMatrix R Sum.inl)) := by
  let e := Fintype.equivFin ι
  let g : CoordinateGenerator M := ⟨n, Fintype.card ι, T.comap2 (selectionMatrix R (Sum.map id e)), x⟩
  refine ⟨g, g.output ∘ e, rfl, g.output_injective.comp e.injective, range_comp_subset_range _ _, ?_, ?_⟩
  · rw [CoordinateGenerator.tripleForm, ← pull_comp, Sum.elim_comp_map]
    rfl
  · have h := map_comap_selection_of_injective (f := Sum.map (id : Fin n → Fin n) e) (injective_id.sumMap e.injective) T
    rw [← congrArg (Sub.map (selectionMatrix R Sum.inl)) h, Sub.map_map2, selection_mul_selection]
    rfl

def derivableSubstitutions (c : M.CompatibleOrder) {α : Type} (S : M.Sub α) : Submodule R (α → CoordIndex M →₀ R) where
  carrier := {v | IsGradeExposed c (sub2 v S)}
  zero_mem' := derivable_top.mono fun ω _ => mem_sub_iff.2 (by rw [ev_zero2]; exact zero_mem _)
  add_mem' h h' := (IsGradeExposed.inf2 h h').mono fun ω hω => mem_sub_iff.2 (by rw [ev_add]; exact add_mem hω.1 hω.2)
  smul_mem' r _ h := IsGradeExposed.mono h fun ω hω => mem_sub_iff.2 (by rw [ev_smul]; exact S.1.smul_mem r hω)

theorem mem_derivable_substitutions_iff {α : Type} {S : M.Sub α} {v : α → CoordIndex M →₀ R} : v ∈ derivableSubstitutions c S ↔ IsGradeExposed c (sub2 v S) := Iff.rfl

theorem derivable_substitutions_inf (A B : M.Sub ι) : derivableSubstitutions c (A ⊓ B) = derivableSubstitutions c A ⊓ derivableSubstitutions c B :=
  Submodule.ext fun _ =>
    ⟨fun h => ⟨IsGradeExposed.mono h fun _ hω => hω.1, IsGradeExposed.mono h fun _ hω => hω.2⟩, fun h => IsGradeExposed.inf2 h.1 h.2⟩

theorem derivable_substitutions_comap (t : Matrix κ ι R) (B : M.Sub κ) :
    derivableSubstitutions c (B.comap2 t) = (derivableSubstitutions c B).comap (act2 (CoordIndex M →₀ R) t) :=
  Submodule.ext fun v => by rw [Submodule.mem_comap, mem_derivable_substitutions_iff, mem_derivable_substitutions_iff, sub_matrix_action]

theorem derivable_substitutions_map_le (t : Matrix κ ι R) (A : M.Sub ι) :
    derivableSubstitutions c (A.map t) ≤ (derivableSubstitutions c A).map (act2 (CoordIndex M →₀ R) t) ⊔ derivableSubstitutions c (⊥ : M.Sub κ) := by
  intro v hWitness
  obtain ⟨n, x, V, rfl⟩ := exists_matrix_coordinate_vectors v
  let T : M.Sub (Fin n ⊕ ι) := A.comap2 (selectionMatrix R Sum.inr) ⊓ (⊥ : M.Sub κ).comap2 (Matrix.fromCols V (-t))
  have hT : ∀ a, a ∈ T.1 ↔ a ∘ Sum.inr ∈ A.1 ∧ act2 M.W V (a ∘ Sum.inl) - act2 M.W t (a ∘ Sum.inr) = 0 := fun a => by
    refine and_congr Sub.mem_comap_reindex ?_
    rw [SetLike.mem_coe, Sub.mem_comap2, arithmeticAction_fromCols, arithmeticAction_neg_apply, sub_eq_add_neg]
    rfl
  obtain ⟨g, y, -, -, -, hScaledEq2, hpre⟩ := exists_generator_for_constraint x T
  have hg : IsGradeExposed c g.pre := IsGradeExposed.mono hWitness fun ω hω => by
    rw [mem_sub_iff, ev_matrix_action, ev_coordinate_vectors] at hω
    obtain ⟨b, hb, e⟩ := Sub.mem_map2.1 hω
    rw [hpre, mem_pull_iff]
    exact Sub.mem_map_reindex.2 ⟨Sum.elim (ω ∘ x) b, (hT _).2 ⟨hb, sub_eq_zero.2 e.symm⟩, rfl⟩
  have hy := hScaledEq2 ▸ hg.tripleForm
  refine Submodule.mem_sup.2 ⟨_, ⟨coordinateVectors R y, hy.mono fun ω hω => ?_, rfl⟩, _, hy.mono fun ω hω => ?_,
    add_sub_cancel _ _⟩
  · rw [sub_coordinate_vectors]
    exact ((hT _).1 hω).1
  · rw [mem_sub_iff, ev_sub, ev_matrix_action, ev_matrix_action, ev_coordinate_vectors, ev_coordinate_vectors]
    exact ((hT _).1 hω).2

def orderPresentation (c : M.CompatibleOrder) : SubmodulePresentation M (CoordIndex M →₀ R) where
  ψ := derivableSubstitutions c
  map_inf2 := derivable_substitutions_inf
  map_comap2 := derivable_substitutions_comap
  map_le_sup_bot := derivable_substitutions_map_le

theorem substitutions_le_iff_compatible_le {A B : M.Sub ι} : derivableSubstitutions c A ≤ derivableSubstitutions c B ↔ c.le A B := by
  refine ⟨fun h => ?_, fun h v hWitness => IsGradeExposed.of_le3 hWitness (sub_le_of_compatible_le v h)⟩
  obtain ⟨g, y, hn, hy, hyg, hScaledEq2, hpre⟩ := exists_generator_for_constraint (M := M) Fin.elim0 (A.comap2 (selectionMatrix R Sum.inr))
  have hRightEqPull : g.tripleForm = pull y A := by rw [hScaledEq2, ← pull_comp, Sum.elim_comp_inr]
  have hg : IsGradeExposed c g.pre := derivable_top.mono fun ω _ => by
    rw [hpre, mem_pull_iff, Subsingleton.elim (ω ∘ Fin.elim0) 0]
    exact zero_mem _
  have hA : coordinateVectors R y ∈ derivableSubstitutions c A := by rw [mem_derivable_substitutions_iff, sub_coordinate_vectors, ← hRightEqPull]; exact hg.tripleForm
  have hB : IsGradeExposed c (pull y B) := sub_coordinate_vectors y B ▸ mem_derivable_substitutions_iff.1 (h hA)
  exact (hRightEqPull ▸ hB.le_tripleForm_of_degree_zero hn (on_pull hyg B)).congr hy

theorem exists_quotient_realizing_order (M : SubmoduleModel.{u} R) (c : M.CompatibleOrder) : ∃ (N : SubmoduleModel.{u} R) (φ : M.Hom N),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.Sub ι), φ.app ι A ≤ φ.app ι B ↔ c.le A B :=
  ⟨(orderPresentation c).transportModel, (orderPresentation c).hom, fun _ _ => (orderPresentation c).hom_app_surjective,
    fun _ _ _ _ => (orderPresentation c).hom_app_le_iff_psi_le.trans substitutions_le_iff_compatible_le⟩

end AuxiliaryTheory.SubmoduleOrderRealization
