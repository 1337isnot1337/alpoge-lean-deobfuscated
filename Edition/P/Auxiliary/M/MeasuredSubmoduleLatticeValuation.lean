/- Reading edition
Derives finite relative dimensions and constructs a strictly increasing modular valuation
on submodules, establishing completeness and preservation of arbitrary joins and meets
under suitable maps.
-/

module

public import P.Auxiliary.R.RelativeDimensionAndBlockOperations
public import P.Auxiliary.V.ValuedModularLatticesAndCompleteness

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MeasuredSystem2
universe u
open SubmoduleModel SubmoduleModel.Sub

section StrictMeasuredSystem
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_bot_eq_card_mul : M.rel (⊤ : M.toSubmoduleModel.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toSubmoduleModel.Sub Unit) ⊥ := by
  rw [← rel_pow, pow_top, pow_bot]

theorem rel_top_bot_ne_top : M.rel (⊤ : M.toSubmoduleModel.Sub ι) ⊥ ≠ ∞ := by
  rw [rel_top_bot_eq_card_mul]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_ne_top (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (rel_mono_antitone _ le_top bot_le)

theorem iSup_rel_ne_top (A B : ℕ → M.toSubmoduleModel.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (iSup_le fun _ => rel_mono_antitone _ le_top bot_le)

abbrev residueCount (A : M.toSubmoduleModel.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem val_eq_rel_add_val_inf (A B : M.toSubmoduleModel.Sub ι) : residueCount A = (M.rel A B).toReal + residueCount (A ⊓ B) := by
  rw [residueCount, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.rel_refl,
    ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)]

theorem val_eq_rel_add_val_of_le {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) : residueCount A = (M.rel A B).toReal + residueCount B := by
  rw [val_eq_rel_add_val_inf A B, inf_eq_right.2 h]

theorem val_sup_add_val_inf3 (A B : M.toSubmoduleModel.Sub ι) : residueCount (A ⊔ B) + residueCount (A ⊓ B) = residueCount A + residueCount B := by
  rw [val_eq_rel_add_val_of_le (le_sup_right : B ≤ A ⊔ B), rel_sup_left, val_eq_rel_add_val_inf A B, add_right_comm]

theorem strictMono_val : StrictMono (residueCount : M.toSubmoduleModel.Sub ι → ℝ) := fun A B h => by
  rw [val_eq_rel_add_val_of_le h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (rel_ne_top _ _)

theorem exists_upper_bound_tendsto_val (A : ℕ → M.toSubmoduleModel.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => residueCount (A n)) atTop (𝓝 (residueCount B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (iSup_rel_ne_top _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (residueCount B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (val_eq_rel_add_val_of_le (M.strict (hB n)))

theorem exists_lower_bound_tendsto_val (A : ℕ → M.toSubmoduleModel.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => residueCount (A n)) atTop (𝓝 (residueCount B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (iSup_rel_ne_top _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (residueCount B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (val_eq_rel_add_val_of_le (M.strict (hB n))).symm

@[reducible] def submoduleValuedLattice : ValuedLattice (M.toSubmoduleModel.Sub ι) where
  val := residueCount
  val_sup_add_val_inf2 := val_sup_add_val_inf3
  strict := strictMono_val
  up A h _ := exists_upper_bound_tendsto_val A h
  down A h _ := exists_lower_bound_tendsto_val A h

theorem exists_lub_directed (s : Set (M.toSubmoduleModel.Sub ι)) : ∃ B, IsLUB s B :=
  letI := submoduleValuedLattice (M := M) (ι := ι)
  ValuedLattice.exists_isLUB2 s

theorem exists_glb_codirected (s : Set (M.toSubmoduleModel.Sub ι)) : ∃ B, IsGLB s B :=
  letI := submoduleValuedLattice (M := M) (ι := ι)
  ValuedLattice.exists_isGLB s

theorem val_eq_add_val_inf_of_rel_eq {A K : M.toSubmoduleModel.Sub ι} {A' : M.toSubmoduleModel.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    residueCount A = residueCount A' + residueCount (A ⊓ K) := by rw [val_eq_rel_add_val_inf A K, ← h]
end StrictMeasuredSystem

theorem iSup_scaled_eq_map {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.mapVector (fun k => t k i) (U i)).1 =
      ((Sub.stack U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := mem_vectorImage.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, mem_pi2.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [arithmeticAction_apply, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : act2 M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [arithmeticAction_apply, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (mem_vectorImage.2 ⟨_, mem_pi2.1 hx i, rfl⟩)

section ValuationPreservingHom
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : BoundedLatticeHom L L') (hWitness : ∀ a, val (f a) = val a)
include hWitness

theorem map_iSup3 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (ValuedLattice.eq_of_le_of_val_le (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iSup_lt (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← hWitness (s.sup _), map_finset_sup] at hs
  rw [hWitness]
  exact hs.le.trans (add_le_add (ValuedLattice.val_mono (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem map_iInf2 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine ValuedLattice.eq_of_le_of_val_le (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iInf_lt (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← hWitness (s.inf _), map_finset_inf] at hs
  rw [hWitness]
  exact (ValuedLattice.val_mono (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end ValuationPreservingHom

end AuxiliaryTheory.MeasuredSystem2
