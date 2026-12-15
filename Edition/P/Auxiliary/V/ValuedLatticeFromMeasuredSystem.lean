/- Reading edition
Shows relative heights in a finitely bounded measured system are finite, defines a real
rank satisfying a modular identity and strict monotonicity, obtains a valued lattice, and
deduces completeness of suprema and infima.
-/

module

public import P.Auxiliary.R.RelativeHeightCalculusInMeasuredSystems
public import P.Auxiliary.V.ValuedLatticeMetricAndCompleteness

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.MeasuredSystem2
universe u
open SubmoduleModel SubmoduleModel.Sub

section StrictMeasuredSystem
variable {R : Type} [CommRing R] {M : FiniteRankModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem rel_top_bot_eq_card_mul :
    M.rel (⊤ : M.toSubmoduleModel.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toSubmoduleModel.Sub Unit) ⊥ := by
  simpa using rel_pow M.toMeasuredSystem ι (⊤ : M.toSubmoduleModel.Sub Unit) ⊥

theorem rel_top_bot_ne_top : M.rel (⊤ : M.toSubmoduleModel.Sub ι) ⊥ ≠ ∞ :=
  rel_top_bot_eq_card_mul (M := M) (ι := ι) ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem rel_ne_top (A B : M.toSubmoduleModel.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (rel_mono_antitone M.toMeasuredSystem le_top bot_le)

theorem iSup_rel_ne_top (A B : ℕ → M.toSubmoduleModel.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top rel_top_bot_ne_top (iSup_le fun _ => rel_mono_antitone M.toMeasuredSystem le_top bot_le)

abbrev residueCount (A : M.toSubmoduleModel.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem val_eq_rel_add_val_inf (A B : M.toSubmoduleModel.Sub ι) : residueCount A = (M.rel A B).toReal + residueCount (A ⊓ B) := by
  unfold residueCount
  rw [M.rel_add (B := A ⊓ B) bot_le inf_le_left, M.rel_refl,
    ENNReal.toReal_add (rel_ne_top _ _) (rel_ne_top _ _)]

theorem val_eq_rel_add_val_of_le {A B : M.toSubmoduleModel.Sub ι} (h : B ≤ A) : residueCount A = (M.rel A B).toReal + residueCount B := by
  rw [val_eq_rel_add_val_inf A B, inf_eq_right.2 h]

theorem val_sup_add_val_inf3 (A B : M.toSubmoduleModel.Sub ι) : residueCount (A ⊔ B) + residueCount (A ⊓ B) = residueCount A + residueCount B := by
  rw [val_eq_rel_add_val_of_le (le_sup_right : B ≤ A ⊔ B), rel_sup_left M.toMeasuredSystem A B, val_eq_rel_add_val_inf A B]
  ring

theorem strictMono_val : StrictMono (residueCount : M.toSubmoduleModel.Sub ι → ℝ) := fun A B hAB => by
  rw [val_eq_rel_add_val_of_le hAB.le]
  linarith [ENNReal.toReal_pos (fun h => hAB.not_ge (M.strict h)) (rel_ne_top B A)]

theorem exists_upper_bound_tendsto_val (A : ℕ → M.toSubmoduleModel.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => residueCount (A n)) atTop (𝓝 (residueCount B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.up A h (iSup_rel_ne_top A fun _ => A 0)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => eq_sub_of_add_eq' (val_eq_rel_add_val_of_le (M.strict (hB n))).symm]
  simpa using tendsto_const_nhds.sub ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT)

theorem exists_lower_bound_tendsto_val (A : ℕ → M.toSubmoduleModel.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => residueCount (A n)) atTop (𝓝 (residueCount B)) := by
  obtain ⟨B, hB, hT⟩ := M.complete.down A h (iSup_rel_ne_top (fun _ => A 0) A)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  simp_rw [fun n => val_eq_rel_add_val_of_le (M.strict (hB n))]
  simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT).add tendsto_const_nhds

@[reducible] def submoduleValuedLattice : ValuedLattice (M.toSubmoduleModel.Sub ι) where
  val := residueCount
  val_sup_add_val_inf2 := val_sup_add_val_inf3
  strict := strictMono_val
  up A h _ := exists_upper_bound_tendsto_val A h
  down A h _ := exists_lower_bound_tendsto_val A h

theorem exists_lub_directed (s : Set (M.toSubmoduleModel.Sub ι)) : ∃ B, IsLUB s B :=
  @ValuedLattice.exists_isLUB2 _ _ (submoduleValuedLattice (M := M) (ι := ι)) _ s

theorem exists_glb_codirected (s : Set (M.toSubmoduleModel.Sub ι)) : ∃ B, IsGLB s B :=
  @ValuedLattice.exists_isGLB _ _ (submoduleValuedLattice (M := M) (ι := ι)) _ s

theorem val_eq_add_val_inf_of_rel_eq {A K : M.toSubmoduleModel.Sub ι} {A' : M.toSubmoduleModel.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    residueCount A = residueCount A' + residueCount (A ⊓ K) := by
  simpa only [residueCount, h] using val_eq_rel_add_val_inf A K
end StrictMeasuredSystem

theorem iSup_scaled_eq_map {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (U : ι → M.Sub Unit) : ⨆ i, (Sub.mapVector (fun k => t k i) (U i)).1 =
      ((Sub.stack U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i x hx => ?_) fun y hy => ?_
  · obtain ⟨w, hw, rfl⟩ := Sub.mem_vectorImage.1 hx
    refine Sub.mem_map2.2 ⟨fun p => if p.2 = i then w else 0, Sub.mem_pi2.2 fun j => ?_, ?_⟩
    · by_cases hj : j = i <;> simp_all [← Pi.zero_def]
    · ext k
      simp [arithmeticAction_apply, Fintype.sum_prod_type]
  · obtain ⟨x, hx, rfl⟩ := Sub.mem_map2.1 hy
    convert Submodule.sum_mem _ (t := .univ) fun i _ =>
      Submodule.mem_iSup_of_mem i (Sub.mem_vectorImage.2 ⟨x ((), i), Sub.mem_pi2.1 hx i, rfl⟩) using 1
    ext k
    simp [arithmeticAction_apply, Fintype.sum_prod_type]

section LatticeHom2
variable {L L' : Type*} [CompleteValuedLattice L] [CompleteValuedLattice L'] (f : BoundedLatticeHom L L')
  (hWitness : ∀ a, val (f a) = val a)
include hWitness

theorem map_iSup3 {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨆ j, a j) = ⨆ j, f (a j) by
    rw [← iSup_plift_down a, ← iSup_plift_down fun j => f (a j)];

    exact this _
  intro J a
  refine (ValuedLattice.eq_of_le_of_val_le (OrderHomClass.mono f).le_map_iSup ?_).symm
  rw [hWitness]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iSup_lt a hε
  have := ValuedLattice.val_mono ((map_finset_sup f s a).trans_le
    (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j))
  linarith [hWitness (s.sup a)]

theorem map_iInf2 {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  suffices ∀ {J : Type _} (a : J → L), f (⨅ j, a j) = ⨅ j, f (a j) by
    rw [← iInf_plift_down a, ← iInf_plift_down fun j => f (a j)]; exact this _
  intro J a
  refine ValuedLattice.eq_of_le_of_val_le (OrderHomClass.mono f).map_iInf_le ?_
  rw [hWitness]
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteValuedLattice.exists_finset_val_iInf_lt a hε
  have := ValuedLattice.val_mono ((Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j).trans_eq
    (map_finset_inf f s a).symm)
  linarith [hWitness (s.inf a)]
end LatticeHom2

end AuxiliaryTheory.MeasuredSystem2
