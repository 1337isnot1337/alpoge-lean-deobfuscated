/- Reading edition
Defines coordinate-copy and lower-coordinate projection matrices on ι × Fin k and
characterizes stacked subspaces through them. Bounds the relative index of a stack by a
sum of relative indices of slices.
-/

module

public import P.Zeta.N.NodeFactorDefinitions
public import P.Zeta.L.LocalDefectAndRelativeIndexLemmas
public import P.Zeta.S.StackedSelectionDefectBound

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.StackedRelative

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace Auxiliary39

attribute [-instance] AddCommGroup.toIntModule

variable {T : Closed2}

def copyIndex (ι : Type) [DecidableEq ι] {k : ℕ} (j : Fin k) : Matrix (ι × Fin k) ι ℤ :=
  Matrix.of fun p i => if p = (i, j) then 1 else 0

def lowCoords (ι : Type) [DecidableEq ι] (k n : ℕ) : Matrix (ι × Fin k) (ι × Fin k) ℤ :=
  Matrix.diagonal fun p => if (p.2 : ℕ) < n then 1 else 0

theorem copyIndex_action_apply (j : Fin k) (y : ι → T.toSubmoduleModel.W) (p : ι × Fin k) :
    act2 T.toSubmoduleModel.W (copyIndex ι j) y p = if p.2 = j then y p.1 else 0 := by
  obtain ⟨a, b⟩ := p
  rw [arithmeticAction_apply]
  by_cases h : b = j
  · subst h
    rw [Finset.sum_eq_single a (fun i _ hi => by
        rw [copyIndex, Matrix.of_apply, if_neg (fun e => hi (Prod.mk.inj e).1.symm)]
        exact T.toSubmoduleModel.mod.zero_smul _) (fun ha => absurd (Finset.mem_univ a) ha)]
    rw [copyIndex, Matrix.of_apply, if_pos rfl, if_pos (rfl : (a, b).2 = b)]
    exact T.toSubmoduleModel.mod.one_smul _
  · rw [if_neg (show (a, b).2 ≠ j from h)]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [copyIndex, Matrix.of_apply, if_neg (fun e => h (Prod.mk.inj e).2)]
    exact T.toSubmoduleModel.mod.zero_smul _

theorem lowCoords_action_apply (n : ℕ) (x : ι × Fin k → T.toSubmoduleModel.W)
    (p : ι × Fin k) : act2 T.toSubmoduleModel.W (lowCoords ι k n) x p = if (p.2 : ℕ) < n then x p else 0 := by
  rw [arithmeticAction_apply, Finset.sum_eq_single p (fun q _ hq => by
      rw [lowCoords, Matrix.diagonal_apply_ne _ (Ne.symm hq)]
      exact T.toSubmoduleModel.mod.zero_smul _) (fun hp => absurd (Finset.mem_univ p) hp), lowCoords,
    Matrix.diagonal_apply_eq]
  by_cases h : (p.2 : ℕ) < n
  · rw [if_pos h, if_pos h]
    exact T.toSubmoduleModel.mod.one_smul _
  · rw [if_neg h, if_neg h]
    exact T.toSubmoduleModel.mod.zero_smul _

theorem sum_arithmetic_action_copy_index_eq (x : ι × Fin k → T.toSubmoduleModel.W) :
    ∑ j, act2 T.toSubmoduleModel.W (copyIndex ι j) (x ∘ fun i => (i, j)) = x := by
  funext p
  rw [Finset.sum_apply]
  simp [copyIndex_action_apply]

omit [Fintype ι] in
theorem low_eq_low_coords (m : Fin k) : low ι m = lowCoords ι k m := by
  unfold low lowCoords
  congr 1

theorem mem_pi2 (J : Fin k → T.Sub ι) (x : ι × Fin k → T.toSubmoduleModel.W) :
    x ∈ (SubmoduleModel.Sub.stack J).1 ↔ ∀ j, (x ∘ fun i => (i, j)) ∈ (J j).1 :=
  SubmoduleModel.Sub.mem_pi2

theorem stack_eq_sup_map_copyIndex (J : Fin k → T.Sub ι) :
    SubmoduleModel.Sub.stack J = Finset.univ.sup fun j => (J j).map (copyIndex ι j) := by
  refine le_antisymm ?_ (Finset.sup_le fun j _ => ?_)
  · show (SubmoduleModel.Sub.stack J).1 ≤ (Finset.univ.sup fun j => (J j).map (copyIndex ι j)).1
    rw [SubmoduleModel.Sub.val_finset_sup]
    intro x hx
    rw [← sum_arithmetic_action_copy_index_eq x]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => ((J j).map (copyIndex ι j)).1) (Finset.mem_univ j)
        (Submodule.mem_map_of_mem ((mem_pi2 J x).1 hx j))
  · show ((J j).map (copyIndex ι j)).1 ≤ (SubmoduleModel.Sub.stack J).1
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    refine (mem_pi2 J _).2 fun j' => ?_
    by_cases h : j' = j
    · subst h
      have e : (act2 T.toSubmoduleModel.W (copyIndex ι j') y ∘ fun i => (i, j')) = y := by
        funext i
        simp [copyIndex_action_apply]
      exact (congrArg (· ∈ (J j').1) e).mpr hy
    · have e : (act2 T.toSubmoduleModel.W (copyIndex ι j) y ∘ fun i => (i, j')) = 0 := by
        funext i
        simp [copyIndex_action_apply, h]
      exact (congrArg (· ∈ (J j').1) e).mpr (J j').1.zero_mem

theorem mem_comap_lowCoords_bot (n : ℕ) (x : ι × Fin k → T.toSubmoduleModel.W) :
    x ∈ (SubmoduleModel.Sub.comap2 (lowCoords ι k n) (⊥ : T.Sub (ι × Fin k))).1 ↔
      ∀ p : ι × Fin k, (p.2 : ℕ) < n → x p = 0 := by
  show act2 T.toSubmoduleModel.W (lowCoords ι k n) x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toSubmoduleModel.W)) ↔ _
  rw [Submodule.mem_bot, funext_iff]
  refine forall_congr' fun p => ?_
  rw [lowCoords_action_apply]
  by_cases h : (p.2 : ℕ) < n <;> simp [h]

theorem mem_comap_coordSelect_bot (m : Fin k) (x : ι × Fin k → T.toSubmoduleModel.W) :
    x ∈ (SubmoduleModel.Sub.comap2 (coordSelect ι m) (⊥ : T.Sub ι)).1 ↔ ∀ i, x (i, m) = 0 := by
  show act2 T.toSubmoduleModel.W (coordSelect ι m) x ∈ (⊥ : Submodule ℤ (ι → T.toSubmoduleModel.W)) ↔ _
  rw [Submodule.mem_bot, coordSelect, arithmeticAction_selection_apply, funext_iff]
  exact Iff.rfl

theorem le_comap_lowCoords_zero (S : T.Sub (ι × Fin k)) :
    S ≤ SubmoduleModel.Sub.comap2 (lowCoords ι k 0) (⊥ : T.Sub (ι × Fin k)) := by
  show S.1 ≤ (SubmoduleModel.Sub.comap2 (lowCoords ι k 0) (⊥ : T.Sub (ι × Fin k))).1
  intro x _
  rw [mem_comap_lowCoords_bot]
  intro p hp
  exact absurd hp (Nat.not_lt_zero _)

theorem comap_lowCoords_top_eq_bot : SubmoduleModel.Sub.comap2 (lowCoords ι k k) (⊥ : T.Sub (ι × Fin k)) = ⊥ := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  rw [mem_comap_lowCoords_bot]
  show _ ↔ x ∈ (⊥ : Submodule ℤ (ι × Fin k → T.toSubmoduleModel.W))
  rw [Submodule.mem_bot]
  constructor
  · intro h
    funext p
    exact h p p.2.isLt
  · rintro rfl p _
    rfl

theorem comap_lowCoords_inf_eq_succ (m : Fin k) :
    SubmoduleModel.Sub.comap2 (lowCoords ι k m) (⊥ : T.Sub (ι × Fin k)) ⊓ SubmoduleModel.Sub.comap2 (coordSelect ι m) (⊥ : T.Sub ι) =
      SubmoduleModel.Sub.comap2 (lowCoords ι k ((m : ℕ) + 1)) (⊥ : T.Sub (ι × Fin k)) := by
  refine Subtype.ext (Submodule.ext fun x => ?_)
  show x ∈ (SubmoduleModel.Sub.comap2 (lowCoords ι k m) (⊥ : T.Sub (ι × Fin k))).1 ⊓
      (SubmoduleModel.Sub.comap2 (coordSelect ι m) (⊥ : T.Sub ι)).1 ↔ _
  rw [Submodule.mem_inf, mem_comap_lowCoords_bot, mem_comap_coordSelect_bot, mem_comap_lowCoords_bot]
  constructor
  · rintro ⟨h1, h2⟩ p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hp | hp
    · exact h1 p hp
    · have e : p = (p.1, m) := Prod.ext rfl (Fin.ext hp)
      rw [e]
      exact h2 p.1
  · intro h
    exact ⟨fun p hp => h p (Nat.lt_succ_of_lt hp), fun i => h (i, m) (Nat.lt_succ_self _)⟩

theorem map_coordSelect_le_of_le_stack (J : Fin k → T.Sub ι) (m : Fin k) {S : T.Sub (ι × Fin k)}
    (hS : S ≤ SubmoduleModel.Sub.stack J) : S.map (coordSelect ι m) ≤ J m := by
  have hS' : S.1 ≤ (SubmoduleModel.Sub.stack J).1 := hS
  show (S.map (coordSelect ι m)).1 ≤ (J m).1
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  have h := (mem_pi2 J x).1 (hS' hx) m
  rwa [coordSelect, arithmeticAction_selection_apply]

end Auxiliary39

open Auxiliary39

theorem stack_mem_closed (T : Closed2) (J : Fin k → T.Sub ι) (hIndexJ : ∀ v, J v ∈ T.C ι) :
    SubmoduleModel.Sub.stack J ∈ T.C (ι × Fin k) := by
  rw [stack_eq_sup_map_copyIndex]
  exact Finset.sup_induction (p := fun S => S ∈ T.C (ι × Fin k)) (T.bot_mem' _)
    (fun _ ha _ hb => (T.C _).supClosed ha hb) fun j _ => T.mapMem _ _ (hIndexJ j)

theorem rel_stack_le_sum (T : Closed2) (J : Fin k → T.Sub ι) (hIndexJ : ∀ v, J v ∈ T.C ι)
    {B : T.Sub (ι × Fin k)} (hB : B ∈ T.C (ι × Fin k)) (hBLeStack : B ≤ SubmoduleModel.Sub.stack J) (W : Fin k → T.Sub ι)
    (hW : ∀ m, W m ≤ (B ⊓ SubmoduleModel.Sub.comap2 (low ι m) ⊥).map (coordSelect ι m)) :
    T.rel (SubmoduleModel.Sub.stack J) B ≤ ∑ m, T.rel (J m) (W m) := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ≥0∞, ∀ i (h : i < k), g i = T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) :=
    ⟨fun i => if h : i < k then T.rel (J ⟨i, h⟩) (W ⟨i, h⟩) else 0, fun i h => dif_pos h⟩
  have key : ∀ n, n ≤ k → T.rel (SubmoduleModel.Sub.stack J) B ≤ (∑ i ∈ Finset.range n, g i) +
      T.rel (SubmoduleModel.Sub.stack J ⊓ SubmoduleModel.Sub.comap2 (lowCoords ι k n) ⊥)
        (B ⊓ SubmoduleModel.Sub.comap2 (lowCoords ι k n) ⊥) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_add, inf_eq_left.2 (le_comap_lowCoords_zero _),
        inf_eq_left.2 (le_comap_lowCoords_zero _)]
    | succ n ih =>
      intro hn
      obtain ⟨m, rfl⟩ : ∃ m : Fin k, (m : ℕ) = n := ⟨⟨n, hn⟩, rfl⟩
      have ih' := ih (Nat.le_of_lt m.isLt)
      have hgm : g m = T.rel (J m) (W m) := hg m m.isLt
      have hA : SubmoduleModel.Sub.stack J ⊓ SubmoduleModel.Sub.comap2 (lowCoords ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.inf_comap _ _ (stack_mem_closed T J hIndexJ) _ (T.bot_mem' _)
      have hB' : B ⊓ SubmoduleModel.Sub.comap2 (lowCoords ι k m) ⊥ ∈ T.C (ι × Fin k) :=
        T.inf_comap _ _ hB _ (T.bot_mem' _)
      have hle : B ⊓ SubmoduleModel.Sub.comap2 (lowCoords ι k m) ⊥ ≤ SubmoduleModel.Sub.stack J ⊓ SubmoduleModel.Sub.comap2 (lowCoords ι k m) ⊥ :=
        inf_le_inf_right _ hBLeStack
      have split := rel_eq_rel_map_add_rel_kernel T hA hB' hle (coordSelect ι m)
      rw [inf_assoc, inf_assoc, comap_lowCoords_inf_eq_succ] at split
      have hWAtM := hW m
      rw [low_eq_low_coords] at hWAtM
      have hMappedInfRel : T.rel ((SubmoduleModel.Sub.stack J ⊓ SubmoduleModel.Sub.comap2 (lowCoords ι k m) ⊥).map (coordSelect ι m))
          ((B ⊓ SubmoduleModel.Sub.comap2 (lowCoords ι k m) ⊥).map (coordSelect ι m)) ≤ T.rel (J m) (W m) :=
        (InterpolationInjectivity.rel_mono_left T (map_coordSelect_le_of_le_stack J m inf_le_left)).trans
          (InterpolationInjectivity.rel_anti_right T hWAtM)
      rw [Finset.sum_range_succ, hgm, add_assoc]
      refine ih'.trans ?_
      rw [split]
      exact add_le_add le_rfl (add_le_add hMappedInfRel le_rfl)
  have hk := key k le_rfl
  rw [comap_lowCoords_top_eq_bot, inf_bot_eq, inf_bot_eq, T.rel_eq_zero_of_le (le_refl (⊥ : T.Sub (ι × Fin k))),
    add_zero] at hk
  refine hk.trans (le_of_eq ?_)
  rw [Finset.sum_range fun i => g i]
  exact Finset.sum_congr rfl fun m _ => hg m m.isLt

end ZetaTheory.Probabilistic.StackedRelative
