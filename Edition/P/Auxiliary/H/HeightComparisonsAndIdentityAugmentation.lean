/- Reading edition
Proves height comparisons under reindexing and column replacement, then uses nested power
bounds to establish convergence when appended identity columns receive increasingly
negative weights.
-/

module

public import P.Auxiliary.R.RealizationsOfHeightFunctionals
public import P.Auxiliary.G.GaussianHingeDecay

@[expose] public section

open Filter Topology Matrix
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory

variable {N : Type} [SizedIndex N] {Q : PartitionPath N → Prop} {J f : Functional N} {Δ : ℕ → Functional N}
  {ρ κ ρ' κ' : Type}

namespace Scheme2
def joinShiftedUnit [DecidableEq ρ] (s : Scheme2 N ρ κ) (φ : ℝ) : Scheme2 N ρ (κ ⊕ ρ) :=
  ⟨fromCols s.v 1, Sum.elim s.x fun _ => PartitionPath.topPath, Sum.elim s.β fun _ => -φ⟩
def eq_zero_of_zsmul_eq_zero (x : PartitionPath N) (β : ℝ) (x' : PartitionPath N) (β' : ℝ) : Scheme2 N Unit Bool :=
  ⟨of fun _ _ => 1, fun b => if b then x' else x, fun b => if b then β' else β⟩

theorem admissible_append_identity [DecidableEq ρ] {s : Scheme2 N ρ κ} (hz : Q PartitionPath.topPath) (hx : ∀ i, Q (s.x i)) (φ : ℝ) :
    (s.joinShiftedUnit φ).IsStandard Q :=
  ⟨by rintro (i | j); exacts [hx i, hz], fun j => ⟨.inr j, fun j' => by simp [joinShiftedUnit, one_apply]⟩⟩
theorem admissible_weighted_pair {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) : (eq_zero_of_zsmul_eq_zero x β x' β').IsStandard Q :=
  ⟨by rintro (_ | _); exacts [hx, hx'], fun _ => ⟨false, fun _ => rfl⟩⟩
theorem diag_preserves_predicate [DecidableEq ρ] {x : ρ → PartitionPath N} (hx : ∀ j, Q (x j)) (β : ρ → ℝ) : (diagonal2 x β).IsStandard Q :=
  ⟨hx, fun j => ⟨j, fun j' => by simp [diagonal2, one_apply]⟩⟩
theorem IsStandard.sum2 [DecidableEq ρ] [DecidableEq ρ'] {s : Scheme2 N ρ κ} {s' : Scheme2 N ρ' κ'} (h : s.IsStandard Q)
    (h' : s'.IsStandard Q) : (s.sum2 s').IsStandard Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h'.1 i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [Scheme2.sum2, glue2, hi]⟩
  · obtain ⟨i, hi⟩ := h'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [Scheme2.sum2, glue2, hi]⟩
theorem IsStandard.glue2 [DecidableEq ρ] [DecidableEq ρ'] {s : Scheme2 N ρ κ} {s' : Scheme2 N ρ' κ'} (h : s.IsStandard Q)
    (h' : ∀ i, Q (s'.x i)) {u : Matrix ρ κ' ℤ}
    (hu : ∀ j, ∃ i, (∀ j', s'.v j' i = if j' = j then 1 else 0) ∧ ∀ k, u k i = 0) : (s.glue2 u s').IsStandard Q := by
  refine ⟨by rintro (i | i); exacts [h.1 i, h' i], ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := h.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [Scheme2.glue2, hi]⟩
  · obtain ⟨i, hi, hi'⟩ := hu j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [Scheme2.glue2, hi, hi']⟩
end Scheme2

namespace BoxEstimates
variable (h : BoxEstimates Q f) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
include h

theorem height_le_of_column_map {s : Scheme2 N ρ κ} {s' : Scheme2 N ρ' κ'} (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) (e : ρ' ≃ ρ)
    (c : κ' → κ) (hWitness : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i ≤ s.β (c i)) : f s' ≤ f s := by
  refine h.mono s s' (selectionMatrix ℤ e) (selectionMatrix ℤ e.symm) (selectionMatrix ℤ c)ᵀ hs hs' ?_ ?_ ?_ fun i i' hq => ?_
  · rw [selection_mul_selection, e.symm_comp_self, selection_id]
  · rw [selection_mul_selection, e.self_comp_symm, selection_id]
  · classical
    ext j i
    simp [mul_apply, selectionMatrix, hWitness]
  · obtain rfl : i = c i' := by simpa [selectionMatrix] using hq
    exact ⟨(hx i').symm, hβ i'⟩

theorem height_eq_of_reindex {s : Scheme2 N ρ κ} {s' : Scheme2 N ρ' κ'} (hs : s.IsStandard Q) (hs' : s'.IsStandard Q) (e : ρ' ≃ ρ)
    (c : κ' ≃ κ) (hWitness : ∀ j i, s'.v j i = s.v (e j) (c i)) (hx : ∀ i, s'.x i = s.x (c i))
    (hβ : ∀ i, s'.β i = s.β (c i)) : f s' = f s :=
  le_antisymm (h.height_le_of_column_map hs hs' e c hWitness hx fun i => (hβ i).le)
    (h.height_le_of_column_map hs' hs e.symm c.symm (by simp [hWitness]) (by simp [hx]) (by simp [hβ]))

theorem weighted_pair_eq_tower_add {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (Scheme2.eq_zero_of_zsmul_eq_zero x β x' β') = f (Scheme2.pair2 x x' (β' - β)) + β := by
  have e := h.raise (Scheme2.eq_zero_of_zsmul_eq_zero x 0 x' (β' - β)) β (Scheme2.admissible_weighted_pair hx hx' _ _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at e
  refine Eq.trans ?_ e
  simp only [Scheme2.eq_zero_of_zsmul_eq_zero, Scheme2.withShifts]
  congr 2
  funext b
  cases b <;> simp

theorem weighted_pair_comm {x x' : PartitionPath N} (hx : Q x) (hx' : Q x') (β β' : ℝ) :
    f (Scheme2.eq_zero_of_zsmul_eq_zero x β x' β') = f (Scheme2.eq_zero_of_zsmul_eq_zero x' β' x β) :=
  h.height_eq_of_reindex (Scheme2.admissible_weighted_pair hx' hx _ _) (Scheme2.admissible_weighted_pair hx hx' _ _) (.refl _) Equiv.boolNot (fun _ _ => rfl)
    (by rintro (_ | _) <;> rfl) (by rintro (_ | _) <;> rfl)

theorem weighted_pair_self {x : PartitionPath N} (hx : Q x) (β : ℝ) : f (Scheme2.eq_zero_of_zsmul_eq_zero x β x β) = β := by
  have e := h.diag (fun _ : Unit => x) (fun _ => β) fun _ => hx
  rw [Fintype.sum_unique] at e
  have hd := Scheme2.diag_preserves_predicate (fun _ : Unit => hx) fun _ => β
  have ht := Scheme2.admissible_weighted_pair hx hx β β
  refine le_antisymm ?_ ?_
  · exact (h.height_le_of_column_map hd ht (.refl _) (fun _ => ()) (fun _ _ => rfl) (by rintro (_ | _) <;> rfl)
      (by rintro (_ | _) <;> rfl)).trans e.le
  · exact e.ge.trans (h.height_le_of_column_map ht hd (.refl _) (fun _ => false) (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl)

theorem height_update_le {s : Scheme2 N ρ κ} (hs : s.IsStandard Q) [DecidableEq κ] (i : κ) {x' : PartitionPath N} (hx' : Q x') (β' : ℝ) :
    f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ + s.β i ≤
      f s + f (Scheme2.eq_zero_of_zsmul_eq_zero (s.x i) (s.β i) x' β') := by
  let a : Scheme2 N ρ (κ ⊕ Unit) :=
    ⟨fromCols s.v (replicateCol Unit fun j => s.v j i), Sum.elim s.x fun _ => x', Sum.elim s.β fun _ => β'⟩
  have hax : ∀ k, Q (a.x k) := by rintro (k | k); exacts [hs.1 k, hx']
  have ha : a.IsStandard Q := ⟨hax, fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk⟩⟩
  let d : Scheme2 N Unit Unit := Scheme2.diagonal2 (fun _ => s.x i) fun _ => s.β i
  have hd : d.IsStandard Q := Scheme2.diag_preserves_predicate (fun _ => hs.1 i) _
  have ht := Scheme2.admissible_weighted_pair (hs.1 i) hx' (s.β i) β'
  have hb : (d.glue2 (fromCols 0 1) a).IsStandard Q :=
    hd.glue2 hax fun j => (hs.2 j).elim fun k hk => ⟨.inl k, hk, fun _ => rfl⟩
  have h₁ : f ⟨s.v, Function.update s.x i x', Function.update s.β i β'⟩ ≤ f a := by
    refine h.height_le_of_column_map ha ⟨fun k => ?_, hs.2⟩ (.refl _) (fun k => if k = i then .inr () else .inl k) ?_ ?_ ?_
    · rcases eq_or_ne k i with rfl | hk
      · simpa using hx'
      · simpa [hk] using hs.1 k
    all_goals intros; split_ifs with hk <;> simp [a, hk]
  have h₂ := h.degree_blockSum_ge d (fromCols 0 1) a hd ha hb
  have h₃ : f (d.glue2 (fromCols 0 1) a) ≤ f ((Scheme2.eq_zero_of_zsmul_eq_zero (s.x i) (s.β i) x' β').sum2 s) := by
    refine h.mono _ _ (fromBlocks 1 0 (replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks 1 0 (-replicateCol Unit fun j => s.v j i) 1)
      (fromBlocks (of fun b _ => if b then 0 else 1) (fromCols 0 (of fun b _ => if b then 1 else 0))
        (of fun k _ => if k = i then -1 else 0) (fromCols 1 0)) (ht.sum2 hs) hb ?_ ?_ ?_ ?_
    · simp [fromBlocks_multiply]
    · simp [fromBlocks_multiply]
    · ext (j | j) (k | k | k) <;>
        simp [Scheme2.glue2, Scheme2.sum2, Scheme2.eq_zero_of_zsmul_eq_zero, d, a, Scheme2.diagonal2, mul_apply, one_apply]
    · rintro ((_ | _) | k) (k' | k' | k') <;>
        simp +contextual [Scheme2.glue2, Scheme2.sum2, Scheme2.eq_zero_of_zsmul_eq_zero, d, a, Scheme2.diagonal2, one_apply]
  rw [h.add _ _ hd ha, h.diag _ _ fun _ => hs.1 i, Fintype.sum_unique] at h₂
  rw [h.add _ _ ht hs] at h₃
  linarith

theorem height_replace_columns_le {s : Scheme2 N ρ κ} (hs : s.IsStandard Q) {x' : κ → PartitionPath N} (hx' : ∀ i, Q (x' i)) (β' : κ → ℝ) :
    f ⟨s.v, x', β'⟩ ≤ f s + ∑ i, (f (Scheme2.eq_zero_of_zsmul_eq_zero (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := by
  classical
  have key : ∀ A : Finset κ, f ⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ ≤
      f s + ∑ i ∈ A, (f (Scheme2.eq_zero_of_zsmul_eq_zero (s.x i) (s.β i) (x' i) (β' i)) - s.β i) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert i A hi ih =>
      have hA : (⟨s.v, A.piecewise x' s.x, A.piecewise β' s.β⟩ : Scheme2 N ρ κ).IsStandard Q :=
        ⟨fun k => by by_cases hk : k ∈ A <;> simp [hk, hx', hs.1], hs.2⟩
      have := h.height_update_le hA i (hx' i) (β' i)
      simp only [Finset.piecewise_eq_of_notMem _ _ _ hi] at this
      rw [Finset.piecewise_insert, Finset.piecewise_insert, Finset.sum_insert hi]
      linarith
  simpa using key Finset.univ

theorem height_le_append_identity {s : Scheme2 N ρ κ} (hz : Q PartitionPath.topPath) (hs : s.IsStandard Q) (φ : ℝ) : f s ≤ f (s.joinShiftedUnit φ) :=
  h.height_le_of_column_map (Scheme2.admissible_append_identity hz hs.1 φ) hs (.refl _) .inl (fun _ _ => rfl) (fun _ => rfl) fun _ => le_rfl
end BoxEstimates

section Model
variable [DecidableEq N] (hQ : ChainClosure Q)
include hQ

theorem ChainClosure.tower_zero_bounds (hp : ∀ I x x' ϑ, Q x → Q x' → PartitionPath.Comparable3 I x x' →
      f (Scheme2.pair2 x x' ϑ) ≤ ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ) {x : PartitionPath N} (hx : Q x) (ϑ : ℝ) :
    f (Scheme2.pair2 x PartitionPath.topPath ϑ) - ϑ ≤ gaussianHinge x.norm ϑ ∧
      f (Scheme2.pair2 PartitionPath.topPath x ϑ) - ϑ ≤ gaussianHinge x.norm ϑ := by
  obtain ⟨I, hI⟩ := hQ.plus hx
  have e : PartitionPath.quantileDist I PartitionPath.topPath x = PartitionPath.quantileDist I x PartitionPath.topPath := by simp only [PartitionPath.quantileDist, sub_sq_comm]
  have h₁ := hp I x _ ϑ hx hQ.zero hI.compatible_zero2
  have h₂ := hp I _ x ϑ hQ.zero hx hI.compatible_zero2.symm
  rw [e] at h₂
  rw [hI.dist_zero_eq_norm] at h₁ h₂
  constructor <;> linarith

variable (h : importedIsModel Q J Δ) (hf : NestedPowerBound Q J f)
include h hf
omit hQ in
theorem NestedPowerBound.tower_height_le (I : Finset N) (x x' : PartitionPath N) (ϑ : ℝ) (hx : Q x) (hx' : Q x') (hc : PartitionPath.Comparable3 I x x') :
    f (Scheme2.pair2 x x' ϑ) ≤ ϑ + gaussianHinge (PartitionPath.quantileDist I x x') ϑ :=
  (hf.le _ (Scheme2.admissible_weighted_pair hx hx' 0 ϑ)).trans (h.pair I x x' ϑ hx hx' hc).le

theorem NestedPowerBound.tower_zero_bounds {x : PartitionPath N} (hx : Q x) (ϑ : ℝ) :
    f (Scheme2.pair2 x PartitionPath.topPath ϑ) - ϑ ≤ gaussianHinge x.norm ϑ ∧
      f (Scheme2.pair2 PartitionPath.topPath x ϑ) - ϑ ≤ gaussianHinge x.norm ϑ := hQ.tower_zero_bounds (hf.tower_height_le h) hx ϑ

theorem NestedPowerBound.tendsto_append_identity_height [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : Scheme2 N ρ κ} (hs : s.IsStandard Q) :
    Tendsto (fun φ => f (s.joinShiftedUnit φ)) atTop (𝓝 (f s)) := by
  choose c hc using hs.2
  have hs' : s.IsStandard Q := ⟨hs.1, fun j => ⟨c j, hc j⟩⟩
  let d : Scheme2 N ρ (κ ⊕ ρ) := ⟨fromCols s.v 1, Sum.elim s.x (s.x ∘ c), Sum.elim s.β (s.β ∘ c)⟩
  have hd : d.IsStandard Q :=
    ⟨by rintro (i | j); exacts [hs.1 i, hs.1 _], fun j => ⟨.inl (c j), hc j⟩⟩
  have h₁ : f d ≤ f s := hf.additionLawsExistIff.height_le_of_column_map hs' hd (.refl _) (Sum.elim id c)
    (by rintro j (i | i) <;> simp [d, hc, one_apply]) (by rintro (i | i) <;> rfl) (by rintro (i | i) <;> rfl)
  have h₂ : ∀ φ, f (s.joinShiftedUnit φ) ≤ f s + ∑ j, gaussianHinge (s.x (c j)).norm (s.β (c j) + φ) := fun φ => by
    refine (hf.additionLawsExistIff.height_replace_columns_le hd (Scheme2.admissible_append_identity hQ.zero hs.1 φ).1 (s.joinShiftedUnit φ).β).trans (add_le_add h₁ ?_)
    rw [Fintype.sum_sum_type]
    simp only [d, Scheme2.joinShiftedUnit, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, hf.additionLawsExistIff.weighted_pair_self (hs.1 _), sub_self,
      Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (hf.tower_zero_bounds hQ h (hs.1 (c j)) (s.β (c j) + φ)).2
    rw [hf.additionLawsExistIff.weighted_pair_comm (hs.1 _) hQ.zero, hf.additionLawsExistIff.weighted_pair_eq_tower_add hQ.zero (hs.1 _), sub_neg_eq_add]
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (hf.additionLawsExistIff.height_le_append_identity hQ.zero hs') h₂
  simpa using (tendsto_finsetSum _ fun j _ => (tendsto_gaussianHinge_atTop (s.x (c j)).norm).comp
    (tendsto_atTop_add_const_left atTop (s.β (c j)) tendsto_id)).const_add (f s)
end Model

end AuxiliaryTheory
