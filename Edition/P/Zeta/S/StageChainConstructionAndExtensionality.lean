/- Reading edition
Constructs a stage chain terminating at any bounded scheme table by induction on total
size and proves invariance of level sets and endpoint disjointness under agreement below
the cutoff.
-/

module

public import P.Zeta.S.StageChainCompatibilityPredicates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Evaluation7

theorem sum_add_eq_of_eq_ne {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∈ s) (u w : α → ℕ)
    (h : ∀ x ∈ s, x ≠ a → u x = w x) : ∑ x ∈ s, u x + w a = ∑ x ∈ s, w x + u a := by
  rw [← Finset.add_sum_erase s u ha, ← Finset.add_sum_erase s w ha,
    Finset.sum_congr rfl fun x hx => h x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)]
  ring

open Classical in
theorem total_size_update_add_old (E : ZeroDensityData2 L) (g : DepthProfile L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) (hj : j < E.index7) (v : ℕ) :
    E.total_layout_size_le (Function.update g τ (Function.update (g τ) j v)) + g τ j = E.total_layout_size_le g + v := by
  have hout := sum_add_eq_of_eq_ne (Finset.mem_univ τ)
    (fun τ' => ∑ j' ∈ Finset.range E.index7, Function.update g τ (Function.update (g τ) j v) τ' j')
    (fun τ' => ∑ j' ∈ Finset.range E.index7, g τ' j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  have hBounds2 := sum_add_eq_of_eq_ne (Finset.mem_range.mpr hj) (fun j' => Function.update (g τ) j v j')
    (fun j' => g τ j') (fun x _ hx => by simp only [Function.update_of_ne hx])
  simp only [Function.update_self] at hout hBounds2
  unfold ZetaTheory.ZeroDensityData2.total_layout_size_le
  omega

open Classical in
theorem exists_stage_chain_of_size (E : ZeroDensityData2 L) (m : ℕ) : ∀ (n : ℕ) (f : DepthProfile L), (∀ τ j, f τ j ≤ m) →
    E.total_layout_size_le f = n → ∃ F : ℕ → DepthProfile L, E.IsBoundedIncrementSequence m n F ∧ ∀ τ, ∀ j < E.index7, F n τ j = f τ j := by
  intro n
  induction n with
  | zero =>
    intro f _ hLayoutSizeLe
    refine ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ _ => Nat.zero_le _⟩, ?_⟩
    intro τ j hj
    unfold ZetaTheory.ZeroDensityData2.total_layout_size_le at hLayoutSizeLe
    have h1 := (Finset.sum_eq_zero_iff.mp hLayoutSizeLe) τ (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff.mp h1) j (Finset.mem_range.mpr hj)
    rw [h2]
    rfl
  | succ n ih =>
    intro f hf hLayoutSizeLe
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.index7 ∧ 0 < f τ j := by
      by_contra hNonzero
      push_neg at hNonzero
      have h0 : E.total_layout_size_le f = 0 := by
        unfold ZetaTheory.ZeroDensityData2.total_layout_size_le
        exact Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun j hj =>
          Nat.le_zero.mp (hNonzero τ j (Finset.mem_range.mp hj))
      omega
    have hStep := total_size_update_add_old E f τ j hj (f τ j - 1)
    obtain ⟨f', hf'⟩ : ∃ f' : DepthProfile L, f' = Function.update f τ (Function.update (f τ) j (f τ j - 1)) := ⟨_, rfl⟩
    rw [← hf'] at hStep
    have hTotalEq : E.total_layout_size_le f' = n := by omega
    have hFUpdate : ∀ τ' j', f' τ' j' = if τ' = τ ∧ j' = j then f τ j - 1 else f τ' j' := by
      intro τ' j'
      rw [hf']
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    have hfPrimeLe : ∀ τ' j', f' τ' j' ≤ m := by
      intro τ' j'
      rw [hFUpdate]
      split_ifs with h
      · have := hf τ j; omega
      · exact hf τ' j'
    obtain ⟨F', hC, hA⟩ := ih f' hfPrimeLe hTotalEq
    have hnext : ∀ τ' j', Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)) τ' j' =
        if τ' = τ ∧ j' = j then F' n τ j + 1 else F' n τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2; simp
        · simp [h2]
      · simp [h1]
    refine ⟨fun i => if i ≤ n then F' i else
      Function.update (F' n) τ (Function.update (F' n τ) j (F' n τ j + 1)), ⟨?_, ?_, ?_⟩, ?_⟩
    · simp only [Nat.zero_le, if_true]
      exact hC.1
    · intro i hi
      by_cases hBounds2 : i < n
      · obtain ⟨τ', j', hj', heq⟩ := hC.2.1 i hBounds2
        refine ⟨τ', j', hj', ?_⟩
        simp only [show i + 1 ≤ n from hBounds2, show i ≤ n from hBounds2.le, if_true]
        exact heq
      · obtain rfl : i = n := by omega
        refine ⟨τ, j, hj, ?_⟩
        simp only [if_neg (Nat.not_succ_le_self i), if_pos (le_refl i)]
    · intro i hi τ' j'
      by_cases hBounds2 : i ≤ n
      · simp only [hBounds2, if_true]
        exact hC.2.2 i hBounds2 τ' j'
      · simp only [hBounds2, if_false]
        rw [hnext]
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          have h3 := hA τ' j' hj
          rw [hFUpdate, if_pos ⟨rfl, rfl⟩] at h3
          have := hf τ' j'
          omega
        · exact hC.2.2 n le_rfl τ' j'
    · intro τ' j' hj'
      simp only [if_neg (Nat.not_succ_le_self n)]
      rw [hnext]
      have h3 := hA τ' j' hj'
      rw [hFUpdate] at h3
      split_ifs at h3 ⊢ with h
      · obtain ⟨rfl, rfl⟩ := h
        omega
      · exact h3

end Evaluation7

theorem exists_maximizing_filtration (E : ZeroDensityData2 L) (m : ℕ) (f : DepthProfile L) (hf : ∀ τ j, f τ j ≤ m) :
    ∃ F : ℕ → DepthProfile L, E.IsBoundedIncrementSequence m (E.total_layout_size_le f) F ∧ ∀ τ, ∀ j < E.index7, F (E.total_layout_size_le f) τ j = f τ j :=
  Evaluation7.exists_stage_chain_of_size E m _ f hf rfl

theorem class_eq_of_eventually_eq (E : ZeroDensityData2 L) {f g : DepthProfile L} (h : ∀ τ, ∀ j < E.index7, f τ j = g τ j) : E.weightLevelSet f = E.weightLevelSet g := by
  funext τ k μ
  unfold ZetaTheory.ZeroDensityData2.weightLevelSet
  exact Finset.sum_congr rfl fun j hj => by rw [h τ j (Finset.mem_range.mp hj)]

theorem disjoint_of_eq_on_lt (E : ZeroDensityData2 L) {f g f' g' : DepthProfile L} (h : ∀ τ, ∀ j < E.index7, f τ j = g τ j)
    (h' : ∀ τ, ∀ j < E.index7, f' τ j = g' τ j) (hT : E.disjointSupports f f') : E.disjointSupports g g' := by
  intro x y hx hy h1 h2
  exact hT x y hx hy (by rwa [h x.1 x.2 hx]) (by rwa [h' y.1 y.2 hy])

end ZetaTheory.ZeroDensityData2.StageChainGram

end
