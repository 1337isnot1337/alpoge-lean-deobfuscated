/- Reading edition
Defines upper bounds and attainable lower estimates using finite families of basic
subobjects, then establishes scaling bounds and rules for combining witnesses.
-/

module

public import P.Auxiliary.C.ConeInputEstimateAssembly
import P.Auxiliary.B.BasicBoundsForGeneratedSubobjects

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
open SubmoduleReindexing
variable (A : ArithmeticModel) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def HasConeUpperBound (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a₀ : Fin n → ℝ), (∀ j, U j ∈ A.basicSubs) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ) (X : ℝ≥0∞) (y : ℝ),
      A.Elimination2 (ι ⊕ μ) (blockSum2 S S') (Sum.elim 0 a') 0 X y →
      ∃ X' y', X ≤ X' ∧ y - B + A.weightedEntropyBound U a₀ ≤ y' ∧
        A.Elimination2 (Fin n ⊕ μ) (blockSum2 (LocalModels.productSub U) S') (Sum.elim a₀ a') 0 X' y'

def HasConeLowerBound (S : A.M.Sub ι) (α s : ℝ) : Prop :=
  ∃ (n : ℕ) (U : Fin n → A.M.Sub Unit) (a : Fin n → ℝ) (X : ℝ≥0∞) (y : ℝ), (∀ j, U j ∈ A.basicSubs) ∧
    A.Elimination2 (ι ⊕ Fin n) (blockSum2 S (LocalModels.productSub U)) (Sum.elim (fun _ => α) a) 0 X y ∧
    (X = ∞ ∨ s ≤ X.toReal + y - A.weightedEntropyBound U a)

variable {A}
private theorem upper_bound_iff_fintype_witness {S : A.M.Sub ι} {B : ℝ} : A.HasConeUpperBound S B ↔ A.hasBasicBound S B := by
  constructor
  · rintro ⟨n, U, a, hU, h⟩
    refine ⟨Fin n, inferInstance, U, a, hU, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ := h S' a' X y hc
    exact ⟨X', y', hX, by linarith, hc'⟩
  · rintro ⟨ν, _, U, a, hU, h⟩
    let e := Fintype.equivFin ν
    refine ⟨_, U ∘ e.symm, a ∘ e.symm, fun j => hU _, fun S' a' X y hc => ?_⟩
    obtain ⟨X', y', hX, hy, hc'⟩ :=
      (h S' a').trans (canTransfer.left (b := a ∘ e.symm) e (perm_matrix_sigmaTensor e U) fun i => by simp) X y hc
    exact ⟨X', y', hX, by rw [weight_comp_equiv]; linarith, hc'⟩

private theorem lower_bound_of_fintype_witness {S : A.M.Sub ι} {α s : ℝ} {U : μ → A.M.Sub Unit} {a : μ → ℝ} {X y}
    (hU : ∀ j, U j ∈ A.basicSubs) (hc : A.Elimination2 (ι ⊕ μ) (blockSum2 S (LocalModels.productSub U)) (Sum.elim (fun _ => α) a) 0 X y)
    (hs : X ≠ ∞ → s ≤ X.toReal + y - A.weightedEntropyBound U a) : A.HasConeLowerBound S α s := by
  let e := Fintype.equivFin μ
  obtain ⟨X', y', hX, hy, hc'⟩ := canTransfer.right (b := a ∘ e.symm) e (perm_matrix_sigmaTensor e U) (fun i => by simp) X y hc
  refine ⟨_, U ∘ e.symm, a ∘ e.symm, X', y', fun j => hU _, hc', or_iff_not_imp_left.2 fun hX' => ?_⟩
  have := hs (ne_top_of_le_ne_top hX' hX)
  have := ENNReal.toReal_mono hX' hX
  rw [weight_comp_equiv]
  linarith

theorem exists_upper_bound_of_generated {S : A.M.Sub ι} (h : A.Generated S) : ∃ B, A.HasConeUpperBound S B :=
  (exists_bound_of_generated h).imp fun _ => upper_bound_iff_fintype_witness.2
theorem HasConeUpperBound.le {S : A.M.Sub ι} {B : ℝ} (h : A.HasConeUpperBound S B) (n : ℕ) {s : ℝ}
    (hs : A.HasConeLowerBound (replicate2 n S) 0 s) : s ≤ n * B := by
  obtain ⟨m, V, c, X, y, hV, hc, hs⟩ := hs
  obtain ⟨hX, hle⟩ := ((upper_bound_iff_fintype_witness.1 h).replicate2 n).bound hV hc
  exact (hs.resolve_left hX).trans hle
theorem matrix_cost_ne_top_of_generated (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) : A.globalMapDefect t S ≠ ∞ := by
  classical
  obtain ⟨B, hB⟩ := exists_bound_of_generated (generated_map (intMatrixCast ℚ (Matrix.fromRows t (1 : Matrix ι ι ℤ))) h)
  exact ne_top_of_le_ne_top hB.mapDefect_ne_top (mapDefect_le_graph t S)

variable {α s s' : ℝ}
theorem HasConeLowerBound.mono {S : A.M.Sub ι} (h : A.HasConeLowerBound S α s) (hs : s' ≤ s) : A.HasConeLowerBound S α s' := by
  obtain ⟨n, U, a, X, y, hU, hc, hX⟩ := h
  exact ⟨n, U, a, X, y, hU, hc, hX.imp id fun h => hs.trans h⟩
theorem HasConeLowerBound.perm_matrix {S : A.M.Sub ι} (h : A.HasConeLowerBound S α s) (e : ι ≃ κ) : A.HasConeLowerBound (perm_matrix e S) α s := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  refine ⟨n, U, a, X, y, hU, hc.reindex3 (e.sumCongr (Equiv.refl _)) ?_ (by rintro (i | i) <;> rfl), hs⟩
  rw [perm_matrix_sumCongr_directSum, perm_matrix_refl]
theorem HasConeLowerBound.self2 (S : A.M.Sub ι) (α : ℝ) : A.HasConeLowerBound S α (α * FiniteRankModel.size2 S) := by
  obtain ⟨X, hc⟩ := Elimination2.self2 S α
  refine lower_bound_of_fintype_witness (μ := Empty) (U := isEmptyElim) (a := 0) isEmptyElim (hc.reindex3 (Equiv.sumEmpty ι Empty).symm
    (perm_matrix_symm_of_eq perm_matrix_sumEmpty_directSum) fun _ => rfl) fun _ => ?_
  rw [weight_of_isEmpty, sub_zero]
  exact le_add_of_nonneg_left ENNReal.toReal_nonneg
theorem HasConeLowerBound.of_flat_and_projection {S : A.M.Sub (ι ⊕ κ)} (h' : A.HasConeLowerBound (flat S) α s') (h : A.HasConeLowerBound (sharp_inequalities_and_all_degrees S) α s) :
    A.HasConeLowerBound S α (s + s' + (A.globalMapDefect (projLeft ι κ) S).toReal) := by
  obtain ⟨n', U', a', X', y', hU', hc', hs'⟩ := h'
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X'', hX, hRep13⟩ := hc'.combine2 hc
  have hα : Sum.elim (fun _ : ι => α) (fun _ : κ => α) = fun _ => α := Sum.elim_const_const α
  rw [← sigmaTensor_sum_elim, hα] at hRep13
  refine lower_bound_of_fintype_witness (Sum.forall.2 ⟨hU, hU'⟩) hRep13 fun hfin => ?_
  obtain ⟨h₁, hNotDvd7⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  obtain ⟨hFinite3, hτ⟩ := ENNReal.add_ne_top.1 h₁
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add h₁ hNotDvd7, ENNReal.toReal_add hFinite3 hτ] at hle
  have := hs.resolve_left hNotDvd7
  have := hs'.resolve_left hFinite3
  rw [weight_sum_elim]
  linarith
theorem HasConeLowerBound.binomialRowFactor {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {β : ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ α - β) (h : A.HasConeLowerBound (commutant_bound_of_pow_sub g S) β s) :
    A.HasConeLowerBound S α (s + (A.globalMapDefect g S).toReal - logRowSupport g) := by
  obtain ⟨n, U, a, X, y, hU, hc, hs⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hc.binomialRowFactor (a := fun _ => α) hg hab
  have hRep13 := hc'.reindex3 (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => β) a)) _ perm_matrix_sumAssoc_directSum
    (by rintro ((i | i) | i) <;> rfl)
  rw [← sigmaTensor_bot, ← sigmaTensor_sum_elim] at hRep13
  refine lower_bound_of_fintype_witness (Sum.forall.2 ⟨fun _ => A.bot_mem_basicSubs, hU⟩) hRep13 fun hfin => ?_
  obtain ⟨hNotDvd7, hτ⟩ := ENNReal.add_ne_top.1 (ne_top_of_le_ne_top hfin hX)
  have hle := ENNReal.toReal_mono hfin hX
  rw [ENNReal.toReal_add hNotDvd7 hτ] at hle
  have := hs.resolve_left hNotDvd7
  rw [weight_sum_elim, weight_bot]
  linarith
theorem HasConeLowerBound.remove_basic_tensor {S : A.M.Sub ι} {U : μ → A.M.Sub Unit} (hU : ∀ j, U j ∈ A.basicSubs)
    (h : A.HasConeLowerBound (blockSum2 S (LocalModels.productSub U)) α s) : A.HasConeLowerBound S α (s - A.weightedEntropyBound U fun _ => α) := by
  obtain ⟨n, V, a, X, y, hV, hc, hs⟩ := h
  have hc' := hc.reindex3 (b := Sum.elim (fun _ => α) (Sum.elim (fun _ => α) a)) _ perm_matrix_sumAssoc_directSum
    (by rintro ((i | i) | i) <;> rfl)
  rw [← sigmaTensor_sum_elim] at hc'
  refine lower_bound_of_fintype_witness (Sum.forall.2 ⟨hU, hV⟩) hc' fun hfin => ?_
  have := hs.resolve_left hfin
  rw [weight_sum_elim]
  linarith

end ArithmeticModel
end AuxiliaryTheory
