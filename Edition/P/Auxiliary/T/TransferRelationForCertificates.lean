/- Reading edition
Defines a transfer relation between weighted subobjects that moves certificates with a
guaranteed gain, and proves reflexive reindexing, transitivity, associativity, shifts,
integer-matrix steps and additivity of weights.
-/

module

public import P.Auxiliary.C.ConeInputEstimateAssembly
public import P.Auxiliary.C.ConeSubmoduleReindexing

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
open SubmoduleReindexing
variable {A : ArithmeticModel} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem Elimination2.reindex3 {S : A.M.Sub ι} {T : A.M.Sub κ} {a : ι → ℝ} {b : κ → ℝ} {X y} (h : A.Elimination2 ι S a 0 X y)
    (e : ι ≃ κ) (hT : ArithmeticModel.perm_matrix e S = T) (hb : ∀ i, b (e i) = a i) : A.Elimination2 κ T b 0 X y := by
  have hab : (fun k => a (e.symm k)) = b := funext fun k => by rw [← hb, e.apply_symm_apply]
  have h' := h.perm_matrix e
  rwa [hT, hab] at h'

theorem mapDefect_le_blockSum (S : A.M.Sub (ι ⊕ κ)) (T : A.M.Sub μ) (T' : A.M.Sub ν) :
    A.globalMapDefect (projLeft ι κ) S ≤
      A.globalMapDefect (projLeft (ι ⊕ μ) (κ ⊕ ν)) (perm_matrix (Equiv.sumSumSumComm ι κ μ ν) (blockSum2 S (blockSum2 T T'))) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  rw [leftProjectionMatrix_sum, extendedLocalDefect_reindex, extendedLocalDefect_blockDiagonal]
  exact le_self_add

theorem Elimination2.combine2 {S : A.M.Sub (ι ⊕ κ)} {T : A.M.Sub μ} {T' : A.M.Sub ν} {a : ι → ℝ} {a' : κ → ℝ}
    {b : μ → ℝ} {b' : ν → ℝ} {X X' y y'} (h' : A.Elimination2 (κ ⊕ ν) (blockSum2 (flat S) T') (Sum.elim a' b') 0 X' y')
    (h : A.Elimination2 (ι ⊕ μ) (blockSum2 (sharp_inequalities_and_all_degrees S) T) (Sum.elim a b) 0 X y) :
    ∃ X'', X' + A.globalMapDefect (projLeft ι κ) S + X ≤ X'' ∧ A.Elimination2 ((ι ⊕ κ) ⊕ (μ ⊕ ν)) (blockSum2 S (blockSum2 T T'))
      (Sum.elim (Sum.elim a a') (Sum.elim b b')) 0 X'' (y + y') := by
  rw [← flat_permuted_directSum (V := T)] at h'
  rw [← leftProjection_permuted_directSum (T' := T')] at h
  obtain ⟨X'', hX, hc⟩ := h'.of_flat_and_projection h
  refine ⟨X'', le_trans ?_ hX, ?_⟩
  · gcongr
    exact mapDefect_le_blockSum S T T'
  · rw [Sum.elim_zero_zero] at hc
    refine hc.reindex3 (Equiv.sumSumSumComm ι κ μ ν).symm (perm_matrix_symm_of_eq rfl) ?_
    rintro ((i | i) | (i | i)) <;> rfl

variable (A) in
def canTransfer (S : A.M.Sub ι) (a : ι → ℝ) (T : A.M.Sub κ) (b : κ → ℝ) (d : ℝ) : Prop :=
  ∀ (X : ℝ≥0∞) (y : ℝ), A.Elimination2 ι S a 0 X y → ∃ X' y', X ≤ X' ∧ y + d ≤ y' ∧ A.Elimination2 κ T b 0 X' y'

namespace canTransfer
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {V : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {c : μ → ℝ} {d d' : ℝ}

theorem mono (h : A.canTransfer S a T b d) (hd : d' ≤ d) : A.canTransfer S a T b d' := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  exact ⟨X', y', hX, by linarith, hc'⟩

theorem trans (h : A.canTransfer S a T b d) (h' : A.canTransfer T b V c d') : A.canTransfer S a V c (d + d') := fun X y hc => by
  obtain ⟨X', y', hX, hy, hc'⟩ := h X y hc
  obtain ⟨X'', y'', hX', hy', hFinalProperty⟩ := h' X' y' hc'
  exact ⟨X'', y'', hX.trans hX', by linarith, hFinalProperty⟩

theorem reindex3 (e : ι ≃ κ) (hT : perm_matrix e S = T) (hb : ∀ i, b (e i) = a i) : A.canTransfer S a T b 0 :=
  fun X y hc => ⟨X, y, le_rfl, (add_zero y).le, hc.reindex3 e hT hb⟩

theorem box_assoc2 : A.canTransfer (blockSum2 (blockSum2 S T) V) (Sum.elim (Sum.elim a b) c)
    (blockSum2 S (blockSum2 T V)) (Sum.elim a (Sum.elim b c)) 0 :=
  reindex3 (Equiv.sumAssoc ι κ μ) perm_matrix_sumAssoc_directSum (by rintro ((i | i) | i) <;> rfl)

theorem assoc_left : A.canTransfer (blockSum2 S (blockSum2 T V)) (Sum.elim a (Sum.elim b c))
    (blockSum2 (blockSum2 S T) V) (Sum.elim (Sum.elim a b) c) 0 :=
  reindex3 (Equiv.sumAssoc ι κ μ).symm (perm_matrix_symm_of_eq perm_matrix_sumAssoc_directSum) (by rintro (i | i | i) <;> rfl)

theorem swap : A.canTransfer (blockSum2 S (blockSum2 T V)) (Sum.elim a (Sum.elim b c))
    (blockSum2 T (blockSum2 S V)) (Sum.elim b (Sum.elim a c)) 0 :=
  reindex3 (sumLeftComm ι κ μ) perm_matrix_sumLeftComm_directSum (by rintro (i | i | i) <;> rfl)

theorem left (e : ι ≃ κ) (hT : perm_matrix e S = T) (hb : ∀ i, b (e i) = a i) :
    A.canTransfer (blockSum2 S V) (Sum.elim a c) (blockSum2 T V) (Sum.elim b c) 0 :=
  reindex3 (e.sumCongr (Equiv.refl μ)) (by rw [perm_matrix_sumCongr_directSum, hT, perm_matrix_refl])
    (by rintro (i | i); exacts [hb i, rfl])

theorem right (e : ι ≃ κ) (hT : perm_matrix e S = T) (hb : ∀ i, b (e i) = a i) :
    A.canTransfer (blockSum2 V S) (Sum.elim c a) (blockSum2 V T) (Sum.elim c b) 0 :=
  reindex3 ((Equiv.refl μ).sumCongr e) (by rw [perm_matrix_sumCongr_directSum, hT, perm_matrix_refl])
    (by rintro (i | i); exacts [rfl, hb i])

theorem shift (α : ℝ) {a' : ι → ℝ} (hb : ∀ i, a' i = a i + α) :
    A.canTransfer S a S a' (α * FiniteRankModel.size2 S) := fun X y hc => by
  obtain rfl : a' = fun i => a i + α := funext hb
  exact ⟨X, _, le_rfl, le_rfl, hc.shift α⟩

theorem binomialRowFactor {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec)
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) :
    A.canTransfer (blockSum2 (commutant_bound_of_pow_sub g S) V) (Sum.elim b c) (blockSum2 (blockSum2 S ⊥) V) (Sum.elim (Sum.elim a b) c) (-logRowSupport g) :=
  fun X y hc => by
    obtain ⟨X', y', hX, hy, hc'⟩ := hc.binomialRowFactor hg hab
    exact ⟨X', y', le_self_add.trans hX, by linarith, hc'⟩

theorem flat (Q : A.M.Sub (ι ⊕ κ)) : A.canTransfer (blockSum2 (flat Q) V) (Sum.elim 0 c) (blockSum2 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := Elimination2.self2 (blockSum2 (sharp_inequalities_and_all_degrees Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : ι ⊕ Empty → ℝ) = Sum.elim (0 : ι → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := hc.combine2 h₀
  refine ⟨X', _, (le_self_add.trans le_self_add).trans hX, by simp, hc'.reindex3
    ((Equiv.refl _).sumCongr ((Equiv.sumComm _ _).trans (Equiv.sumEmpty μ Empty))) ?_ ?_⟩
  · rw [perm_matrix_sumCongr_directSum, perm_matrix_refl, perm_matrix_trans, perm_matrix_sumComm_directSum, perm_matrix_sumEmpty_directSum]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, i.elim, rfl]

theorem sharp_inequalities_and_all_degrees (Q : A.M.Sub (ι ⊕ κ)) : A.canTransfer (blockSum2 (sharp_inequalities_and_all_degrees Q) V) (Sum.elim 0 c) (blockSum2 Q V) (Sum.elim 0 c) 0 := by
  intro X y hc
  obtain ⟨X₀, h₀⟩ := Elimination2.self2 (blockSum2 (ArithmeticModel.flat Q) (⊥ : A.M.Sub Empty)) 0
  have hz : (fun _ => 0 : κ ⊕ Empty → ℝ) = Sum.elim (0 : κ → ℝ) (0 : Empty → ℝ) := Sum.elim_zero_zero.symm
  rw [hz] at h₀
  obtain ⟨X', hX, hc'⟩ := h₀.combine2 hc
  refine ⟨X', _, le_add_self.trans hX, by simp, hc'.reindex3
    ((Equiv.refl _).sumCongr (Equiv.sumEmpty μ Empty)) ?_ ?_⟩
  · rw [perm_matrix_sumCongr_directSum, perm_matrix_refl, perm_matrix_sumEmpty_directSum]
  · rintro ((i | i) | (i | i))
    exacts [rfl, rfl, rfl, i.elim]

end canTransfer

theorem weight_sum_elim (U : ι → A.M.Sub Unit) (U' : κ → A.M.Sub Unit) (a : ι → ℝ) (a' : κ → ℝ) :
    A.weightedEntropyBound (Sum.elim U U') (Sum.elim a a') = A.weightedEntropyBound U a + A.weightedEntropyBound U' a' := by
  simp [weightedEntropyBound, Fintype.sum_sum_type]

theorem weight_comp_equiv (e : κ ≃ ι) (U : ι → A.M.Sub Unit) (a : ι → ℝ) :
    A.weightedEntropyBound (U ∘ e) (a ∘ e) = A.weightedEntropyBound U a :=
  e.sum_comp fun j => a j * FiniteRankModel.size2 (U j) + Real.binEntropy (FiniteRankModel.size2 (U j))

theorem weight_bot (a : ι → ℝ) : A.weightedEntropyBound (fun _ => ⊥) a = 0 := by
  simp [weightedEntropyBound, FiniteRankModel.dim_bot]

theorem weight_of_isEmpty [IsEmpty ι] (U : ι → A.M.Sub Unit) (a : ι → ℝ) : A.weightedEntropyBound U a = 0 := by
  simp [weightedEntropyBound]

end ArithmeticModel
end AuxiliaryTheory
