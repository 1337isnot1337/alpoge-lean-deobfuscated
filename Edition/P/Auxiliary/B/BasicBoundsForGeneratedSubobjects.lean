/- Reading edition
Defines when a subobject is bounded by basic subobjects through transfers, shows closure
under reindexing, projections, block sums, powers and injective maps, and proves every
generated subobject admits such a bound.
-/

module

public import P.Auxiliary.T.TransferRelationForCertificates

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace ArithmeticModel
open SubmoduleReindexing
variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def hasBasicBound (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.basicSubs) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.canTransfer (blockSum2 S S') (Sum.elim 0 a') (blockSum2 (LocalModels.productSub U) S') (Sum.elim a₀ a') (A.weightedEntropyBound U a₀ - B)

namespace hasBasicBound
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem exists_power_series_correction {U : A.M.Sub Unit} (hU : U ∈ A.basicSubs) : A.hasBasicBound U (A.weightedEntropyBound (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [constPow_unit_eq, sub_self]
  exact canTransfer.reindex3 (Equiv.refl _) perm_matrix_refl fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.hasBasicBound S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [weight_of_isEmpty, sub_self, eq_of_isEmpty (LocalModels.productSub _) S]
  exact canTransfer.reindex3 (Equiv.refl _) perm_matrix_refl fun _ => rfl

theorem of_transfer (h : A.hasBasicBound S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.canTransfer (blockSum2 T S') (Sum.elim 0 a') (blockSum2 S S') (Sum.elim 0 a') 0) : A.hasBasicBound T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem perm_matrix (h : A.hasBasicBound S B) (e : ι ≃ κ) : A.hasBasicBound (perm_matrix e S) B :=
  h.of_transfer fun _ _ => canTransfer.left e.symm (perm_matrix_symm_of_eq rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.hasBasicBound Q B) : A.hasBasicBound (flat Q) B := h.of_transfer fun _ _ => canTransfer.flat Q

theorem sharp_inequalities_and_all_degrees {Q : A.M.Sub (ι ⊕ κ)} (h : A.hasBasicBound Q B) : A.hasBasicBound (sharp_inequalities_and_all_degrees Q) B := h.of_transfer fun _ _ => canTransfer.sharp_inequalities_and_all_degrees Q

theorem blockSum2 (h : A.hasBasicBound S B) (h' : A.hasBasicBound T B') : A.hasBasicBound (blockSum2 S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [sigmaTensor_sum_elim, weight_sum_elim, ← Sum.elim_zero_zero]
  refine ((((canTransfer.box_assoc2.trans (h _ _)).trans canTransfer.swap).trans (h' _ _)).trans canTransfer.assoc_left).mono ?_
  linarith

theorem replicate2 (h : A.hasBasicBound S B) (n : ℕ) : A.hasBasicBound (replicate2 n S) (n * B) := by
  induction n with
  | zero => simpa using empty (ArithmeticModel.replicate2 0 S)
  | succ n ih =>
    rw [← repeatedCopies_succ, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.blockSum2 ih).perm_matrix _

theorem commutant_bound_of_pow_sub (h : A.hasBasicBound S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.hasBasicBound (commutant_bound_of_pow_sub g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -logRowSupport g - r * FiniteRankModel.size2 S + (A.weightedEntropyBound U a - B) + r * FiniteRankModel.size2 (LocalModels.productSub U)
  refine ⟨A.weightedEntropyBound U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.bot_mem_basicSubs⟩,
    fun V c => ?_⟩
  have gate : A.canTransfer (ArithmeticModel.blockSum2 (ArithmeticModel.commutant_bound_of_pow_sub g S) V) (Sum.elim 0 c) (ArithmeticModel.blockSum2 S (ArithmeticModel.blockSum2 ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-logRowSupport g + 0) :=
    (canTransfer.binomialRowFactor hg fun k i _ => by simpa using hr (k, i)).trans canTransfer.box_assoc2
  have down : A.canTransfer (ArithmeticModel.blockSum2 S (ArithmeticModel.blockSum2 (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    canTransfer.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.canTransfer (ArithmeticModel.blockSum2 (LocalModels.productSub U) (ArithmeticModel.blockSum2 (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    canTransfer.shift r (by rintro (i | i | i) <;> simp)
  rw [sigmaTensor_sum_elim, sigmaTensor_bot]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans canTransfer.assoc_left).mono (le_of_eq ?_)
  simp only [d, FiniteRankModel.dim_sum]
  ring

theorem bound (h : A.hasBasicBound S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.basicSubs) {c : μ → ℝ} {X y}
    (hc : A.Elimination2 (ι ⊕ μ) (ArithmeticModel.blockSum2 S (LocalModels.productSub V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.weightedEntropyBound V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← sigmaTensor_sum_elim] at hc'
  obtain ⟨hX', hle⟩ := hc'.ne_top_and_to_real_add_le (Sum.forall.2 ⟨hU, hV⟩)
  rw [weight_sum_elim] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem mapDefect_ne_top {Q : A.M.Sub (ι ⊕ κ)} (h : A.hasBasicBound Q B) : A.globalMapDefect (projLeft ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := Elimination2.self2 (ArithmeticModel.flat Q) 0
  obtain ⟨X, h₀⟩ := Elimination2.self2 (ArithmeticModel.sharp_inequalities_and_all_degrees Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.of_flat_and_projection h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.reindex3 (T := ArithmeticModel.blockSum2 Q (LocalModels.productSub (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (perm_matrix_symm_of_eq perm_matrix_sumEmpty_directSum) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end hasBasicBound

theorem exists_bound_of_generated {S : A.M.Sub ι} (h : A.Generated S) : ∃ B, A.hasBasicBound S B := by
  refine generated_induction (P := fun ι _ S => ∃ B, A.hasBasicBound S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, hasBasicBound.exists_power_series_correction hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.blockSum2 h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.perm_matrix e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.commutant_bound_of_pow_sub hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.sharp_inequalities_and_all_degrees⟩

theorem mapDefect_le_graph [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalMapDefect t S ≤ A.globalMapDefect (projLeft κ ι) (commutant_bound_of_pow_sub (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := extendedLocalDefect_mul_le ℓ (projLeft κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [leftProjectionMatrix_mul_fromRows, extendedLocalDefect_of_left_inverse ℓ split, add_zero] at this

end ArithmeticModel
end AuxiliaryTheory
