/- Reading edition
Under AsymptoticCompatibility, gives translated Gram pairings. With NonposPairingOfSwapFixed,
proves opposition, zero pairings, and box sums for UpperStack Q (E ⊓ ker φ).
-/

module

public import P.PrimeCoordinates.U.UpperStacksOfFiniteSubspaces
public import P.PrimeCoordinates.C.ConjugationLimitExtensions

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.Top
open MetricCone
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K} {c : FiniteRankModel.DimensionPreservingMap M N} {V' : N.F}

section Shift
variable {V : M.F} (h : FiniteRankModel.AsymptoticCompatibility c V V')
include h
theorem gram_image_opposite_eq_neg (x : M.F) : pairing2 (c.toFiltration3 x) V' = -pairing2 x V := by
  linarith [(h.isOpposite.compatible_iff_inner_add_eq_zero _).1 (h.eval_pairing_cancels x), h.pairing_preserved x]
theorem gram_image_translated_image (x y : M.F) : pairing2 (c.toFiltration3 x) (c.toFiltration3 y ⊞₂ V') = pairing2 (c.toFiltration3 x) (c.toFiltration3 y) - pairing2 x V := by
  rw [h.isOpposite.symm.inner_box_right_of_cancelsOnSteps (h.eval_pairing_cancels y).symm (h.eval_pairing_cancels x).symm, gram_image_opposite_eq_neg h, sub_eq_add_neg]
theorem norm_opposite_eq : norm2 V' = norm2 V := (norm_inner_dist_of_box_eq_zero h.isOpposite).1.trans (norm_toFiltration c V)
theorem gram_translated_images (x y : M.F) :
    pairing2 (c.toFiltration3 x ⊞₂ V') (c.toFiltration3 y ⊞₂ V') = pairing2 (c.toFiltration3 x) (c.toFiltration3 y) - pairing2 x V - pairing2 y V + norm2 V ^ 2 := by
  have low := h.isOpposite.symm.compatible_box (h.eval_pairing_cancels x).symm h.isOpposite.symm.compatible_left
  rw [h.isOpposite.symm.inner_box_right_of_cancelsOnSteps (h.eval_pairing_cancels y).symm low, inner_comm, gram_image_translated_image h, inner_comm _ V', box_comm, gram_self_box, norm_opposite_eq h,
    inner_comm V', gram_image_opposite_eq_neg h, inner_comm]
  ring
theorem opposite_and_cancels_translated {n n' x : M.F} (ho : Filtration2.IsOpposite n n') (hV : Filtration2.CancelsOnSteps n n' V) (hx : Filtration2.CancelsOnSteps n n' x) :
    Filtration2.IsOpposite (c.toFiltration3 n) (c.toFiltration3 n') ∧ Filtration2.CancelsOnSteps (c.toFiltration3 n) (c.toFiltration3 n') (c.toFiltration3 x ⊞₂ V') := by
  obtain ⟨hOpposite, -, hCancels⟩ := opposite_cancels_map h ho hV
  exact ⟨hOpposite, hOpposite.compatible_box (map_cancellation_and_gram c hOpposite hx).1 hCancels⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : GroupAction2 (finitaryGL p) M} {Q : VectorFiltrationSystem a} (hQ : Q.NonposPairingOfSwapFixed) {E B B' C : CoordSubspace p}
  [FiniteDimensional (ZMod p) E] (h : FiniteRankModel.AsymptoticCompatibility c (UpperStack Q E) V') {u v : CoordSpace p} {φ ψ : CoordDual p}
include hQ h

theorem norm_sq_translated_upperStack (le : B ≤ E) :
    norm2 (c.toFiltration3 (UpperStack Q B) ⊞₂ V') ^ 2 = coordinateFiltrationNormSq Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← inner_self, gram_translated_images h, inner_self, norm_toFiltration, norm_upperStack_sq hQ, norm_upperStack_sq hQ, gram_upperStack_of_le hQ le]
  ring
theorem gram_translated_stacks_lower_bound (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    coordinateFiltrationNormSq Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      pairing2 (c.toFiltration3 (UpperStack Q B) ⊞₂ V') (c.toFiltration3 (UpperStack Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [gram_translated_images h, norm_upperStack_sq hQ, gram_upperStack_of_le hQ le, gram_upperStack_of_le hQ le']
  linarith [common_rank_le_gram_upperStack hQ hC hC', gram_le_gram_toFiltration c (UpperStack Q B) (UpperStack Q B')]
theorem gram_vector_translated_stack_nonneg (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ pairing2 (c.toFiltration3 (Q.F u)) (c.toFiltration3 (UpperStack Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : coordLine u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [gram_image_translated_image h, ← upperStack_line hQ u0, gram_upperStack_of_le hQ (sub.trans le), ← gram_upperStack_of_le hQ sub]
  exact sub_nonneg.2 (gram_le_gram_toFiltration c _ _)
theorem isOpposite_vector_translated_ker_stack (hu : u ∈ E) (hφ : φ u ≠ 0) :
    Filtration2.IsOpposite (c.toFiltration3 (Q.F u)) (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ UpperStack Q (E ⊓ LinearMap.ker φ) = UpperStack Q E := by rw [← upperStack_sup_line hQ out, line_sup_inf_ker_eq hu hφ]
  have hFiltSplit : c.toFiltration3 (UpperStack Q E) = c.toFiltration3 (Q.F u) ⊞₂ c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := ne_zero_of_notMem out
    have sub : coordLine u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine Filtration2.map_box_of_dist_eq2 _ _ _ (h.preserves_dist_of_additivity ?_)
    rw [sum, ← upperStack_line hQ u0, inner_self, inner_comm _ (UpperStack Q (coordLine u)), inner_comm (UpperStack Q E), norm_upperStack_sq hQ,
      gram_upperStack_of_le hQ sub, gram_upperStack_of_le hQ inf_le_left, finrank_span_singleton u0, finrank_eq_finrank_inf_ker_add_one hu hφ]
    push_cast
    ring
  rw [Filtration2.IsOpposite, ← h.isOpposite.symm.box_assoc_of_compatible (h.eval_pairing_cancels _).symm (h.eval_pairing_cancels _).symm, ← hFiltSplit]
  exact h.isOpposite
theorem gram_vector_vector_and_dual_zero (hu : u ∈ E) (hWitness : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    pairing2 (c.toFiltration3 (Q.F u)) (c.toFiltration3 (Q.F v)) = 0 ∧
      pairing2 (c.toFiltration3 (Q.F u)) (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (isOpposite_vector_translated_ker_stack hQ h hWitness h₁).inner_add_inner_nonpos (c.toFiltration3 (Q.F u))
  have h₃ := gram_vector_translated_stack_nonneg hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (gram_vectors_nonneg Q u0 fun e => h₁ (by rw [e, map_zero])).trans (gram_le_gram_toFiltration c _ (Q.F v))
  constructor <;> linarith
theorem dual_gram_zero_and_box_eq (hu : u ∈ E) (hWitness : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    pairing2 (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := finrank_eq_finrank_inf_ker_add_one hu hφ
  have d₂ := finrank_eq_finrank_inf_ker_add_one hWitness h₁
  have d₃ := finrank_eq_finrank_inf_ker_add_one (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := gram_translated_stacks_lower_bound hQ h inf_le_left inf_le_left l₁ l₂
  have le := (isOpposite_vector_translated_ker_stack hQ h hu hφ).inner_add_inner_nonpos (c.toFiltration3 (UpperStack Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [inner_comm, (gram_vector_vector_and_dual_zero hQ h hu hWitness (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, inner_comm] at le
  have n₁ := norm_sq_translated_upperStack hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := norm_sq_translated_upperStack hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := norm_sq_translated_upperStack hQ h l₃
  have p₁ := gram_translated_stacks_lower_bound hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := gram_translated_stacks_lower_bound hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (eq_add_of_norm_le (le_of_sq_le_sq ?_ (normOf_nonneg _)) ?_).symm⟩ <;> rw [normOf_box_sq (_ ⊞₂ V'), zero] <;> linarith

end AuxiliaryTheory.PrimeCoordinates.Top
