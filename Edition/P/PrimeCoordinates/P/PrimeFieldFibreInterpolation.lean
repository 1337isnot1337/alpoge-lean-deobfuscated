/- Reading edition
Establishes empty and single contribution formulas for prime field fibre interpolation and
proves that compatible shifts and Gram pairings sum across the interpolation set.
-/

module

public import P.PrimeCoordinates.W.WeightedFamilyTransportAndLineNorms

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone
variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} {C : Finset (OnePoint (ZMod p))}
  {z z' : OnePoint (ZMod p) → M.F}

private theorem inv_fun_projective_embedding_apply (v : OnePoint (ZMod p)) : Function.invFun (embed2 (K := PrimeFieldClosure p) p) (embed2 p v) = v :=
  Function.leftInverse_invFun (embed2 p).injective v
theorem forall_mem_projective_image {P : OnePoint (ZMod p) → Prop} (h : ∀ v ∈ C, P v) :
    ∀ w ∈ C.map (embed2 (K := PrimeFieldClosure p) p), P (Function.invFun (embed2 p) w) := fun w hw => by
  obtain ⟨v, hWitness, rfl⟩ := Finset.mem_map.1 hw
  rw [inv_fun_projective_embedding_apply]
  exact h v hWitness
theorem projective_op_congr (h : ∀ v ∈ C, z v = z' v) (s) : fibreInterp p C z s = fibreInterp p C z' s := supportFiberLimit_congr p _ _ _ _ (forall_mem_projective_image h)
theorem sum_gram_le_projective_op_gram (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) (s) (u : M.F) :
    ∑ v ∈ C, pairing2 (z v) u ≤ pairing2 (fibreInterp p C z s) u := by
  simpa only [fibreInterp, Finset.sum_map, inv_fun_projective_embedding_apply] using
    sum_gram_le_supportFiberLimit p (C.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s) u
theorem fibre_interp_empty (z : OnePoint (ZMod p) → M.F) (s) : fibreInterp p ∅ z s = 0 :=
  normOf_eq_zero.1 (le_antisymm (norm_supportFiberLimit_le p _ _ _) (normOf_nonneg _))
theorem fibre_interp_eq_of_zero_elsewhere {a : OnePoint (ZMod p)} (ha : a ∈ C) (h0 : ∀ v ∈ C, v ≠ a → z v = 0) (s) : fibreInterp p C z s = z a := by
  rw [fibreInterp, supportFiberLimit_subset_zero p _ _ (N := {embed2 p a}) (by simpa using ha), supportFiberLimit_singleton, inv_fun_projective_embedding_apply]
  intro w hw hNonzero
  obtain ⟨v, hWitness, rfl⟩ := Finset.mem_map.1 hw
  rw [inv_fun_projective_embedding_apply]
  exact h0 v hWitness fun e => hNonzero (by simp [e])

variable {n n' : M.F} (hn : Filtration2.IsOpposite n n') (hk : ∀ v ∈ C, Filtration2.CancelsOnSteps n n' (z v))
include hn hk
theorem fibre_interp_cancels_on_steps (s) : Filtration2.CancelsOnSteps n n' (fibreInterp p C z s) := support_fiber_cancels_on_steps p _ _ _ hn (forall_mem_projective_image hk)
theorem fibre_interp_add_const_smul (c : ℝ≥0) (s) : fibreInterp p C (fun v => z v ⊞₂ c • n) s = fibreInterp p C z s ⊞₂ ((C.card : ℝ≥0) * c) • n := by
  simpa only [fibreInterp, Finset.sum_const, Finset.card_map, nsmul_eq_mul] using
    support_fiber_add_smul p (C.map (embed2 p)) (fun v => z (Function.invFun (embed2 p) v)) (embed2 p s) hn (forall_mem_projective_image hk) fun _ => c
theorem gram_fibre_interp_eq_sum (s) : pairing2 n (fibreInterp p C z s) = ∑ v ∈ C, pairing2 n (z v) := by
  have h₁ := sum_gram_le_projective_op_gram C z s n
  have h₂ := sum_gram_le_projective_op_gram C z s n'
  have h₃ := (hn.compatible_iff_inner_add_eq_zero _).1 (fibre_interp_cancels_on_steps hn hk s)
  have h₄ : ∑ v ∈ C, pairing2 (z v) n + ∑ v ∈ C, pairing2 (z v) n' = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun v hWitness => (hn.compatible_iff_inner_add_eq_zero _).1 (hk v hWitness)
  simp only [inner_comm n]
  linarith

end AuxiliaryTheory.PrimeCoordinates
