/- Reading edition
Shows centered folds stay centered, group actions commute with translation, and globally
fixed points have Gram-additive inverses and act by distance-preserving commuting
addition.
-/

module
public import P.AuxiliaryBounds.G.GaloisAveragedGramIdentities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem firstMoment_foldr_zero (l : List h.W.M.F) (hl : ∀ x ∈ l, x.mean2 = 0) :
    (l.foldr (· ⊞₂ ·) 0).mean2 = 0 := by
  induction l with
  | nil => exact Filtration2.first_moment_eq_zero2
  | cons a l ih =>
    rw [List.foldr_cons, Filtration2.degree_box, hl a List.mem_cons_self,
      ih (fun x hx => hl x (List.mem_cons_of_mem a hx)), add_zero]

theorem smul_translate_comm (g : finiteRenamingGroup CoordSlot) (y : h.W.M.F) (c : ℝ) :
    g • y.translate2 c = (g • y).translate2 c := by
  rw [EquivariantModel.smul_eq_actOn, EquivariantModel.actOn_shift, ← EquivariantModel.smul_eq_actOn]

theorem exists_fixed_inverse (p : h.W.M.F) (hp : GloballyFixed p) (hm : p.mean2 = 0) :
    ∃ p' : h.W.M.F, GloballyFixed p' ∧ p ⊞₂ p' = 0 ∧ ∀ y : h.W.M.F, pairing2 y p + pairing2 y p' = 0 := by
  classical
  have hσ : ∀ σ : L ≃ₐ[ℚ] L, GloballyFixed (h.galoisAction4 σ p) := fun σ g => by rw [← h.galoisAct_comm_renaming, hp g]
  set s : Finset (L ≃ₐ[ℚ] L) := Finset.univ.erase 1 with hs
  set p' : h.W.M.F := coneSum s (fun σ => h.galoisAction4 σ p) with hp'
  have hinv : GloballyFixed p' := (globally_fixed_closed_subcone (X := h.W.M.F)).1.coneSum (fun σ _ => hσ σ)
  have hsum : ∀ y : h.W.M.F, ∑ σ, pairing2 y (h.galoisAction4 σ p) = 0 := by
    intro y
    have e := h.sum_gram_conj_of_globally_fixed p hp y
    rw [finsum_eq_sum_of_fintype, hm, mul_zero] at e
    exact e
  have h1 : ∀ y : h.W.M.F, 0 ≤ pairing2 y p + pairing2 y p' := by
    intro y
    have e := hsum y
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : L ≃ₐ[ℚ] L)), (h.galoisAct_mul_one 1 1 p).2] at e
    have e2 := sum_inner_le_inner_finset_box_sum y s (fun σ => h.galoisAction4 σ p)
    linarith
  set q : h.W.M.F := p ⊞₂ p' with hq
  have hQEvalNonneg : ∀ y : h.W.M.F, 0 ≤ pairing2 y q := fun y => (h1 y).trans (inner_box_left_of_compatible y p p')
  have hQBox : GloballyFixed q := (globally_fixed_closed_subcone (X := h.W.M.F)).1.box p hp p' hinv
  have hQComponentZero : q.mean2 = 0 := by
    rw [hq, Filtration2.degree_box, hm, zero_add, hp']
    apply h.firstMoment_foldr_zero
    intro x hx
    obtain ⟨σ, -, rfl⟩ := List.mem_map.1 hx
    rw [(h.galoisAct_firstMoment_zero σ p).1, hm]
  have hsq : ∑ σ, pairing2 q (h.galoisAction4 σ q) = 0 := by
    have e := h.sum_gram_conj_of_globally_fixed q hQBox q
    simp only [finsum_eq_sum_of_fintype, hQComponentZero, mul_zero] at e
    exact e
  have hnn : ∀ σ ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), 0 ≤ pairing2 q (h.galoisAction4 σ q) := fun σ _ => by
    rw [inner_comm]; exact hQEvalNonneg _
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsq 1 (Finset.mem_univ _)
  rw [(h.galoisAct_mul_one 1 1 q).2, inner_self] at h0
  have hQZero : q = 0 := normOf_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
  exact ⟨p', hinv, hQZero, fun y => le_antisymm (inner_add_nonpos_of_box_eq_zero hQZero y) (h1 y)⟩

theorem exists_globally_fixed_opposite (p : h.W.M.F) (hp : GloballyFixed p) :
    ∃ p' : h.W.M.F, GloballyFixed p' ∧ Filtration2.IsOpposite p p' ∧ ∀ y : h.W.M.F, pairing2 y p + pairing2 y p' = 0 := by
  have hMassOne : AuxiliaryTheory.mass2 (h.W.M.Sub Unit) = 1 := by rw [FiniteRankModel.lattice_unitDim_eq]; exact h.W.mass
  set m : ℝ := p.mean2 with hmEq2
  set c : h.W.M.F := p.center2 with hCDef13
  have hp_eq : p = c.translate2 m := by
    rw [hCDef13, Filtration2.center2, Filtration2.translate2_translate2, neg_add_cancel, Filtration2.translate_zero]
  have hc : GloballyFixed c := fun g => by
    rw [hCDef13, Filtration2.center2, h.smul_translate_comm, hp g]
  obtain ⟨q', hQPrime, hTopNegCompatible, hip⟩ := h.exists_fixed_inverse c hc (by rw [hCDef13, Filtration2.center2, Filtration2.degree_translate, hMassOne]; ring)
  refine ⟨q'.translate2 (-m), fun g => by rw [h.smul_translate_comm, hQPrime g], ?_, fun y => ?_⟩
  · show p ⊞₂ q'.translate2 (-m) = 0
    rw [hp_eq, Filtration2.box_translate_left, box_comm c, Filtration2.box_translate_left, Filtration2.translate2_translate2, box_comm q', hTopNegCompatible,
      neg_add_cancel, Filtration2.translate_zero]
  · have e1 := Filtration2.inner_translate_right y c m
    rw [← hp_eq] at e1
    have e2 := Filtration2.inner_translate_right y q' (-m)
    linarith [hip y]

theorem fixed_add_properties (p : h.W.M.F) (hp : GloballyFixed p) (x y : h.W.M.F) :
    pairing2 (x ⊞₂ y) p = pairing2 x p + pairing2 y p ∧ (x ⊞₂ p) ⊞₂ y = (x ⊞₂ y) ⊞₂ p ∧ dist (x ⊞₂ p) (y ⊞₂ p) = dist x y := by
  obtain ⟨p', -, hTopNegCompatible, hip⟩ := h.exists_globally_fixed_opposite p hp
  have hSumZero : p ⊞₂ p' = 0 := hTopNegCompatible
  have hx : Orthogonal2 p p' x := hip x
  have hy : Orthogonal2 p p' y := hip y
  refine ⟨?_, ?_, Orthogonal2.dist_box_eq_of_compatible hSumZero hx hy⟩
  · rw [inner_comm, Orthogonal2.inner_box_of_compatible hSumZero hx hy, inner_comm p x, inner_comm p y]
  · rw [box_comm (x ⊞₂ p) y, ← Orthogonal2.box_assoc2 hSumZero hy hx, box_comm y x]

end Ext

end ZeroEstimates.Field
