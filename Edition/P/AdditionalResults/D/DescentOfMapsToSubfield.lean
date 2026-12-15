/- Reading edition
Shows conjugation preserves periodicity and derives that a homogeneous map descends to a
closed subfield when periodic coordinates lie there or derivations act linearly on them.
-/

import P.AdditionalResults.W.WedgeMatricesAndJacobianTransport
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option pp.maxSteps 9

namespace SupplementaryConditions.ThetaHeights
open MvPolynomial hiding funext
open IntermediateField Matrix BoundContext
noncomputable section

variable {k ι : Type} [Field k] [IsAlgClosed k] [CharZero k] [Fintype ι] [DecidableEq ι] {d : ℕ} {F : ι → MvPolynomial ι k}
  {k₀ : Subfield k}
omit [IsAlgClosed k] [CharZero k] in
theorem FrameReduction.conj {G : ι → MvPolynomial ι k} {g : Matrix ι ι k} (hg : g.det ≠ 0) (h : ∀ y, weightedCopies F (g *ᵥ y) = g *ᵥ weightedCopies G y) (c : ι → k) :
    FrameReduction F (g *ᵥ c) ↔ FrameReduction G c := exists₂_congr fun a b => and_congr_right fun _ => by
  have s : ∀ n, (weightedCopies F)^[n] (g *ᵥ c) = g *ᵥ (weightedCopies G)^[n] c := fun n =>
    ((Function.Semiconj.iterate_right (f := (g *ᵥ ·)) (fun y => (h y).symm) n).eq c).symm
  rw [s, s]
  exact (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det g).2 hg.isUnit)).eq_iff
theorem HomogeneousSelfMap.conjugateDefinedOver_of_descent (h : HomogeneousSelfMap d F) (hc : IsRelAlgClosed2 k₀) {g : Matrix ι ι k} (hg : g.det ≠ 0) (H : ∀ c, FrameReduction F (g *ᵥ c) → ∀ i, c i ∈ k₀) :
    ConjugateDefinedOver k₀ d F := by
  obtain ⟨G, g1, g2⟩ : ∃ G : ι → MvPolynomial ι k, (∀ i, (G i).IsHomogeneous d) ∧ ∀ y, weightedCopies G y = g⁻¹ *ᵥ weightedCopies F (g *ᵥ y) := by
    refine ⟨fun i => ∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j),
      fun i => IsHomogeneous.sum _ _ _ fun j _ => ?_, fun y => funext fun i => ?_⟩
    · have := (h.hom j).aeval (fun a => ∑ b, C (g a b) * X b : ι → MvPolynomial ι k) fun a =>
        IsHomogeneous.sum _ _ 1 fun b _ => isHomogeneous_C_mul_X _ _
      rw [one_mul] at this
      exact this.C_mul _
    · have : ∀ j, eval y (bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = eval (g *ᵥ y) (F j) := fun j =>
        (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (fun t => eval t (F j)) (funext fun a => by simp [mulVec, dotProduct]))
      show eval y (∑ j, C (g⁻¹ i j) * bind₁ (fun a => ∑ b, C (g a b) * X b) (F j)) = ∑ j, g⁻¹ i j * eval (g *ᵥ y) (F j)
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, eval_C, this]
  have hConjCopies : ∀ y, weightedCopies F (g *ᵥ y) = g *ᵥ weightedCopies G y := fun y => by rw [g2, mulVec_mulVec, mul_nonsing_inv _ hg.isUnit, one_mulVec]
  have hGValid : HomogeneousSelfMap d G := ⟨h.two, g1, fun y e => by
    have : weightedCopies F (g *ᵥ y) = 0 := by rw [hConjCopies, show weightedCopies G y = 0 from funext e, mulVec_zero]
    exact eq_zero_of_mulVec_eq_zero hg (h.hSolutions _ (congrFun this))⟩
  refine ⟨g, G, hg, hGValid, fun i α => hc.mem_hom_iff_intertwines fun D hD => ?_, hConjCopies⟩
  have z : lexKey D (G i) = 0 := by_contra fun n => by
    obtain ⟨y, a, b, lt, e, z⟩ := periodic_point_avoids_hypersurface k ι d G hGValid _ n
    have p : FrameReduction G (weightedCopies G y) := ⟨a, b, lt, by
      rw [← Function.iterate_succ_apply (weightedCopies G) a, ← Function.iterate_succ_apply (weightedCopies G) b, Function.iterate_succ_apply',
        Function.iterate_succ_apply', e]⟩
    exact z ((derivation_aeval_of_vanishing (E := D) (fun _ => rfl) (fun j => hD _ (H y ((FrameReduction.conj hg hConjCopies y).2 ⟨a, b, lt, e⟩) j)) (G i)).symm.trans
      (hD _ (H (weightedCopies G y) ((FrameReduction.conj hg hConjCopies _).2 p) i)))
  exact (coeff_coeffDerivation D (G i) α).symm.trans (congrArg (fun P : MvPolynomial ι k => P.coeff α) z)
theorem HomogeneousSelfMap.desc' (h : HomogeneousSelfMap d F) (hc : IsRelAlgClosed2 k₀)
    (H : ∀ D, Corresponds k₀ D → ∃ m : Matrix ι ι k, ∀ p, FrameReduction F p → ∀ i, D (p i) = (m *ᵥ p) i) : ConjugateDefinedOver k₀ d F := by
  have : ∀ s : Finset ι, ∃ g : Matrix ι ι k, g.det ≠ 0 ∧ ∀ j ∈ s, FrameReduction F fun i => g i j := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert j s _ ih =>
      obtain ⟨g, hStepAux5, hg⟩ := ih
      have e : ∀ y, eval y (∑ i, C (g.adjugate j i) * X i : MvPolynomial ι k) = (g.updateCol j y).det := fun y => by
        rw [← cramer_apply, cramer_eq_adjugate_mulVec]; simp [mulVec, dotProduct]
      obtain ⟨y, a, b, lt, p, z⟩ := periodic_point_avoids_hypersurface k ι d F h (∑ i, C (g.adjugate j i) * X i) fun z => hStepAux5 (by
        rw [← updateCol_eq_self g j, ← e, z, map_zero])
      refine ⟨g.updateCol j y, (e y).symm.trans_ne z, fun l hl => ?_⟩
      by_cases c : l = j
      · simp only [c, updateCol_self]
        exact ⟨a, b, lt, p⟩
      · simpa only [updateCol_ne c] using hg l ((Finset.mem_insert.1 hl).resolve_left c)
  obtain ⟨g, hStepAux5, hg⟩ := this Finset.univ
  refine h.conjugateDefinedOver_of_descent hc hStepAux5 fun c p i => hc.mem_hom_iff_intertwines fun D hD => congrFun (eq_zero_of_mulVec_eq_zero hStepAux5 (v := fun j => D (c j))
    (funext fun l => ?_)) i
  obtain ⟨m, hm⟩ := H D hD
  have := hm _ p l
  rw [mulVec_mulVec] at this
  simp only [mulVec, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib,
    show ∀ j, D (g l j) = (m * g) l j from fun j => hm _ (hg j (Finset.mem_univ j)) l, mul_comm (c _)] at this
  exact add_eq_right.1 this

end
end SupplementaryConditions.ThetaHeights
