/- Reading edition
Shows the local norm of a top differential form is unchanged under algebra isomorphisms
and scales exactly by the valuation of a Q̄ constant, using comparison inequalities in
both directions.
-/

module
public import P.AbelianHeights.V.ValuationComapAndSupremumBound

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {E F : Type} [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F] {g : ℕ} {s : FinitePlace5}

public theorem TopFormBaseChange.eq (h : TopFormBaseChange) (j : E →ₐ[AlgebraicNumbers3] F) {φ ψ : E} {x T : Fin g → E}
    (e : tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 ψ T) : tripleForm AlgebraicNumbers3 (j φ) (j ∘ x) = tripleForm AlgebraicNumbers3 (j ψ) (j ∘ T) := by
  have := (h AlgebraicNumbers3 E AlgebraicNumbers3 F (RingHom.id _) j g 2 ![φ, -ψ] ![x, T] (RingHom.ext j.commutes)).1 (by
    simpa [tripleForm, add_neg_eq_zero] using e)
  simpa [tripleForm, add_neg_eq_zero] using this

private theorem isFrame_comap_equiv (j : E ≃ₐ[AlgebraicNumbers3] F) {v : Valuation E ℝ≥0} {T : Fin g → E} (h : IsBoundedDifferentialFrame v T) :
    IsBoundedDifferentialFrame (v.comap (j.symm : F →+* E)) (j ∘ T) := by
  let _ := (j : E →+* F).toAlgebra
  have := IsScalarTower.of_algebraMap_eq (R := AlgebraicNumbers3) (S := E) (A := F) fun c => (j.commutes c).symm
  refine ⟨⟨h.basis.1.map' (f := (j : E →ₐ[AlgebraicNumbers3] F)) j.injective, ?_⟩, fun i => by simpa using h.mem i, fun f hf => ?_⟩
  · have := h.basis.2
    have e : (adjoin AlgebraicNumbers3 (Set.range T)).map (j : E →ₐ[AlgebraicNumbers3] F) = adjoin AlgebraicNumbers3 (Set.range (j ∘ T)) := by
      rw [adjoin_map, Set.range_comp]
      rfl
    exact Module.Finite.of_equiv_equiv (((adjoin AlgebraicNumbers3 (Set.range T)).equivMap (j : E →ₐ[AlgebraicNumbers3] F)).trans
      (equivOfEq e)).toRingEquiv j.toRingEquiv (RingHom.ext fun _ => rfl)
  · obtain ⟨a, ha, hd⟩ := h.span (j.symm f) hf
    refine ⟨j ∘ a, fun i => by simpa using ha i, ?_⟩
    have := congrArg (KaehlerDifferential.map AlgebraicNumbers3 AlgebraicNumbers3 E F) hd
    simp only [map_sum, map_smul, KaehlerDifferential.map_D] at this
    rw [show algebraMap E F (j.symm f) = f from j.apply_symm_apply f] at this
    rw [this]
    exact Finset.sum_congr rfl fun i _ => (algebraMap_smul F (a i) _).symm

private theorem localFormNorm_le_map_equiv (h : TopFormBaseChange) (j : E ≃ₐ[AlgebraicNumbers3] F) (φ : E) (x : Fin g → E) :
    localFormNorm s φ x ≤ localFormNorm s (j φ) (j ∘ x) :=
  iSup₂_le fun _ _ => iSup_le fun ⟨hWitness, T, ψ, hT, e, ht⟩ => witness_le_localFormNorm ⟨hWitness.comap2 (j.symm : F →ₐ[AlgebraicNumbers3] E), j ∘ T, j ψ,
    isFrame_comap_equiv j hT, h.eq (j : E →ₐ[AlgebraicNumbers3] F) e, by simpa using ht⟩

private theorem valuation_mul_norm_le_scaled_norm (c : AlgebraicNumbers3) (φ : E) (x : Fin g → E) :
    s.v c * localFormNorm s φ x ≤ localFormNorm s (algebraMap AlgebraicNumbers3 E c * φ) x := by
  simp only [localFormNorm.eq_1 s φ, ENNReal.mul_iSup]
  refine iSup₂_le fun _ _ => iSup_le fun ⟨hWitness, T, ψ, hT, e, ht⟩ => ?_
  rw [← ENNReal.coe_mul]
  refine witness_le_localFormNorm ⟨hWitness, T, algebraMap AlgebraicNumbers3 E c * ψ, hT, ?_, by rw [map_mul, hWitness.const, ht]⟩
  simp only [tripleForm, mul_smul] at e ⊢
  rw [e]

public theorem localFormNorm_invariance : normScalingStep := by
  intro h E F _ _ _ _ s g φ x
  refine ⟨fun c hc => le_antisymm ?_ (valuation_mul_norm_le_scaled_norm c φ x), fun j => le_antisymm ?_ (localFormNorm_le_map_equiv h j φ x)⟩
  · have := mul_le_mul_right (valuation_mul_norm_le_scaled_norm (s := s) c⁻¹ (algebraMap AlgebraicNumbers3 E c * φ) x) (s.v c)
    rwa [← mul_assoc, ← ENNReal.coe_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, ENNReal.coe_one, one_mul,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at this
  · simpa [Function.comp_def] using localFormNorm_le_map_equiv (s := s) h j.symm (j φ) (j ∘ x)

end ArithmeticCore.AbelianHeights2.Dual
