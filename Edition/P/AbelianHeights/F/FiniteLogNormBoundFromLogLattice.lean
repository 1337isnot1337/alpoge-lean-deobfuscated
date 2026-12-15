/- Reading edition
Shows a finite-place logarithmic norm of an imported top-form model is bounded at every
height-one prime by a valuation of one nonzero scalar, using a log lattice bound.
-/

module
public import P.AbelianHeights.T.ThetaChartsAndFiniteLogNormBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain

namespace ImportedTopFormModel

variable {g : ℕ} {L K : Type} [Field L] [Field K] [Algebra L K]

private theorem tensor_product_map_injective :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K)) := by
  have h : Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K)
      (IsScalarTower.toAlgHom L L K) = (Algebra.TensorProduct.rid L L K).toAlgHom :=
    Algebra.TensorProduct.ext' fun a b => by
      simp [Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def, mul_comm]
  rw [h]
  exact (Algebra.TensorProduct.rid L L K).injective

private theorem adjoin_range_self_eq_top :
    IntermediateField.adjoin L (Set.range (algebraMap K K)) = ⊤ := by
  simp [Algebra.algebraMap_self, IntermediateField.adjoin_univ]

variable [NumberField L]

private theorem is_above_place_refl (w : HeightOneSpectrum (𝓞 L)) : IsAbovePlace2 w w :=
  fun _ => Iff.rfl

theorem fin_log_norm_bound_of_log_lattice : finLogNormBoundOfLogLattice (g := g) := by
  intro L K _ _ _ _ m hU
  obtain ⟨c, hc, hUProp⟩ := hU
  refine ⟨c, hc, fun w => ?_⟩
  have hsup : (⨆ (O : ValuationSubring K)
      (_ : ∀ c' : L, algebraMap L K c' ∈ O ↔ w.valuation L c' ≤ 1)
      (_ : ∀ a : K, ∃ k : ℕ, algebraMap L K ((Ideal.absNorm w.asIdeal : L) ^ k) * a ∈ O),
      sInf ((fun t : ℝ => (t : EReal)) '' m.logNormSet2 (L' := L) (K' := K) w w O)) ≤
      ((normalizedLogAbs2 w w c : ℝ) : EReal) := by
    refine iSup₂_le fun O hO => iSup_le fun _ => sInf_le ⟨normalizedLogAbs2 w w c, ?_, rfl⟩
    refine ⟨c, hc, ?_, rfl⟩
    exact hUProp L K w O fun c' h => (hO c').2 h
  unfold finLogNorm2
  refine le_trans ?_ hsup
  refine iInf_le_of_le L (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance
    (iInf_le_of_le (Algebra.id L) (iInf_le_of_le K (iInf_le_of_le inferInstance
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le (Algebra.id K)
    (iInf_le_of_le inferInstance (iInf_le_of_le inferInstance (iInf_le_of_le w
    (iInf_le_of_le tensor_product_map_injective (iInf_le_of_le adjoin_range_self_eq_top
    (iInf_le_of_le (is_above_place_refl w) le_rfl))))))))))))))

end ImportedTopFormModel

end ArithmeticCore.AbelianHeights2
