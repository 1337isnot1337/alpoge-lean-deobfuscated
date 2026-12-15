/- Reading edition
Shows that a valuation compatibility condition survives restriction along algebra
embeddings and combines auxiliary hypotheses to bound a supremum over valuations.
-/

module
public import P.AbelianHeights.L.LocalFormNormLiftBound

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open scoped NNReal ENNReal

public theorem IsLocallyDiscreteExtension.comap2 {E F : Type} [Field E] [Field F] [Algebra AlgebraicNumbers3 E] [Algebra AlgebraicNumbers3 F] {s : FinitePlace5}
    {v : Valuation F ℝ≥0} (h : IsLocallyDiscreteExtension s v) (i : E →ₐ[AlgebraicNumbers3] F) : IsLocallyDiscreteExtension s (v.comap (i : E →+* F)) := by
  classical
  refine ⟨fun c => by rw [Valuation.comap_apply, ← h.const c]; exact congrArg v (i.commutes c), fun S => ?_⟩
  obtain ⟨K, π, h₁, h₂, h₃, h₄, h₅⟩ := h.level (S.image i)
  exact ⟨K.comap (i : E →+* F), π, fun x hx => h₁ (Finset.mem_coe.2 (Finset.mem_image_of_mem i hx)),
    show i _ ∈ K by rwa [i.commutes], h₃, h₄, fun x hx h₀ => h₅ _ hx ((map_ne_zero i).2 h₀)⟩

public theorem valuation_sup_bound_of_inputs : productNormStep := by
  intro hB hP hF hC hD J _ E _ _ F _ _ i g G e s φ x hx
  refine iSup₂_le fun v t => iSup_le fun h => ?_
  obtain ⟨T, ψ, hT, -, -⟩ := h.2
  have key (j : J) : ∃ (T' : Fin g → E j) (ψ' : E j), IsBoundedDifferentialFrame (v.comap (i j : E j →+* F)) T' ∧
      tripleForm AlgebraicNumbers3 (φ j) (x j) = tripleForm AlgebraicNumbers3 ψ' T' := by
    let _ := (i j : E j →+* F).toAlgebra
    have := IsScalarTower.of_algebraMap_eq (R := AlgebraicNumbers3) (S := E j) (A := F) fun c => ((i j).commutes c).symm
    obtain ⟨T₁, b, g₁⟩ := hD (E j) F s v g G (x j) T (hx j) hT.basis (hF F s v G T h.1 hT)
    obtain ⟨T₂, c⟩ := (hC (E j) s _ g).1 T₁ (h.1.comap2 (i j)) b g₁
    obtain ⟨ψ', e', -⟩ := ((hB AlgebraicNumbers3 (E j) g T₂).2.2 c.frame.basis).1 (tripleForm AlgebraicNumbers3 (φ j) (x j))
    exact ⟨T₂, ψ', c.frame, e'⟩
  choose T' ψ' fr eq using key
  have le := ((hC F s v G).2 _ t h).2 _ _ (fun n => (fr (e n).1).mem (e n).2) (hP J E F i g G e φ ψ' x T' hx eq)
  rw [map_prod] at le
  refine (ENNReal.coe_le_coe.2 le).trans ?_
  rw [ENNReal.coe_finset_prod]
  exact Finset.prod_le_prod' fun j _ => witness_le_localFormNorm ⟨h.1.comap2 (i j), T' j, ψ' j, fr j, eq j, rfl⟩

end ArithmeticCore.AbelianHeights2.Dual
