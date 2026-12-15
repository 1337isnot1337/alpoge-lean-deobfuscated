/- Reading edition
Bounds valuations of determinants of integral matrices and compares coefficients of equal
top forms over frames, assembling a local form-norm estimate.
-/

module
public import P.AbelianHeights.M.ModularHypothesisChainStatements

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open scoped NNReal ENNReal
open IntermediateField

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {g : ℕ} {s : FinitePlace5} {v : Valuation F ℝ≥0}

private theorem val_det_le_one {a : Matrix (Fin g) (Fin g) F} (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine v.map_sum_le fun σ _ => ?_
  rw [map_mul, map_prod]
  refine mul_le_one' ?_ (Finset.prod_le_one' fun i _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

private theorem val_coeff_le_of_frame_eq (hB : TopFormCoordinates) {T f : Fin g → F} {ψ φ : F} (hT : IsBoundedDifferentialFrame v T) (hf : ∀ i, v (f i) ≤ 1)
    (e : tripleForm AlgebraicNumbers3 ψ T = tripleForm AlgebraicNumbers3 φ f) : v ψ ≤ v φ := by
  choose a ha hd using fun i => hT.span (f i) (hf i)
  obtain ⟨h₁, -, h₃⟩ := hB AlgebraicNumbers3 F g T
  rw [h₁ φ f (Matrix.of a) hd] at e
  rw [((h₃ hT.basis).1 _).unique rfl e, map_mul]
  exact mul_le_of_le_one_right' (val_det_le_one ha)

public theorem local_form_norm_holds : SharpWitnessImplication := by
  intro hB hC hG hE hF hS hX F _ _ s v g
  have hTransfer (T : Fin g → F) (hWitness : IsLocallyDiscreteExtension s v) (hT : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 T) (hg : IsGaussValuation s.v v T) :
      ∃ T' : Fin g → F, IsSharpFrame s v T' := by
    obtain ⟨T', b, g', sep⟩ := hS F s v g T hT hg
    obtain ⟨y, hy⟩ := hX F s v g T' hWitness b sep
    let E := adjoin AlgebraicNumbers3 (Set.range T')
    let t : Fin g → E := fun i => ⟨T' i, subset_adjoin _ _ ⟨i, rfl⟩⟩
    have top : adjoin AlgebraicNumbers3 (Set.range t) = ⊤ := by
      apply lift_injective
      rw [lift_adjoin, lift_top, ← Set.range_comp]
      rfl
    have hComapGood : IsGaussValuation s.v (v.comap (algebraMap E F)) t := fun P => by
      rw [← g' P, Valuation.comap_apply]
      exact congrArg v (MvPolynomial.aeval_algebraMap_apply F t P).symm
    exact ⟨T', hWitness, hE.1 E F s v y g t (hG AlgebraicNumbers3 E g t s s.v _ (hC s).1 top hComapGood).1 hy (hE.2 E s _ g t top hComapGood), g',
      sep, y, hy⟩
  refine ⟨hTransfer, ?_⟩
  rintro _ _ ⟨hWitness, T, ψ, hT, rfl, rfl⟩
  refine ⟨?_, fun f φ hf e => val_coeff_le_of_frame_eq hB hT hf e⟩
  obtain ⟨T', h⟩ := hTransfer T hWitness hT.basis (hF F s v g T hWitness hT)
  obtain ⟨ψ', e, -⟩ := ((hB AlgebraicNumbers3 F g T').2.2 h.frame.basis).1 (tripleForm AlgebraicNumbers3 ψ T)
  exact ⟨T', ψ', h, e, le_antisymm (val_coeff_le_of_frame_eq hB h.frame hT.mem e.symm) (val_coeff_le_of_frame_eq hB hT h.frame.mem e)⟩

end ArithmeticCore.AbelianHeights2.Dual
