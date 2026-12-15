/- Reading edition
Shows exactness of a graded complex from degree d0 on is preserved by flat base change,
using the base change isomorphism of graded pieces compatible with differentials.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

@[expose] public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open TensorProduct

universe u

variable {ι B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B']

private lemma baseChange_equiv_diff_compat (C : GradedFreeComplex ι B) (k : ℕ) (d : ℤ)
    (hmem : ∀ v ∈ C.gradedPiece (k + 1) d, (C.diff k).mulVec v ∈ C.gradedPiece k d)
    (e₀ : B' ⊗[B] C.gradedPiece k d ≃ₗ[B'] (C.baseChange2 (algebraMap B B')).gradedPiece k d)
    (he₀ : ∀ (x : C.gradedPiece k d) (l : Fin (C.rank k)),
      (e₀ (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l))
    (e₁ : B' ⊗[B] C.gradedPiece (k + 1) d ≃ₗ[B'] (C.baseChange2 (algebraMap B B')).gradedPiece (k + 1) d)
    (he₁ : ∀ (x : C.gradedPiece (k + 1) d) (l : Fin (C.rank (k + 1))),
      (e₁ (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l))
    (t : B' ⊗[B] C.gradedPiece (k + 1) d) :
    (e₀ ((((C.diff k).mulVecLin.restrictScalars B).restrict hmem).lTensor B' t)).1 =
      ((C.baseChange2 (algebraMap B B')).diff k).mulVec (e₁ t).1 := by
  induction t using TensorProduct.inductionOn with
  | tmul b x =>
    have hb : ∀ {N : Type u} [AddCommGroup N] [Module B N] (y : N), b ⊗ₜ[B] y = b • (1 ⊗ₜ y) :=
      fun y => by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.lTensor_tmul, hb, hb x, map_smul, map_smul, Submodule.coe_smul,
      Submodule.coe_smul, Matrix.mulVec_smul]
    congr 1
    funext l
    refine (he₀ _ l).trans ?_
    rw [show (e₁ (1 ⊗ₜ x)).1 = fun i => MvPolynomial.map (algebraMap B B') (x.1 i) from
      funext (he₁ x)]
    change MvPolynomial.map _ ((C.diff k).mulVec x.1 l) = _
    simp [Matrix.mulVec, dotProduct]
    rfl
  | add s t hs ht => simp [hs, ht, Matrix.mulVec_add]

theorem flat_baseChange_preserves_exactness : FlatBaseChangeAssembly.{u} := by
  intro hbc hbcAux ι B B' _ _ _ _ _ C j d₀ hC d hd v hv hvBound
  obtain ⟨hm₀, hex⟩ := hbcAux ι B C j
  obtain ⟨hm₁, -⟩ := hbcAux ι B C (j + 1)
  obtain ⟨e₀, he₀⟩ := hbc ι B B' C j d
  obtain ⟨e₁, he₁⟩ := hbc ι B B' C (j + 1) d
  obtain ⟨e₂, he₂⟩ := hbc ι B B' C (j + 1 + 1) d
  let f := ((C.diff (j + 1)).mulVecLin.restrictScalars B).restrict (hm₁ d)
  let g := ((C.diff j).mulVecLin.restrictScalars B).restrict (hm₀ d)
  have hfg : Function.Exact f g := by
    intro y
    constructor
    · intro hy
      obtain ⟨u, hu, huy⟩ := (hex d₀).1 hC d hd y.1 y.2 (congrArg Subtype.val hy)
      exact ⟨⟨u, hu⟩, Subtype.ext huy⟩
    · rintro ⟨u, rfl⟩
      apply Subtype.ext
      change (C.diff j).mulVec ((C.diff (j + 1)).mulVec u.1) = 0
      rw [Matrix.mulVec_mulVec, C.diff_mul_diff, Matrix.zero_mulVec]
  set t := e₁.symm ⟨v, hv⟩
  have ht : g.lTensor B' t = 0 := by
    apply e₀.injective
    apply Subtype.ext
    rw [baseChange_equiv_diff_compat C j d (hm₀ d) e₀ he₀ e₁ he₁ t]
    simpa [t] using hvBound
  obtain ⟨s, hs⟩ := (Module.Flat.lTensor_exact B' hfg t).1 ht
  refine ⟨(e₂ s).1, ?_⟩
  rw [← baseChange_equiv_diff_compat C (j + 1) d (hm₁ d) e₁ he₁ e₂ he₂ s]
  simp [f, hs, t]

end ArithmeticCore.AbelianHeights2.AlgebraicTools
