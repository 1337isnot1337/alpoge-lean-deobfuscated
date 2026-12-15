/- Reading edition
Proves monotonicity of recursive, defining weight, and domination conditions and combines
their parameter bounds into the stated uniform criterion.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly

set_option autoImplicit false
namespace UniformPoints2.ParameterBoundComposition
open MvPolynomial IntermediateField Set

theorem level2 {σ σ' : ℕ} (h : σ ≤ σ') {k K : Type} [Field k] [Field K] [Algebra k K] (l : recursiveStep σ k K) : recursiveStep σ' k K := by
  obtain ⟨n, z, D, m, g, a, b, c, d, e⟩ := l
  exact ⟨n, z, D, m, g, a, b, c, d.trans h, e⟩

theorem cut2 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : UniformBounds2.GeneralPosition2.CutOutInWeight2 δ X) : UniformBounds2.GeneralPosition2.CutOutInWeight2 δ' X :=
  Exists.imp (fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩) c

theorem hermitianDomain2 {k : Type} [Field k] {N δ : ℕ} (σ : ℕ) {X : Set (Fin N → k)} (c : UniformPoints2.Dominates2 δ X) : UniformPoints2.Dominates2 (δ + σ) X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, hW⟩ := c
  have l := Nat.le_add_right δ σ
  refine ⟨L, inferInstance, inferInstance, ξ, Fin.append a fun _ => 0, b, W, h1, fun i => ?_, h3.trans l, h4.trans (le_antisymm ?_ ?_), h5, level2 l hW⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (h2 j).trans l
    · rw [Fin.append_right, totalDegree_zero]
      exact Nat.zero_le _
  · exact adjoin.mono _ _ _ (range_subset_iff.2 fun j => ⟨Fin.castAdd σ j, by simp only [Fin.append_left]⟩)
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact subset_adjoin _ _ ⟨j, rfl⟩
    · rw [Fin.append_right, map_zero, zero_div]
      exact IntermediateField.zero_mem _

theorem uniform_bound_of_parameter_composition : UniformPoints2.BoundsFromUniformity := by
  rintro ⟨c, cc, bne⟩ ⟨G, cG, un⟩ paddedRefines_comp_iff
  obtain ⟨G', hGComp, hGSpec⟩ := paddedRefines_comp_iff c cc
  refine ⟨⟨fun σ => G (c σ + σ), cG.comp (Primrec.nat_add.to_comp.comp cc Computable.id), fun k _ _ _ σ N hN t ht K hK X hX on => ?_⟩,
    G', hGComp, fun k _ _ _ σ N hN t ht K hK X hX => ?_⟩
  · have l := Nat.le_add_left σ (c σ)
    exact un k (c σ + σ) N (hN.trans l) t ht K (hK.trans (Nat.cast_le.2 l)) X (cut2 l hX) (hermitianDomain2 σ (bne σ k N hN X hX on))
  · obtain ⟨Z, hZFinite, hZSub, hZSpec⟩ := hGSpec k σ N hN t ht K hK X hX
    refine ⟨Z, hZFinite, hZSub, fun Y hY => ?_⟩
    obtain ⟨i, e, l, l', u, n⟩ := hZSpec Y hY
    refine ⟨i, cut2 l u, fun o => ?_⟩
    obtain ⟨L, _, _, ξ, W, a, b, d, v⟩ := o
    exact n (bne e k N (hN.trans l') Y u ⟨L, inferInstance, inferInstance, ξ, W, a, b, d, level2 l' v⟩)
end UniformPoints2.ParameterBoundComposition
