/- Reading edition
Proves leading automorphisms preserve monic pole order, basis elements have integral
coefficients under small box data, and pulled-back basis elements stay monic poles inside
the mapped ring.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2.BasisPullbackFacts
open LaurentFiltrations

theorem monic_pole_of_leading_auto {R : Type} [CommRing R] {Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΨ : IsLeadingScaledAuto 1 Ψ) {j : ℕ}
    {y : R⸨X⸩} (hy : IsMonicPole j y) : IsMonicPole j (Ψ y) := by
  obtain ⟨h1, h2⟩ := hΨ (-(j : ℤ)) y hy.2
  refine ⟨?_, h1⟩
  rw [h2, hy.1]
  simp

theorem is_monic_pair_relation_map2 {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) (h : IsMonicPairRelation a b y z F) : IsMonicPairRelation a b (Ψ y) (Ψ z) F := by
  refine ⟨?_, h.2⟩
  have e : (![Ψ y, Ψ z] : Fin 2 → R⸨X⸩) = fun i => Ψ (![y, z] i) := by
    ext i
    fin_cases i <;> rfl
  rw [e, ← MvPolynomial.comp_aeval_apply, h.1, map_zero]

theorem basis_coeffs_mem_valuation_ring (cells : CellDecomposition) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ}
    (D' : SaturatedFiltration L g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hD' : D'.IsStandard) (hN : D'.MatchedGenerated)
    (hdisc : ∀ p ∈ scalingBox g, O.valuation (D'.c p.1 p.2) < 1) (j : ℕ) (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) :
    ∀ n, (D'.f j).coeff n ∈ O := by
  have shiftedVertexProduct := cells.order_zero_constant_coeff.hReduce L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hchain : IsNormalizedGenerators g D'.ring D'.f := ⟨hN.1, fun i hi => ⟨hmem i, shiftedVertexProduct.2.1 i hi.1⟩⟩
  have hw : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1),
      LowCoeffsIn (O.toSubring : Set L) i ((4 * g + 2) ^ 2) (D'.f i) := by
    intro i hi w hwProp
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp only [Nat.cast_zero, zero_sub]
      rw [(shiftedVertexProduct.2.1 i hi.1).1]
      exact O.toSubring.one_mem
    · have hp : ((i, (w : ℤ)) : ℕ × ℤ) ∈ scalingBox g :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr ⟨show (1 : ℤ) ≤ w by exact_mod_cast hw0,
          show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) by exact_mod_cast hwProp⟩⟩
      exact (O.valuation_le_one_iff _).mp (hdisc _ hp).le
  exact fun n => ((cells.order_zero_constant_coeff.generate L O.toSubring g D' hg hs hD').1 D'.f hchain hw).1 j hj n

theorem automorphism_mem_frame (cells : CellDecomposition) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : SaturatedFiltration O g)
    (D' : SaturatedFiltration L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hD' : D'.IsStandard) (hiso : (D.map O.subtype).EquivariantBasisChanges D' 1 Φ)
    (j : ℕ) (hj : 2 * g ≤ j) :
    IsMonicPole j (D'.f j) ∧ D'.f j ∈ D'.ring ∧ Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧
      IsMonicPole j (Φ.symm (D'.f j)) := by
  have hmono := (cells.order_zero_constant_coeff.hReduce L g D' hD').2.1 j hj
  have hmem : D'.f j ∈ D'.ring := Algebra.subset_adjoin (Set.mem_range_self j)
  have hsymm : IsLeadingScaledAuto 1 Φ.symm := by
    have := (((cells.order_zero_constant_coeff.base2 L).2 1).2 Φ hiso.1).1
    rwa [inv_one] at this
  refine ⟨hmono, hmem, ?_, monic_pole_of_leading_auto hsymm hmono⟩
  have hMem := hmem
  rw [← hiso.2] at hMem
  obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.mp hMem
  have hx' : Φ.symm (D'.f j) = x := by
    rw [← hxe]
    simp
  rw [hx']
  exact hx

theorem exists_common_monic_pair_relation (cells : CellDecomposition) {L : Type} [Field L] {g : ℕ} (D' : SaturatedFiltration L g) (hg : 0 < g)
    (hD' : D'.IsStandard) (Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ F : MvPolynomial (Fin 2) L, IsMonicPairRelation j (j + 1) (D'.f j) (D'.f (j + 1)) F ∧
      IsMonicPairRelation j (j + 1) (Ψ (D'.f j)) (Ψ (D'.f (j + 1))) F := by
  have shiftedVertexProduct := cells.order_zero_constant_coeff.hReduce L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hcop : j.Coprime (j + 1) := by simp
  obtain ⟨F, hF⟩ := (cells.order_zero_constant_coeff.relation L j (j + 1) (D'.f j) (D'.f (j + 1)) (by omega) (by omega) hcop
    (shiftedVertexProduct.2.1 j hj) (shiftedVertexProduct.2.1 (j + 1) (by omega))).2.2.2 g D' inferInstance hD' (hmem j) (hmem (j + 1))
  exact ⟨F, hF, is_monic_pair_relation_map2 Ψ hF⟩

end ArithmeticCore.MilnorWood2.Genus2.Scheme2.BasisPullbackFacts
