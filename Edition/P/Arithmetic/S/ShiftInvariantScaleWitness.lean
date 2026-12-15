/- Reading edition
Transfers orthonormality through a shift compatible additive equivalence, places base
field constants in the intermediate field, and bounds conjugate differences by a scale
witness with log value equal to the scale parameter.
-/

import P.Arithmetic.I.IntegralOrthonormalBasisChange

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction

open Module IntermediateField
open scoped NNReal

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : FiniteIntermediateField L t} {σ : Ω ≃ₐ[L⟮t⟯] Ω}
  {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V'] {r : ℕ}

theorem isOrthonormal_map_of_shift (hM : MeanValueAxioms L t) {j : V ≃+ V'} {ν : NormalizedPlace L t → V → ℝ≥0} {ν' : NormalizedPlace L t → V' → ℝ≥0}
    {e : Fin r → V} (hShiftInv6 : SemilinearGraphData N σ j ν ν' e) {b : NormalizedPlace L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c)
    {H : Matrix (Fin r) (Fin r) Ω} (hH : ∀ i l, H i l ∈ N.1) (hDiffBound9 : IsOrthonormal2 b.1 (ν b) fun i => ∑ l, H i l • e l) :
    IsOrthonormal2 b.1 (ν' b) fun i => j (∑ l, H i l • e l) := by
  obtain ⟨b', hb'⟩ := hM.move σ b
  obtain ⟨γ, hγ⟩ := hM.conj N b b' fun a ha => by rw [hb' a, hcol a ha]
  intro a
  have hj : ∑ i, a i • j (∑ l, H i l • e l) = j (∑ i, σ.symm (a i) • ∑ l, H i l • e l) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hShiftInv6.hFixed66, AlgEquiv.apply_symm_apply]
  rw [hj, hShiftInv6.conj b b' hb', IsGaloisEquivariantNormFamily.matrix_linear_combination hShiftInv6.independentSections hH γ b b' hγ, hDiffBound9]
  congr 1
  funext i
  rw [← hγ, hb', AlgEquiv.apply_symm_apply]

theorem algebraMap_mem_field (N : FiniteIntermediateField L t) (l : L) : algebraMap L Ω l ∈ N.1 :=
  N.1.algebraMap_mem ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩

theorem scale_witness_props (hM : MeanValueAxioms L t) {b : NormalizedPlace L t} {w : Ω} (hw : size2 (b.1 w) = b.positiveOrderInf N) :
    0 < b.1 w ∧ b.1 w < 1 ∧ ((b.1 w : ℝ≥0) : ℝ) = Real.exp (-b.positiveOrderInf N) := by
  have hpos := (hM.exists_local_uniformizer_pow_factorization N b).1
  have h0 : b.1 w ≠ 0 := by
    intro h
    rw [h, neg_log_zero] at hw
    linarith
  have hp : (0 : ℝ) < b.1 w := by exact_mod_cast pos_iff_ne_zero.mpr h0
  have hLogEq : Real.log (b.1 w) = -b.positiveOrderInf N := by
    unfold size2 at hw
    linarith
  refine ⟨pos_iff_ne_zero.mpr h0, ?_, ?_⟩
  · have : Real.log (b.1 w) < 0 := by linarith
    exact_mod_cast (Real.log_neg_iff hp).mp this
  · rw [← hLogEq, Real.exp_log hp]

theorem sub_conj_le_scale_witness (hM : MeanValueAxioms L t) {b : NormalizedPlace L t} (hcol : ∀ c ∈ N.1, b.1 (σ c) = b.1 c) {w : Ω}
    (hw : size2 (b.1 w) = b.positiveOrderInf N) {c : Ω} (hc : c ∈ N.1) (hc1 : b.1 c ≤ 1) : b.1 (σ c - c) ≤ b.1 w := by
  obtain ⟨l, hl⟩ := hM.residue b c hc1
  have hSigmaFix : σ (algebraMap L Ω l) = algebraMap L Ω l := σ.commutes ⟨algebraMap L Ω l, L⟮t⟯.algebraMap_mem l⟩
  have hmN : c - algebraMap L Ω l ∈ N.1 := sub_mem hc (algebraMap_mem_field N l)
  have hs : σ c - c = σ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hSigmaFix]
    ring
  have key : b.1 (c - algebraMap L Ω l) ≤ b.1 w := by
    by_cases hm0 : c - algebraMap L Ω l = 0
    · rw [hm0, Valuation.map_zero]
      exact zero_le
    obtain ⟨hUnitW, -, -⟩ := scale_witness_props hM hw
    obtain ⟨hunit, -, hExistsN⟩ := hM.exists_local_uniformizer_pow_factorization N b
    obtain ⟨n, hn⟩ := hExistsN _ hmN
    have hp : (0 : ℝ) < b.1 (c - algebraMap L Ω l) := by
      exact_mod_cast pos_iff_ne_zero.mpr ((b.1.ne_zero_iff).mpr hm0)
    have hlt : Real.log (b.1 (c - algebraMap L Ω l)) < 0 :=
      Real.log_neg hp (by exact_mod_cast hl)
    have hn1 : (1 : ℝ) ≤ n := by
      have h1 : (0 : ℝ) < n * b.positiveOrderInf N := by
        rw [← hn]
        unfold size2
        linarith
      have h2 : (0 : ℝ) < n := pos_of_mul_pos_left h1 hunit.le
      exact_mod_cast (show (0 : ℤ) < n by exact_mod_cast h2)
    have hle : size2 (b.1 w) ≤ size2 (b.1 (c - algebraMap L Ω l)) := by
      rw [hw, hn]
      nlinarith
    have hle' : Real.log (b.1 (c - algebraMap L Ω l)) ≤ Real.log (b.1 w) := neg_le_neg_iff.mp hle
    exact_mod_cast (Real.log_le_log_iff hp (by exact_mod_cast hUnitW)).mp hle'
  rw [hs]
  exact (b.1.map_sub _ _).trans (max_le ((hcol _ hmN).trans_le key) key)

end ArithmeticCore.ValuedFunctionFields.Pair.PairNormConstruction
