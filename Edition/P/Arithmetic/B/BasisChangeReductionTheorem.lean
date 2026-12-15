/- Reading edition
Shows orthonormal families are linearly independent, any basis is a nondegenerate matrix
change of an orthonormal one, and combines these with chart reductions to prove the
standard chart slope formula.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open Module
open scoped Classical NNReal

theorem ValuationApproximation.linear_independent3 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {r : ℕ} {q : Fin r → V} (h : IsOrthonormal2 b ν q) : LinearIndependent Ω q := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have h0 := h 0
  have h1 := h a
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, map_zero] at h0
  rw [ha, h0] at h1
  have h2 : b (a i) ≤ Finset.univ.sup fun _ : Fin r => (0 : ℝ≥0) :=
    h1 ▸ Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  simpa using h2.trans (Finset.sup_le fun _ _ => le_rfl)

theorem ValuationApproximation.change {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}
    {W : Submodule Ω V} (h : HasOrthogonalBasis b ν W) {r : ℕ} {e : Fin r → V} (he : IsBasisOf Ω e W) : ∃ (q : Fin r → V)
    (g : Matrix (Fin r) (Fin r) Ω), Submodule.span Ω (Set.range q) = W ∧ IsOrthonormal2 b ν q ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • q j := by
  obtain ⟨r₁, q, hq, hon⟩ := h
  obtain rfl : r₁ = r := by
    have h1 := finrank_span_eq_card (ValuationApproximation.linear_independent3 hon)
    have h2 := finrank_span_eq_card he.1
    rw [hq] at h1
    rw [he.2, h1] at h2
    simpa using h2
  have : ∀ i, ∃ c : Fin r₁ → Ω, ∑ j, c j • q j = e i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun Ω).1 (by rw [hq, ← he.2]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose g hg using this
  refine ⟨q, Matrix.of g, hq, hon, ?_, funext fun i => (hg i).symm⟩
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
  refine LinearIndependent.of_comp (Fintype.linearCombination Ω q) ?_
  convert he.1 using 1
  funext i
  exact hg i

theorem reduction_of_standard_charts : ReductionOfStandardCharts := by
  intro cl ad zeroAddShift bu la lo tensorMap cp channelSide lt al L Ω F _ _ _ _ _ _ t ht hg C n hn r r' e e' he corootLieNe
  have := ht.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  obtain ⟨d, hdMem, hd⟩ := al L Ω t ht
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la Ω F C.X).1 d 0
  obtain ⟨D₀, N₀, hp₀⟩ := (lo Ω F C.X d a₀ ha₀).1
  have ex : ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F), IsBasisOf Ω e (C.X.R n 0) →
      ∃ τ, HasWitness C.X n a₀ D₀ (fun P => P.uniformizer5) N₀ e τ := fun n hn r e he => by
    choose p hp using fun P : Place5 Ω F => (tensorMap Ω F C.X n).1 hg hn P _ (P.order_uniformizer cl.valNeZero)
    obtain ⟨τ, hτ⟩ := (tensorMap Ω F C.X n).2 d a₀ D₀ _ N₀ p r e ha₀ hp₀ (fun P _ => hp P) he.2
    exact ⟨τ, p, fun P _ => hp P, hτ⟩
  obtain ⟨τ, hτ⟩ := ex n hn r e he
  obtain ⟨τ', hτ'⟩ := ex 2 le_rfl r' e' corootLieNe
  refine ⟨13 * τ - mumfordCoeff n * τ', fun b S M hM hB => ?_⟩
  obtain ⟨u, hlogLt, hResidue, hres⟩ := hd b
  have wd : ∀ β, ∃ ρ : ℚ, β ∈ S.nodeSupport2 → M.branchLength β = ρ ∧ ∃ c, IsNodeSmoothing M β c ∧ LocalCondition2 b.1 ((u • d) c / c) (ρ : L) := by
    intro β
    by_cases hβ : β ∈ S.nodeSupport2
    · obtain ⟨c, c0, -, hc⟩ := (hM.par β).2.2 hβ
      obtain ⟨ρ, h1, h2⟩ := hResidue c c0
      refine ⟨ρ, fun _ => ⟨?_, c, hc, by simpa [LocalCondition2] using h2⟩⟩
      have h3 := (zeroAddShift.coord L Ω F t ht C.X b S M hM.pre (S.other4 β)).2.2.1
      rw [← h1, ← hM.ext (S.other4 β).1, ← hc, map_mul, h3, mul_one, GaussianRayAgreement.branchLength]
    · exact ⟨0, fun h => absurd h hβ⟩
  choose ρ hρ using wd
  obtain ⟨a, D, N, σ, ha, hDisjoint, hdis, hp, hl⟩ := lt L Ω F t ht hg C.X b S M hM hB (u • d) D₀ (fun β => ρ β) hlogLt
    (fun c => by simp [hdMem]) fun β hβ => (hρ β hβ).2
  obtain ⟨σ', hσ⟩ := cp Ω F C.X d u a₀ a D₀ D _ _ N₀ N ha₀ ha hp₀ hp hdis hDisjoint
  have small : ∀ (m : ℚ) (x : Ω), b.1 x < 1 → b.1 (m * x) < 1 := fun m x hx => by
    have := b.valuation_algebra_map_le_one12 (m : L)
    rw [map_ratCast] at this
    rw [map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right this (by simp) hx
  have key : ∀ n ≥ (2 : ℤ), ∀ (r : ℕ) (e : Fin r → F) τ, IsBasisOf Ω e (C.X.R n 0) →
      HasWitness C.X n a₀ D₀ (fun P => P.uniformizer5) N₀ e τ → ∃ κ : ℚ, size2 (determinantNorm Ω (C.ν n b) e) = κ ∧
        b.1 (4 * (u * τ - κ) + mumfordCoeff n * (4 * σ' - algebraMap L Ω σ) - n * (n - 1) * (∑ β ∈ S.nodeSupport2, ρ β : ℚ)) < 1 := by
    intro n hn r e τ he hτ
    obtain ⟨q, g, hq, hon, hg0, rfl⟩ := ValuationApproximation.change ((bu L Ω F t ht hg C n hn).1.1 b) he
    obtain ⟨τ₁, h1, h2⟩ := hl n hn r q hq hon
    have h3 := hσ n (by omega) r _ _ _ he hτ (channelSide Ω F C.X (u • d) a D _ N n r q g τ₁ ha (fun P hP => (hp.1 P hP).1)
      (fun i => hq ▸ Submodule.subset_span ⟨i, rfl⟩) hg0 h1)
    obtain ⟨κ, h4, h5⟩ := hResidue _ hg0
    refine ⟨κ, by rw [(ad.norm Ω F F b.1).change2 _ _ _ _ hon, h4], ?_⟩
    convert b.1.map_add_lt h2 (small 4 _ h5) using 2
    simp only [Derivation.smul_apply, smul_eq_mul] at h3
    simp only [map_add, map_mul, map_sum, map_intCast, map_ratCast]
    push_cast
    linear_combination -4 * h3
  obtain ⟨κ, hKappaPos, hSizeUpper⟩ := key n hn r e τ he hτ
  obtain ⟨κ', k1', hSizeLower⟩ := key 2 le_rfl r' e' τ' corootLieNe hτ'
  refine ⟨13 * κ - mumfordCoeff n * κ' + (13 * (n * (n - 1) / 2) - mumfordCoeff n) * ((∑ β ∈ S.nodeSupport2, ρ β) / 2), hres _ _ ?_, ?_⟩
  · convert b.1.map_sub_lt (small (13 / 4) _ hSizeUpper) (small (mumfordCoeff n / 4) _ hSizeLower) using 2
    have : mumfordCoeff 2 = 13 := by decide
    rw [this]
    push_cast
    ring
  · rw [hKappaPos, k1', GaussianRayAgreement.total_layout_size_le, Finset.sum_congr rfl fun β hβ => (hρ β hβ).1]
    push_cast
    ring

end ArithmeticCore.ValuedFunctionFields.Conjugation
