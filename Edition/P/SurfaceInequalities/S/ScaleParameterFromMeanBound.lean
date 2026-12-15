/- Reading edition
Uses the mean property of the base hypotheses to derive a bound on a scale parameter for
positive data. Comparable scaled points are shown to share the same scale parameter.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace scale_bound_of_mean

theorem scaleParameter_eq_of_comparable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω} {N : FiniteIntermediateField L t}
    {b b' : NormalizedPlace L t} (h : NormalizedPlace.MutuallyComparable N b b') : b.positiveOrderInf N = b'.positiveOrderInf N := by
  unfold NormalizedPlace.positiveOrderInf
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

end scale_bound_of_mean

theorem scale_bound_of_mean : SectionFromBase := by
  intro hB L Ω _ _ _ t ht φ hφ hpos
  have hM := hB.2.mean L Ω t ht
  have hC := hB.1
  obtain ⟨⟨N, hN⟩, hNSpec⟩ := hφ
  obtain ⟨hReduction, π, hπ, hPiAux, hValEq, hIntegralZero, -⟩ := hM.slot_optional_label_card_le N
  have := hReduction
  obtain ⟨s, hs⟩ := hM.finite N _ hNSpec
  let psi : Place5 L N.1 → ℝ := fun P => φ (hπ P).choose / (hπ P).choose.positiveOrderInf N
  have hPhiFactor : ∀ b, psi (π b) * b.positiveOrderInf N = φ b := by
    intro b
    have hChoose : NormalizedPlace.MutuallyComparable N (hπ (π b)).choose b := (hPiAux _ _).1 (hπ (π b)).choose_spec
    have hu := (hM.exists_local_uniformizer_pow_factorization N b).1
    show φ (hπ (π b)).choose / (hπ (π b)).choose.positiveOrderInf N * b.positiveOrderInf N = φ b
    rw [hN _ _ hChoose, scale_bound_of_mean.scaleParameter_eq_of_comparable hChoose]
    exact div_mul_cancel₀ _ hu.ne'
  have hsupp : ∀ P, psi P ≠ 0 → P ∈ s.image π := by
    intro P hP
    obtain ⟨b, rfl⟩ := hπ P
    have hb : φ b ≠ 0 := by
      intro h0
      apply hP
      have h1 := hPhiFactor b
      rw [h0] at h1
      exact (mul_eq_zero.1 h1).resolve_right (hM.exists_local_uniformizer_pow_factorization N b).1.ne'
    rcases hs b with h | ⟨b', hb', hChoose⟩
    · exact absurd h hb
    · exact Finset.mem_image.2 ⟨b', hb', ((hPiAux b b').2 hChoose).symm⟩
  let ψ : Place5 L N.1 →₀ ℝ := Finsupp.onFinset (s.image π) psi hsupp
  have hψ : ∀ P, ψ P = psi P := fun P => Finsupp.onFinset_apply
  have hPhiEq : φ = fun b => ψ (π b) * b.positiveOrderInf N := by
    funext b
    rw [hψ, hPhiFactor]
  have hsum : 0 < ψ.sum (fun _ x => x) := by
    rw [hPhiEq, (hIntegralZero ψ).2] at hpos
    have h0 : (0 : ℝ) < finrank L⟮t⟯ N.1 := by
      have := N.2
      exact_mod_cast Module.finrank_pos
    exact (div_pos_iff_of_pos_right h0).1 hpos
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((2 * genus2 L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x))
  have hnPos : 0 < n := by
    have h0 :
        (0 : ℝ) ≤ ((2 * genus2 L N.1 + ψ.support.card : ℕ) : ℝ) / ψ.sum (fun _ x => x) :=
      div_nonneg (Nat.cast_nonneg _) hsum.le
    exact_mod_cast h0.trans_lt hn
  have hnS : ((2 * genus2 L N.1 + ψ.support.card : ℕ) : ℝ) < n * ψ.sum (fun _ x => x) := by
    rwa [div_lt_iff₀ hsum] at hn
  let floorDivisor : Place5 L N.1 → ℤ := fun P => ⌊(n : ℝ) * ψ P⌋
  have hSupportMem : ∀ P, floorDivisor P ≠ 0 → P ∈ ψ.support := by
    intro P hP
    rw [Finsupp.mem_support_iff]
    intro h0
    apply hP
    show ⌊(n : ℝ) * ψ P⌋ = 0
    rw [h0, mul_zero, Int.floor_zero]
  let E : Divisor2 L N.1 := Finsupp.onFinset ψ.support floorDivisor hSupportMem
  have hE : ∀ P, E P = floorDivisor P := fun P => Finsupp.onFinset_apply
  have hDegreeGt : 2 * (genus2 L N.1 : ℤ) < E.indexWeight := by
    have h1 : E.indexWeight = ∑ P ∈ ψ.support, floorDivisor P := by
      unfold Divisor2.indexWeight
      exact Finsupp.onFinset_sum hSupportMem (fun _ => rfl)
    have h2 : ψ.sum (fun _ x => x) = ∑ P ∈ ψ.support, ψ P := rfl
    have h3 : ∑ P ∈ ψ.support, ((n : ℝ) * ψ P - 1) ≤ ∑ P ∈ ψ.support, (floorDivisor P : ℝ) :=
      Finset.sum_le_sum fun P _ => by
        have := Int.sub_one_lt_floor ((n : ℝ) * ψ P)
        simp only [floorDivisor]
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum,
      ← h2] at h3
    have h4 : (2 * (genus2 L N.1 : ℝ)) < ((∑ P ∈ ψ.support, floorDivisor P : ℤ) : ℝ) := by
      push_cast at hnS ⊢
      linarith
    rw [h1]
    exact_mod_cast h4
  have hrank := hC.weightData L N.1 E (by omega)
  have hFinrankPos : 0 < Module.finrank L (riemannRochSpace2 L E) := by omega
  have := Module.nontrivial_of_finrank_pos hFinrankPos
  obtain ⟨⟨f, hFunctionMem⟩, hNeZero⟩ := exists_ne (0 : riemannRochSpace2 L E)
  have hfNeZero : f ≠ 0 := fun h => hNeZero (Subtype.ext h)
  have hSpace := (hC.spaceMono L N.1 E f).1 hFunctionMem
  have := ht.closed
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((f : N.1) : Ω) hnPos
  refine ⟨a, ?_, fun b => ?_⟩
  · rintro rfl
    apply hfNeZero
    have h0 : ((f : N.1) : Ω) = 0 := by rw [← ha, zero_pow hnPos.ne']
    exact_mod_cast h0
  · have hl : size2 (b.1 ((f : N.1) : Ω)) = (π b).order3 f * b.positiveOrderInf N := hValEq b f
    have hp : size2 (b.1 (a ^ n)) = n * size2 (b.1 a) := by rw [map_pow, neg_log_pow]
    rw [ha, hl] at hp
    rcases hSpace (π b) with h | h
    · exact absurd h hfNeZero
    rw [hE] at h
    have hfl : (floorDivisor (π b) : ℝ) ≤ n * ψ (π b) := Int.floor_le _
    have hu := (hM.exists_local_uniformizer_pow_factorization N b).1
    have hPhiApply : φ b = ψ (π b) * b.positiveOrderInf N := by rw [hψ, hPhiFactor]
    have h' : ((-(floorDivisor (π b)) : ℤ) : ℝ) ≤ ((π b).order3 f : ℝ) := by exact_mod_cast h
    push_cast at h'
    have hn' : (0 : ℝ) < n := by exact_mod_cast hnPos
    have hk : -(n : ℝ) * φ b ≤ n * size2 (b.1 a) := by
      rw [← hp, hPhiApply]
      nlinarith
    nlinarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
