/- Reading edition
Combines frame existence, single-point divisor degrees and a chain of analytic and
algebraic hypotheses to derive the Riemann–Roch dimension formula for divisors of degree
above 2g − 2 plus companion statements.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

theorem nonempty_frame5 (hFE : ExistsDerivationOfNonconstant) {k F : Type} [Field k] [Field F] [Algebra k F] [hK : IsCurveFunctionField k F] :
    Nonempty (Frame k F) := by
  obtain ⟨x, hx, -⟩ := hK.exists_transcendental5
  have hnc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hFE k F x hnc
  exact ⟨⟨x, D, hD⟩⟩

theorem Divisor2.degree_single4 {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place5 k F) (n : ℤ) :
    Divisor2.indexWeight (Finsupp.single P n : Divisor2 k F) = n := by
  unfold Divisor2.indexWeight
  exact Finsupp.sum_single_index rfl

theorem riemann_roch_of_axioms : LargeDegreeStep := by
  intro hRadius hDAux hDN hLAuxiliary hLogLeS hI hDLe hFibreInterp hM hFE hIP
  have hMain : riemannRochLarge := by
    intro k F _ _ _ _ E hE
    obtain ⟨Φ⟩ := nonempty_frame5 hFE (k := k) (F := F)
    have h := hRadius k F Φ E
    have hDegNeg : (Φ.K - E).indexWeight < 0 := by
      rw [Divisor2.degree_sub, hDAux k F Φ]; omega
    rw [hDN k F _ hDegNeg, finrank_bot] at h
    push_cast at h
    omega
  refine ⟨hMain, ?_, ?_⟩
  · intro k F _ _ _ _ E P hE
    have h1 := hMain k F E (by omega)
    have h2 := hMain k F (E - Finsupp.single P 1) (by rw [Divisor2.degree_sub, Divisor2.degree_single4]; omega)
    rw [Divisor2.degree_sub, Divisor2.degree_single4] at h2
    omega
  · intro k F _ _ _ _ E hE
    have := hIP k F
    obtain ⟨P⟩ : Nonempty (Place5 k F) := inferInstance
    set A : Divisor2 k F := E - (E.indexWeight + 1) • Finsupp.single P 1 with hA
    have hADeg : A.indexWeight = -1 := by
      rw [hA, Divisor2.degree_sub, Divisor2.degree_zsmul, Divisor2.degree_single4]; ring
    have hALeE : A ≤ E := by
      intro Q
      rw [hA, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      have : 0 ≤ (Finsupp.single P (1 : ℤ)) Q := by
        rw [Finsupp.single_apply]; split_ifs <;> norm_num
      nlinarith
    have h := hLogLeS k F A E hALeE
    rw [hDN k F A (by omega), finrank_bot, Divisor2.degree_sub, hADeg] at h
    push_cast at h
    omega

end ArithmeticCore.ValuedFunctionFields
