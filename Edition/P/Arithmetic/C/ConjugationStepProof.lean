/- Reading edition
Proves the conjugation step from chart, closure and bound hypotheses applied to the given
reduction data.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas
import P.Arithmetic.N.NodalVanishingPredicateAlgebra
import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.U.UpperTailOrderAtPlaces

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem conjugation_step_holds : PowerPerturbationReduction := by
  intro hC hG hK hKey L Ω F _ _ _ _ _ _ b S V hb hV f hf g hg
  have k := hK L Ω F b S V hb hV
  have ch := hKey L Ω F b S V hb hV f hf
  have hf' : EnumeratesGaussValuations b V.v f⁻¹ := fun w => by
    rw [← hf w]
    exact ⟨fun h => by simpa using ((hG L Ω F b hb w _).2 h).2.1, fun h => ((hG L Ω F b hb w _).2 h).2.1⟩
  have ch' := hKey L Ω F b S V hb hV _ hf'
  have hfNe : f ≠ 0 := by simpa using ch.mem_or_inv_mem3 0
  have u1 : ∀ i, V.v i f = 1 := fun i => ((hG L Ω F b hb _ _).2 (ch.taylorGaussNorm i)).1
  obtain ⟨n, hn⟩ := exists_pow_clearing_poles hC (inv_ne_zero hfNe) (a := g) (by simpa using hg.1)
  obtain ⟨R, hR⟩ := ch.ring
  obtain ⟨R', hR'⟩ := ch'.ring
  refine ⟨n + 1, fun ν => ?_⟩
  have g1 : mapConstant Ω ν * g ∈ V.A Ω f := hR.le (R.mul_mem (hR.ge (ch.const _ (hb.algebra_map_le_one ν))) (hR.ge hg))
  have g2 : mapConstant Ω ν * g * f⁻¹ ^ n ∈ V.A Ω f⁻¹ := by
    rw [mul_assoc]
    exact hR'.le (R'.mul_mem (hR'.ge (ch'.const _ (hb.algebra_map_le_one ν))) (hR'.ge ⟨hn, fun i => by simpa [u1] using hg.2 i⟩))
  generalize mapConstant Ω ν * g = h at g1 g2
  have s1 : f ^ (n + 1) + h ∈ V.A Ω f := hR.le (R.add_mem (R.pow_mem (hR.ge ch.self) _) (hR.ge g1))
  have hSimplexIff : ∀ β, V.IsRegular3 (f ^ (n + 1) + h) β ↔ V.IsRegular3 f β := fun β => by
    have h2 := ch'.reg _ g2 β
    unfold ReductionData5.IsRegular3 at h2 ⊢
    rw [hV.addLe _ _ _ (g1.2 _) (by simp [u1]), hV.red_pow (by simp [u1]), hV.red_inv (u1 _)] at h2
    rw [hV.mulLe _ _ _ (by simp [u1]) (g1.2 _), hV.red_pow (u1 _).le]
    exact upperTail_zero_pow_add_iff hC _ ((hV.val_eq_one_iff_reduce_ne_zero (u1 _).le).1 (u1 _)) n (ch.reg h g1 β) h2
  refine ⟨fun w => ⟨fun hw => (hf w).1 ?_, ?_⟩, fun x => upperTail_zero_pow_add_iff hC x hfNe n (g1.1 x) (g2.1 x), hSimplexIff⟩
  · have he := fun c => (hw c).1
    have h1 := ((hG L Ω F b hb w _).1 he).1 hw
    have h2 : w f ≤ 1 := not_lt.1 fun h2 => by
      have h3 : w f⁻¹ ≤ 1 := by rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h2).le
      have h4 : w ((f ^ (n + 1) + h) * f⁻¹ ^ n) ≤ 1 := by
        rw [map_mul, map_pow]; exact mul_le_one' h1.1 (pow_le_one₀ zero_le h3)
      refine h2.not_ge ?_
      convert w.map_sub_le h4 (ch'.val _ g2 w he h3).1 using 2
      rw [inv_pow]
      field_simp
      ring
    exact ((hG L Ω F b hb w _).1 he).2 ⟨h2, fun l hl => ((ch.val _ s1 w he h2).2 l hl).elim h1.2⟩
  · rintro ⟨i, rfl⟩
    refine (k.taylorGaussNorm i _).2 ⟨s1.2 i, fun l hl => ?_⟩
    obtain ⟨P, hP⟩ := exists_pole_of_nonconstant hC ((k.taylorGaussNorm i f).1 (ch.taylorGaussNorm i)).2
    exact hP ((hSimplexIff ⟨i, P⟩).1 (by unfold ReductionData5.IsRegular3; rw [hl]; exact P.ordGe_zero_algebraMap hC.valZero l))

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
