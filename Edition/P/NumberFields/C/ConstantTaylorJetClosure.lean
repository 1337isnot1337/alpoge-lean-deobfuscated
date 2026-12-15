/- Reading edition
Proves that the constant Taylor jet condition holds for integers and is preserved by
addition, subtraction, multiplication and reduction of jet order.
-/

import P.NumberFields.C.ConstantTaylorJetsAndDifferent

noncomputable section
namespace ArithmeticCore.NumberFields
open MvPolynomial

theorem constant_taylor_jet_closure : ConstantTaylorJetClosure := by
  intro R _ m
  refine ⟨fun c => ?_, fun x y hx hy => ⟨?_, ?_, ?_⟩, fun m' x hm hx => ?_⟩
  · intro r s _
    refine ⟨C c, fun μ _ => ?_⟩
    rw [aeval_C, eq_intCast, map_intCast]
  · intro r s hs
    obtain ⟨P, hP⟩ := hx r s hs
    obtain ⟨Q, hQ⟩ := hy r s hs
    refine ⟨P + Q, fun μ hμ => ?_⟩
    rw [map_add, MvPolynomial.coeff_add, hP μ hμ, hQ μ hμ, ← MvPolynomial.coeff_add, ← map_add]
  · intro r s hs
    obtain ⟨P, hP⟩ := hx r s hs
    obtain ⟨Q, hQ⟩ := hy r s hs
    refine ⟨P - Q, fun μ hμ => ?_⟩
    rw [map_sub, coeff_sub, hP μ hμ, hQ μ hμ, ← coeff_sub, ← map_sub]
  · intro r s hs
    obtain ⟨P, hP⟩ := hx r s hs
    obtain ⟨Q, hQ⟩ := hy r s hs
    refine ⟨P * Q, fun μ hμ => ?_⟩
    rw [map_mul, map_mul C, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hν
    have h1 : ν.1.degree ≤ μ.degree := by rw [← hν]; exact Finsupp.degree_mono le_self_add
    have h2 : ν.2.degree ≤ μ.degree := by rw [← hν]; exact Finsupp.degree_mono le_add_self
    rw [hP _ (lt_of_le_of_lt h1 hμ), hQ _ (lt_of_le_of_lt h2 hμ)]
  · intro r s hs
    obtain ⟨P, hP⟩ := hx r s hs
    exact ⟨P, fun μ hμ => hP μ (lt_of_lt_of_le hμ hm)⟩

end ArithmeticCore.NumberFields
