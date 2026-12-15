/- Reading edition
Lifts a simple root of a reduced monic integer polynomial to a Witt vector root with the
prescribed zeroth coefficient.
-/

import P.NumberFields.A.ArithmeticModelsByRestrictionOfScalarsPart3

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module Polynomial

theorem exists_witt_lift_of_simple_root (P : Nat.Primes) (f : ℤ[X]) (hf : f.Monic) (y : algClosureZMod P)
    (hy : (f.map (Int.castRingHom (algClosureZMod P))).IsRoot y)
    (hy' : (f.map (Int.castRingHom (algClosureZMod P))).derivative.eval y ≠ 0) :
    ∃ b : ResidueClosureWittVectors P, aeval b f = 0 ∧ b.coeff 0 = y := by
  have hcc : ∀ (h : ℤ[X]) (b : ResidueClosureWittVectors P), ((h.map (Int.castRingHom (ResidueClosureWittVectors P))).eval b).coeff 0 =
      (h.map (Int.castRingHom (algClosureZMod P))).eval (b.coeff 0) := by
    intro h b
    have key := Polynomial.hom_eval₂ h (Int.castRingHom (ResidueClosureWittVectors P)) (WittVector.constantCoeff) b
    rw [RingHom.ext_int (WittVector.constantCoeff.comp (Int.castRingHom (ResidueClosureWittVectors P)))
      (Int.castRingHom (algClosureZMod P))] at key
    rw [eval_map, eval_map]
    exact key
  set g : (ResidueClosureWittVectors P)[X] := f.map (Int.castRingHom (ResidueClosureWittVectors P)) with hg
  obtain ⟨a₀, ha₀⟩ := WittVector.constantCoeff_surjective (p := (P : ℕ)) (R := algClosureZMod P) y
  have ha₀' : a₀.coeff 0 = y := ha₀
  have h₁ : g.eval a₀ ∈ Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)} := by
    rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, hg, hcc, ha₀']
    exact hy
  have h₂ : IsUnit (Ideal.Quotient.mk (Ideal.span {((P : ℕ) : ResidueClosureWittVectors P)}) (g.derivative.eval a₀)) := by
    refine IsUnit.map _ (WittVector.isUnit_of_coeff_zero_ne_zero _ ?_)
    rw [hg, derivative_map, hcc, ha₀', ← derivative_map]
    exact hy'
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian g (hf.map _) a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · rw [aeval_def, ← eval_map]
    exact ha
  · rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero] at haI
    have hsub : WittVector.constantCoeff (a - a₀) = 0 := haI
    rw [map_sub, sub_eq_zero] at hsub
    rw [← ha₀']
    exact hsub

end ArithmeticCore.NumberFields
