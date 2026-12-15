/- Reading edition
Shows a complex number with finitely many images under automorphisms of ℂ fixing the
algebraic numbers already lies in the image of the algebraic numbers.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.E.ExponentialNaturalMultiples
import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates
import P.AdditionalResults.T.TranscendenceBasesAndFieldAutomorphisms
import P.AdditionalResults.T.ThetaFunctionsWithRealCharacteristics

namespace Transcendence.K

open Complex ComplexConjugate
open AbelianVarietyArithmetic MvPolynomial
variable {κ N : ℕ} {ι : AlgNumbers →+* ℂ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem mem_range_of_finite_orbit2 {x : ℂ}
    (h : {y | ∃ ψ : RingAut ℂ, (∀ a, ψ (ι a) = ι a) ∧ y = ψ x}.Finite) : x ∈ ι.range := by
  let := ι.toAlgebra
  by_contra hx
  obtain ⟨ψ, h1, h2⟩ := exists_aut_add_one_of_transcendental (k := AlgNumbers) (a := x) fun ha =>
    hx (minpoly.mem_range_of_degree_eq_one AlgNumbers x
      (IsAlgClosed.degree_eq_one_of_irreducible AlgNumbers (minpoly.irreducible ha.isIntegral)))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => x + n)
    (fun a b e => by simpa using e) (fun n => ?_) h
  induction n with
  | zero => exact ⟨1, fun _ => rfl, by simp⟩
  | succ n ih =>
    obtain ⟨χ, c1, c2⟩ := ih
    refine ⟨χ.trans ψ, fun a => (congrArg ψ (c1 a)).trans (h1 a), ?_⟩
    rw [RingEquiv.trans_apply, ← c2, map_add, h2, map_natCast]
    push_cast
    ring

end Transcendence.K
