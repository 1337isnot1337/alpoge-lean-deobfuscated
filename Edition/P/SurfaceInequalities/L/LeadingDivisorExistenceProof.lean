/- Reading edition
Uses an available monomial order with lattice and independence inputs to prove the
existence of a leading divisor for a finite generating set.
-/

import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.F.FlagFiltrationReductionChain

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem leading_divisor_existence : LeadingDivisorReduction := by
  intro hO hL hI L Ω K _ _ _ _ _ t x ht hx W _ _ ρ G e hG
  obtain ⟨o, ho⟩ := (hO ρ).1
  have : Module.Finite K W := Module.Finite.of_basis e
  have hC : ∃ M, IsLeadingDivisorBasis L Ω o G e M := by
    have h : ∀ i, ∃ N, IsLeadingDivisor L Ω G (.span K (e '' {j | varPrecedes o j i})) (e i) N := fun i =>
      ((hL L Ω K t x ht hx W G _ (e i)).1 hG
        (e.linearIndependent.notMem_span_image (fun hi => (lt_irrefl i) ((ho i i).1 hi))))
    exact ⟨fun i => (h i).choose, fun i => (h i).choose_spec⟩
  obtain ⟨M, hM⟩ := hC
  exact ⟨M, ((hI L Ω K t x ht hx W ρ G e o M ho).1).2 hM⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
