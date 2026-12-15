/- Reading edition
Constructs a homomorphism from Kˣ to ℤ, the p-adic valuation, whose kernel is contained in
the subgroup of p-units.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.E.EquivariantPrimeValuationMap

namespace Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

theorem exists_valuation_hom_ker_le_units (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ∃ g : Kˣ →* Multiplicative ℤ, g.ker ≤ RayNormReciprocity.NormIndex.localCongruenceSubgroup K p 0 := by
  obtain ⟨φ, -, hPhiProperty, -⟩ := RayNormReciprocity.NormIndex.CyclicFiltration.PrimesAbove.exists_equivariant_valuation_map (K := K) (M := K) 1 p hp
    (Equiv.refl _) (fun Q => by ext x; simp [Ideal.mem_comap])
  have hsub : ∀ Q : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p}, Q.1 = p := by
    intro Q
    have h := Q.2.2
    simpa [Ideal.under] using h
  let maximalIdealOverP : {Q : Ideal (𝓞 K) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} :=
    ⟨p, hp, by simp [Ideal.under]⟩
  refine ⟨(Pi.evalMonoidHom (fun _ => Multiplicative ℤ) maximalIdealOverP).comp φ, ?_⟩
  intro x hx
  have hQ : ∀ Q, Q = maximalIdealOverP := fun Q => Subtype.ext (hsub Q)
  have h1 : φ x = 1 := by
    funext Q
    rw [hQ Q]
    exact MonoidHom.mem_ker.mp hx
  exact (hPhiProperty x).1 h1 maximalIdealOverP

end

end Deduction2.ZetaDivisibility.CoverStatement.LocalUnitReduction
