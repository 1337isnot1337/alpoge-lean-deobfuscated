/- Reading edition
Shows that if at least k Γ0(M)-orbits contain a point whose scaled Eichler integral
differs from w by a lattice period, then k distinct period preimages exist.
-/

module
public import P.Consequences.C.CuspFormMassAndPeriodBounds

@[expose] public section

namespace ArithmeticResults

open StatementData Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem distinct_preimages_of_orbit_encard {M : ℕ} {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair} {k : ℕ} {w : ℂ}
    (hk : (k : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * eichlerIntegral a τ - w ∈ L.lattice}.encard) :
    hasDistinctPeriodPreimages M a c L k w := by
  obtain ⟨t, htSpec, hStrictAtK⟩ := Set.exists_subset_encard_eq hk
  have htf : t.Finite := Set.finite_of_encard_eq_coe hStrictAtK
  have hcard : Nat.card t = k := by
    rw [Nat.card_coe_set_eq]
    exact_mod_cast htf.cast_ncard_eq.trans hStrictAtK
  have : Finite t := htf.to_subtype
  let e : Fin k ≃ t := (finCongr hcard.symm).trans (Finite.equivFin t).symm
  have hmem : ∀ i, ∃ τ : ℍ, Quotient.mk'' τ = (e i : MulAction.orbitRel.Quotient (Gamma0 M) ℍ) ∧
      c * eichlerIntegral a τ - w ∈ L.lattice := fun i => htSpec (e i).2
  choose τ hτ using hmem
  refine ⟨τ, fun i => (hτ i).2, fun i j γ hγ h => ?_⟩
  have hq : (Quotient.mk'' (τ j) : MulAction.orbitRel.Quotient (Gamma0 M) ℍ) =
      Quotient.mk'' (τ i) := by
    apply Quotient.sound'
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨⟨γ, hγ⟩, h⟩
  rw [(hτ i).1, (hτ j).1] at hq
  exact e.injective (Subtype.ext hq).symm

end ArithmeticResults
