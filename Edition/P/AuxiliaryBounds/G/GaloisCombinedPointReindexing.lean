/- Reading edition
Shows that reindexing algebraic integer variables and the corresponding profile
coordinates preserves the good combined point condition while leaving Galois automorphisms
unchanged.
-/

module
public import P.AuxiliaryBounds.W.WeightedApproximantFamilies
public import P.AuxiliaryBounds.T.TowerProfilesAndReindexing

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

theorem IsGoodCombinedPoint.reindex3 {sc : InfiniteDepthScaling} (hω : w.Support2 sc.ω) {ν ν' : Type} [Fintype ν] [DecidableEq ν]
    [Fintype ν'] [DecidableEq ν'] (e : ν ≃ ν') {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, IsDecreasingProfile sc.n (a i)) {V : ν → SampleDomain → 𝓞 L} {x : w.W.M.F} (h : w.IsGoodCombinedPoint sc a V x) :
    w.IsGoodCombinedPoint sc (fun i => a (e.symm i.1, i.2)) (fun β => V (e.symm β)) x := by
  classical
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, h1, PrimeWeights2.ForMostGoodPrimes.mono _ h2 le_rfl ?_⟩
  intro P _ hQ E hE
  obtain ⟨hENondeg, hEAux⟩ := hE
  let e' : ν' × (L ≃ₐ[ℚ] L) ≃ ν × (L ≃ₐ[ℚ] L) := Equiv.prodCongr e.symm (Equiv.refl _)
  have hNondegPerm : Uniform2 fun o k => E (e'.symm k) o := Uniform2.reindex3 (by convert hENondeg) e'.symm.injective
  have hp' : ∀ α τ', prob (fun o => E (e'.symm (α, τ')) o ≠ w.primePowerReduction P sc.n (τ' • V α o)) ≤ sc.τ := by
    intro α τ'
    have := hEAux (e α) τ'
    simpa [e', Equiv.apply_symm_apply] using this
  have hd := hQ (fun k => E (e'.symm k)) ⟨by convert hNondegPerm, hp'⟩
  have hb := ZeroEstimates.TowerProfiles.boxSum_reindex w.toBase5 P sc.n e' hs hNondegPerm
  simp only [Equiv.symm_apply_apply] at hb
  have hb' : (coneSum Finset.univ fun i : ν' × (L ≃ₐ[ℚ] L) => w.toBase5.cone2 P sc.n (a (e.symm i.1, i.2)) (E i)) =
      coneSum Finset.univ fun k => w.toBase5.cone2 P sc.n (a k) (E (e'.symm k)) := hb
  exact (congrArg (dist (w.reduce2 P x)) hb').le.trans hd

end Setup2

end ZeroEstimates.Field.Quantitative2
