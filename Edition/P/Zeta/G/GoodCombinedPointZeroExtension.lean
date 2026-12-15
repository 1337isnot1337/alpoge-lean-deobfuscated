/- Reading edition
Proves that an injective reindexing preserves good combined points when the original data
agree on the image and all extra profiles vanish.
-/

module

public import P.Zeta.C.ChainGatheringInterpolation
import P.ZeroEstimates.C.ConeSumReindexingAndCentering

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold.GoodCombinedPointExtension
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
private theorem good_combined_point_extend_aux {w : Setup2 L} {sc : InfiniteDepthScaling} {ν ν' : Type} [Fintype ν] [Fintype ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, IsDecreasingProfile sc.n (a' p))
    {V : ν → SampleDomain → 𝓞 L} {V' : ν' → SampleDomain → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.IsGoodCombinedPoint sc a V x) : w.IsGoodCombinedPoint sc a' V' x := by
  obtain ⟨hm, hA, hMostGood⟩ := h
  refine ⟨hm, hA, PrimeWeights2.ForMostGoodPrimes.mono (ω := sc.ω) hMostGood le_rfl fun P _ hP E' hEMem => ?_⟩
  let e₀ : ν × (L ≃ₐ[ℚ] L) → ν' × (L ≃ₐ[ℚ] L) := fun p => (e p.1, p.2)
  have he₀ : Function.Injective e₀ := he.prodMap Function.injective_id
  have hU : Uniform2 fun o p => E' (e₀ p) o := by
    let f : (ν' × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) →+ (ν × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ sc.n)) :=
      { toFun := fun x β => x (e₀ β), map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y =>
      ⟨Function.extend e₀ y 0, funext fun β => he₀.extend_apply y 0 β⟩
    exact hEMem.1.comp (uniform_fibers_surjective_add_hom f hf)
  have hE : w.conjugatesNearResidues P sc.n sc.τ (fun p => E' (e₀ p)) V := by
    refine ⟨hU, fun α τ' => ?_⟩
    have h1 := hEMem.2 (e α) τ'
    rw [hV α] at h1
    exact h1
  have hOffSupport : ∀ β, (∀ p ∈ (Finset.univ : Finset (ν × (L ≃ₐ[ℚ] L))), e₀ p ≠ β) → a' β = 0 := by
    rintro ⟨j, τ⟩ hβ
    refine ha0 j (fun i hi => hβ (i, τ) (Finset.mem_univ _) ?_) τ
    simp only [e₀, hi]
  have hsum : (coneSum Finset.univ fun i => w.toBase5.cone2 P sc.n (a' i) (E' i)) =
      coneSum Finset.univ fun p => w.toBase5.cone2 P sc.n (a p) (E' (e₀ p)) := by
    rw [← w.boxSum_cone_reindex_eq_univ P sc.n a' hs E' hEMem.1 Finset.univ e₀ (fun i _ j _ hij => he₀ hij) hOffSupport]
    refine congrArg (coneSum Finset.univ) (funext fun p => ?_)
    obtain ⟨i, τ⟩ := p
    simp only [e₀, hae]
  exact (le_of_eq (congrArg (dist (w.reduce2 P x)) hsum)).trans (hP _ hE)

theorem good_combined_point_zero_extend {w : Setup2 L} {sc : InfiniteDepthScaling} {ν ν' : Type} [Fintype ν] [DecidableEq ν] [Fintype ν']
    [DecidableEq ν'] (e : ν → ν') (he : Function.Injective e) {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : ν' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hae : ∀ i τ, a' (e i, τ) = a (i, τ))
    (ha0 : ∀ j, (∀ i, e i ≠ j) → ∀ τ, a' (j, τ) = 0) (hs : ∀ p, IsDecreasingProfile sc.n (a' p))
    {V : ν → SampleDomain → 𝓞 L} {V' : ν' → SampleDomain → 𝓞 L} (hV : ∀ i, V' (e i) = V i) {x : w.W.M.F}
    (h : w.IsGoodCombinedPoint sc a V x) : w.IsGoodCombinedPoint sc a' V' x :=
  good_combined_point_extend_aux e he hae ha0 hs hV h

end ZetaTheory.SmallDigitFold.GoodCombinedPointExtension
