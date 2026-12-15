/- Reading edition
Shows that specialization preserves rational polynomial relations and constructs a field
embedding carrying generators to their prescribed images when specialization holds in both
directions.
-/

module
public import P.Consequences.C.ClearDenominatorsOverFieldGenerators

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace orthogonalCore
open MvPolynomial ArithmeticCore.V.Vojta

private theorem aeval_eq_zero_of_specialises {γ K F : Type} [Field K] [CharZero K] [Field F] [CharZero F]
    {w : γ → K} {w' : γ → F} (h : Specialises2 w w') (q : MvPolynomial γ ℚ) (hq : aeval w q = 0) :
    aeval w' q = 0 := by
  obtain ⟨N, q', hN, hq'⟩ := exists_int_polynomial_clear_denominators2 q
  have h1 : aeval w q' = 0 := by
    have := congrArg (aeval w) hq'
    rwa [aeval_map_algebraMap, map_mul, aeval_C, map_intCast, hq, mul_zero] at this
  have h2 := congrArg (aeval w') hq'
  rw [aeval_map_algebraMap, h q' h1, map_mul, aeval_C, map_intCast] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast hN)

theorem exists_ring_hom_of_mutual_specialisation {γ k L : Type} [Field k] [CharZero k] [Field L] [CharZero L] {c : γ → k} (hc : gen c = ⊤)
    {W : γ → L} (h₁ : Specialises2 c W) (h₂ : Specialises2 W c) : ∃ ψ : k →+* L, ∀ j, ψ (c j) = W j := by
  let evalBase : MvPolynomial γ ℚ →ₐ[ℚ] k := aeval c
  let evalHom : MvPolynomial γ ℚ →ₐ[ℚ] L := aeval W
  let T := evalBase.range
  let f : MvPolynomial γ ℚ →+* T := evalBase.rangeRestrict.toRingHom
  have hf : Function.Surjective f := evalBase.rangeRestrict_surjective
  have hKerLe : RingHom.ker f ≤ RingHom.ker evalHom.toRingHom := by
    intro q hq
    rw [RingHom.mem_ker] at hq ⊢
    exact aeval_eq_zero_of_specialises h₁ q (congrArg Subtype.val hq)
  let liftHom : T →+* L := f.liftOfSurjective hf ⟨evalHom.toRingHom, hKerLe⟩
  have hLiftComp : ∀ q, liftHom (f q) = evalHom q := fun q => f.liftOfSurjective_comp_apply hf _ q
  have hinj : Function.Injective liftHom := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨q, rfl⟩ := hf t
    rw [hLiftComp] at ht
    exact Subtype.ext (aeval_eq_zero_of_specialises h₂ q ht)
  haveI : IsFractionRing T k := IsFractionRing.of_field T k fun z => by
    have hz : z ∈ gen c := hc ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.lift hinj, fun j => ?_⟩
  have hj : c j = algebraMap T k (f (X j)) := by simp [f, evalBase]
  rw [hj, IsFractionRing.lift_algebraMap, hLiftComp]
  simp [evalHom]

end orthogonalCore
end ArithmeticResults.LogCotangent2
