/- Reading edition
Shows that for two sections without common zeros, the map (u, v) ↦ su + tv onto L(A + B)
is surjective when deg(B − A) exceeds 2g − 2, using a syzygy map.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem mul_mem_riemannRoch_add (hI : memRRSpaceIff) (hM : OrderMul) {D E : Divisor2 k F} {a b : F}
    (ha : a ∈ riemannRochSpace2 k D) (hb : b ∈ riemannRochSpace2 k E) : a * b ∈ riemannRochSpace2 k (D + E) := by
  rw [hI k F] at ha hb ⊢
  intro P
  rw [Finsupp.add_apply, neg_add]
  exact P.bounded_mul67 hM (ha P) (hb P)

private noncomputable def pairCombination (B : Divisor2 k F) (s t : F) : (riemannRochSpace2 k B × riemannRochSpace2 k B) →ₗ[k] F :=
  (LinearMap.mulLeft k s).comp ((riemannRochSpace2 k B).subtype.comp (LinearMap.fst k _ _)) +
    (LinearMap.mulLeft k t).comp ((riemannRochSpace2 k B).subtype.comp (LinearMap.snd k _ _))

omit [IsCurveFunctionField k F] in
private theorem pairCombination_apply (B : Divisor2 k F) (s t : F) (p : riemannRochSpace2 k B × riemannRochSpace2 k B) :
    pairCombination B s t p = s * p.1 + t * p.2 := rfl

private noncomputable def syzygyMap (hI : memRRSpaceIff) (hM : OrderMul) {A B : Divisor2 k F} {s t : F}
    (hs : s ∈ riemannRochSpace2 k A) (ht : t ∈ riemannRochSpace2 k A) : riemannRochSpace2 k (B - A) →ₗ[k] riemannRochSpace2 k B × riemannRochSpace2 k B :=
  LinearMap.prod
    (LinearMap.codRestrict (riemannRochSpace2 k B) ((LinearMap.mulLeft k t).comp (riemannRochSpace2 k (B - A)).subtype)
      fun w => by
        have h := mul_mem_riemannRoch_add hI hM ht w.2
        rwa [add_sub_cancel] at h)
    (LinearMap.codRestrict (riemannRochSpace2 k B) (-(LinearMap.mulLeft k s).comp (riemannRochSpace2 k (B - A)).subtype)
      fun w => by
        have h := mul_mem_riemannRoch_add hI hM hs w.2
        rw [add_sub_cancel] at h
        exact neg_mem h)

private theorem range_pairCombination_eq (hP : BasePointFreePencilTrick) (hL : riemannRochLarge) (hN : rrSpaceNegDegree) (hI : memRRSpaceIff)
    (hF : rrSpaceFiniteDim) (hM : OrderMul) {A B : Divisor2 k F} {s t : F} (hs : s ∈ riemannRochSpace2 k A)
    (ht : t ∈ riemannRochSpace2 k A) (hs0 : s ≠ 0) (htNeZero8 : t ≠ 0)
    (hst : ∀ P : Place5 k F, P.order3 s + A P = 0 ∨ P.order3 t + A P = 0)
    (hDegLt18 : 2 * (genus2 k F : ℤ) - 2 < (B - A).indexWeight) :
    LinearMap.range (pairCombination B s t) = riemannRochSpace2 k (A + B) := by
  have := hF k F B
  have := hF k F (B - A)
  have := hF k F (A + B)
  have hA : 0 ≤ A.indexWeight := by
    by_contra h
    have hbot := hN k F A (by omega)
    rw [hbot, Submodule.mem_bot] at hs
    exact hs0 hs
  have hBA := Divisor2.degree_sub B A
  have hAB := Divisor2.degree_add3 A B
  have hLB := hL k F B (by omega)
  have hDiffDim := hL k F (B - A) hDegLt18
  have hLAB := hL k F (A + B) (by omega)
  have hle : LinearMap.range (pairCombination B s t) ≤ riemannRochSpace2 k (A + B) := by
    rintro _ ⟨p, rfl⟩
    rw [pairCombination_apply]
    exact add_mem (mul_mem_riemannRoch_add hI hM hs p.1.2) (mul_mem_riemannRoch_add hI hM ht p.2.2)
  have hKerEqRange : LinearMap.ker (pairCombination B s t) =
      LinearMap.range (syzygyMap (B := B) hI hM hs ht) := by
    ext p
    constructor
    · intro hp
      rw [LinearMap.mem_ker, pairCombination_apply] at hp
      obtain ⟨w, hw, h1, h2⟩ := hP k F A B s t p.1 p.2 hs ht hs0 htNeZero8 hst p.1.2 p.2.2 hp
      refine ⟨⟨w, hw⟩, ?_⟩
      ext
      · exact h1.symm
      · exact h2.symm
    · rintro ⟨w, rfl⟩
      rw [LinearMap.mem_ker, pairCombination_apply]
      show s * (t * (w : F)) + t * (-(s * (w : F))) = 0
      ring
  have hinj : Function.Injective (syzygyMap (B := B) hI hM hs ht) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h := congrArg (fun p : riemannRochSpace2 k B × riemannRochSpace2 k B => (p.1 : F)) hw
    change t * (w : F) = 0 at h
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left htNeZero8)
  have hrn := LinearMap.finrank_range_add_finrank_ker (pairCombination B s t)
  rw [hKerEqRange, LinearMap.finrank_range_of_inj hinj, Module.finrank_prod] at hrn
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hRankSum : (Module.finrank k (LinearMap.range (pairCombination B s t)) : ℤ) +
      Module.finrank k (riemannRochSpace2 k (B - A)) = Module.finrank k (riemannRochSpace2 k B) + Module.finrank k (riemannRochSpace2 k B) := by
    exact_mod_cast hrn
  have h : (Module.finrank k (LinearMap.range (pairCombination B s t)) : ℤ) =
      Module.finrank k (riemannRochSpace2 k (A + B)) := by omega
  exact_mod_cast h

theorem mem_pair_span_of_large_degree : DifferentialModelConsequenceStep := by
  intro hP _ hL hN hI hF hM _ k F _ _ _ _ A B s t hs ht hs0 htNeZero8 hst hDegLt18 f hf
  rw [← range_pairCombination_eq hP hL hN hI hF hM hs ht hs0 htNeZero8 hst hDegLt18] at hf
  obtain ⟨p, rfl⟩ := hf
  exact ⟨p.1, p.1.2, p.2, p.2.2, rfl⟩

end ArithmeticCore.ValuedFunctionFields
