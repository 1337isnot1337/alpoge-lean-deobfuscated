/- Reading edition
For a compatible backward orbit tower, shows iterates commute with algebra maps, recovers
earlier tower points by iteration, and bounds relative field degrees between tower levels
by powers of the map degree.
-/

import P.AdditionalResults.O.OrbitDerivationsAndDivisorialPlaces
import P.AdditionalResults.R.RelativeDegreesOfMonomialAdjunctions
import P.AdditionalResults.P.PolarizedDynamicsDivisorsAndOrbits
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section
variable {S : Scheme2 Qbar} {Ω : Type} [Field Ω] [Algebra Qbar Ω]
namespace OrbitDerivationData
variable (T : OrbitDerivationData S Ω) {u n m : ℕ}
theorem iterate_map_comp_algHom {K L : Type} [Field K] [Field L] [Algebra Qbar K] [Algebra Qbar L] (φ : K →ₐ[Qbar] L) (J : ℕ)
    (y : S.ι → K) : S.map_mem2^[J] (φ ∘ y) = φ ∘ S.map_mem2^[J] y := by
  induction J with
  | zero => rfl
  | succ J ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact funext fun i => (comp_aeval_apply _ φ _).symm
theorem iterate_map_tower_point (u J : ℕ) : S.map_mem2^[J] (T.w (u + J)) = T.w u := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Function.iterate_succ_apply, ← add_assoc, T.app, ih]
theorem on_and_iterate_of_tower {M L : Type} [Field M] [Field L] [Algebra Qbar M] [Algebra Qbar L] (v : M →ₐ[Qbar] Ω) (φ : M →ₐ[Qbar] L)
    {J : ℕ} (y y₀ : S.ι → M) (h1 : v ∘ y = T.w (u + J)) (h0 : v ∘ y₀ = T.w u) :
    S.On2 (φ ∘ y) ∧ S.map_mem2^[J] (φ ∘ y) = φ ∘ y₀ := by
  constructor
  · intro P hP
    have h : aeval (v ∘ y) P = 0 := by rw [h1]; exact T.on (u + J) hP
    have : aeval y P = 0 := (map_eq_zero v).1 ((comp_aeval_apply y v P).trans h)
    exact (comp_aeval_apply y φ P).symm.trans (by rw [this, map_zero])
  · rw [iterate_map_comp_algHom]
    congr 1
    refine Function.Injective.comp_left (g := v) v.injective ?_
    show v ∘ _ = v ∘ _
    rw [← iterate_map_comp_algHom, h1, h0, T.iterate_map_tower_point]
theorem relfinrank_tower_bounds (u J : ℕ) : (T.fullField u).relfinrank (T.fullField (u + J)) = S.d ^ J * (T.Φ u).relfinrank (T.Φ (u + J)) ∧
    0 < (T.fullField u).relfinrank (T.fullField (u + J)) ∧ (T.fullField u).relfinrank (T.fullField (u + J)) ≤ S.d ^ (J * S.n) := by
  have h0 : ∀ u, T.s u 0 ≠ 0 := fun u h => by simpa [h] using T.dual u 0 0
  have hle := T.fullField_mono (Nat.le_add_right u J)
  constructor
  · have hc : T.s u 0 / T.s (u + J) 0 ^ (S.d ^ J) ∈ T.Φ (u + J) := by
      have := T.scaledMem_iterate (u := u) (g := T.s u 0) (e := 1) (by simp [scaledMem, h0]) J
      rw [scaledMem, mul_one] at this
      exact_mod_cast this
    have := BoundContext.J.relfinrank_sup_monomial (T.baseField_mono (Nat.le_add_right u J)) (T.trdeg_ratio_field u) (T.trdeg_ratio_field _) _ (T.first_coord_transcendental_and_sup (u + J)).1 _ hc
      (div_ne_zero (h0 u) (pow_ne_zero _ (h0 _))) (S.d ^ J) (pow_pos (by have := S.two_le; omega) J)
    rwa [div_mul_cancel₀ _ (pow_ne_zero _ (h0 _)), (T.first_coord_transcendental_and_sup u).2, (T.first_coord_transcendental_and_sup _).2] at this
  · haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap Qbar Ω).injective
    have e : extendScalars hle = adjoin (T.fullField u) (Set.range (T.w (u + J))) := by
      refine le_antisymm (show T.fullField (u + J) ≤ (adjoin (T.fullField u) (Set.range (T.w (u + J)))).restrictScalars Qbar from
        adjoin_le_iff.2 ?_) (adjoin_le_iff.2 fun x hx => subset_adjoin Qbar _ (.inl hx))
      rintro x (hx | hx)
      · exact subset_adjoin (T.fullField u) _ hx
      · exact (adjoin (T.fullField u) (Set.range (T.w (u + J)))).algebraMap_mem ⟨x, subset_adjoin Qbar _ (.inr hx)⟩
    rw [relfinrank_eq_finrank_of_le hle, e]
    let z : S.ι → AlgebraicClosure Ω := fun i => algebraMap Ω _ (T.w u i)
    refine (BoundContext.J.degree_le3 (T.w (u + J)) (fun i => ?_) _ (S.finite_iterate_fiber2 J z) fun φ => ?_).imp_right
      (·.trans (S.fiber_card_le_degree2 J z))
    · exact (IsAlgebraic.tower_top_of_subalgebra_le (B := (T.fullField u).toSubalgebra)
        (Algebra.adjoin_le (by rintro _ ⟨a, rfl⟩; exact T.coord_mem_fullField u a))
        (IsIntegral.isAlgebraic ((T.integral_iff_integral _ u _).1 (T.integral4 (u + J) i)))).isIntegral (K := T.fullField u)
    · exact (T.on_and_iterate_of_tower ((adjoin (T.fullField u) (Set.range (T.w (u + J)))).val.restrictScalars Qbar) (φ.restrictScalars Qbar)
        (fun i => ⟨T.w (u + J) i, subset_adjoin _ _ ⟨i, rfl⟩⟩)
        (fun i => algebraMap (T.fullField u) _ ⟨T.w u i, subset_adjoin Qbar _ (.inl ⟨i, rfl⟩)⟩) rfl rfl).imp_right
        (·.trans (funext fun i => φ.commutes _))
end OrbitDerivationData
end
end BoundContext
