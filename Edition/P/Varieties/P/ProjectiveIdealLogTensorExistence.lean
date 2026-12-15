/- Reading edition
Constructs logarithmic tensors attached to projective ideals from the direction hypotheses
and potential good reduction, using conjugation by general linear matrices and a
stabilizer property.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Hypersurfaces.I.IntegralCoefficientDescent

set_option autoImplicit false
namespace ProjectiveVarieties2
open MvPolynomial

theorem log_tensor_of_good_reduction : DirectionsIncluded → logTensorOfPotentialGoodReduction → projectiveIdealLogTensorExistence := by
  intro o fb N n d a b K _ _ I 𝒯 a0 prodB weightedMonomial ln fin graphSubgroup
  have hOData := o.combineInputs
  rcases o.stabilizerProperty N n d a b K I a0 weightedMonomial ln with rfl | ⟨t, -, F, interp, rfl⟩
  · refine ⟨0, 0, Fin.elim0, fun _ => 1, 1, ∅, algebraicIndependent_empty_type, fun z => one_ne_zero (congrFun z Fin.elim0), fun _ h => h.elim, fun f => ?_,
      fun O _ => ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun _ i => i.elim0, fun i J => ?_⟩⟩
    · have s0 : hom_isSaturated (⊥ : Ideal (Poly2 N K)) = ⊥ := le_bot_iff.1 fun f h => (weightedMonomial.cut f).2 ((o.sat N K ⊥).2.2.1 _ bot_le h)
      have s1 := (o.field N K (AlgebraicClosure K) ⊥).2.1
      rw [s0, Ideal.map_bot] at s1
      rw [(o.move N _ _ 1).1, Ideal.map_bot, Ideal.span_empty]
      exact ⟨fun h => s1.ge h, fun h => s1.le h⟩
    · refine O.mul_mem _ _ ?_ (by simpa [multilinearContract] using O.one_mem)
      refine Fin.cases ?_ (fun i => i.elim0) i
      exact O.one_mem
  obtain ⟨q, q0, hq⟩ := o.stabilizerReduction t N d
  have hInterpProp := ((hOData t N n d a b K F).2 _ (algebraMap K (AlgebraicClosure K))).2 interp
  obtain ⟨p, m, τ, π, h, h1, h2, h3, h4⟩ := fb t N n d a b K F 𝒯 a0 prodB interp fin fun T hT O hO hTMem => by
    obtain ⟨g₁, m₁⟩ := graphSubgroup T hT O hO hTMem
    obtain ⟨r₁, i₁⟩ := ((hOData t N n d a b K F).1 interp).1 g₁
    obtain ⟨u, pu⟩ := ((o.pointCriterion t N n d a b K O _ r₁.isMultihomogeneous_action).1 r₁.ne).1
    obtain ⟨r₂, i₂⟩ := ((hOData t N n d a b K _).1 r₁).2.1 u
    have v : O.valuation (q : K) = 1 := (SmoothHypersurfaces2.IntegralCoefficientDescent.valuation_eq_one_iff_mem_and_inv2 O _).2 ⟨Nat.cast_ne_zero.2 q0.ne', natCast_mem O q, by simpa using hO (q : ℚ)⁻¹⟩
    obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) u) (Nat.mul_pos t.succ_pos interp.pos)
    have hRhoNeZero : ρ ≠ 0 := fun z => (_root_.map_ne_zero _).2 u.ne_zero (by rw [← hρ, z, zero_pow (Nat.mul_pos t.succ_pos interp.pos).ne'])
    refine ⟨_, Units.mk0 ρ hRhoNeZero • Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g₁,
      hq n a b K O _ a0 v r₂ ⟨pu, by rw [i₂, i₁]; exact m₁⟩, ?_⟩
    rw [map_mul, map_C, ((o.linearSubst4 t N K F).2.2.2.2.2.1 _ _).1, ← hρ]
    exact (((o.linearSubst4 t N _ _).2.2.2.1 d hInterpProp.isMultihomogeneous_action).2.1 ρ _).symm
  obtain ⟨j, -, hj⟩ := (o.components3 t N d).1
  refine ⟨p, m, τ, π, h, Set.range (components3 d (linearSubst4 h.val (map (algebraMap K (AlgebraicClosure K)) F))), h1, h2, ?_, fun f => ?_, h4⟩
  · rintro _ ⟨β, rfl⟩ α
    rw [hj]
    exact h3 _
  · have e₁ : components3 d (map (algebraMap K (AlgebraicClosure K)) F) = quarterMin (algebraMap K _) (components3 d F) :=
      _root_.funext fun β => MvPolynomial.ext _ _ fun α => by rw [hj, quarterMin, coeff_map, coeff_map, hj]
    have e₂ : (defectIdeal d F).map (map (algebraMap K (AlgebraicClosure K))) = defectIdeal d (map (algebraMap K (AlgebraicClosure K)) F) := by
      rw [defectIdeal, defectIdeal, e₁, ((o.gen N K _ (components3 d F)).2.2.2 _ _).1, (o.field N K _ _).2.1]
    rw [e₂, ← (((hOData t N n d a b _ _).1 hInterpProp).1 h).2]
    exact Iff.rfl

end ProjectiveVarieties2
