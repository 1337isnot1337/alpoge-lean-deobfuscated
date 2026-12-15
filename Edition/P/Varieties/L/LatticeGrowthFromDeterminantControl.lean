/- Reading edition
Derives the lattice growth property from the imported foundations together with the
determinant control property for finitely generated subalgebras.
-/

import P.Varieties.R.ReductionAndImportedFoundations
import P.Varieties.D.DerivationsPreserveIntegrality
import P.Varieties.V.ValuationIntegralityCriterion

set_option autoImplicit false
namespace ProjectiveVarieties2.B
open OrbitDistance
theorem lattice_growth_of_det_control : ImportedFoundations → IntegralSpecializationExists → IntegralityFromSpecializations := by
  intro o sec K Ω _ _ _ _ _ _ p τ E fg ind hE σ _ _ A _ z D D' B ι _ s overlapToParameterChart overlapToInverseChart coordForm requiredDegree weightDenominator ackSixScale
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := isAlgClosed_of_relative_algebraic_closure _ E hE
  obtain ⟨φ₀⟩ := nonempty_algHom_of_fg B overlapToInverseChart
  have := (Subalgebra.fg_iff_finiteType A).1 overlapToParameterChart
  have := Algebra.FiniteType.isNoetherianRing ℚ A
  have : Module.Finite A (integralClosure A K) := o.patchAux ℚ K A overlapToParameterChart
  have := IsNoetherianRing.of_finite A (integralClosure A K)
  have : IsFractionRing (integralClosure A K) K := integralClosure.isFractionRing_of_finite_extension K K
  have : IsIntegrallyClosed (integralClosure A K) := integralClosure.isIntegrallyClosedOfFiniteExtension K
  obtain ⟨T, f, hT⟩ : ∃ T : (B →ₐ[E] E) → Set Ω, (∀ φ, (T φ).Finite) ∧ ∀ φ (O : ValuationSubring Ω), T φ ⊆ O ↔ ∀ a, (φ (s a) : Ω) ∈ O ∧ ∀ b, D' b (φ (s a) : Ω) ∈ O :=
    ⟨fun φ => Set.range (fun a => (φ (s a) : Ω)) ∪ Set.range fun q : ι × σ => D' q.2 (φ (s q.1) : Ω), fun _ => (Set.finite_range _).union (Set.finite_range _), fun φ O => by
      simp only [Set.union_subset_iff, Set.range_subset_iff, Prod.forall, forall_and, SetLike.mem_coe]⟩
  obtain ⟨F, hFSpec, hF⟩ := exists_finite_integrality_test (R := integralClosure A K) (K := K) φ₀ T (f φ₀) (fun q h => o.mem_range_of_mem_all_dvr _ K q fun O a b => h O ⟨a, b⟩) (fun S => o.first_component Ω _ S T f) fun O l => by
    have hDMem := fun b => (DerivationIntegrality3.derivation_mem_valuationSubring A (D b) (o.holomorphicInput ℚ K A overlapToParameterChart _ (requiredDegree b)) _ l.2).2
    refine (o.valuation_div_eq_one_iff ℚ K fg σ z D coordForm _ ⟨l.1, (DerivationIntegrality3.derivation_mem_valuationSubring A 0 (fun _ _ => isIntegral_zero) _ l.2).1⟩).imp (fun h a => ?_) fun ⟨u, i, d, _⟩ => ?_
    · obtain ⟨u, h1, h2⟩ := h a
      have j : DerivationHeights.Frame2.J.map_log_jacobian_det D u ∈ O.comap (algebraMap K Ω) := by
        rw [DerivationHeights.Frame2.J.map_log_jacobian_det, Matrix.det_apply']
        exact sum_mem fun t _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => hDMem (t i) _ (h1 i))
      rw [one_mul, pow_one] at h2
      exact (ValuationSubring.valuation_le_one_iff (O.comap (algebraMap K Ω)) a).1 (h2.trans ((ValuationSubring.valuation_le_one_iff _ _).2 j))
    · obtain ⟨φ, h⟩ := sec K Ω p τ E fg ind hE σ O u i B ι s overlapToInverseChart d fun a => by
        obtain ⟨x, m, e⟩ := ackSixScale a
        rw [← e]
        exact ⟨l.sub2 (algebraMap A _ ⟨x, m⟩), x, rfl⟩
      refine ⟨φ, (hT φ O).2 fun a => ⟨(h a).1, fun b => (h a).2 _ ?_⟩⟩
      rintro _ ⟨x, rfl⟩ m
      rw [weightDenominator]
      exact hDMem b x m
  obtain ⟨q, φ, -, rfl⟩ := hFSpec.fin_param
  refine ⟨q, φ, fun c h O u => mem_hom_iff_intertwines (R := integralClosure A K) O (fun r => mem_hom_iff_intertwines (R := A) (O.comap (algebraMap K Ω)) (fun a => u ⟨a, a.2, rfl⟩) r.2) (hF c ?_)⟩
  rintro V _ ⟨j, rfl⟩ a b
  exact h V j (Set.image_subset_iff.2 fun x m => a (algebraMap A _ ⟨x, m⟩)) ((hT _ V).1 b)
end ProjectiveVarieties2.B
