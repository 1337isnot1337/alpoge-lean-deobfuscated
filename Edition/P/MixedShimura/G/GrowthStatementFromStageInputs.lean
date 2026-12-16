/- Reading edition
Combines the base, conjugation and Frobenius-step stage hypotheses with monotonicity to
derive the growth statement for every genus, assuming the packaged orbit, function-field
and theta input structures.
-/

import P.MixedShimura.H.HolomorphicDiscsInSpecialLoci

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open N

theorem growth_statement_of_inputs2 (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (b : factorization3) : GrowthStatement := fun g => EventuallyOnPositiveMultiples.mono (EventuallyOnPositiveMultiples.conj2 (b.frobBase g) (b.frobStep g))
    fun M _ ⟨⟨c, 𝒯, hg⟩, ha⟩ r 𝔲 D V hV p hp => by
  have hs := (ha r 𝔲 D).1
  have cl := fun p hp => (hs.sub _ (hs.least p hp).1.1).1.1
  have s1 : ∀ p ∈ siegelBlockMatrices g r, ∀ p' ∈ siegelBlockMatrices g r, NonzeroScalarProportional (D.θ p) (D.θ p') → D.toFamily2 p' ⊆ D.toFamily2 p := fun p hp p' hp' e =>
    (hs.least p' hp').2 ⟨(hs.least p hp).1.1, mem_closed_of_proportional (cl p hp) (hs.least p hp).1.2 hp' e⟩
  obtain ⟨_, nm⟩ := (b.hMLeB2 g r M c 𝒯 hg).fin
  have sp : ∀ γ, FixesLowVectors γ → ∀ p ∈ siegelBlockMatrices g r, D.toFamily2 (act2 γ.1 p) = act2 γ.1 '' D.toFamily2 p := fun γ hγ p hp => by
    rw [AsympMonotone.toFamily2, ← ((eq_zero_of_posDef_adjoint_trace G l hγ (conj_transport_special_hull G l hγ 𝔲 hp)).2.2 p hp).2.2.1]
    refine Set.ext fun _ => ⟨?_, ?_⟩
    · rintro ⟨δ, h1, _, ⟨T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ (fixes_low_inv l hγ)).1 δ h1
      refine ⟨_, ⟨_, h3, T, h2, rfl⟩, ?_⟩
      rw [← arithmeticAction_mul_apply G l (fixes_low_of_mem_level_group l h3) hγ h2.1, ← arithmeticAction_mul_apply G l hγ (fixes_low_of_mem_level_group l h1) h2.1]
      congr 2
      group
    · rintro ⟨_, ⟨δ, h1, T, h2, rfl⟩, rfl⟩
      have h3 := (nm _ hγ).1 δ h1
      refine ⟨_, h3, _, ⟨T, h2, rfl⟩, ?_⟩
      rw [← arithmeticAction_mul_apply G l (fixes_low_of_mem_level_group l h1) hγ h2.1, ← arithmeticAction_mul_apply G l hγ (fixes_low_of_mem_level_group l h3) h2.1, inv_mul_cancel_right]
  refine ⟨fun p' hp' e => (and_iff_left_of_imp fun e' ⟨W, a1, a2, a3, hBaseStep8, hStageProp2⟩ => ⟨W, a1, mem_closed_of_proportional a1.1 a2 hp (projectively_equivalent_symm e),
    a3, hBaseStep8, e' ▸ hStageProp2⟩).2 ((s1 p hp p' hp' e).antisymm (s1 p' hp' p hp (projectively_equivalent_symm e))), fun γ hγ =>
      ⟨(closed_image_of_fixesLow G b hg D hγ hV).1, sp γ hγ p hp, fun ⟨W, a1, a2, a3, hBaseStep8, hStageProp2⟩ => ?_⟩⟩
  have hi := fixes_low_inv l hγ
  obtain ⟨-, b1, b2⟩ := closed_image_of_fixesLow G b hg D hi a1.1
  refine ⟨_, b1 a1, ⟨_, a2, arithmetic_action_inv_apply2 G l hγ hp⟩, Set.image_subset_iff.2 fun T hT => (a3 hT).elim fun T' h => ?_,
    hBaseStep8.trans b2.ge, Set.forall_mem_image.2 fun T hT => ?_⟩
  · rw [Set.mem_preimage, ← h.2, arithmetic_action_inv_apply2 G l hγ (subset_of_closed6 hV h.1)]
    exact h.1
  · have h := subset_of_closed6 a1.1 hT
    have := hStageProp2 T hT
    rw [sp γ hγ p hp] at this
    rw [sp _ hi T h]
    exact ((closed_image_of_fixesLow G b hg D hi (cl T h)).2.2.trans_le this).trans_eq
      (congrArg₂ _ (closed_image_of_fixesLow G b hg D hγ (cl p hp)).2.2 b2.symm)

theorem adapted_valuation_estimates_of_bounds (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (nb : PointCountingStatement) : AdaptedValuationEstimates := fun g => EventuallyOnPositiveMultiples.mono (nb g) fun M _ nb r 𝔲 D V hV ε hε => by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : CoordinateFamily (g + r) → CoordinateFamily (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ hPrime7 : Lie (g' + r'),
        (∀ T, IsAdmissibleExtension hPrime7 (β T) ↔ IsAdmissibleExtension 𝔥 T) ∧ ∀ N, SizeAtMost2 𝔥 N → SizeAtMost2 hPrime7 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = blockIndexEquiv 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [blockIndexEquiv]
  refine (nb r 𝔲 D 0 0 V ε hV hε).imp fun C h k N S h1 h2 => h 0 ⟨isSymm_zero, Subsingleton.elim (α := CoordinateFamily 0) _ _,
    (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ k N S h1 fun p hp => ?_
  obtain ⟨a1, a2, n, a3, 𝔥, T₀, hBaseStep8, hStageProp2, hTSpec⟩ := h2 p hp
  obtain ⟨γ, b1, T, b2, rfl⟩ := hTSpec.le (mem_orbit_hull _ (mem_own_lie_domain _ (subset_of_closed6 hV a1)))
  obtain ⟨𝔨, hK⟩ := exists_conjugate_lie2 G γ 𝔥
  obtain ⟨hFirstCost, -, hFirstSize⟩ := eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l b1) hK
  obtain ⟨-, hSecond, hThird, -⟩ := hFirstSize T b2.1
  obtain ⟨hPrime7, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (reindexedBlockDiagonal 0) (fun T i j => by simp [e, reindexedBlockDiagonal]) 𝔨
  replace hSecond := hSecond (hBaseStep8.mem_lie_domain_iff_admissible.1 b2)
  refine ⟨a1, a2, hPrime7, (c1 _).2 hSecond, c2 _ (budget_mono2 (hFirstCost _ hStageProp2) a3), fun T' _ h => ?_⟩
  obtain ⟨T', hTMem, rfl⟩ := hThird.ge (hSecond.mem_lie_domain_iff_admissible.2 ((c1 _).1 h))
  exact hTSpec.ge ⟨γ, b1, T', hBaseStep8.lie_domain_eq_of_admissible (hBaseStep8.mem_lie_domain_iff_admissible.1 b2) ▸ hTMem, rfl⟩
end MixedShimura2
