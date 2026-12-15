/- Reading edition
Shows regular sections lie in the cubic residual, relates threshold properties of fields
to recursive steps, and assembles a uniform regularity bound from an ultrafilter input.
-/

import P.UniformPoints.A.AutomorphicZilberPinkAssembly
import P.UniformPoints.F.FiniteGenerationAndSpanBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.BoundedFieldRepresentations
open GT UniformBounds2 DerivationHeights.Frame2.J
open IntermediateField (adjoin adjoin_le_iff subset_adjoin)
variable {k K : Type} [Field k] [Field K] [Algebra k K] {m : ℕ}

theorem mem_cubicResidual_of_regular {n : ℕ} {D : Fin n → Derivation k K K} {g : K} (h : Regular2 D m g) : g ∈ inWidth D m := mem_weightedDerivationSpace_iff.2 fun O o => by
  obtain ⟨a, u, e⟩ := h O o.1 o.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [one_mul, ← map_pow]
  exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩

theorem level2 (m0 : 0 < m) (h : HasNonzeroTaggedElement k K m) : recursiveStep m k K := by
  obtain ⟨σ, _, _, z, D, coordForm, g, hGProp, hg⟩ := h
  have e := (Fintype.equivFin σ).symm
  have r : ∀ a, TaggedIndex D m (fun _ => 1) a → Regular2 (D ∘ e) m a := fun a ha => regular_of_tagged_index_one fun O o => by
    obtain ⟨u, hu, le⟩ := ha O o
    refine ⟨u ∘ e, fun i => hu _, ?_⟩
    rwa [show map_log_jacobian_det (D ∘ e) (u ∘ e) = map_log_jacobian_det D u from Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D a (u b))]
  refine ⟨_, z ∘ e, D ∘ e, m, g, (isTranscendenceBasis_equiv e).2 coordForm.tb, Matrix.ext fun a b => (coordForm.dual _ _).trans ?_, m0, le_rfl, hGProp,
    r g fun O o => (hg O o).mono ((inv_le_one₀ (height_pos z O)).2 (one_le_height7 z O)), fun i => ?_⟩
  · simp [Matrix.one_apply]
  · rw [mul_comm]
    exact r _ fun O o => (hg O o).smul ((mul_inv_le_iff₀ (height_pos z O)).2 ((valuation_le_inv_height z O (e i)).trans_eq (one_mul _).symm))

theorem uniform_regular_bound_of_ultrafilter (derivation_space_properties_proof : UniformBounds2.DerivationSpaceProperties) : UniformPoints2.boundedGivesOrderedLevels := by
  intro bdd N
  choose m₀ hm using bdd
  obtain ⟨m, m0, mm⟩ : ∃ m > 0, ∀ n ≤ N, m₀ n ≤ m := ⟨∑ n ∈ Finset.range (N + 1), m₀ n + 1, Nat.succ_pos _, fun n h =>
    (Finset.single_le_sum (f := m₀) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans (Nat.le_succ _)⟩
  refine ⟨m, fun k K _ _ _ _ _ t gt => level2 m0 ?_⟩
  obtain ⟨fg, n, z, D, _, _, tb, hTbBound, -⟩ := id gt
  have nN : n ≤ N := by
    rw [← tb.cardinalMk_eq_trdeg, Cardinal.mk_fin] at t
    exact_mod_cast t
  have gen : ∀ B : IntermediateField k K, (∀ g ∈ inWidth D m, ∀ g' ∈ inWidth D m, g / g' ∈ B) → ∀ x, x ∈ B := fun B hB x =>
    ((hm n m (mm n nN) k K z D UniformBounds2.BoundedFieldRepresentations.interp gt tb hTbBound).ge.trans (adjoin_le_iff.2 (by
      rintro _ ⟨g, g', r, r', rfl⟩
      exact hB g (mem_cubicResidual_of_regular r) g' (mem_cubicResidual_of_regular r')))) IntermediateField.mem_top
  refine (derivation_space_properties_proof k K fg (Fin n) z D ⟨fg, tb, fun a b => congrFun (congrFun hTbBound a) b⟩ m).2.2.2.1.2 ⟨fun b => ?_,
    ⟨fun x => isAlgebraic_algebraMap (⟨x, gen _ (fun g r g' r' => subset_adjoin _ _ (Set.mem_setOf.2 ⟨g, r, g', r', rfl⟩)) x⟩ :
      adjoin k {a | ∃ g ∈ inWidth D m, ∃ g' ∈ inWidth D m, a = g / g'})⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | p
  · exact one_ne_zero ((Submodule.eq_bot_iff _).1 b 1 (mem_cubicResidual_of_regular fun O _ _ => ⟨1, Fin.elim0, by simp⟩))
  · obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (gen ⊥ (fun g r g' _ => by
      rw [(Submodule.eq_bot_iff _).1 b g r, zero_div]
      exact zero_mem _) (z ⟨0, p⟩))
    exact tb.1.transcendental ⟨0, p⟩ (by rw [← hc]; exact isAlgebraic_algebraMap c)
end UniformPoints2.BoundedFieldRepresentations
