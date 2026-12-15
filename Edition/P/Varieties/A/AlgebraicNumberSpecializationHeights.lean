/- Reading edition
Combines the direction hypotheses, uniform bound inputs and algebraic height domination to
produce specializations over algebraic numbers with controlled powers and degrees,
assembled through a centralizer argument over the algebraic closure of ℚ.
-/

import P.Varieties.D.DirectionsIncludedBundle
import P.Varieties.R.ReindexingInvarianceOfHeightBounds
import P.AdditionalResults.B.BlockMonomialProductFactorization

set_option autoImplicit false

namespace ProjectiveVarieties2
open MvPolynomial SmoothHypersurfaces2 UniformBounds2 UniformBounds2.ProductEmbeddingReduction ProjectiveVarieties2.ReindexingInvariance

theorem tagged_index_bound_exists : DirectionsIncluded → UniformBoundInputs → AlgebraicHeightDomination → AlgebraicTaggedBound := by
  intro _ u hL E R τ κ' _ _ _ _ _ _ _ _ _ _ t y D hDProp tb hField ge gt va q κ w
  have := charZero_of_algebra AlgNumbers E
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := u.commutator3 E R τ κ' t y D hDProp tb hField ge gt
  obtain ⟨s₀, hs⟩ := va r ψ bi
  obtain ⟨B, _, _, j, pj⟩ := u.pow.1 E R hField.fg (Fin s₀ × Fin r)
  let _ : Algebra AlgNumbers B := ((algebraMap E B).comp (algebraMap AlgNumbers E)).toAlgebra
  have : IsScalarTower AlgNumbers E B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let z : Equiv.Perm (Fin s₀ × Fin r) → B := fun π => commutator3 ψ (j ∘ π) / commutator3 ψ j
  obtain ⟨P, n, n0, P0, hP⟩ := hL AlgNumbers B _ _ z (algebraMap E B ∘ Sum.elim b w) fun i => hs B j pj _
  obtain ⟨g, hgProp, hg⟩ := hb (Fin (c * n + κ * (n * m)) × Fin s₀)
  obtain ⟨L, _, _, ι, p'⟩ := u.pow.1 E R hField.fg (Fin (Fintype.card ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r)))
  let _ : Algebra AlgNumbers L := ((algebraMap E L).comp (algebraMap AlgNumbers E)).toAlgebra
  have : IsScalarTower AlgNumbers E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨ε⟩ : Nonempty ((Fin (c * n + κ * (n * m)) × Fin s₀) × Fin r ≃ Fin _) := ⟨Fintype.equivFin _⟩
  have hProj := generic_family_comp_equiv p' ε
  choose α β hα hα' hβ using exists_compatible_algHom_extension (F := AlgNumbers) u.pow u.normalize4 hField.fg ge bi pj hProj
  have hEvalNeZero : commutator3 ψ (ι ∘ ε) ≠ 0 := (u.normalize4 AlgNumbers E R hField.fg ge r ψ bi _ L _ hProj).1
  have hz1Eq : z 1 = 1 := div_self (u.normalize4 AlgNumbers E R hField.fg ge r ψ bi _ B _ pj).1
  refine ⟨_, n * m, L, inferInstance, inferInstance, inferInstance, inferInstance, ι, (g • commutator3 ψ (ι ∘ ε)) ^ n * ∏ ν, α ν (aeval z P),
    Nat.mul_pos n0 hm, p', mul_ne_zero (pow_ne_zero _ (smul_ne_zero hgProp hEvalNeZero)) (Finset.prod_ne_zero_iff.2 fun ν _ =>
      (map_ne_zero_iff _ (α ν).toRingHom.injective).2 P0), fun D' hDNew i O o => ?_⟩
  have ex : ∀ ν, ∃ π, O.valuation (α ν (z π)) = ht ((α ν : B →+* L) ∘ z) O := fun ν => by
    obtain ⟨x, hx, -, e⟩ := exists_mem_valuation_eq_height ((α ν : B →+* L) ∘ z) O
    rcases hx with rfl | ⟨π, rfl⟩
    · exact ⟨1, by rw [hz1Eq, map_one, e]⟩
    · exact ⟨π, e⟩
  choose π hπ using ex
  obtain ⟨v, hvMem, le⟩ := growth_function_reindex ε (growth_function_reindex (liftPermFamily π) (hg L _ (generic_family_comp_equiv hProj (liftPermFamily π)))) D' hDNew O o
  have e1 : g • commutator3 ψ ((ι ∘ ε) ∘ liftPermFamily π) = g • commutator3 ψ (ι ∘ ε) * ∏ ν, α ν (z (π ν)) := by
    rw [prod_map_monoElt_ratio α hα π, smul_mul_assoc, mul_div_cancel₀ _ hEvalNeZero]
  rw [e1, map_mul, map_prod] at le
  refine ⟨v, hvMem, ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_prod]
  refine valuation_reindex_bound2 (H := ht (algebraMap E L ∘ Sum.elim b w) O) (height_pos _ _) (ht_mono_of_range_subset ?_) ?_ (fun ν => ?_) le
  · rintro _ ⟨a, rfl⟩
    exact ⟨.inl a, rfl⟩
  · refine Fin.cases ?_ (fun a => valuation_le_inv_height (algebraMap E L ∘ Sum.elim b w) O (.inr a)) i
    rw [show one2 w 0 = 1 from rfl, map_one, map_one]
    exact one_le_height7 _ _
  · have := ReindexingInvariance.move (α ν : B →+* L) O (hP _ fun a => by
      show α ν (algebraMap AlgNumbers B a) ∈ O
      rw [(α ν).commutes]
      exact o.2 a)
    rw [show (α ν : B →+* L) ∘ algebraMap E B ∘ Sum.elim b w = algebraMap E L ∘ Sum.elim b w from _root_.funext fun a => hα' ν _] at this
    rw [hπ]
    exact this

end ProjectiveVarieties2
