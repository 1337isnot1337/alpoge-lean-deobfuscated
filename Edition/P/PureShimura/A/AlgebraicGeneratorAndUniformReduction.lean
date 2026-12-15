/- Reading edition
Shows every finite extension of ℚ inside ℂ is fixed by automorphisms fixing one algebraic
number, relates two valuation smallness tests, and combines model inputs into uniform
reduction data.
-/

import P.PureShimura.R.ReductiveStructureReductionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open IntermediateField

theorem exists_algebraic_fixing_generator (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] :
    ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ a ∈ K, σ a = a := by
  obtain ⟨z, hz⟩ := Field.exists_primitive_element ℚ K
  refine ⟨z, (Algebra.IsAlgebraic.isAlgebraic z).algHom K.val, fun σ h a ha => ?_⟩
  exact DFunLike.congr_fun (algHom_ext_of_eq_adjoin ℚ hz.symm (φ₁ := (σ.toRingHom.toRatAlgHom.comp K.val).comp (val ⊤))
    (φ₂ := K.val.comp (val ⊤)) fun x hx => by rw [Set.mem_singleton_iff] at hx; subst hx; exact h) ⟨⟨a, ha⟩, mem_top⟩
theorem Loc.lowerTail {p : ℕ} (e : Loc p) {x : ℂ} : e.w.V.valuation x < 1 ↔ e.v.ν x < 1 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp
  rw [← not_le, ← not_le, ← inv_le_one₀ ((Valuation.pos_iff _).2 h), ← inv_le_one₀ (e.v.ν.pos h), ← map_inv₀, ← map_inv₀,
    ValuationSubring.valuation_le_one_iff, e.hMemIff14]
theorem environment_bound_of_lie_models (S : Scheme2) (mod : normProduct.existsUniformFamilyModel S) (all : normProduct.GoodReductionAndHeckeBounds S) (hundred_le_lam : normProduct.boundedCommonFieldExtension) (output : boundedFiberWitnesses) (model_bound_of_growth_and_coordinates : PeriodCoordinatesSatisfyDomain) : hasUniformReductionData S := fun D hD => by
  obtain ⟨𝔱, b⟩ := hundred_le_lam D hD
  obtain ⟨s, l, H, μ, r, N₀, K, 𝒢, h1, h2, h3, h4, hImageEq, h5, hDepthExpLower, h7, N₂, hNPos, hAuxBound⟩ := mod D _ 𝔱 b 1 one_pos
  obtain ⟨N₁, hNOneSpec, hNOneBound⟩ := all D D
  haveI := h7.fin.2.1
  obtain ⟨-, l₀, H₀, P₀, hPZeroSpec⟩ := model_bound_of_growth_and_coordinates D 𝔱 hD b
  haveI : FiniteDimensional ℚ (adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2)) :=
    finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hPZeroSpec.2.2.1 _ _).isIntegral)
  obtain ⟨ζ, hZetaSpec, hZetaFix⟩ := exists_algebraic_fixing_generator (K ⊔ adjoin ℚ (Set.range fun i : _ × _ => P₀ i.1 i.2))
  have hZetaFixK := fun σ h a (ha : a ∈ K) => hZetaFix σ h a ((le_sup_left : K ≤ _) ha)
  refine ⟨⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, hDepthExpLower, h7⟩, l₀, H₀, P₀, hPZeroSpec⟩, N₀ + N₁ + N₂, ζ, hZetaSpec, fun p hp v hc cp hz => ?_⟩
  obtain ⟨⟨sh, v', hvSpec, w, hMemIff14, K₀, σ, hK, ϖ, hϖ⟩, rfl, rfl⟩ := output.1 p v ⟨s, l, H, μ, h2, h1.symm, h3⟩ cp
  have n0 : ¬ p ∣ N₀ := fun e => (Nat.le_of_dvd h5 e).not_gt (by omega)
  let e : Loc p := ⟨⟨s, l, H, μ, h2, h1.symm, h3⟩, v', hvSpec, w, hMemIff14, K₀, σ, hK, ϖ, hϖ⟩
  obtain ⟨δ, sp, cr⟩ := (hAuxBound p (fun e => (Nat.le_of_dvd hNPos e).not_gt (by omega)) w).2 fun a ha hAux => e.lowerTail.2 (by
    have := (v'.fr a).2 ((hMemIff14 a).1 hAux)
    rwa [hZetaFixK _ hz a ha, AbsoluteValue.map_sub] at this)
  obtain ⟨𝒜, Φ, cr⟩ := cr ⟨(output.2 p e).2.2.1.2, v', hvSpec, hMemIff14⟩
  have a := (hNOneBound p hp.out (fun e => (Nat.le_of_dvd hNOneSpec e).not_gt (by omega)) w).2
  exact ⟨⟨e, r, N₀, K, 𝒢, 𝔱, b, ⟨h4, h5, hDepthExpLower, h7⟩, l₀, H₀, P₀, hPZeroSpec, δ, 𝒜, Φ, ⟨n0, hZetaFixK _ hz, fun i j =>
    hZetaFix _ hz _ ((le_sup_right : _ ≤ K ⊔ _) (subset_adjoin _ _ ⟨(i, j), rfl⟩))⟩, sp, cr, a.1, a.2, hImageEq⟩, rfl, rfl⟩

end PureShimura2.LatticeModel
