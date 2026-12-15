/- Reading edition
Proves that a smooth local algebra over a number ring contains elements whose
differentials generate all Kähler differentials of its fraction field over the base field.
-/

module
public import P.AbelianHeights.F.FractionDominationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings

open NumberField Module KaehlerDifferential TensorProduct

public theorem differential_basis_exists : DifferentialBasisExists := by
  intro L K _ _ _ _ g B hg hB
  obtain ⟨hloc, hRestEq, hft, hLocAux⟩ := hB
  haveI := hloc
  haveI := hft
  haveI := hLocAux
  haveI : Module.Free B Ω[B⁄𝓞 L] := Module.free_of_flat_of_isLocalRing
  haveI : Algebra.FormallyEtale B K := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors B)
  haveI : Algebra.FormallyEtale (𝓞 L) L :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors (𝓞 L))
  have hinj : Function.Injective (map (𝓞 L) L K K) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_mapBaseChange_map (𝓞 L) L K x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  let e₂ : Ω[K⁄𝓞 L] ≃ₗ[K] Ω[K⁄L] := LinearEquiv.ofBijective (map (𝓞 L) L K K) ⟨hinj, map_surjective (𝓞 L) L K⟩
  have hrank : finrank B Ω[B⁄𝓞 L] = g := by
    rw [← hg, ← LinearEquiv.finrank_eq ((isBaseChange_of_formallyEtale (𝓞 L) B K).equiv.trans e₂),
      Module.finrank_baseChange]
  let k := IsLocalRing.ResidueField B
  let T : Set (k ⊗[B] Ω[B⁄𝓞 L]) := Set.range fun b : B => (1 : k) ⊗ₜ[B] D (𝓞 L) B b
  have hT : Submodule.span k T = ⊤ := by
    have h1 := (IsLocalRing.map_tensorProduct_mk_eq_top (R := B)
      (N := Submodule.span B (Set.range (D (𝓞 L) B)))).mpr (span_range_derivation (𝓞 L) B)
    rw [Submodule.map_span, ← Set.range_comp] at h1
    refine eq_top_iff.mpr fun v _ => ?_
    have hVSpan : v ∈ Submodule.span B (Set.range (⇑(TensorProduct.mk B k Ω[B⁄𝓞 L] 1) ∘ D (𝓞 L) B)) := by
      rw [h1]; exact Submodule.mem_top
    exact Submodule.span_le_restrictScalars B k _ hVSpan
  obtain ⟨s, hSSub, hSpan, hli⟩ := exists_linearIndependent k T
  let basisS : Basis s k (k ⊗[B] Ω[B⁄𝓞 L]) := Basis.mk hli (by rw [Subtype.range_coe, hSpan, hT])
  haveI : Finite s := Module.Finite.finite_basis basisS
  haveI : Fintype s := Fintype.ofFinite s
  have hcard : Fintype.card s = g := by
    rw [← hrank, ← Module.finrank_baseChange (R := k), Module.finrank_eq_card_basis basisS]
  let σ : s ≃ Fin g := Fintype.equivFinOfCardEq hcard
  have hmem : ∀ i : Fin g, ∃ b : B, (1 : k) ⊗ₜ[B] D (𝓞 L) B b = (σ.symm i : k ⊗[B] Ω[B⁄𝓞 L]) :=
    fun i => hSSub (σ.symm i).2
  choose t ht using hmem
  have hgen : Submodule.span B (Set.range fun i => D (𝓞 L) B (t i)) = ⊤ :=
    IsLocalRing.span_eq_top_of_tmul_eq_basis (R := B) (fun i => D (𝓞 L) B (t i)) (basisS.reindex σ)
      (fun i => by rw [ht, Basis.reindex_apply, Basis.mk_apply])
  refine ⟨fun i => (t i : K), fun i => (t i).2, fun b hb => ?_⟩
  have hDMem : D (𝓞 L) B ⟨b, hb⟩ ∈ Submodule.span B (Set.range fun i => D (𝓞 L) B (t i)) := by
    rw [hgen]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hDMem
  refine ⟨fun i => (c i : K), fun i => (c i).2, ?_⟩
  have h1 := congrArg (fun ω => map (𝓞 L) L K K (map (𝓞 L) (𝓞 L) B K ω)) hc
  simp only [map_sum, map_smul, map_D, algebraMap_smul] at h1
  have h2 : D L K b = ∑ x, c x • D L K (t x : K) := by simpa using h1.symm
  rw [h2]
  exact Finset.sum_congr rfl fun i _ => (algebraMap_smul K (c i) _).symm

end ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings
