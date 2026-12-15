/- Reading edition
Shows that top exterior powers and their tensor powers are one-dimensional over a spanning
tuple, and deduces that every pluriform in characteristic zero is a scalar multiple of the
basis power of a transcendence basis.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.W.WedgeIndependenceAndDeterminantEvaluation

noncomputable section

open ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness

theorem exterior_power_mem_span_of_span_top {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    {n : ℕ} {v : Fin n → M} (hWitness : Submodule.span K (Set.range v) = ⊤) (x : ⋀[K]^n M) :
    x ∈ K ∙ exteriorPower.ιMulti K n v := by
  have htop : Submodule.span K (Set.range (exteriorPower.ιMulti_family K n v)) ≤
      K ∙ exteriorPower.ιMulti K n v := by
    rw [Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    have hbij : Function.Bijective (Set.powersetCard.ofFinEmbEquiv.symm s : Fin n → Fin n) :=
      Finite.injective_iff_bijective.mp (Set.powersetCard.ofFinEmbEquiv.symm s).injective
    rw [SetLike.mem_coe, exteriorPower.ιMulti_family,
      show v ∘ (Set.powersetCard.ofFinEmbEquiv.symm s : Fin n → Fin n) =
        v ∘ (Equiv.ofBijective _ hbij) from rfl, AlternatingMap.map_perm]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [exteriorPower.ιMulti_family_span_of_span K hWitness] at htop
  exact htop Submodule.mem_top

theorem tensor_power_mem_span_tprod {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    {w : W} (hw : ∀ x : W, x ∈ K ∙ w) (m : ℕ) (t : TensorPower K m W) :
    t ∈ K ∙ (PiTensorProduct.tprod K fun _ => w : TensorPower K m W) := by
  have htop : Submodule.span K (Set.range (PiTensorProduct.tprod K :
      ((i : Fin m) → W) → TensorPower K m W)) ≤
      K ∙ (PiTensorProduct.tprod K fun _ => w : TensorPower K m W) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    choose c hc using fun e => Submodule.mem_span_singleton.mp (hw (x e))
    have hx : x = fun e => c e • w := funext fun e => (hc e).symm
    subst hx
    rw [SetLike.mem_coe, MultilinearMap.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  rw [PiTensorProduct.span_tprod_eq_top] at htop
  exact htop Submodule.mem_top

theorem span_kaehlerD_eq_top {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}
    {τ : Fin n → K} (hτ : IsTranscendenceBasis k τ) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D k K (τ i)) = ⊤ := by
  set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D k K (τ i))
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range τ), KaehlerDifferential.D k K a ∈ N :=
    WedgeEvaluation.d_mem_of_mem_adjoin N (by
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i, rfl⟩)
  have := hτ.isAlgebraic
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation k K, Submodule.span_le]
  rintro _ ⟨a, rfl⟩
  exact WedgeEvaluation.d_mem_of_is_algebraic _ N hA (Algebra.IsAlgebraic.isAlgebraic a)

theorem pluriform_eq_power_of_trans_basis {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n : ℕ}
    {τ : Fin n → K} (hτ : IsTranscendenceBasis k τ) (m : ℕ) (ω : PluriForm2 k K n m) :
    ∃ f : K, ω = power2 k m τ f := by
  obtain ⟨f, hf⟩ := Submodule.mem_span_singleton.mp
    (tensor_power_mem_span_tprod (exterior_power_mem_span_of_span_top (span_kaehlerD_eq_top hτ)) m ω)
  exact ⟨f, hf.symm⟩

end ArithmeticCore.ImportedLogarithmicSpecialAck.PolynomialFibreFiniteness
