/- Reading edition
Shows that every finite-dimensional complex representation of a Galois group admits, at
each finite prime, a function satisfying the local factor condition.
-/

module

public import P.Zeta.A.ArtinLogSeriesData
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Frobenius

@[expose] public section

namespace ZetaTheory.LocalFactors

open NumberField IsDedekindDomain
open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exists_local_factor [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ P : ℂ → ℂ, IsEulerFactor2 ρ v P := by
  have hinv : Algebra.IsInvariant (𝓞 K) (𝓞 L) Gal(L/K) := by
    refine ⟨fun b hb => ?_⟩
    have hGaloisCriterion := ((IsGalois.tfae (F := K) (E := L)).out 1 2).mp ‹IsGalois K L›
    have hfix : (b : L) ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) := by
      rintro ⟨g, -⟩
      exact congrArg ((↑) : 𝓞 L → L) (hb g)
    rw [hGaloisCriterion, IntermediateField.mem_bot] at hfix
    obtain ⟨k, hk⟩ := hfix
    have hki : IsIntegral ℤ k := by
      have hb' : IsIntegral ℤ (b : L) := b.2
      rw [← hk] at hb'
      exact isIntegral_algebraMap_iff.mp hb'
    refine ⟨⟨k, hki⟩, RingOfIntegers.ext ?_⟩
    rw [← hk]
    rfl
  have := Algebra.IsInvariant.isIntegral (𝓞 K) (𝓞 L) Gal(L/K)
  have := v.isMaximal
  obtain ⟨Q, hQMaximal, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) v.asIdeal
    (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact bot_le)
  have := hQMaximal
  have hQNeBot : Q ≠ ⊥ := by
    rintro rfl
    apply v.ne_bot
    rw [← hQ]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
  have : Finite (𝓞 L ⧸ Q) := Ideal.finiteQuotientOfFreeOfNeBot Q hQNeBot
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(L/K) Q
  have hSpecQ : IsFrobeniusAt2 v σ Q := by
    intro x
    have h := hσ x
    rw [show Q.under (𝓞 K) = v.asIdeal from hQ] at h
    exact h
  have hstab : σ • Q = Q := hσ.mem_stabilizer
  have hconj : ∀ g ∈ Q.inertia Gal(L/K), σ⁻¹ * g * σ ∈ Q.inertia Gal(L/K) := by
    intro g hg y
    have hz : g • (σ • y) - σ • y ∈ σ • Q := by
      rw [hstab]
      exact hg (σ • y)
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub] at hz
    simpa [mul_smul] using hz
  have hmaps : ∀ x ∈ inertiaInvariants2 ρ Q, ρ σ x ∈ inertiaInvariants2 ρ Q := by
    intro x hx
    rw [inertiaInvariants2, Representation.mem_invariants] at hx ⊢
    intro g
    have key : ρ (σ⁻¹ * g * σ) x = x := hx ⟨_, hconj g g.2⟩
    change ρ g (ρ σ x) = ρ σ x
    rw [← Module.End.mul_apply, ← map_mul, show (g : Gal(L/K)) * σ = σ * (σ⁻¹ * g * σ) by group,
      map_mul, Module.End.mul_apply, key]
  let A : Module.End ℂ (inertiaInvariants2 ρ Q) := (ρ σ).restrict hmaps
  exact ⟨fun z => LinearMap.det (1 - z • A), Q, inferInstance, hQ, σ, hSpecQ, A,
    fun x => rfl, fun z => rfl⟩

end ZetaTheory.LocalFactors
