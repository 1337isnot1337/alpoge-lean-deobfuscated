/- Reading edition
Shows Galois automorphisms preserve integral units and S-units of an extension, integral
units lie among S-units, and norms of S-units land in the base S-unit and ray norm
subgroups.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.R.RayNormQuotientsAndReciprocity
import P.Analytic.R.RayNormIndexDefinitions
import P.Analytic.C.CyclicTateCohomologyQuotient
import P.Analytic.S.SUnitHerbrandSetup
import P.Analytic.L.LocalCongruenceAndPositivity
import P.Analytic.N.NormPositivityAtRamifiedRealPlaces

namespace Deduction2

namespace RayNormReciprocity

namespace NormIndex

namespace PrimeSet

open NumberField NumberField.InfinitePlace CyclicCohomology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private theorem mem_localCongruence_zero_iff (F : Type) [Field F] [NumberField F] (p : Ideal (𝓞 F))
    [p.IsPrime] (a : Fˣ) :
    a ∈ localCongruenceSubgroup F p 0 ↔ ∃ x y : 𝓞 F, x ∉ p ∧ y ∉ p ∧ (a : F) * (y : F) = (x : F) := by
  rw [mem_localCongruence_iff]
  simp

private theorem galRestrict_coe_apply (σ : Gal(M/K)) (y : 𝓞 M) :
    ((galRestrict (𝓞 K) K M (𝓞 M) σ y : 𝓞 M) : M) = σ (y : M) :=
  algebraMap_galRestrict_apply (𝓞 K) σ y

private theorem comap_galRestrict_maximal_under (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).IsMaximal ∧
      (Q.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)).under (𝓞 K) = Q.under (𝓞 K) := by
  refine ⟨Ideal.comap_isMaximal_of_surjective _ (galRestrict (𝓞 K) K M (𝓞 M) σ).surjective, ?_⟩
  ext c
  simp [Ideal.under, Ideal.mem_comap]

theorem galoisUnits_mem_integralUnits (σ : Gal(M/K)) : ∀ x ∈ integralUnitsSubgroup M, galoisUnitsMap K M σ x ∈ integralUnitsSubgroup M := by
  rintro x ⟨u, rfl⟩
  refine ⟨Units.map ((galRestrict (𝓞 K) K M (𝓞 M) σ : 𝓞 M ≃ₐ[𝓞 K] 𝓞 M) : 𝓞 M →* 𝓞 M) u, ?_⟩
  ext
  simp [galoisUnitsMap, galRestrict_coe_apply]

theorem galoisUnits_mem_sUnits (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    ∀ x ∈ unitsCongruentAwayFrom K M S, galoisUnitsMap K M σ x ∈ unitsCongruentAwayFrom K M S := by
  intro x hx
  simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf] at hx ⊢
  rintro Q ⟨hQMaximal2, hQOver⟩
  obtain ⟨h1, h2⟩ := comap_galRestrict_maximal_under σ Q hQMaximal2
  have hx' := hx _ ⟨h1, h2 ▸ hQOver⟩
  have := hQMaximal2.isPrime
  have := h1.isPrime
  rw [mem_localCongruence_zero_iff] at hx' ⊢
  obtain ⟨a, b, ha, hb, hab⟩ := hx'
  refine ⟨galRestrict (𝓞 K) K M (𝓞 M) σ a, galRestrict (𝓞 K) K M (𝓞 M) σ b, ha, hb, ?_⟩
  rw [galRestrict_coe_apply, galRestrict_coe_apply, ← hab]
  simp [galoisUnitsMap]

theorem integralUnits_le_sUnits (S : Finset (Ideal (𝓞 K))) : integralUnitsSubgroup M ≤ unitsCongruentAwayFrom K M S := by
  rintro x ⟨u, rfl⟩
  simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf]
  rintro Q ⟨hQMaximal2, -⟩
  have := hQMaximal2.isPrime
  rw [mem_localCongruence_zero_iff]
  refine ⟨u, 1, fun h => hQMaximal2.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit),
    fun h => hQMaximal2.ne_top ((Ideal.eq_top_iff_one _).2 h), ?_⟩
  simp

private theorem norm_not_mem_of_avoid_conjugates (q : Ideal (𝓞 K)) (Q₀ : Ideal (𝓞 M)) (hQMax2 : Q₀.IsMaximal)
    (hQZeroOver : Q₀.under (𝓞 K) = q) (c : 𝓞 M)
    (hc : ∀ σ : Gal(M/K), c ∉ Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ)) :
    RingOfIntegers.norm K c ∉ q := by
  intro hn
  have := hQMax2.isPrime
  have hmem : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) ∈ Q₀ := by
    rw [← hQZeroOver] at hn
    exact hn
  have heq : algebraMap (𝓞 K) (𝓞 M) (RingOfIntegers.norm K c) =
      ∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c := by
    apply RingOfIntegers.coe_injective
    refine (RingOfIntegers.coe_algebraMap_norm K c).trans ?_
    rw [Algebra.norm_eq_prod_automorphisms]
    change _ = algebraMap (𝓞 M) M (∏ σ : Gal(M/K), galRestrict (𝓞 K) K M (𝓞 M) σ c)
    rw [map_prod]
    exact Finset.prod_congr rfl fun σ _ => (galRestrict_coe_apply σ c).symm
  rw [heq] at hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.mp hmem
  exact hc σ hσ

theorem norm_mem_sUnitSubgroup (S : Finset (Ideal (𝓞 K))) (x : Mˣ) (hx : x ∈ unitsCongruentAwayFrom K M S) :
    Units.map (Algebra.norm K : M →* K) x ∈ sUnitSubgroup K S := by
  simp only [unitsCongruentAwayFrom, Subgroup.mem_iInf] at hx
  simp only [sUnitSubgroup, Subgroup.mem_iInf]
  rintro q ⟨hqm, hqOver⟩
  have := hqm.isPrime
  rw [mem_localCongruence_zero_iff]
  have hKerLe : RingHom.ker (algebraMap (𝓞 K) (𝓞 M)) ≤ q := by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 M))).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 M))]
    exact bot_le
  obtain ⟨Q₀, hQ0Max, hQZeroOver⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral q hKerLe
  set f : Gal(M/K) → Ideal (𝓞 M) := fun σ => Q₀.comap (galRestrict (𝓞 K) K M (𝓞 M) σ) with hf
  have hfm : ∀ σ, (f σ).IsMaximal := fun σ => (comap_galRestrict_maximal_under σ Q₀ hQ0Max).1
  have hxf : ∀ σ, ∃ u v : 𝓞 M, u ∉ f σ ∧ v ∉ f σ ∧ (x : M) * (v : M) = (u : M) := by
    intro σ
    have := (hfm σ).isPrime
    have h := hx (f σ) ⟨hfm σ, by rw [(comap_galRestrict_maximal_under σ Q₀ hQ0Max).2, hQZeroOver]; exact hqOver⟩
    rwa [mem_localCongruence_zero_iff] at h
  let I : Ideal (𝓞 M) :=
    { carrier := {b | ∃ c : 𝓞 M, (b : M) * (x : M) = (c : M)}
      add_mem' := by
        rintro b₁ b₂ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩
        exact ⟨c₁ + c₂, by push_cast; rw [add_mul, h₁, h₂]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c b ⟨c₁, h₁⟩
        exact ⟨c * c₁, by simp only [smul_eq_mul]; push_cast; rw [mul_assoc, h₁]⟩ }
  have hnot : ¬ ((I : Set (𝓞 M)) ⊆ ⋃ σ ∈ (↑(Finset.univ : Finset Gal(M/K)) : Set Gal(M/K)), f σ) := by
    rw [Ideal.subset_union_prime 1 1 (fun σ _ _ _ => (hfm σ).isPrime)]
    rintro ⟨σ, -, hσ⟩
    obtain ⟨u, v, -, hWitness, huv⟩ := hxf σ
    exact hWitness (hσ ⟨u, by rw [mul_comm]; exact huv⟩)
  rw [Set.not_subset] at hnot
  obtain ⟨b, ⟨a, hab⟩, hb⟩ := hnot
  simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion, SetLike.mem_coe,
    not_exists] at hb
  have ha : ∀ σ, a ∉ f σ := by
    intro σ hSigmaMem
    have := (hfm σ).isPrime
    obtain ⟨u, v, hu, hWitness, huv⟩ := hxf σ
    have hbu : b * u = a * v := by
      have e : ((b * u : 𝓞 M) : M) = ((a * v : 𝓞 M) : M) := by
        change algebraMap (𝓞 M) M (b * u) = algebraMap (𝓞 M) M (a * v)
        rw [map_mul, map_mul]
        linear_combination (-(b : M)) * huv + (v : M) * hab
      exact RingOfIntegers.coe_injective e
    have : b * u ∈ f σ := hbu ▸ Ideal.mul_mem_right _ _ hSigmaMem
    rcases (hfm σ).isPrime.mem_or_mem this with h | h
    · exact hb σ h
    · exact hu h
  refine ⟨RingOfIntegers.norm K a, RingOfIntegers.norm K b, norm_not_mem_of_avoid_conjugates q Q₀ hQ0Max hQZeroOver a ha,
    norm_not_mem_of_avoid_conjugates q Q₀ hQ0Max hQZeroOver b hb, ?_⟩
  simp only [Units.coe_map, MonoidHom.coe_coe, RingOfIntegers.coe_norm]
  rw [← map_mul, mul_comm, hab]

theorem norm_mem_rayNormSubgroup (S : Finset (Ideal (𝓞 K))) (k : Ideal (𝓞 K) → ℕ) (x : Mˣ) :
    Units.map (Algebra.norm K : M →* K) x ∈ rayNormSubgroup K M S k := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.subset_closure fun v hWitness => ?_, ?_⟩
  · simpa using norm_pos_at_ramified_real_place (x : M) x.ne_zero v hWitness
  · simp only [Subgroup.mem_iInf]
    intro p _
    exact Subgroup.mem_sup_right ⟨x, rfl⟩

end PrimeSet

end NormIndex

end RayNormReciprocity

end Deduction2
