/- Reading edition
Proves that integral differential relations make regular top forms integral multiples of a
coordinate wedge. Combines this with normality and valuation overring results to show
forms regular at all smooth places are regular.
-/

module
public import P.AbelianHeights.F.FractionDominationStatements
public import P.AbelianHeights.K.KaehlerDifferentialBasis
public import P.AbelianHeights.S.SmoothnessViaLocalization
public import P.AbelianHeights.S.SmoothLocalAlgebrasNormal
public import P.AbelianHeights.V.ValuationOverringsOfNormalDomains

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings

open NumberField Module KaehlerDifferential

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem wedge_integral_combination_eq_mul (O : Subring K) (t : Fin g → K) (v : Fin g → Ω[K⁄L])
    (hWitness : ∀ i, ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ v i = ∑ j, c j • D L K (t j)) :
    ∃ h ∈ O, exteriorPower.ιMulti K g v = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  choose c hcMem16 hc using hWitness
  set η := exteriorPower.ιMulti K g (fun i => D L K (t i))
  have hvc : v = fun i => ∑ j, c i j • D L K (t j) := funext hc
  have hs : exteriorPower.ιMulti K g (fun i => ∑ j, c i j • D L K (t j)) =
      ∑ r : Fin g → Fin g, exteriorPower.ιMulti K g (fun i => c i (r i) • D L K (t (r i))) :=
    (exteriorPower.ιMulti K g).toMultilinearMap.map_sum (fun i j => c i j • D L K (t j))
  rw [hvc, hs]
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • η) ?_ ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro σ _
    have hIotaSmul : exteriorPower.ιMulti K g (fun i => c i (σ i) • D L K (t (σ i))) =
        (∏ i, c i (σ i)) • exteriorPower.ιMulti K g (fun i => D L K (t (σ i))) :=
      (exteriorPower.ιMulti K g).toMultilinearMap.map_smul_univ (fun i => c i (σ i)) (fun i => D L K (t (σ i)))
    rw [hIotaSmul]
    have hProdMem : ∏ i, c i (σ i) ∈ O := O.prod_mem fun i _ => hcMem16 i (σ i)
    by_cases hσ : Function.Injective σ
    · let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
      have hPerm := (exteriorPower.ιMulti K g).map_perm (fun i => D L K (t i)) e
      have he : (fun i => D L K (t (σ i))) = (fun i => D L K (t i)) ∘ e := rfl
      refine ⟨(∏ i, c i (σ i)) * ((Equiv.Perm.sign e : ℤ) : K), O.mul_mem hProdMem (intCast_mem O _), ?_⟩
      rw [he, hPerm, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul K]
    · refine ⟨0, O.zero_mem, ?_⟩
      rw [(exteriorPower.ιMulti K g).map_eq_zero_of_not_injective _ (fun h => hσ fun a b hab =>
        h (congrArg (fun k => D L K (t k)) hab)), smul_zero, zero_smul]

theorem D_integral_combination_of_generators (O : Subring K) (B : Set K) (hSub24 : B ⊆ O) (hO : IsFractionDominated B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i)) (y : K) (hy : y ∈ O) :
    ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ D L K y = ∑ j, c j • D L K (t j) := by
  obtain ⟨b, hb, s, hs, hs0, hSUnit, rfl⟩ := hO y hy
  obtain ⟨costB, hcb, hDB⟩ := ht b hb
  obtain ⟨cs, hcs, hDs⟩ := ht s hs
  have hinv : D L K s⁻¹ = -(s⁻¹ * s⁻¹) • D L K s := by
    have h1 : D L K (s * s⁻¹) = 0 := by rw [mul_inv_cancel₀ hs0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : s • D L K s⁻¹ = -(s⁻¹ • D L K s) := eq_neg_of_add_eq_zero_left h1
    calc D L K s⁻¹ = s⁻¹ • (s • D L K s⁻¹) := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  refine ⟨fun j => s⁻¹ * costB j + b * (-(s⁻¹ * s⁻¹)) * cs j, fun j => ?_, ?_⟩
  · exact O.add_mem (O.mul_mem hSUnit (hSub24 (hcb j)))
      (O.mul_mem (O.mul_mem (hSub24 hb) (O.neg_mem (O.mul_mem hSUnit hSUnit))) (hSub24 (hcs j)))
  · rw [Derivation.leibniz, hinv, hDB, hDs, smul_smul]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, ← add_smul]
    congr 1
    ring

theorem regular_form_eq_mul_wedge_of_gens (O : Subring K) (B : Set K) (hSub24 : B ⊆ O) (hO : IsFractionDominated B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i))
    (ω : ⋀[K]^g Ω[K⁄L]) (hω : RegularOn2 L (O : Set K) ω) :
    ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := hω
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • exteriorPower.ιMulti K g (fun i => D L K (t i))) ?_
    ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro j _
    obtain ⟨h, hh, he⟩ := wedge_integral_combination_eq_mul O t _ fun i =>
      D_integral_combination_of_generators O B hSub24 hO t ht (f j i) ((hmem j).2 i)
    exact ⟨a j * h, O.mul_mem (hmem j).1 hh, by rw [he, mul_smul]⟩

theorem regular_of_locally_regular_of_parts (hD : DifferentialBasisExists) (hF : SmoothOfFractionDominated) (hN : SmoothLocalNormal)
    (hK : ValuationSeparatesNonmembers) : formIntegralFromValuationRings := by
  intro L K _ _ _ _ g B ω hg hB hreg
  obtain ⟨t, htMem, ht⟩ := hD L K g B hg hB
  have place : ∀ O : Subalgebra (𝓞 L) K, B ≤ O → (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) → IsFractionDominated (B : Set K) O →
      ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
    intro O hSub24 hWitness hfr
    obtain ⟨h1, h2⟩ := hF L K B O hB hSub24 hfr
    exact regular_form_eq_mul_wedge_of_gens O.toSubring B hSub24 hfr t ht ω (hreg O ⟨hWitness, h1, h2⟩ hSub24)
  have hBProp := hB.2.1
  have htop : IsFractionDominated (B : Set K) (⊤ : Subalgebra (𝓞 L) K) := by
    intro y _
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    refine ⟨a, a.2, s, s.2, ?_, Algebra.mem_top, div_eq_mul_inv _ _⟩
    exact fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  obtain ⟨h₀, -, hTopProp⟩ := place ⊤ le_top (fun _ => Or.inl (Algebra.mem_top)) htop
  by_cases hη : exteriorPower.ιMulti K g (fun i => D L K (t i)) = 0
  · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    rw [hTopProp, hη, smul_zero]
    simp
  · have hB₀ : h₀ ∈ B := by
      by_contra hx
      obtain ⟨hBFinite, hInt⟩ := hN L K B hB
      obtain ⟨O, hSub24, hWitness, hfr, hOProp⟩ := hK K B.toSubring hBFinite hInt hBProp h₀ hx
      let O' : Subalgebra (𝓞 L) K := { O with algebraMap_mem' := fun r => hSub24 (B.algebraMap_mem r) }
      obtain ⟨h, hh, hω⟩ := place O' (fun x hx => hSub24 hx) hWitness hfr
      have : h₀ = h := smul_left_injective K hη (hTopProp.symm.trans hω)
      exact hOProp (by rw [this]; exact hh)
    refine ⟨1, fun _ => h₀, fun _ => t, fun _ => ⟨hB₀, htMem⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact hTopProp

end ArithmeticCore.AbelianHeights2.Neron2.formIntegralFromValuationRings

namespace ArithmeticCore.AbelianHeights2.Neron2

public theorem regular_top_form_local_global : formIntegralFromValuationRings :=
  formIntegralFromValuationRings.regular_of_locally_regular_of_parts formIntegralFromValuationRings.differential_basis_exists formIntegralFromValuationRings.smooth_of_fraction_dominated
    formIntegralFromValuationRings.smooth_local_integrally_closed formIntegralFromValuationRings.exists_valuation_overring_not_mem

end ArithmeticCore.AbelianHeights2.Neron2
