/- Reading edition
Proves that a curve function field admits a basis integral over k[t] whose rescaled
elements span integral elements over k[1/t], combining finite dimensionality and
transcendence with the two-chart integrality lemmas.
-/

module
public import P.Consequences.N.NormalizedIntegralFamiliesAtInfinity

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.IntegralBasisCharts
open Polynomial IntermediateField Module Finset

theorem exists_two_chart_integral_basis : ArithmeticResults.Curves2.TwoChartIntegralBasisExistence := by
  intro k K _ _ _ _ hK t ht
  have := finite_dimensional_adjoin_transcendental hK ht
  have hExt := ne_zero_of_transcendental ht
  obtain ⟨m, hm⟩ : ∃ m, finrank k⟮t⟯ K = m + 1 := Nat.exists_eq_succ_of_ne_zero finrank_pos.ne'
  have hcard : Fintype.card (Fin (m + 1)) = finrank k⟮t⟯ K := by rw [Fintype.card_fin, hm]
  obtain ⟨intBasis, hSpan, hIntegral⟩ := exists_integral_basis ht
  have hb₀ : IntegralSpanningFamily k t (intBasis ∘ finCongr hm.symm) :=
    { integral := fun l => hSpan _
      spanIntegral := fun f hf => by
        obtain ⟨c, hc⟩ := hIntegral f hf
        refine ⟨c ∘ finCongr hm.symm, ?_⟩
        rw [hc]
        exact (Equiv.sum_comp (finCongr hm.symm) fun l => aeval t (c l) * intBasis l).symm }
  obtain ⟨ω₁, hOmegaOne⟩ := exists_minimal_integral_family ⟨_, hb₀⟩
  obtain ⟨ω₂, hOmegaSecond, hOneLeTTwo⟩ := exists_minimal_family_with_one hK.2 ht hcard hOmegaOne 0
  obtain ⟨ω, hOmegaSpec, h1, hOmegaProp⟩ := exists_minimal_family_trace_zero ht hOmegaSecond 0 hOneLeTTwo
  have hli := hOmegaSpec.1.linearIndependent_iterates hcard
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hb : ⇑b = ω := coe_basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hMulClosed : ∀ l l', ∃ c : Fin (m + 1) → k[X], ω l * ω l' = ∑ a, aeval t (c a) * ω a :=
    fun l l' => hOmegaSpec.1.spanIntegral _ ((hOmegaSpec.1.integral l).mul (hOmegaSpec.1.integral l'))
  choose table htable using hMulClosed
  obtain ⟨D, hD⟩ := exists_derivation_apply_eq_one ht
  let 𝓑 : IntegralBasisData k K :=
    { t := t
      transcendental := ht
      m := m
      ω := b
      d := fun l => integralityExponentAtInfinity k t (ω l)
      atZero := by rw [hb]; exact h1
      d_zero := by simp only [h1, pole_order_one]
      d_pos := fun l hl => hOmegaSpec.pole_order_pos_of_ne_one_index hK.2 ht hcard h1 hl
      traceZero := fun l hl => by rw [hb]; exact hOmegaProp l hl
      table := table
      mul_eq := fun l l' => by rw [hb]; exact htable l l'
      tableIntegral := fun l l' a ha => by
        refine hOmegaSpec.coordinate_degree_add_pole_order_le hK.2 ht hcard (table l l')
          (D := integralityExponentAtInfinity k t (ω l) + integralityExponentAtInfinity k t (ω l')) ?_ a ha
        rw [← htable, pow_add]
        convert (integral_at_pole_order hExt (hOmegaSpec.1.integral l)).mul
          (integral_at_pole_order hExt (hOmegaSpec.1.integral l')) using 1
        ring
      dual := (Algebra.traceForm k⟮t⟯ K).dualBasis (traceForm_nondegenerate _ _) b
      deltaBound := fun l l' => by
        have h := LinearMap.BilinForm.apply_dualBasis_right (traceForm_nondegenerate k⟮t⟯ K)
          (Algebra.traceForm_isSymm k⟮t⟯) b l l'
        rwa [Algebra.traceForm_apply] at h
      D := D
      hTrans4 := hD }
  refine ⟨𝓑, rfl, fun f hf => ?_, fun f hf => ?_⟩
  · obtain ⟨c, hc⟩ := hOmegaSpec.1.spanIntegral f hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩
  · obtain ⟨c, hc⟩ := hOmegaSpec.exists_expansion_at_infinity hK.2 ht hcard hf
    exact ⟨c, by rw [hc]; simp [𝓑, hb]⟩

end ArithmeticResults.Curves2.IntegralBasisCharts
