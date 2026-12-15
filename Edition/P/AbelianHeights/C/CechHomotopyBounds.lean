/- Reading edition
Shows the vertex-insertion contracting homotopy lowers subset cardinality by one and
preserves homogeneity, choosing the vertex as a coordinate where the exponent is
nonnegative.
-/

module
public import P.AbelianHeights.S.SmallIndexCechStatements

public section

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

variable {ι B κ : Type*}

private lemma mem_support_homotopy [Fintype ι] [LinearOrder ι] [CommRing B]
    {vertex : (ι → ℤ) → ι} {c : Finset ι → κ → LaurentRing ι B} {K : Finset ι} {l : κ}
    {a : ι → ℤ} (ha : a ∈ (cechHomotopy vertex c K l).coeff.support) :
    vertex a ∉ K ∧ a ∈ (c (insert (vertex a) K) l).coeff.support := by
  rw [Finsupp.mem_support_iff] at ha ⊢
  simp only [cechHomotopy, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.onFinset_apply] at ha
  by_cases hWitness : vertex a ∈ K
  · simp [hWitness] at ha
  · exact ⟨hWitness, fun h0 => ha (by simp [hWitness, h0])⟩

private lemma nonneg_at_chosen_vertex (i₀ : ι) {a : ι → ℤ} (h : ∃ i, 0 ≤ a i) :
    0 ≤ a (firstNonnegIndex i₀ a) := by
  simpa [firstNonnegIndex, h] using h.choose_spec

theorem homotopy_preserves_bounds : HomotopyBoundsSmall := by
  intro ι B κ _ _ _ i₀ n μ c hc hμ hneg
  refine ⟨⟨fun K hK => ?_, fun K l a ha i hi => ?_⟩, fun K l a ha => ?_⟩
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 hK
    obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.2 (AddMonoidAlgebra.coeff_eq_zero.not.2 hl)
    obtain ⟨hWitness, ha⟩ := mem_support_homotopy ha
    have hcard := hc.card_eq (insert (firstNonnegIndex i₀ a) K) fun h0 => by simp [h0] at ha
    rw [Finset.card_insert_of_notMem hWitness] at hcard
    omega
  · obtain ⟨-, ha⟩ := mem_support_homotopy ha
    by_cases hiv : i = firstNonnegIndex i₀ a
    · exact hiv ▸ nonneg_at_chosen_vertex i₀ (hneg _ l a ha)
    · exact hc.hLift38 _ l a ha i (by simp [hiv, hi])
  · exact hμ _ l a (mem_support_homotopy ha).2

end ArithmeticCore.AbelianHeights2.AlgebraicTools
