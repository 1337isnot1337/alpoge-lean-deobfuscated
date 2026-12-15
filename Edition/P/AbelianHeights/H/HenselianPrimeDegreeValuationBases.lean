/- Reading edition
P.M04014 · From a generator criterion to a power basis

Assume henselianPrimeDegreeGenerator and uniqueness of the Henselian valuation
extension. For M/F of prime degree ℓ as in lines 13–23, the criterion supplies
a nonzero α in M. In either case every term aⱼαʲ has valuation at most that
of the whole sum, for coefficients in F and 0 ≤ j < ℓ.

• Distinct classes (lines 32–80). A tie between nonzero terms i < j would
  give v(α^(j − i)) = v(aᵢ / aⱼ), excluded by the criterion. A unique
  largest term therefore controls any sum with a nonzero term.
• Unit case (lines 82–105). Here v(α) = 1. Unless all coefficients vanish,
  divide by one of maximal valuation. The criterion gives the normalized sum
  valuation one. Scaling back gives the bound even when several terms tie.

In a zero sum the bound forces every coefficient to vanish. These ℓ powers
are independent, so the degree makes them a basis (lines 107–151).
-/

module

public import P.AbelianHeights.P.PrimeDegreeLogDerivationBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Finset

def henselianPrimeDegreeGenerator : Prop :=
  HenselianValuationUnique →
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → IntermediateField.relfinrank F M = l →
    ∃ α ∈ M, α ≠ 0 ∧
      ((∀ i ∈ Ioo 0 l, ∀ c ∈ F, O.valuation (α ^ i) ≠ O.valuation c) ∨
        (O.valuation α = 1 ∧ ∀ a : ℕ → K, (∀ i, a i ∈ F) →
          (∀ i ∈ range l, O.valuation (a i) ≤ 1) → (∃ j ∈ range l, O.valuation (a j) = 1) →
          O.valuation (∑ i ∈ range l, a i * α ^ i) = 1))

def henselianGeneratorImplication : Prop :=
  henselianPrimeDegreeGenerator → ValuationUniquenessImpliesPowerBasis

section Sums

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

private theorem valuation_le_sum_of_distinct (s : Finset ℕ) (t : ℕ → K)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → t i ≠ 0 → t j ≠ 0 → v (t i) ≠ v (t j)) :
    ∀ j ∈ s, v (t j) ≤ v (∑ i ∈ s, t i) := by
  intro j hj
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun i => v (t i)) ⟨j, hj⟩
  by_cases h0 : t m = 0
  · have : v (t j) = 0 := le_antisymm (by simpa [h0] using hmax j hj) zero_le
    rw [this]
    exact zero_le
  have hlt : v (∑ i ∈ s.erase m, t i) < v (t m) := by
    refine v.map_sum_lt ((v.ne_zero_iff).2 h0) fun i hi => ?_
    obtain ⟨hNonzero, his⟩ := Finset.mem_erase.1 hi
    by_cases hTermZero : t i = 0
    · rw [hTermZero, v.map_zero]
      exact zero_lt_iff.2 ((v.ne_zero_iff).2 h0)
    · exact lt_of_le_of_ne (hmax i his) (hdist i his m hm hNonzero hTermZero h0)
  rw [← Finset.add_sum_erase s t hm, v.map_add_eq_of_lt_left hlt]
  exact hmax j hj

end Sums

section Orthogonal

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem valuation_pow_eq_ratio_of_eq (O : ValuationSubring K) {α : K} (hα : α ≠ 0) (a : ℕ → K)
    {i j : ℕ} (hij : i < j) (hj0 : a j * α ^ j ≠ 0)
    (heq : O.valuation (a i * α ^ i) = O.valuation (a j * α ^ j)) :
    O.valuation (α ^ (j - i)) = O.valuation (a i / a j) := by
  have haj : a j ≠ 0 := left_ne_zero_of_mul hj0
  have hsplit : a i / a j = α ^ (j - i) * (a i * α ^ i) / (a j * α ^ j) := by
    rw [← pow_sub_mul_pow α hij.le]
    field_simp
  have hNonzero : O.valuation (a j * α ^ j) ≠ 0 := (O.valuation.ne_zero_iff).2 hj0
  rw [hsplit, map_div₀, map_mul, heq, mul_div_assoc, div_self hNonzero, mul_one]

private theorem term_le_sum_of_distinct_classes (F : IntermediateField L' K) (O : ValuationSubring K) (l : ℕ)
    {α : K} (hα : α ≠ 0) (hPowValNeBase : ∀ i ∈ Ioo 0 l, ∀ c ∈ F, O.valuation (α ^ i) ≠ O.valuation c) :
    ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i) := by
  intro a ha
  refine valuation_le_sum_of_distinct O.valuation _ (fun i => a i * α ^ i)
    fun i hi j hj hij hTermNeZero hj0 heq => ?_
  simp only [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hPowValNeBase (j - i) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩) _ (F.div_mem (ha i) (ha j))
      (valuation_pow_eq_ratio_of_eq O hα a h hj0 heq)
  · exact hPowValNeBase (i - j) (Finset.mem_Ioo.2 ⟨by omega, by omega⟩) _ (F.div_mem (ha j) (ha i))
      (valuation_pow_eq_ratio_of_eq O hα a h hTermNeZero heq.symm)

private theorem term_le_sum_of_unit_residue (F : IntermediateField L' K) (O : ValuationSubring K)
    (l : ℕ) {α : K} (hα1 : O.valuation α = 1)
    (hres : ∀ a : ℕ → K, (∀ i, a i ∈ F) → (∀ i ∈ range l, O.valuation (a i) ≤ 1) →
      (∃ j ∈ range l, O.valuation (a j) = 1) → O.valuation (∑ i ∈ range l, a i * α ^ i) = 1) :
    ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i) := by
  intro a ha j hj
  have hvt : ∀ i, O.valuation (a i * α ^ i) = O.valuation (a i) := fun i => by
    rw [map_mul, map_pow, hα1, one_pow, mul_one]
  obtain ⟨m, hm, hmax⟩ := (range l).exists_max_image (fun i => O.valuation (a i)) ⟨j, hj⟩
  by_cases h0 : a m = 0
  · have : O.valuation (a j) = 0 := le_antisymm (by simpa [h0] using hmax j hj) zero_le
    rw [hvt, this]
    exact zero_le
  have hpos : 0 < O.valuation (a m) := zero_lt_iff.2 ((O.valuation.ne_zero_iff).2 h0)
  have hc := hres (fun i => a i / a m) (fun i => F.div_mem (ha i) (ha m))
    (fun i hi => by rw [map_div₀, div_le_one₀ hpos]; exact hmax i hi)
    ⟨m, hm, by rw [div_self h0, map_one]⟩
  have hsum : ∑ i ∈ range l, a i * α ^ i = a m * ∑ i ∈ range l, a i / a m * α ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  rw [hsum, O.valuation.map_mul (a m), hc, mul_one, hvt]
  exact hmax j hj

private theorem exists_power_basis_expansion (F M : IntermediateField L' K) (hFM : F ≤ M)
    (O : ValuationSubring K) (l : ℕ) (hl : 0 < l) (hrank : IntermediateField.relfinrank F M = l)
    {α : K}
    (hAlphaMem : α ∈ M) (hα : α ≠ 0)
    (hTermBound : ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i)) :
    ∀ y ∈ M, ∃ a : ℕ → K, (∀ i, a i ∈ F) ∧ y = ∑ i ∈ range l, a i * α ^ i := by
  set E := IntermediateField.extendScalars hFM
  have hfin : Module.finrank F E = l := by
    rw [← IntermediateField.relfinrank_eq_finrank_of_le hFM]
    exact hrank
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (hfin ▸ hl)
  let b : Fin l → E := fun i => ⟨α ^ (i : ℕ), (IntermediateField.mem_extendScalars hFM).2
    (pow_mem hAlphaMem _)⟩
  let seq : (Fin l → F) → ℕ → K := fun c k => if h : k < l then ((c ⟨k, h⟩ : F) : K) else 0
  have hSeqMem2 : ∀ c i, seq c i ∈ F := fun c i => by
    simp only [seq]
    split_ifs
    · exact (c _).2
    · exact F.zero_mem
  have hseq : ∀ c : Fin l → F, ((∑ i, c i • b i : E) : K) = ∑ i ∈ range l, seq c i * α ^ i := by
    intro c
    rw [← Fin.sum_univ_eq_sum_range (fun i => seq c i * α ^ i) l]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [seq, b, Algebra.smul_def]
  have hli : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 := hseq c
    rw [hc] at h0
    have hi := hTermBound (seq c) (hSeqMem2 c) i (Finset.mem_range.2 i.2)
    rw [← h0] at hi
    simp only [ZeroMemClass.coe_zero, map_zero, le_zero_iff, map_eq_zero, mul_eq_zero,
      pow_eq_zero_iff', hα, false_and, or_false] at hi
    simp only [seq, i.2, ↓reduceDIte] at hi
    exact_mod_cast hi
  have hSpanEqTop := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  intro y hy
  have hYMemSpanB : (⟨y, hy⟩ : E) ∈ Submodule.span F (Set.range b) := by
    rw [hSpanEqTop]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 hYMemSpanB
  refine ⟨seq c, hSeqMem2 c, ?_⟩
  rw [← hseq c, hc]

end Orthogonal

theorem henselian_generator_implication : henselianGeneratorImplication := by
  intro hG hU L' K _ _ _ _ l hl F M O hFM hDVR hHenselian hrank
  obtain ⟨α, hAlphaMem, hα, hAlphaSpec⟩ := hG hU L' K l hl F M O hFM hDVR hHenselian hrank
  have hTermBound : ∀ a : ℕ → K, (∀ i, a i ∈ F) → ∀ j ∈ range l,
      O.valuation (a j * α ^ j) ≤ O.valuation (∑ i ∈ range l, a i * α ^ i) := by
    rcases hAlphaSpec with h | ⟨h1, h⟩
    · exact term_le_sum_of_distinct_classes F O l hα h
    · exact term_le_sum_of_unit_residue F O l h1 h
  exact ⟨α, hAlphaMem, hα, exists_power_basis_expansion F M hFM O l hl.pos hrank hAlphaMem hα hTermBound, hTermBound⟩

end ArithmeticCore.AbelianHeights2
