/- Reading edition
Uses the small bad locus of a stable state to retain separation probability at least κ/4
while requiring a product fibre of size at least R0.
-/

module
public import P.Consequences.S.SumProductProofArchitecture
public import P.Consequences.V.ValuationSubgroupsAndResidues
public import P.Consequences.E.EntropyLawsAndCouplingMarginals
public import P.Consequences.C.ConditionalCopyFibreCounting
public import P.Consequences.R.ResiduePredictionCopyBound

@[expose] public section

noncomputable section
namespace ArithmeticResults.SumProduct2.LargeFibreSeparation
open Finset NumberField IsDedekindDomain ValuationSubgroups
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem prob_le_inter_add_compl {Ω : Type} (μ : FiniteDistribution Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) (E F : Ω → Prop) :
    μ.hProb2 E ≤ μ.hProb2 (fun ω => E ω ∧ F ω) + μ.hProb2 (fun ω => ¬ F ω) := by
  unfold FiniteDistribution.hProb2
  rw [← sum_filter_add_sum_filter_not (μ.supp.filter E) F, filter_filter, filter_filter]
  refine add_le_add (le_of_eq (sum_congr (by ext; simp) fun _ _ => rfl)) (sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω)
  intro ω hω
  simp only [mem_filter] at hω ⊢
  exact ⟨hω.1, hω.2.2⟩

theorem uniform_triple_fst_mem_prob {Ω : Type} (A' B C s : Finset Ω) (hs : s ⊆ A') (hB : B.Nonempty) (hC : C.Nonempty) :
    (FiniteDistribution.uniform2 (A' ×ˢ B ×ˢ C)).hProb2 (fun ω => ω.1 ∈ s) = #s / #A' := by
  have hf : ((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) = s ×ˢ (B ×ˢ C) := by
    ext ⟨a, b, c⟩
    simp only [mem_filter, mem_product]
    constructor
    · rintro ⟨⟨_, hb, hc⟩, ha⟩; exact ⟨ha, hb, hc⟩
    · rintro ⟨ha, hb, hc⟩; exact ⟨⟨hs ha, hb, hc⟩, ha⟩
  have h0 : (#(B ×ˢ C) : ℝ) ≠ 0 := by exact_mod_cast (hB.product hC).card_pos.ne'
  have h2 : ((#((A' ×ˢ B ×ˢ C).filter fun ω => ω.1 ∈ s) : ℕ) : ℝ) = #s * #(B ×ˢ C) := by
    rw [hf, card_product]; push_cast; ring
  rw [DistributionIdentities.uniform_prob_eq_card_filter_div_card]
  calc _ = (#s * #(B ×ˢ C) : ℝ) / #(A' ×ˢ B ×ˢ C) := by congr 1; convert h2 using 3; ext; simp
    _ = _ := by rw [card_product (s := A')]; push_cast; rw [mul_div_mul_right _ _ h0]

theorem half_large_fibres_of_not_bad {B C : Finset K} {σ : SumProductState K} (R₀ : ℕ) (hB : B.Nonempty) {a : K}
    (ha : a ∉ σ.badLocus B C R₀) (haMemAPrime : a ∈ σ.A') :
    (#C : ℝ) ≤ 2 * #(C.filter fun c => R₀ ≤ σ.hRep4 C a c) := by
  have hb : ¬ (#B * #C ≤ 2 * #((B ×ˢ C).filter fun p => σ.hRep4 C a p.2 < R₀)) := by
    intro h; exact ha (mem_filter.2 ⟨haMemAPrime, h⟩)
  have hf : ((B ×ˢ C).filter fun p => σ.hRep4 C a p.2 < R₀) = B ×ˢ C.filter fun c => σ.hRep4 C a c < R₀ := by
    ext ⟨b, c⟩
    simp only [mem_filter, mem_product]
    tauto
  rw [hf, card_product] at hb
  have hsplit := card_filter_add_card_filter_not (s := C) (fun c => σ.hRep4 C a c < R₀)
  have hpos := hB.card_pos
  have : #(C.filter fun c => σ.hRep4 C a c < R₀) * 2 < #C := by
    by_contra hc; push Not at hc
    exact hb (by nlinarith)
  have heq : (C.filter fun c => ¬ σ.hRep4 C a c < R₀) = C.filter fun c => R₀ ≤ σ.hRep4 C a c := by
    ext c; simp
  rw [heq] at hsplit
  have : #C ≤ 2 * #(C.filter fun c => R₀ ≤ σ.hRep4 C a c) := by omega
  exact_mod_cast this

theorem coupled_separation_large_fibre_bound {ε κ : ℝ} {R₀ : ℕ} {P : Finset (HeightOneSpectrum (𝓞 K))}
    {A B C : Finset K} {σ : SumProductState K} (hB : B.Nonempty) (hC : C.Nonempty) (hst : σ.IsStuck P A B C ε κ R₀)
    (q : HeightOneSpectrum (𝓞 K)) (k : ℤ)
    (h1 : κ < ((σ.extendedGroupLaw B C).copyFiltration fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)).hProb2
      fun p => p.1.1 - p.2.1 ∉ valuationSubgroup q k) :
    κ / 4 ≤ ((σ.extendedGroupLaw B C).copyFiltration fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)).hProb2
      fun x => x.1.1 - x.2.1 ∉ valuationSubgroup q k ∧ R₀ ≤ σ.hRep4 C x.1.1 x.1.2.2 := by
  have hμ := ResiduePredictionCopyBound.triple_law_is_probability2 hst.1.2.1 hB hC
  set ν := (σ.extendedGroupLaw B C).copyFiltration fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1) with hν
  have hWeightNonneg := ResiduePredictionCopyBound.conditional_copy_weight_nonneg (σ.extendedGroupLaw B C) hμ fun ω => (ω.1 + ω.2.1, localBallFamily P σ.n ω.1)
  let good : K → Prop := fun a => a ∈ σ.A' ∧ a ∉ σ.badLocus B C R₀
  have hg0 := ConditionalCopyFibreCounting.copy_prob_le_twice_of_half_density σ.A' B C (fun p : K × K => (p.1 + p.2, localBallFamily P σ.n p.1))
    (fun a (_ : K) a' (_ : K) => a - a' ∉ valuationSubgroup q k) (fun a c => R₀ ≤ σ.hRep4 C a c) good
    (fun a ha => by
      have h := half_large_fibres_of_not_bad R₀ hB ha.2 ha.1
      convert h using 4
      ext; simp)
  have hg : ν.hProb2 (fun x => x.1.1 - x.2.1 ∉ valuationSubgroup q k ∧ good x.1.1) ≤
      2 * ν.hProb2 (fun x => x.1.1 - x.2.1 ∉ valuationSubgroup q k ∧ R₀ ≤ σ.hRep4 C x.1.1 x.1.2.2) := hg0
  have hsplit := prob_le_inter_add_compl ν hWeightNonneg (fun x => x.1.1 - x.2.1 ∉ valuationSubgroup q k) (fun x => good x.1.1)
  have hProbBad : ν.hProb2 (fun x => ¬ good x.1.1) ≤ #(σ.badLocus B C R₀) / #σ.A' := by
    rw [hν, DistributionIdentities.coupling_fst_prob (σ.extendedGroupLaw B C) _ hμ (fun ω => ¬ good ω.1)]
    rw [← uniform_triple_fst_mem_prob σ.A' B C (σ.badLocus B C R₀) (filter_subset _ _) hB hC]
    refine ResiduePredictionCopyBound.prob_mono_on_support2 _ hμ.1 fun ω hω h => ?_
    have hMemA : ω.1 ∈ σ.A' := by simpa [SumProductState.extendedGroupLaw, FiniteDistribution.uniform2, mem_product] using (mem_product.1 hω).1
    by_contra hb
    exact h ⟨hMemA, hb⟩
  have hA : (0 : ℝ) < #σ.A' := by exact_mod_cast hst.1.2.1.card_pos
  have hlt : (#(σ.badLocus B C R₀) : ℝ) / #σ.A' < κ / 2 := by
    rw [div_lt_iff₀ hA]; exact hst.2.2.1
  linarith

end ArithmeticResults.SumProduct2.LargeFibreSeparation
