/- Reading edition
Proves that imposing finitely many linear vanishing conditions on a generating set yields
new finite generators whose valuation lattices equal the constrained old lattices after a
bounded divisor twist.
-/

import P.SurfaceInequalities.U.UnitNormsAndMonomialOrderFacts
import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace subspace_condition_holds

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W]

def Good (G : Finset W) (P : W → Prop) (G' : Finset W) (S : Finset K) : Prop :=
  HasNonzero2 S ∧ ∀ (V : ValuationSubring K) (γ : V.ValueGroup) (w : W),
    w ∈ boundedSpan V γ (G' : Set W) ↔ P w ∧ w ∈ boundedSpan V (γ * divisorValue (finsetDivisor K S) V) (G : Set W)

variable [IsAlgClosed K]

theorem exists_growth_kernel (G : Finset W) (la : W →ₗ[K] K) :
    ∃ (G' : Finset W) (S : Finset K), Good G (fun w => la w = 0) G' S := by
  by_cases h : ∀ g ∈ G, la g = 0
  · refine ⟨G, 1, hasNonzero_one, fun V γ w => ⟨fun hw => ⟨?_, ?_⟩, fun hw => ?_⟩⟩
    · have hle : Submodule.span K (G : Set W) ≤ LinearMap.ker la :=
        Submodule.span_le.mpr fun g hg => h g hg
      exact hle (mem_span_of hw)
    · rwa [budget_valClosure_one, mul_one]
    · rw [budget_valClosure_one, mul_one] at hw
      exact hw.2
  simp only [not_forall] at h
  obtain ⟨g₁, hg₁, hgOne⟩ := h
  have hS : HasNonzero2 (G.image la) := ⟨la g₁, Finset.mem_image_of_mem _ hg₁, hgOne⟩
  refine ⟨(G ×ˢ G).image (fun p => la p.1 • p.2 - la p.2 • p.1), G.image la, hS,
    fun V γ w => ⟨fun hw => ⟨?_, ?_⟩, ?_⟩⟩
  · have hle : Submodule.span K
        (((G ×ˢ G).image (fun p : W × W => la p.1 • p.2 - la p.2 • p.1) : Finset W) : Set W) ≤
        LinearMap.ker la := by
      refine Submodule.span_le.mpr ?_
      intro z hz
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hz
      obtain ⟨p, _, rfl⟩ := hz
      simp [mul_comm]
    exact hle (mem_span_of hw)
  · refine closure_le_mul_of_mem (fun z hz => ?_) hw
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product] at hz
    obtain ⟨p, ⟨h1, h2⟩, rfl⟩ := hz
    refine sub_mem (smul_mem_closure (Finset.mem_coe.mpr h2) ?_) ?_
    · simpa using valuation_le_budget_valClosure (K := K) hS V (Finset.mem_image_of_mem la h1)
    · refine smul_mem_closure (Finset.mem_coe.mpr h1) ?_
      simpa using valuation_le_budget_valClosure (K := K) hS V (Finset.mem_image_of_mem la h2)
  · rintro ⟨hla, hw⟩
    obtain ⟨c, hc, rfl⟩ := mem_boundedSpan_finset_iff.mp hw
    obtain ⟨s, hs, hMaxValue⟩ := exists_valuation_eq_budget_valClosure (K := K) hS V
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hs
    replace hMaxValue : V.valuation (la g₀) = divisorValue (finsetDivisor K (G.image la)) V := hMaxValue
    have hz := budget_ne_zero (finsetDivisor K (G.image la)) V
    have h0 : la g₀ ≠ 0 := fun h0 => hz (by rw [← hMaxValue, h0, map_zero])
    have hsum : ∑ g ∈ G, c g * la g = 0 := by simpa [map_sum] using hla
    have e : ∑ g ∈ G, c g • g = ∑ g ∈ G, (c g / la g₀) • (la g₀ • g - la g • g₀) := by
      simp only [smul_sub, smul_smul, Finset.sum_sub_distrib, div_mul_cancel₀ _ h0,
        ← Finset.sum_smul]
      have h' : ∑ g ∈ G, c g / la g₀ * la g = 0 := by
        simp only [div_mul_eq_mul_div, ← Finset.sum_div, hsum, zero_div]
      rw [h', zero_smul, sub_zero]
    rw [e]
    refine sum_mem fun g hg => smul_mem_closure ?_ ?_
    · simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
      exact ⟨(g₀, g), ⟨hg₀, hg⟩, rfl⟩
    · rw [map_div₀, hMaxValue, div_eq_mul_inv]
      calc V.valuation (c g) * (divisorValue (finsetDivisor K (G.image la)) V)⁻¹
          ≤ γ * divisorValue (finsetDivisor K (G.image la)) V * (divisorValue (finsetDivisor K (G.image la)) V)⁻¹ :=
            mul_le_mul' (hc g hg) le_rfl
        _ = γ := mul_inv_cancel_right₀ hz γ

theorem exists_growth_kernel_list (G : Finset W) (l : List (W →ₗ[K] K)) :
    ∃ (G' : Finset W) (S : Finset K), Good G (fun w => ∀ la ∈ l, la w = 0) G' S := by
  induction l with
  | nil => exact ⟨G, 1, hasNonzero_one, fun V γ w => by simp [budget_valClosure_one (K := K) (F := K)]⟩
  | cons la l ih =>
    obtain ⟨G₁, S₁, hS₁, h₁⟩ := ih
    obtain ⟨G₂, S₂, hS₂, h₂⟩ := exists_growth_kernel G₁ la
    refine ⟨G₂, S₂ * S₁, hS₂.mul hS₁, fun V γ w => ?_⟩
    rw [h₂, h₁, budget_valClosure_mul hS₂ hS₁, mul_assoc]
    simp only [List.forall_mem_cons]
    tauto

end subspace_condition_holds

theorem subspace_condition_holds : SubspaceCondition := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ _ G A
  have := hx.closed
  obtain ⟨G', S, hS, h⟩ := subspace_condition_holds.exists_growth_kernel_list G
    (List.ofFn fun i => ((Module.finBasis K (W ⧸ A)).coord i).comp A.mkQ)
  have hA : ∀ w, (∀ la ∈ List.ofFn (fun i => ((Module.finBasis K (W ⧸ A)).coord i).comp A.mkQ),
      la w = 0) ↔ w ∈ A := by
    intro w
    simp only [List.forall_mem_ofFn_iff, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Basis.forall_coord_eq_zero_iff, Submodule.Quotient.mk_eq_zero]
  exact ⟨G', S, hS, fun V γ w => (h V γ w).trans (and_congr_left fun _ => hA w)⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
