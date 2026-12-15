/- Reading edition
Combines the base hypotheses with generic and local inputs to assemble a count for a power
region. The precise statement depends on predicates defined elsewhere in the library.
-/

import P.SurfaceInequalities.F.FlagFiltrationReductionChain
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.Arithmetic.R.ReductionMapsAndBranchLocalOrders

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem generic_sequence_reduction : GenericSequenceReduction := by
  intro ⟨_, hA⟩ hG hL hM L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hc A
  have := hx.closed
  obtain ⟨g1, g2⟩ := hG Ω K x hx W G
  rw [hc.span] at g1 g2
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian A
  induction s using Finset.induction_on with
  | empty => simp [hc.bot.1, degree_bot3 hA hx]
  | insert w s _ ih =>
  rw [Finset.coe_insert]
  by_cases hw : w ∈ Submodule.span K (s : Set W)
  · rwa [Submodule.span_insert_eq_span hw]
  rw [Submodule.span_insert, sup_comm]
  generalize Submodule.span K (s : Set W) = A at ih hw
  obtain ⟨M, hS⟩ := (hL L Ω K t x ht hx W G A w).1 hc.span hw
  obtain ⟨f, hfVanish, f1⟩ := LinearMap.exists_extend_of_notMem (0 : A →ₗ[K] K) hw 1
  have hfZeroOnA : ∀ z ∈ A, f z = 0 := fun z hz => LinearMap.congr_fun hfVanish ⟨z, hz⟩
  have hWMemSup : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have dec : ∀ v ∈ A ⊔ K ∙ w, ∃ z ∈ A, v = f v • w + z := fun v hWitness => by
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hWitness
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨z, hz, by simp [hfZeroOnA z hz, f1, add_comm]⟩
  have ker : (A ⊔ K ∙ w) ⊓ LinearMap.ker f = A := le_antisymm (fun v hWitness => by
    obtain ⟨z, hz, e⟩ := dec v hWitness.1
    rwa [e, LinearMap.mem_ker.1 hWitness.2, zero_smul, zero_add]) fun z hz => ⟨Submodule.mem_sup_left hz, hfZeroOnA z hz⟩
  have im : ∀ a, a ∈ (A ⊔ K ∙ w).map f := fun a => ⟨a • w, Submodule.smul_mem _ _ hWMemSup, by simp [f1]⟩
  have hU := admissible_mono7 hA hx g1 (le_top : A ⊔ K ∙ w ≤ ⊤)
  obtain ⟨hQuotDeriv, hQuotDerivAux⟩ := (hA.degree Ω K x hx W K K).shift_div_gen_eq _ f _ hU
  obtain ⟨hLine, hLineAux⟩ := (hA.degree Ω K x hx K K K).line _ _ 1 hQuotDeriv (im 1) one_ne_zero
  have e1 : (A ⊔ K ∙ w).map f = K ∙ (1 : K) :=
    le_antisymm (fun a _ => Submodule.mem_span_singleton.2 ⟨a, by simp⟩) fun a _ => im a
  have hMApplied := hM L Ω K t x ht hx B hB M (fun p => (quotientNorm2 (spanGauge p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) fun p u hu => by
    have iso := p.1.isEquiv_valuation_valuationSubring
    have hMemIff : ∀ v, v ∈ boundedSpan p.1.valuationSubring 1 (G : Set W) ↔ spanGauge p.1 (G : Set W) v ≤ 1 := fun v => by
      simp only [mem_boundedSpan_finset_iff, g2 p v trivial, iso.le_one_iff_le_one]
    have st : ∀ a, p.1 a * quotientNorm2 (spanGauge p.1 (G : Set W)) f (A ⊔ K ∙ w) 1 ≤ 1 ↔ p.1 a ≤ p.1 u := fun a => by
      rw [iso a u, hu, ← hS.2 _ (fun l => p.valuation_algebra_map_le_one12 _) a, ← norm_smul4 (hQuotDeriv.1 p) a (im 1), smul_eq_mul, mul_one]
      refine ⟨fun h => ?_, fun ⟨z, hz, h⟩ => ?_⟩
      · obtain ⟨v, hWitness, rfl, e⟩ := ((hA.norm K W K p.1).quotient2 _ f _ (hU.1 p)).2 a (im a)
        obtain ⟨z, hz, e'⟩ := dec v hWitness
        exact ⟨z, hz, e' ▸ (hMemIff v).2 (e.trans_le h)⟩
      · have := differenceQuotient_map_le (ν := spanGauge p.1 (G : Set W)) f (add_mem (Submodule.smul_mem _ a hWMemSup) (Submodule.mem_sup_left hz))
        rw [show f (a • w + z) = a by simp [f1, hfZeroOnA z hz]] at this
        exact this.trans ((hMemIff _).1 h)
    obtain ⟨a, a0, ha⟩ := exists_scalar_eq_norm (hQuotDeriv.1 p) (im 1) one_ne_zero
    have a1 : p.1 a ≠ 0 := by simpa using a0
    beta_reduce at ha
    rw [← ha] at st ⊢
    refine le_antisymm ?_ (map_inv₀ p.1 a ▸ (st a⁻¹).1 (by simp [a1]))
    rw [← one_div, le_div_iff₀ (zero_lt_iff.2 a1)]
    exact (st u).2 le_rfl
  have e2 : (fun p : NormalizedPlace Ω x => size2 (quotientNorm2 (spanGauge p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) =
      (-1 : ℝ) • fun p => size2 (quotientNorm2 (spanGauge p.1 (G : Set W)) f (A ⊔ K ∙ w) 1) := funext fun p => by simp [neg_log_inv]
  rw [e2, (hA.mean Ω K x hx).linear2.smul _ _ hLine] at hMApplied
  have hStep := (hc.step A w M hS).1.right hB (eval2 K t)
  rw [map_sub, map_sub] at hStep
  rw [ker, e1, hLineAux, vectorDegree] at hQuotDerivAux
  rw [Submodule.finrank_sup_span_singleton hw]
  push_cast
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
