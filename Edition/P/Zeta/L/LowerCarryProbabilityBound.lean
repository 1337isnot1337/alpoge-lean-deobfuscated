/- Reading edition
Proves that when Q is at least N·T⁸ coordinatewise, the probability that adding a
nondegenerate lower coordinate pair carries past Q is at most T⁻⁸.
-/

module
public import P.Zeta.S.ShearCarryIndicators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

variable {Pl Rest σ : Type} (e : PairDecomposition Pl Rest σ) {N Q : σ → ℕ}

theorem prob_lower_carries_le [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {B' : SampleDomain → Box Q}
    {Z : SampleDomain → Box N} (h : Uniform2 (pair2 B' Z)) {T : ℝ} (hT : 0 < T) (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (π : Pl) :
    prob (fun o => lowerCarries e (B' o) (Z o) π = true) ≤ (T ^ 8)⁻¹ := by
  classical
  let f : Box Q × Box N →+ ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) :=
    { toFun := fun p => (p.1 (e.lo π), p.2 (e.lo π)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(Pi.single (e.lo π) x, Pi.single (e.lo π) y), by simp [f]⟩
  have hU : Uniform2 (⇑f ∘ pair2 B' Z) := h.comp (uniform_fibers_surjective_add_hom f hf)
  have h2 := Locality.prob_uniform_pred hU
    (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val)
  have h3 : prob (fun o => lowerCarries e (B' o) (Z o) π = true) =
      AuxiliaryTheory.FiniteEntropy.prob (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val) := by
    rw [← h2]
    exact Locality.prob_congr fun o => by simp [lowerCarries, f]
  have key : ∀ (inst : DecidablePred fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
      Q (e.lo π) ≤ p.1.val + p.2.val),
      ((Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val).card : ℝ) ≤ N (e.lo π) * N (e.lo π) := by
    intro inst
    have hS : (Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val) ⊆
        (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ Finset.univ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_filter]
      have h4 := ZMod.val_lt p.2
      have h5 := hp.2
      exact ⟨⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩
    have hX : (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val).card ≤
        N (e.lo π) := by
      have h1 := Finset.card_le_card_of_injOn (fun x : ZMod (Q (e.lo π)) => x.val)
        (s := Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val)
        (t := Finset.Ico (Q (e.lo π) - N (e.lo π)) (Q (e.lo π)))
        (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq,
            Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
          exact ⟨hx, ZMod.val_lt x⟩)
        (fun x _ y _ hxy => ZMod.val_injective _ hxy)
      rw [Nat.card_Ico] at h1
      omega
    have h7 : ((Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ
        (Finset.univ : Finset (ZMod (N (e.lo π))))).card ≤ N (e.lo π) * N (e.lo π) := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact Nat.mul_le_mul_right _ hX
    have hCardBound := (Finset.card_le_card hS).trans h7
    exact_mod_cast hCardBound
  have hQLoPos : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hNLoPos : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hTEighthPos : 0 < T ^ 8 := by positivity
  rw [h3]
  unfold AuxiliaryTheory.FiniteEntropy.prob
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, div_le_iff₀ (mul_pos hQLoPos hNLoPos)]
  refine (key _).trans ?_
  rw [inv_mul_eq_div, le_div_iff₀ hTEighthPos]
  nlinarith [mul_le_mul_of_nonneg_right (hQ (e.lo π)) hNLoPos.le]

end ZetaTheory.IsAdmissibleZeta.ShearedCellApprox.ShearCarry
