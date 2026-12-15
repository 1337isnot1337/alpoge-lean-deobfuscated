import P.Consequences.E.EntropySumProductStateDefinitions

/-!
# Marginals of conditional copies

Given a finite probability distribution and an observation `W`, choose an observation
value according to its mass, then sample twice from its fibre. Each sample has the
original law. In the archive's finite-sum model, the cancellation of the fibre mass
needs a separate argument when that mass is zero.

Adapted from the Alpöge–Anonymous–Claude archive, project-03, `P.M90108` 55–101.
The definitions of a finite distribution, probability and conditional copying come
unchanged from `P.M77800`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

namespace ErdosSzemerediTeaching

open ArithmeticResults.SumProduct2 (FiniteDistribution)
open scoped Classical

variable {Ω γ : Type}

-- Project 03 · P.M90108 · lines 63–82 · adapted row calculation
private theorem copyRowSumsToWeight (μ : FiniteDistribution Ω) (W : Ω → γ)
    (hNonnegative : ∀ a, 0 ≤ μ.w a) {a : Ω} (ha : a ∈ μ.supp) :
    (∑ b ∈ μ.supp.filter (fun b => W a = W b),
      μ.w a * μ.w b / μ.hProb2 (fun z => W z = W a)) = μ.w a := by
  let fibreMass := μ.hProb2 (fun z => W z = W a)
  have hSameFibre : μ.supp.filter (fun b => W a = W b) = μ.supp.filter (fun b => W b = W a) :=
    Finset.filter_congr (fun _ _ => eq_comm)
  have hFibreSum : (∑ b ∈ μ.supp.filter (fun b => W a = W b), μ.w b) = fibreMass := by
    simp only [hSameFibre, fibreMass, FiniteDistribution.hProb2]
  calc
    _ = (μ.w a / fibreMass) * ∑ b ∈ μ.supp.filter (fun b => W a = W b), μ.w b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      change μ.w a * μ.w b / fibreMass = μ.w a / fibreMass * μ.w b
      ring
    _ = μ.w a := by
      rw [hFibreSum]
      by_cases hZeroMass : fibreMass = 0
      · -- The fibre contains `a`; a zero total mass forces its weight to be zero.
        have hPointLeMass : μ.w a ≤ fibreMass := by
          rw [← hFibreSum]
          exact Finset.single_le_sum (f := μ.w) (fun b _ => hNonnegative b)
            (Finset.mem_filter.mpr ⟨ha, rfl⟩)
        have hZeroWeight : μ.w a = 0 := by linarith [hPointLeMass, hNonnegative a]
        rw [hZeroMass, mul_zero, hZeroWeight]
      · exact div_mul_cancel₀ _ hZeroMass

-- Project 03 · P.M90108 · lines 57–62 and 83 · adapted event bookkeeping
private theorem firstEventProbabilityAsFibreRows (μ : FiniteDistribution Ω) (W : Ω → γ)
    (event : Ω → Prop) :
    (μ.copyFiltration W).hProb2 (fun pair => event pair.1) =
      ∑ a ∈ μ.supp.filter event, ∑ b ∈ μ.supp.filter (fun b => W a = W b),
        μ.w a * μ.w b / μ.hProb2 (fun z => W z = W a) := by
  let pairWeight (pair : Ω × Ω) :=
    μ.w pair.1 * μ.w pair.2 / μ.hProb2 (fun z => W z = W pair.1)
  change (∑ pair ∈ ((μ.supp ×ˢ μ.supp).filter (fun pair => W pair.1 = W pair.2)).filter
        (fun pair => event pair.1), pairWeight pair) =
    ∑ a ∈ μ.supp.filter event, ∑ b ∈ μ.supp.filter (fun b => W a = W b), pairWeight (a, b)
  simp only [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hEvent : event a <;> simp [hEvent]

-- Project 03 · P.M90108 · lines 55–83 · w647791 · adapted
/-- The first coordinate of the conditional-copy distribution has the original law. -/
theorem firstMarginalOfConditionalCopies (μ : FiniteDistribution Ω) (W : Ω → γ)
    (hμ : μ.IsProbability) (event : Ω → Prop) :
    (μ.copyFiltration W).hProb2 (fun pair => event pair.1) = μ.hProb2 event := by
  calc
    _ = ∑ a ∈ μ.supp.filter event, ∑ b ∈ μ.supp.filter (fun b => W a = W b),
          μ.w a * μ.w b / μ.hProb2 (fun z => W z = W a) :=
      firstEventProbabilityAsFibreRows μ W event
    _ = μ.hProb2 event := by
      unfold FiniteDistribution.hProb2
      exact Finset.sum_congr rfl fun a ha => copyRowSumsToWeight μ W hμ.1 (Finset.mem_filter.mp ha).1

-- Project 03 · P.M90108 · lines 88–101 · adapted swap argument
private theorem copyEventIsSwapInvariant (μ : FiniteDistribution Ω) (W : Ω → γ)
    (event : Ω × Ω → Prop) :
    (μ.copyFiltration W).hProb2 (fun pair => event pair.swap) = (μ.copyFiltration W).hProb2 event := by
  let fibrePairs := (μ.supp ×ˢ μ.supp).filter (fun pair => W pair.1 = W pair.2)
  let pairWeight (pair : Ω × Ω) :=
    μ.w pair.1 * μ.w pair.2 / μ.hProb2 (fun z => W z = W pair.1)
  have hSwapSupport {pair : Ω × Ω} (hp : pair ∈ fibrePairs) : pair.swap ∈ fibrePairs := by
    simp only [fibrePairs, Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  have hSwapWeight (pair : Ω × Ω) (hp : pair ∈ fibrePairs) : pairWeight pair = pairWeight pair.swap := by
    have hSameObservation : W pair.1 = W pair.2 := (Finset.mem_filter.mp hp).2
    simp only [pairWeight, Prod.fst_swap, Prod.snd_swap, hSameObservation, mul_comm (μ.w pair.1) (μ.w pair.2)]
  -- The pair swap is an involution that preserves support and weights.
  change (∑ pair ∈ fibrePairs.filter (fun pair => event pair.swap), pairWeight pair) =
    ∑ pair ∈ fibrePairs.filter event, pairWeight pair
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) ?_
  · intro pair hp
    obtain ⟨hSupport, hEvent⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hSwapSupport hSupport, hEvent⟩
  · intro pair hp
    obtain ⟨hSupport, hEvent⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hSwapSupport hSupport, by simpa only [Prod.swap_swap] using hEvent⟩
  · intro pair hp
    exact hSwapWeight pair (Finset.mem_filter.mp hp).1

-- Project 03 · P.M90108 · lines 85–101 · w464647 · adapted
/-- Swapping the two copies reduces the second marginal to the first one. -/
theorem secondMarginalOfConditionalCopies (μ : FiniteDistribution Ω) (W : Ω → γ)
    (hμ : μ.IsProbability) (event : Ω → Prop) :
    (μ.copyFiltration W).hProb2 (fun pair => event pair.2) = μ.hProb2 event := by
  calc
    _ = (μ.copyFiltration W).hProb2 (fun pair => event pair.1) := by
      simpa only [Prod.fst_swap] using copyEventIsSwapInvariant μ W (fun pair => event pair.1)
    _ = μ.hProb2 event := firstMarginalOfConditionalCopies μ W hμ event

end ErdosSzemerediTeaching
