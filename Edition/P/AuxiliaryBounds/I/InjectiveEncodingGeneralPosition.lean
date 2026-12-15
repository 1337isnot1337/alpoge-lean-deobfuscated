/- Reading edition
For a nondegenerate pair of coordinates mod pⁿ, an injective encoding of a large index box
gives a general position estimate controlled by an approximation error involving log
cardinality plus two.
-/

module
public import P.AuxiliaryBounds.T.TopDigitShearMidpointConstruction
public import P.AuxiliaryBounds.A.ApproximateUniformPairCompletion
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.E.EntropyFanoApproximationBounds
public import P.ZeroEstimates.J.JoiningDigitsModuloPrimePowers

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates.Field.Quantitative2.GeneralPosition2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZeroEstimates.Cone ZeroEstimates.ProfileSteps ZeroEstimates.LogIntegration

variable {p : ℕ} [Fact p.Prime]

theorem exists_quantitative_witness (W : ResidueClosureModel p) {n : ℕ} {I₀ : Finset CoordSlot} {firstCoord secondCoord : SampleDomain → ZMod (p ^ n)}
    (hCoordPairNondeg : Uniform2 (pair2 firstCoord secondCoord)) {ρ' : Type} [Fintype ρ'] [Nonempty ρ'] [DecidableEq ρ']
    (φ : ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot))) → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ')
    {domain5 : Set ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot)))} (hφ : Set.InjOn φ domain5)
    (hc : Fintype.card (ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ') ≤
      Fintype.card ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot))))
    (ℓ pointPairs : ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot))) → ℤ) (dec : ZMod (p ^ (n + 1)) × ρ' → ℤ)
    (hErrLe9 : Function.Injective dec) (hℓ : ∀ x ∈ domain5, ℓ x = dec ((φ x).1, (φ x).2.2.1))
    (hDecEq : ∀ x ∈ domain5, pointPairs x = dec ((φ x).1 + (p : ZMod (p ^ (n + 1))) * (((φ x).2.1.val : ℕ) : ZMod (p ^ (n + 1))),
      (φ x).2.2.2))
    (v : ℤ) {τ₀ : ℝ} (hTauBound7 : 0 ≤ τ₀)
    (hBaseChange13 : prob (fun o => (firstCoord o, secondCoord o) ≠ ((((φ (restrictTo I₀ o)).1.val : ℕ) : ZMod (p ^ n)) -
      (v : ZMod (p ^ n)) * (φ (restrictTo I₀ o)).2.1, (φ (restrictTo I₀ o)).2.1)) ≤ 2 * τ₀)
    (hτ : 4 * τ₀ + 2 * prob (fun o => restrictTo I₀ o ∉ domain5) ≤ 1) :
    Nonempty (ShearLiftData W n v firstCoord secondCoord I₀ (fun o => ℓ (restrictTo I₀ o)) (fun o => pointPairs (restrictTo I₀ o))
      (2 * hKBound6 (4 * τ₀ + 2 * prob (fun o => restrictTo I₀ o ∉ domain5))
        (Real.log (Fintype.card ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot)))) + 2))) := by
  classical
  have hpp : p.Prime := Fact.out
  haveI : NeZero p := ⟨hpp.ne_zero⟩
  haveI : Nonempty ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot))) := by
    refine Fintype.card_pos_iff.mp (lt_of_lt_of_le Fintype.card_pos hc)
  let G : (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ') → ZMod (p ^ (n + 1)) × ZMod (p ^ n) × ρ' × ρ' :=
    fun t => (appendBasePDigit p n t.1.1 t.2.1, t.1.2, t.2.2.1, t.2.2.2)
  have hG : Function.Bijective G := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, y⟩, d, r, r'⟩ ⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩ h
      simp only [G, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have k := joinDigits_injective (p := p) (n := n)
        (show (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (x, d) =
          (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (x₂, d₂) from h1)
      simp only [Prod.mk.injEq] at k
      obtain ⟨rfl, rfl⟩ := k
      subst h2 h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  let gEquiv := Equiv.ofBijective G hG
  obtain ⟨V, hVDef⟩ : ∃ V : SampleDomain → (ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ'),
      V = fun o => gEquiv.symm (φ (restrictTo I₀ o)) := ⟨_, rfl⟩
  have hGVEq : ∀ o, G (V o) = φ (restrictTo I₀ o) := by
    intro o
    rw [hVDef]
    exact Equiv.ofBijective_apply_symm_apply G hG _
  have hc' : Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) ≤
      Fintype.card ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot))) := by
    rw [Fintype.card_congr gEquiv]
    exact hc
  have hVFinset : ∀ A : Finset ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')),
      prob (fun o => V o ∈ A) ≤ A.card / Fintype.card ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) +
        prob (fun o => restrictTo I₀ o ∉ domain5) := by
    intro A
    rw [hVDef]
    exact prob_mem_image_le_of_inj_on (coordinate_restriction_nondegenerate I₀) (fun x => gEquiv.symm (φ x)) (gEquiv.symm.injective.comp_injOn hφ) hc' A
  have hVLoc : Loc V := by
    rw [hVDef]
    exact (Locality.loc_restrict I₀).comp fun x => gEquiv.symm (φ x)
  have hShearNondeg : Uniform2 fun o => (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) :=
    Locality.nondegenerate_comp_equiv hCoordPairNondeg
      ⟨fun selectedCoordinates => (selectedCoordinates.1 + (v : ZMod (p ^ n)) * selectedCoordinates.2, selectedCoordinates.2), fun selectedCoordinates => (selectedCoordinates.1 - (v : ZMod (p ^ n)) * selectedCoordinates.2, selectedCoordinates.2),
        fun selectedCoordinates => by simp, fun selectedCoordinates => by simp⟩
  have h0 : prob (fun o => (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) ≠ (V o).1) ≤ 2 * τ₀ := by
    refine le_trans (FiniteProbability.prob_mono ?_) hBaseChange13
    intro o hNonzero heq
    apply hNonzero
    rw [Prod.mk.injEq] at heq
    obtain ⟨ha, hb⟩ := heq
    have g1 : (φ (restrictTo I₀ o)).1 = appendBasePDigit p n (V o).1.1 (V o).2.1 := (congrArg Prod.fst (hGVEq o)).symm
    have g2 : (φ (restrictTo I₀ o)).2.1 = (V o).1.2 := (congrArg (fun t => t.2.1) (hGVEq o)).symm
    refine Prod.ext ?_ ?_
    · show firstCoord o + (v : ZMod (p ^ n)) * secondCoord o = (V o).1.1
      rw [ha, hb, g1, joinDigits_cast_down]
      ring
    · show secondCoord o = (V o).1.2
      rw [hb, g2]
  obtain ⟨Z, hZConditions, hZEstimate⟩ := exists_nondegenerate_pair_completion hVLoc hVFinset hShearNondeg h0
  obtain ⟨e, he, hEPairCondition⟩ := exists_nondegenerate_indep (ZMod p) hZConditions.1
  have hNestedPairNondeg : Uniform2 (pair2 (pair2 (fun o => (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o)) Z) e) :=
    nondegenerate_pair_iff.2 ⟨hZConditions, he, hEPairCondition.symm⟩
  let F : ((ZMod (p ^ n) × ZMod (p ^ n)) × (ZMod p × ρ' × ρ')) × ZMod p →
      ZMod (p ^ (n + 1)) × ZMod (p ^ (n + 1)) × ρ' × ρ' :=
    fun t => (appendBasePDigit p n t.1.1.1 t.1.2.1, appendBasePDigit p n t.1.1.2 t.2, t.1.2.2.1, t.1.2.2.2)
  have hF : Function.Bijective F := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨x, y⟩, d, r, r'⟩, d'⟩ ⟨⟨⟨x₂, y₂⟩, d₂, r₂, r₂'⟩, d₂'⟩ h
      simp only [F, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      have hEvalXD := joinDigits_injective (p := p) (n := n)
        (show (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (x, d) =
          (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (x₂, d₂) from h1)
      have hEvalYDPrime := joinDigits_injective (p := p) (n := n)
        (show (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (y, d') =
          (fun digitPair : ZMod (p ^ n) × ZMod p => appendBasePDigit p n digitPair.1 digitPair.2) (y₂, d₂') from h2)
      simp only [Prod.mk.injEq] at hEvalXD hEvalYDPrime
      obtain ⟨rfl, rfl⟩ := hEvalXD
      obtain ⟨rfl, rfl⟩ := hEvalYDPrime
      subst h3 h4
      rfl
    · simp only [Fintype.card_prod, ZMod.card]
      ring
  have hEquivTransport := Locality.nondegenerate_comp_equiv hNestedPairNondeg (Equiv.ofBijective F hF)
  have key : ∀ A : SampleDomain → Prop, (∀ o, (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) = (V o).1 → Z o = (V o).2 →
      restrictTo I₀ o ∈ domain5 → ¬ A o) → prob A ≤ 4 * τ₀ + 2 * prob (fun o => restrictTo I₀ o ∉ domain5) := by
    intro A hA
    have s1 : prob A ≤ prob (fun o => (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) ≠ (V o).1) +
        prob (fun o => Z o ≠ (V o).2 ∨ restrictTo I₀ o ∉ domain5) := by
      refine FiniteProbability.event_measure_le_add_of_imp_or ?_
      intro o h1 h2 hAtPoint
      push_neg at h1 h2
      exact hA o h1 h2.1 h2.2 hAtPoint
    have s2 : prob (fun o => Z o ≠ (V o).2 ∨ restrictTo I₀ o ∉ domain5) ≤
        prob (fun o => Z o ≠ (V o).2) + prob (fun o => restrictTo I₀ o ∉ domain5) := by
      refine FiniteProbability.event_measure_le_add_of_imp_or ?_
      intro o h1 h2 h3
      exact h3.elim h1 h2
    linarith
  have hOfVEqs : ∀ o, (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o, secondCoord o) = (V o).1 → Z o = (V o).2 →
      (appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1, secondCoord o, (Z o).2.1, (Z o).2.2) =
        φ (restrictTo I₀ o) := by
    intro o hA hB
    have hA1 : firstCoord o + (v : ZMod (p ^ n)) * secondCoord o = (V o).1.1 := congrArg Prod.fst hA
    have hA2 : secondCoord o = (V o).1.2 := congrArg Prod.snd hA
    rw [hA1, hA2, hB]
    exact hGVEq o
  have hτ' : 0 ≤ 4 * τ₀ + 2 * prob (fun o => restrictTo I₀ o ∉ domain5) := by
    have := FiniteProbability.prob_nonneg (fun o => restrictTo I₀ o ∉ domain5)
    linarith
  have hOfLeFunctionCard : ∀ k : ℕ, k ≤ Fintype.card ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot))) →
      Real.log k ≤ Real.log (Fintype.card ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot)))) + 2 := by
    intro k hk
    have hLogFunctionCardNonneg : 0 ≤ Real.log (Fintype.card ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot)))) :=
      Real.log_natCast_nonneg _
    rcases Nat.eq_zero_or_pos k with rfl | hKPos8
    · simp only [Nat.cast_zero, Real.log_zero]
      linarith
    · have := Real.log_le_log (by exact_mod_cast hKPos8) (Nat.cast_le.mpr hk)
      linarith
  have r₀ : ρ' := Classical.arbitrary ρ'
  have hProductCardLeFunctionCard : Fintype.card (ZMod (p ^ (n + 1)) × ρ') ≤
      Fintype.card ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot))) := by
    refine le_trans (Fintype.card_le_of_injective (fun a : ZMod (p ^ (n + 1)) × ρ' => (a.1, (0 : ZMod (p ^ n)),
      a.2, r₀)) ?_) hc
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  have hIntFunction : ∀ f : ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot))) → ℤ,
      Real.log (Finset.univ.image f).card ≤
        Real.log (Fintype.card ((m : I₀) → Fin (SizedIndex.size (m : CoordSlot)))) + 2 :=
    fun f => hOfLeFunctionCard _ (Finset.card_image_le.trans (by rw [Finset.card_univ]))
  refine ⟨{
    ρ := ρ'
    E₁ := fun o => appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1
    E₂ := fun o => appendBasePDigit p n (secondCoord o) (e o)
    R := fun o => (Z o).2.1
    R' := fun o => (Z o).2.2
    exists_uniform_multiplier_of_lifts := hEquivTransport
    firstCompat := fun o => joinDigits_cast_down _ _
    secondCompat := fun o => joinDigits_cast_down _ _
    baseCongr := fun o o' h => congrArg ℓ h
    shiftedCongr := fun o o' h => congrArg pointPairs h
    controlled_approx_of_same_point := ?_
    hApproxBound2 := ?_
    hAdditionalBound2 := ?_ }⟩
  · refine dist_partition_le_of_mutual_approx W (show Loc fun o => ℓ (restrictTo I₀ o) from (Locality.loc_restrict I₀).comp ℓ)
      (show Loc (pair2 (fun o => appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1) fun o => (Z o).2.1) from FiniteProbability.loc_comp_binary hNestedPairNondeg.1 (FiniteProbability.loc_const ()) fun t _ => (appendBasePDigit p n t.1.1.1 t.1.2.1, t.1.2.2.1))
      dec (Function.invFun dec) (Finset.univ.image ℓ) Finset.univ
      (fun o => Finset.mem_image_of_mem ℓ (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hIntFunction ℓ) (hOfLeFunctionCard _ (by rw [Finset.card_univ]; exact hProductCardLeFunctionCard))
    · intro o hA hB hG hNonzero
      apply hNonzero
      rw [hℓ _ hG, ← hOfVEqs o hA hB]
    · intro o hA hB hG hNonzero
      apply hNonzero
      have h1 : ℓ (restrictTo I₀ o) = dec (appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1, (Z o).2.1) := by
        rw [hℓ _ hG, ← hOfVEqs o hA hB]
      show _ = Function.invFun dec (ℓ (restrictTo I₀ o))
      rw [h1, Function.leftInverse_invFun hErrLe9]
  · refine dist_partition_le_of_mutual_approx W (show Loc fun o => pointPairs (restrictTo I₀ o) from (Locality.loc_restrict I₀).comp pointPairs)
      (show Loc (pair2 (fun o => appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1 +
        (p : ZMod (p ^ (n + 1))) * appendBasePDigit p n (secondCoord o) (e o)) fun o => (Z o).2.2) from FiniteProbability.loc_comp_binary hNestedPairNondeg.1 (FiniteProbability.loc_const ()) fun t _ => (appendBasePDigit p n t.1.1.1 t.1.2.1 +
        (p : ZMod (p ^ (n + 1))) * appendBasePDigit p n t.1.1.2 t.2, t.1.2.2.2))
      dec (Function.invFun dec) (Finset.univ.image pointPairs) Finset.univ
      (fun o => Finset.mem_image_of_mem pointPairs (Finset.mem_univ _)) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hIntFunction pointPairs) (hOfLeFunctionCard _ (by rw [Finset.card_univ]; exact hProductCardLeFunctionCard))
    all_goals
      intro o hA hB hG
      have hm : (p : ZMod (p ^ (n + 1))) * appendBasePDigit p n (secondCoord o) (e o) =
          (p : ZMod (p ^ (n + 1))) * (((secondCoord o).val : ℕ) : ZMod (p ^ (n + 1))) := by
        rw [prime_mul_joinDigits_eq (Y := ((secondCoord o).val : ℤ)) (by simp)]
        push_cast
        ring
      have h1 : pointPairs (restrictTo I₀ o) = dec (appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1 +
          (p : ZMod (p ^ (n + 1))) * appendBasePDigit p n (secondCoord o) (e o), (Z o).2.2) := by
        rw [hDecEq _ hG, ← hOfVEqs o hA hB, hm]
      intro hNonzero
      apply hNonzero
    · exact h1
    · show _ = Function.invFun dec (pointPairs (restrictTo I₀ o))
      rw [h1, Function.leftInverse_invFun hErrLe9]
  · refine dist_partition_le_of_mutual_approx W (Locality.loc_restrict I₀)
      (show Loc fun o => (appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1, secondCoord o, (Z o).2.1, (Z o).2.2) from
        FiniteProbability.loc_comp_binary hNestedPairNondeg.1 hCoordPairNondeg.1 fun t e' => (appendBasePDigit p n t.1.1.1 t.1.2.1, e'.2, t.1.2.2.1, t.1.2.2.2))
      (Function.invFunOn φ domain5) φ Finset.univ Finset.univ
      (fun _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) hτ'
      (key _ ?_) (key _ ?_) (hOfLeFunctionCard _ (by rw [Finset.card_univ])) (hOfLeFunctionCard _ (by rw [Finset.card_univ]; exact hc))
    · intro o hA hB hG hNonzero
      apply hNonzero
      have hx := hOfVEqs o hA hB
      show _ = Function.invFunOn φ domain5
        (appendBasePDigit p n (firstCoord o + (v : ZMod (p ^ n)) * secondCoord o) (Z o).1, secondCoord o, (Z o).2.1, (Z o).2.2)
      rw [hx]
      exact (hφ.leftInvOn_invFunOn hG).symm
    · intro o hA hB hG hNonzero
      exact hNonzero (hOfVEqs o hA hB)

end ZeroEstimates.Field.Quantitative2.GeneralPosition2
