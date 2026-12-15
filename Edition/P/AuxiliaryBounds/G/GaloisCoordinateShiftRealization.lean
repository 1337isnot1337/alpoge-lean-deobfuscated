/- Reading edition
Evaluates successive shifts along distinct Galois automorphisms and constructs residue
coordinates whose filtration agrees with the shift at a distinguished automorphism.
-/

module
public import P.AuxiliaryBounds.G.GaloisShiftInvarianceStatement
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.D.DisjointRowShearInvariance
public import P.AuxiliaryBounds.R.RowShearBoundsAndConeSums
public import P.AuxiliaryBounds.S.ShearPerturbationEntropyBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2.GaloisCoordinateShifts
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def addRowsAlongAutomorphisms {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁) (c : (L ≃ₐ[ℚ] L) → ZMod m)
    (autList : List (L ≃ₐ[ℚ] L)) (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m :=
  autList.foldr (fun t F => rowShear2 F (none, t) (some (.inr j), t) (c t)) E

omit [IsGalois ℚ L] in
open Classical in
theorem shift_split_coordinate_apply {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁)
    (c : (L ≃ₐ[ℚ] L) → ZMod m) (autList : List (L ≃ₐ[ℚ] L)) (hls : autList.Nodup)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod m) (α : Option (σ₀ ⊕ σ₁)) (t : L ≃ₐ[ℚ] L) (o : SampleDomain) :
    addRowsAlongAutomorphisms j c autList E (α, t) o =
      if α = none ∧ t ∈ autList then E (none, t) o + c t * E (some (.inr j), t) o else E (α, t) o := by
  induction autList generalizing α t with
  | nil => simp [addRowsAlongAutomorphisms]
  | cons s autList ih =>
    rw [List.nodup_cons] at hls
    obtain ⟨hs, hls⟩ := hls
    show rowShear2 (addRowsAlongAutomorphisms j c autList E) (none, s) (some (.inr j), s) (c s) (α, t) o = _
    simp only [rowShear2]
    by_cases hx : (α, t) = (none, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      rw [hx, Function.update_self, ih hls, ih hls]
      simp [hs]
    · rw [Function.update_of_ne hx, ih hls]
      by_cases hα : α = none
      · subst hα
        have hTNeS : t ≠ s := fun h => hx (by rw [h])
        simp [hTNeS]
      · simp [hα]

open Classical in
theorem exists_residue_family_for_shift (w : Setup2 L) (P : Nat.Primes) (hP : P ∈ w.SubFamily) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (component2 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsDecreasingProfile n (b i))
    (heq : ∀ τ', τ' ≠ component2 → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L) {τ τ₀ τ' : ℝ}
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : w.conjugatesNearResidues P n τ E V)
    (u : 𝓞 L) {V₀ : SampleDomain → 𝓞 L} (hVZeroErrorLe : prob (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀)
    (hτ' : 2 * τ + τ₀ ≤ τ') (hτ : 0 ≤ τ) :
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n),
      w.conjugatesNearResidues P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) ∧
      w.toBase5.coneSum2 P n b E' =
        w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2) (w.primePowerReduction P n (component2 • u))) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨hU, hpr⟩ := hE
  have hTauZeroNonneg : 0 ≤ τ₀ := le_trans (Locality.prob_nonneg _) hVZeroErrorLe
  let c : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) := fun t => w.primePowerReduction P n (t • u)
  let otherAutomorphisms : List (L ≃ₐ[ℚ] L) := (Finset.univ.filter (· ≠ component2)).toList
  have hOthersNodup : otherAutomorphisms.Nodup := Finset.nodup_toList _
  have hmem : ∀ t, t ∈ otherAutomorphisms ↔ t ≠ component2 := by intro t; simp [otherAutomorphisms]
  let E₁ := rowShear2 E (none, component2) (some (.inr j), component2) (c component2)
  have hsplit : addRowsAlongAutomorphisms j c (otherAutomorphisms ++ [component2]) E = addRowsAlongAutomorphisms j c otherAutomorphisms E₁ := by
    simp only [addRowsAlongAutomorphisms, List.foldr_append]
    rfl
  have hAppendNodup : (otherAutomorphisms ++ [component2]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hOthersNodup, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact (hmem x).1 hx
  have hEvalEq : ∀ α t o, addRowsAlongAutomorphisms j c otherAutomorphisms E₁ (α, t) o =
      if α = none then E (none, t) o + w.primePowerReduction P n (t • u) * E (some (.inr j), t) o else E (α, t) o := by
    intro α t o
    rw [← hsplit, shift_split_coordinate_apply j c _ hAppendNodup]
    by_cases hα : α = none
    · have ht : t ∈ otherAutomorphisms ++ [component2] := by
        by_cases h : t = component2
        · simp [h]
        · exact List.mem_append_left _ ((hmem t).2 h)
      simp [hα, ht, c]
    · simp [hα]
  let qs : List ((Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) × (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ×
      ZMod ((P : ℕ) ^ n)) := otherAutomorphisms.map fun t => ((none, t), (some (.inr j), t), c t)
  have hq : qs.foldr (fun q F => rowShear2 F q.1 q.2.1 q.2.2) E₁ = addRowsAlongAutomorphisms j c otherAutomorphisms E₁ := by
    simp only [qs, List.foldr_map]
    rfl
  have hoff : ∀ q ∈ qs, q.1 ≠ (none, component2) ∧ q.1 ≠ (some (.inr j), component2) ∧ q.2.1 ≠ (none, component2) ∧
      q.2.1 ≠ (some (.inr j), component2) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    have h := (hmem t).1 ht
    simp [h]
  have hBEqualOnPairs : ∀ q ∈ qs, b q.1 = b q.2.1 := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    exact heq t ((hmem t).1 ht)
  have hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
      simp
    · rw [List.pairwise_map]
      refine hOthersNodup.imp fun {t t'} htt' => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hU' : Uniform2 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hU
  have hU₁ : Uniform2 fun o i => E₁ i o := ZeroEstimates.nondegenerate_shear5 (by simp) hU' (c component2)
  have hR := disjoint_row_shears_preserve_data (w.toBase5.sys P h7) b hb (i := (none, component2)) (j := (some (.inr j), component2)) (by simp) qs
    hoff hBEqualOnPairs hdisj E₁ hU₁
  dsimp only at hR
  rw [hq] at hR
  obtain ⟨hRLeft, hRMiddle, -⟩ := hR
  refine ⟨addRowsAlongAutomorphisms j c otherAutomorphisms E₁, ⟨?_, fun α t => ?_⟩, ?_⟩
  · convert hRLeft
  · cases α with
    | none =>
      have hsub : {o | addRowsAlongAutomorphisms j c otherAutomorphisms E₁ (none, t) o ≠ w.primePowerReduction P n (t • V₀ o)} ⊆
          ({o | E (none, t) o ≠ w.primePowerReduction P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.primePowerReduction P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
        intro o ho
        simp only [Set.mem_ofPred_eq, Set.mem_union] at ho ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply ho
        rw [hEvalEq none t o, if_pos rfl, h1, h2, h3, smul_add, smul_mul', map_add, w.primePowerReduction_mul hP]
      calc prob (fun o => addRowsAlongAutomorphisms j c otherAutomorphisms E₁ (none, t) o ≠ w.primePowerReduction P n (t • (Option.elim none V₀ fun γ => V (some γ)) o))
          = prob (fun o => addRowsAlongAutomorphisms j c otherAutomorphisms E₁ (none, t) o ≠ w.primePowerReduction P n (t • V₀ o)) := rfl
        _ ≤ pairConsistencyIndicator.real (({o | E (none, t) o ≠ w.primePowerReduction P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.primePowerReduction P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o}) := MeasureTheory.measureReal_mono hsub
        _ ≤ pairConsistencyIndicator.real ({o | E (none, t) o ≠ w.primePowerReduction P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.primePowerReduction P n (t • V (some (.inr j)) o)}) +
            pairConsistencyIndicator.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (pairConsistencyIndicator.real {o | E (none, t) o ≠ w.primePowerReduction P n (t • V none o)} +
            pairConsistencyIndicator.real {o | E (some (.inr j), t) o ≠ w.primePowerReduction P n (t • V (some (.inr j)) o)}) +
            pairConsistencyIndicator.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
          gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
          gcongr
          · exact hpr none t
          · exact hpr (some (.inr j)) t
          · exact hVZeroErrorLe
        _ ≤ τ' := by linarith
    | some γ =>
      have h1 : addRowsAlongAutomorphisms j c otherAutomorphisms E₁ (some γ, t) = E (some γ, t) := by
        funext o
        rw [hEvalEq (some γ) t o]
        simp
      show prob (fun o => addRowsAlongAutomorphisms j c otherAutomorphisms E₁ (some γ, t) o ≠ w.primePowerReduction P n (t • V (some γ) o)) ≤ τ'
      rw [h1]
      exact (hpr (some γ) t).trans (by linarith)
  · rw [ZeroEstimates.Setup2.coneSum_eq_shiftIncrement w.toBase5 P h7 n b, ZeroEstimates.Setup2.coneSum_eq_shiftIncrement w.toBase5 P h7 n b, hRMiddle]

end ZeroEstimates.Field.Quantitative2.GaloisCoordinateShifts
