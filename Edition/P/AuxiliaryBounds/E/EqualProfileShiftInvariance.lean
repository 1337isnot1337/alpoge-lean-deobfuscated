/- Reading edition
Proves that shifts between coordinates with equal decreasing profiles preserve the digit
filtration and combines these shifts to control residue errors away from a distinguished
automorphism.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeTransferHypotheses
public import P.AuxiliaryBounds.P.ProjectiveLinePencilsAndCosts
public import P.AuxiliaryBounds.P.PrimePowerReductionOfIntegers
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.S.ShearPerturbationEntropyBounds
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

namespace EqualProfileShifts

theorem coordinate_shifts_commute {ι : Type} [DecidableEq ι] {m : ℕ} (E : ι → SampleDomain → ZMod m) {i j i' j' : ι} (hi'i : i' ≠ i)
    (hiPrimeNeJ : i' ≠ j) (hjPrimeNeI : j' ≠ i) (s χ : ZMod m) :
    rowShear2 (rowShear2 E i' j' χ) i j s = rowShear2 (rowShear2 E i j s) i' j' χ := by
  funext α ω
  by_cases hα : α = i
  · subst hα
    simp [rowShear2, Function.update_of_ne hi'i.symm, Function.update_of_ne hiPrimeNeJ.symm, Function.update_of_ne hi'i]
  · by_cases hα' : α = i'
    · subst hα'
      simp [rowShear2, Function.update_of_ne hi'i, Function.update_of_ne hjPrimeNeI]
    · simp [rowShear2, Function.update_of_ne hα, Function.update_of_ne hα']

theorem digit_sum_shift_of_eq_profile (w : ZeroEstimates.Setup2) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {b : ι → ℕ → ℝ → ℝ≥0} (hb : ∀ i, IsDecreasingProfile n (b i)) {i j : ι} (hij : i ≠ j) (hImageEq9 : b i = b j)
    (χ : ZMod ((P : ℕ) ^ n)) {F : ι → SampleDomain → ZMod ((P : ℕ) ^ n)} (hF : Uniform2 fun o α => F α o) :
    w.coneSum2 P n b (rowShear2 F i j χ) = w.coneSum2 P n b F := by
  have key := ZeroEstimates.Setup2.cone_update_eq2 w P h7 hb hij 0 (fun m μ _ => by simp [hImageEq9]) 1 χ hF
  convert key using 2
  funext α o
  by_cases h : α = i
  · subst h; simp [rowShear2]
  · simp [rowShear2, Function.update_of_ne h]

def shear6 {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ} (E : Option κ × G → SampleDomain → ZMod m) (j : κ)
    (component2 : G) (c : G → ZMod m) (S : Finset G) : Option κ × G → SampleDomain → ZMod m :=
  fun i o => if i.1 = none ∧ i.2 ∈ S ∧ i.2 ≠ component2 then E i o + c i.2 * E (some j, i.2) o else E i o

variable {κ G : Type} [DecidableEq κ] [DecidableEq G] {m : ℕ}

theorem shift_split_coordinate_empty (E : Option κ × G → SampleDomain → ZMod m) (j : κ) (component2 : G) (c : G → ZMod m) :
    shear6 E j component2 c ∅ = E := by
  funext i o
  simp [shear6]

theorem shift_insert_distinguished (E : Option κ × G → SampleDomain → ZMod m) (j : κ) (component2 : G) (c : G → ZMod m) (S : Finset G) :
    shear6 E j component2 c (insert component2 S) = shear6 E j component2 c S := by
  funext i o
  simp only [shear6, Finset.mem_insert]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem shift_insert_of_ne (E : Option κ × G → SampleDomain → ZMod m) (j : κ) (component2 : G) (c : G → ZMod m) {S : Finset G} {a : G}
    (ha : a ∉ S) (hANeStep : a ≠ component2) :
    shear6 E j component2 c (insert a S) = rowShear2 (shear6 E j component2 c S) (none, a) (some j, a) (c a) := by
  funext i o
  by_cases hi : i = (none, a)
  · subst hi
    simp [rowShear2, shear6, ha, hANeStep]
  · rw [rowShear2, Function.update_of_ne hi]
    obtain ⟨index, aut⟩ := i
    simp only [ne_eq, Prod.mk.injEq, not_and] at hi
    simp only [shear6, Finset.mem_insert]
    split_ifs <;> first | rfl | (exfalso; tauto)

theorem shift_preserves_digit_sums (w : ZeroEstimates.Setup2) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n : ℕ} [Fintype κ] [Fintype G]
    (b : Option κ × G → ℕ → ℝ → ℝ≥0) (hb : ∀ i, IsDecreasingProfile n (b i)) (j : κ) (component2 : G)
    (heq : ∀ τ', τ' ≠ component2 → b (none, τ') = b (some j, τ')) (c : G → ZMod ((P : ℕ) ^ n))
    (E : Option κ × G → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 fun o i => E i o) (S : Finset G) :
    (Uniform2 fun o i => shear6 E j component2 c S i o) ∧ w.coneSum2 P n b (shear6 E j component2 c S) = w.coneSum2 P n b E ∧
      ∀ x, w.coneSum2 P n b (rowShear2 (shear6 E j component2 c S) (none, component2) (some j, component2) x) =
        w.coneSum2 P n b (rowShear2 E (none, component2) (some j, component2) x) := by
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hNoneNeSomeAtStep : ((none : Option κ), component2) ≠ (some j, component2) := by simp
  refine Finset.induction_on S ?_ ?_
  · rw [shift_split_coordinate_empty]
    exact ⟨hE, rfl, fun _ => rfl⟩
  · intro a S ha ih
    by_cases hANeStep : a = component2
    · subst hANeStep
      rw [shift_insert_distinguished]
      exact ih
    · rw [shift_insert_of_ne E j component2 c ha hANeStep]
      obtain ⟨hU, hM, hL⟩ := ih
      have hNoneNeSomeAtA : ((none : Option κ), a) ≠ (some j, a) := by simp
      refine ⟨ZeroEstimates.nondegenerate_shear5 hNoneNeSomeAtA hU _, (digit_sum_shift_of_eq_profile w h7 hb hNoneNeSomeAtA (heq a hANeStep) _ hU).trans hM, fun x => ?_⟩
      rw [coordinate_shifts_commute _ (i := (none, component2)) (j := (some j, component2)) (by simpa using hANeStep) (by simp) (by simp)]
      rw [digit_sum_shift_of_eq_profile w h7 hb hNoneNeSomeAtA (heq a hANeStep) _ (ZeroEstimates.nondegenerate_shear5 hNoneNeSomeAtStep hU x)]
      exact hL x

end EqualProfileShifts

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_shifted_residue_error_bounds (w : Setup2 L) {P : Nat.Primes} (hP : P ∈ w.SubFamily) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (component2 : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)
    (heq : ∀ τ', τ' ≠ component2 → b (none, τ') = b (some (.inr j), τ')) (hb : ∀ i, IsDecreasingProfile n (b i)) (V : Option (σ₀ ⊕ σ₁) → SampleDomain → 𝓞 L)
    {τ τ' : ℝ} (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : w.conjugatesNearResidues P n τ E V)
    (u : 𝓞 L) {Θ : Type} [Fintype Θ] (Z : SampleDomain → Θ) (integerShift : Θ → 𝓞 L)
    (hProbLe4 : prob (fun o => integerShift (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ τ') (A₀ : Finset (σ₀ ⊕ σ₁))
    (κ : σ₀ ⊕ σ₁ → Θ → 𝓞 L) (hκ : ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ γ (Z o)) :
    ∃ s : ℤ, (s : ZMod ((P : ℕ) ^ n)) = w.primePowerReduction P n (component2 • u) ∧
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n), Uniform2 (fun o i => E' i o) ∧
      (∀ i, i.1 ≠ none ∨ i.2 = component2 → E' i = E i) ∧
      w.toBase5.coneSum2 P n b E' = w.toBase5.coneSum2 P n b E ∧
      (∀ x : ZMod ((P : ℕ) ^ n), w.toBase5.coneSum2 P n b (rowShear2 E' (none, component2) (some (.inr j), component2) x) =
        w.toBase5.coneSum2 P n b (rowShear2 E (none, component2) (some (.inr j), component2) x)) ∧
      prob (fun o => pencilCombination E' (none, component2) (some (.inr j), component2) (some s) o ≠ w.primePowerReduction P n (component2 • integerShift (Z o))) ≤
        2 * τ + τ' ∧
      (∀ τ'', τ'' ≠ component2 → prob (fun o => E' (none, τ'') o ≠ w.primePowerReduction P n (τ'' • integerShift (Z o))) ≤ 2 * τ + τ') ∧
      ∀ γ ∈ A₀, ∀ τ'', prob (fun o => E' (some γ, τ'') o ≠ w.primePowerReduction P n (τ'' • κ γ (Z o))) ≤ τ := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hENondegenerate : Uniform2 fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by
    have := hE.1
    convert this
  obtain ⟨hU, hM, hL⟩ := EqualProfileShifts.shift_preserves_digit_sums w.toBase5 h7 b hb (.inr j) component2 heq
    (fun τ'' => w.primePowerReduction P n (τ'' • u)) E hENondegenerate Finset.univ
  set E' := EqualProfileShifts.shear6 E (.inr j) component2 (fun τ'' => w.primePowerReduction P n (τ'' • u)) Finset.univ with hRenamed
  have hEUnchanged : ∀ i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L), i.1 ≠ none ∨ i.2 = component2 → E' i = E i := by
    intro i hi
    funext o
    rw [hRenamed, EqualProfileShifts.shear6, if_neg]
    rintro ⟨h1, -, h3⟩
    rcases hi with hi | hi
    · exact hi h1
    · exact h3 hi
  have hENoneUpdate : ∀ τ'', τ'' ≠ component2 → ∀ o,
      E' (none, τ'') o = E (none, τ'') o + w.primePowerReduction P n (τ'' • u) * E (some (.inr j), τ'') o := by
    intro τ'' hτ o
    simp [hRenamed, EqualProfileShifts.shear6, hτ]
  have key : ∀ τ'' o, E (none, τ'') o = w.primePowerReduction P n (τ'' • V none o) →
      E (some (.inr j), τ'') o = w.primePowerReduction P n (τ'' • V (some (.inr j)) o) →
      integerShift (Z o) = V none o + u * V (some (.inr j)) o →
      E (none, τ'') o + w.primePowerReduction P n (τ'' • u) * E (some (.inr j), τ'') o = w.primePowerReduction P n (τ'' • integerShift (Z o)) := by
    intro τ'' o h1 h2 h3
    rw [h1, h2, h3, smul_add, smul_mul', map_add, w.primePowerReduction_mul hP]
  have bound : ∀ τ'', prob (fun o => E (none, τ'') o + w.primePowerReduction P n (τ'' • u) * E (some (.inr j), τ'') o ≠
      w.primePowerReduction P n (τ'' • integerShift (Z o))) ≤ 2 * τ + τ' := by
    intro τ''
    calc _ ≤ τ + (τ + τ') := AuxiliaryTheory.PrimeCoordinates.TowerApproximation.event_measure_le_add_of_imp_or (hE.2 none τ'')
          (AuxiliaryTheory.PrimeCoordinates.TowerApproximation.prob_or_le_add (hE.2 (some (.inr j)) τ'') hProbLe4) (fun o h1 h23 => by
            simp only [not_not, not_or, ne_eq] at h1 h23 ⊢
            exact key τ'' o h1 h23.1 h23.2)
      _ = 2 * τ + τ' := by ring
  refine ⟨((w.primePowerReduction P n (component2 • u)).val : ℤ), by rw [Int.cast_natCast, ZMod.natCast_zmod_val], E', by convert hU, hEUnchanged, hM,
    hL, ?_, ?_, ?_⟩
  · have h0 : E' (none, component2) = E (none, component2) := hEUnchanged _ (Or.inr rfl)
    have h1 : E' (some (.inr j), component2) = E (some (.inr j), component2) := hEUnchanged _ (Or.inl (by simp))
    have hs : (((w.primePowerReduction P n (component2 • u)).val : ℤ) : ZMod ((P : ℕ) ^ n)) = w.primePowerReduction P n (component2 • u) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    simp only [pencilCombination, Option.elim, h0, h1, hs]
    exact bound component2
  · intro τ'' hτ
    simp only [hENoneUpdate τ'' hτ]
    exact bound τ''
  · intro γ hγ τ''
    rw [hEUnchanged (some γ, τ'') (Or.inl (by simp))]
    simp only [← hκ γ hγ]
    exact hE.2 (some γ) τ''

end ZeroEstimates.Field.Quantitative2
