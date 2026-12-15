/- Reading edition
Studies cone points built from two decreasing profiles, proving invariance under row
operations and swaps, closure of decreasing profiles under scaling and averaging, and that
half sums of swapped pairs equal the averaged pair.
-/

module
public import P.AuxiliaryBounds.E.EntropyBoundsForConePerturbations
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.S.ShiftIncrementCommutation
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
namespace TwoProfileCone

def averageProfile (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 := fun i μ => (a i μ + c i μ) / 2

theorem isDecreasingProfile_smul5 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) : IsDecreasingProfile n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hB m μ
  · simp only [Pi.smul_apply, smul_eq_mul]
    gcongr
    exact hd m μ
  · simp [hz m hm']

theorem isDecreasingProfile_average {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) :
    IsDecreasingProfile n (averageProfile a c) := by
  obtain ⟨ham, ⟨A, hA⟩, had, haz⟩ := ha
  obtain ⟨hcm, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ((ham m).add (hcm m)).div_const 2, ⟨(A + C) / 2, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold averageProfile
    gcongr
    · exact hA m μ
    · exact hC m μ
  · unfold averageProfile
    gcongr
    · exact had m μ
    · exact hcd m μ
  · funext μ
    simp [averageProfile, haz m hm, hcz m hm]

section Setup2
variable (w : Setup2) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

private theorem coneSum_eq_shift {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)) :
    w.coneSum2 P n a E = (w.core P).shiftIncrement (Cone.coneSum2 (w.sys P hP) n a fun o α => E α o) := by
  unfold Setup2.coneSum2 Cone.coneSum2 Setup2.cone2
  simp only [dif_pos hP]
  rw [shift_increment_finset_box_sum]

theorem conePoint_row_operation_invariant {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    (hca : ∀ m μ, c m μ ≤ a m μ) {E₀ E₁ : SampleDomain → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 fun o α => ![E₀, E₁] α o)
    (β : (ZMod ((P : ℕ) ^ n))ˣ) (χ : ZMod ((P : ℕ) ^ n)) :
    w.coneSum2 P n ![a, c] ![E₀, fun o => (β : ZMod ((P : ℕ) ^ n)) * E₁ o + χ * E₀ o] = w.coneSum2 P n ![a, c] ![E₀, E₁] := by
  rw [coneSum_eq_shift w hP, coneSum_eq_shift w hP]
  congr 1
  have hA : ∀ α, IsDecreasingProfile n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have key := Cone.cone_update_eq2 (w.sys P hP) hA (α := 1) (γ := 0) (by decide) 0
    (fun m μ _ => by simpa using hca m μ) β χ hE
  convert key using 2
  funext o α
  fin_cases α <;> simp [Function.update]

theorem conePoint_swap (a c : ℕ → ℝ → ℝ≥0) (F₀ F₁ : SampleDomain → ZMod ((P : ℕ) ^ n)) :
    w.coneSum2 P n ![a, c] ![F₀, F₁] = w.coneSum2 P n ![c, a] ![F₁, F₀] := by
  unfold Setup2.coneSum2
  rw [cone_sum_fin_two, cone_sum_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  exact box_comm _ _

theorem half_sum_swap_eq_average {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c) {F : Fin 2 → SampleDomain → ZMod ((P : ℕ) ^ n)}
    (hF : Uniform2 fun o α => F α o) :
    (1 / 2 : ℝ≥0) • w.coneSum2 P n ![a, c] F ⊞₂ (1 / 2 : ℝ≥0) • w.coneSum2 P n ![c, a] F =
      w.coneSum2 P n ![averageProfile a c, averageProfile a c] F := by
  have hA : ∀ α, IsDecreasingProfile n (![a, c] α) := by
    intro α; fin_cases α
    · exact ha
    · exact hc
  have hB : ∀ α, IsDecreasingProfile n (![c, a] α) := by
    intro α; fin_cases α
    · exact hc
    · exact ha
  rw [coneSum_eq_shift w hP, coneSum_eq_shift w hP, coneSum_eq_shift w hP, ← Core.shift_increment_smul, ← Core.shift_increment_smul, ← Core.shift_increment_box,
    ← Cone.cone_sum_smul (w.sys P hP) hA _ hF, ← Cone.cone_sum_smul (w.sys P hP) hB _ hF]
  have e1 := Cone.dimScaleRel (w.sys P hP) (A := (1 / 2 : ℝ≥0) • ![a, c]) (B := (1 / 2 : ℝ≥0) • ![c, a])
    (fun α => isDecreasingProfile_smul5 (hA α) _) (fun α => isDecreasingProfile_smul5 (hB α) _) hF
  rw [← e1]
  congr 2
  funext α i μ
  fin_cases α <;> simp [averageProfile] <;> ring

end Setup2

theorem bounds_rename {σ : Type} [Fintype σ] [DecidableEq σ] {m : ℕ} [NeZero m] {τ : ℝ} {E : σ → SampleDomain → ZMod m}
    {V : σ → SampleDomain → ℤ} (h : Bounds5 τ E V) (hV : ∀ α, Loc (V α)) (g : RenamingGroup) :
    Bounds5 τ (fun α => rename2 g (E α)) (fun α => rename2 g (V α)) := by
  refine ⟨?_, fun α => ?_⟩
  · exact h.1.rename2 g
  · have hloc : Loc fun o => E α o ≠ project2 m (V α) o :=
      ((h.1.1.comp fun x => x α).pair2 ((hV α).comp fun v => (v : ZMod m))).comp fun p => p.1 ≠ p.2
    have := prob_rename g hloc
    calc prob (fun o => rename2 g (E α) o ≠ project2 m (rename2 g (V α)) o) = prob (rename2 g fun o => E α o ≠ project2 m (V α) o) := rfl
      _ = prob (fun o => E α o ≠ project2 m (V α) o) := this
      _ ≤ τ := h.2 α

end TwoProfileCone
end ZeroEstimates
