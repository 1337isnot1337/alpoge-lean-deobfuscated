/- Reading edition
Derives probability bounds for unions and exact probabilities for modular value intervals
by counting representatives and residue classes.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ZeroEstimates.ModularSampling
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

theorem prob_mono11 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B :=
  measureReal_mono fun ω hω => h ω hω

theorem prob_or_le_add2 (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem prob_or_eq_add_of_disjoint {A B : SampleDomain → Prop} (hB : Loc B) (h : ∀ ω, A ω → ¬ B ω) :
    prob (fun ω => A ω ∨ B ω) = prob A + prob B :=
  measureReal_union (Set.disjoint_left.2 fun ω ha hb => h ω ha hb) (measurableSet_of_loc hB)

theorem card_filter_zmod_val_eq_range {r : ℕ} [NeZero r] (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : ZMod r => P x.val).card = ((Finset.range r).filter P).card := by
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    simp [Finset.mem_filter, ZMod.val_lt, hx]
  · intro x _ y _ h
    exact ZMod.val_injective r h
  · intro v hWitness
    simp only [Finset.mem_filter, Finset.mem_range] at hWitness
    exact ⟨(v : ZMod r), by simp [ZMod.val_cast_of_lt hWitness.1, hWitness.2], ZMod.val_cast_of_lt hWitness.1⟩

theorem prob_val_eq_card_div {r : ℕ} [NeZero r] {X : SampleDomain → ZMod r} (hX : Uniform2 X) (P : ℕ → Prop) [DecidablePred P] :
    prob (fun ω => P (X ω).val) = ((Finset.range r).filter P).card / r := by
  rw [prob_uniform_pred hX (fun x => P x.val), FiniteEntropy.prob, ZMod.card]
  congr 2
  convert card_filter_zmod_val_eq_range (r := r) P using 2
  ext x
  simp

theorem prob_val_lt {r t : ℕ} [NeZero r] {X : SampleDomain → ZMod r} (hX : Uniform2 X) (ht : t ≤ r) :
    prob (fun ω => (X ω).val < t) = t / r := by
  rw [prob_val_eq_card_div hX (· < t)]
  congr 2
  rw [show (Finset.range r).filter (· < t) = Finset.range t by ext v; simp; omega, Finset.card_range]

theorem prob_le_val {r t : ℕ} [NeZero r] {X : SampleDomain → ZMod r} (hX : Uniform2 X) (ht : t ≤ r) :
    prob (fun ω => t ≤ (X ω).val) = (r - t : ℕ) / r := by
  rw [prob_val_eq_card_div hX (t ≤ ·)]
  congr 2
  rw [show (Finset.range r).filter (t ≤ ·) = Finset.Ico t r by ext v; simp; omega, Nat.card_Ico]

theorem card_filter_mod_eq {s u v₀ : ℕ} (hv₀ : v₀ < s) :
    ((Finset.range (s * u)).filter fun v => v % s = v₀).card = u := by
  have key : (Finset.range u).card = ((Finset.range (s * u)).filter fun v => v % s = v₀).card := by
    refine Finset.card_bij (fun i _ => v₀ + s * i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_range] at hi
      have h2 : s * (i + 1) ≤ s * u := Nat.mul_le_mul_left s hi
      simp only [Finset.mem_filter, Finset.mem_range, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv₀, and_true]
      linarith [Nat.mul_succ s i]
    · intro i _ j _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < s) (Nat.add_left_cancel h)
    · intro v hWitness
      simp only [Finset.mem_filter, Finset.mem_range] at hWitness
      refine ⟨v / s, Finset.mem_range.2 (Nat.div_lt_of_lt_mul hWitness.1), ?_⟩
      rw [← hWitness.2]
      exact Nat.mod_add_div v s
  rw [← key, Finset.card_range]

theorem nat_div_le_div_of_mul_le_mul {x y m b : ℕ} (hy : 0 < y) (hb : 0 < b) (h : x * b ≤ m * y) :
    (x : ℝ) / y ≤ m / b := by
  rw [div_le_div_iff₀ (by exact_mod_cast hy) (by exact_mod_cast hb)]
  exact_mod_cast h

end ZeroEstimates.ModularSampling
