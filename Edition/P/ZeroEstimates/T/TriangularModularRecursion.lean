/- Reading edition
Constructs a triangular additive transformation of modular tuples, proves it preserves
nondegeneracy using an explicit inverse, and relates its recursion to integer lifts.
-/

module
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

open scoped BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable (n k m : ℕ) (a c : ℤ)

def backwardRec (g : Fin (n + 1) → ZMod m) : ℕ → ZMod m
  | 0 => (c : ZMod m) * g (Fin.last n)
  | d + 1 => g ⟨n - (d + 1), by omega⟩ + (a : ZMod m) * backwardRec g d

def degree_blockSum_ge (g : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if (j : ℕ) ≤ k ∨ (j : ℕ) = n then g j else backwardRec n m a c g (n - j)

def undoTriangularRec (e : Fin (n + 1) → ZMod m) : Fin (n + 1) → ZMod m := fun j =>
  if h : (j : ℕ) ≤ k ∨ (j : ℕ) = n then e j else
    e j - (a : ZMod m) * (if (j : ℕ) + 1 = n then (c : ZMod m) * e (Fin.last n) else
      e ⟨(j : ℕ) + 1, by have := j.isLt; omega⟩)

variable {n k m a c}

theorem backwardRec_step (g : Fin (n + 1) → ZMod m) {j : ℕ} (hj : j < n) :
    backwardRec n m a c g (n - j) = g ⟨j, by omega⟩ + (a : ZMod m) * backwardRec n m a c g (n - j - 1) := by
  obtain ⟨d, hd⟩ : ∃ d, n - j = d + 1 := ⟨n - j - 1, by omega⟩
  rw [hd, backwardRec, show d + 1 - 1 = d by omega]
  congr 2
  exact Fin.ext (by simp only; omega)

theorem backwardRec_add (g h : Fin (n + 1) → ZMod m) (d : ℕ) :
    backwardRec n m a c (g + h) d = backwardRec n m a c g d + backwardRec n m a c h d := by
  induction d with
  | zero => simp [backwardRec, mul_add]
  | succ d ih => simp only [backwardRec, Pi.add_apply, ih]; ring

theorem backwardRec_zero (d : ℕ) : backwardRec n m a c 0 d = 0 := by
  induction d with
  | zero => simp [backwardRec]
  | succ d ih => simp [backwardRec, ih]

theorem undoTriangularRec_leftInverse (g : Fin (n + 1) → ZMod m) : undoTriangularRec n k m a c (degree_blockSum_ge n k m a c g) = g := by
  funext j
  have hjl := j.isLt
  by_cases h : (j : ℕ) ≤ k ∨ (j : ℕ) = n
  · simp [undoTriangularRec, degree_blockSum_ge, h]
  · have hjn : (j : ℕ) < n := by omega
    have hlast : degree_blockSum_ge n k m a c g (Fin.last n) = g (Fin.last n) := by simp [degree_blockSum_ge]
    simp only [undoTriangularRec, h, dite_false, hlast]
    simp only [degree_blockSum_ge, h, if_false]
    rw [backwardRec_step g hjn]
    by_cases h1 : (j : ℕ) + 1 = n
    · rw [if_pos h1, show n - (j : ℕ) - 1 = 0 by omega, backwardRec]
      simp
    · rw [if_neg h1]
      have h2 : ¬ ((j : ℕ) + 1 ≤ k ∨ (j : ℕ) + 1 = n) := by omega
      simp only [h2, if_false, show n - ((j : ℕ) + 1) = n - (j : ℕ) - 1 by omega]
      simp

def triangularRecHom : (Fin (n + 1) → ZMod m) →+ (Fin (n + 1) → ZMod m) where
  toFun := degree_blockSum_ge n k m a c
  map_zero' := by funext j; simp [degree_blockSum_ge, backwardRec_zero]
  map_add' g h := by funext j; simp only [degree_blockSum_ge, Pi.add_apply]; split_ifs <;> simp [backwardRec_add]

theorem triangularRec_surjective [NeZero m] : Function.Surjective (degree_blockSum_ge n k m a c) :=
  Finite.injective_iff_surjective.mp (Function.LeftInverse.injective (undoTriangularRec_leftInverse (k := k) (a := a) (c := c)))

theorem nondegenerate_triangularRec [NeZero m] {G : SampleDomain → (Fin (n + 1) → ZMod m)} (hG : Uniform2 G) :
    Uniform2 (fun ω => degree_blockSum_ge n k m a c (G ω)) :=
  Uniform2.comp hG (uniform_fibers_surjective_add_hom (triangularRecHom (n := n) (k := k) (m := m) (a := a) (c := c)) triangularRec_surjective)

theorem backwardRec_eq_intCast (g : Fin (n + 1) → ZMod m) (ℓ H : ℕ → ℤ)
    (htop : g (Fin.last n) = (H n : ZMod m))
    (hg : ∀ i (hi : i < n), k < i → g ⟨i, by omega⟩ = (ℓ i : ZMod m))
    (hH : ∀ j, k < j → j < n → H j = ℓ j + a * (if j + 1 = n then c * H n else H (j + 1)))
    {j : ℕ} (hkj : k < j) (hjn : j < n) : backwardRec n m a c g (n - j) = (H j : ZMod m) := by
  have key : ∀ t j, j + t + 1 = n → k < j → backwardRec n m a c g (n - j) = (H j : ZMod m) := by
    intro t
    induction t with
    | zero =>
      intro j hj hkj
      rw [backwardRec_step g (by omega), hg j (by omega) hkj, show n - j - 1 = 0 by omega, backwardRec, htop,
        hH j hkj (by omega), if_pos (by omega)]
      push_cast
      ring
    | succ t ih =>
      intro j hj hkj
      rw [backwardRec_step g (by omega), hg j (by omega) hkj, show n - j - 1 = n - (j + 1) by omega,
        ih (j + 1) (by omega) (by omega), hH j hkj (by omega), if_neg (by omega)]
      push_cast
      ring
  exact key (n - j - 1) j (by omega) hkj

theorem measure_finset_exists_le_sum {ι : Type} (s : Finset ι) (A : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, prob (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [FiniteProbability.prob_eq_zero_of_impossible fun ω h => by simp at h]
    simp
  | @insert b s hb ih =>
    rw [Finset.sum_insert hb]
    refine le_trans (FiniteProbability.event_measure_le_add_of_imp_or (B := A b) (C := fun ω => ∃ i ∈ s, A i ω) fun ω hB hC h => ?_)
      (add_le_add le_rfl ih)
    obtain ⟨i, hi, hA⟩ := h
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hB hA
    · exact hC ⟨i, hi, hA⟩
end ZeroEstimates
