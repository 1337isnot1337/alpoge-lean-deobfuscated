/- Reading edition
Shows that specialisation preserves polynomial evaluation and finite sums of products,
bounds evaluations at finite places, and represents ideal membership modulo the evaluation
kernel.
-/

module
public import P.Consequences.N.NumberFieldPlaceEstimates
public import P.Vojta.P.PairHeightConjectureReduction

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.LocalCodimensionTwoReduction
open NumberField MvPolynomial ArithmeticCore.V

section Point
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_eq_phi_of_mem3 {a : K} (ha : a ∈ z.A) : z.val a = z.φ ⟨a, ha⟩ := by
  simp [RationalPoint2.val, ha]

theorem mem_and_val_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_phi_of_mem3 z (z.A.add_mem ha hb), val_eq_phi_of_mem3 z ha, val_eq_phi_of_mem3 z hb, ← map_add]
  rfl

theorem mem_and_val_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_phi_of_mem3 z (z.A.mul_mem ha hb), val_eq_phi_of_mem3 z ha, val_eq_phi_of_mem3 z hb, ← map_mul]
  rfl

theorem val_sub4 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_phi_of_mem3 z (z.A.sub_mem ha hb), val_eq_phi_of_mem3 z ha, val_eq_phi_of_mem3 z hb, ← map_sub]
  rfl

theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem3 z z.A.one_mem, ← map_one z.φ]
  rfl

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem3 z z.A.zero_mem, ← map_zero z.φ]
  rfl

variable {k : Type} [Field k] [Algebra k K] {r : ℕ}

def baseFieldHom2 (hk : ∀ c : k, algebraMap k K c ∈ z.A) : k →+* F :=
  z.φ.comp ((algebraMap k K).codRestrict z.A hk)

variable {z} (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A)
include hk hy

theorem aeval_mem (p : MvPolynomial (Fin (r + 1)) k) : aeval y p ∈ z.A := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hk a
  | add p q hp hq => rw [map_add]; exact z.A.add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact z.A.mul_mem hp (hy l)

theorem val_aeval2 (p : MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y p) = eval₂ (baseFieldHom2 z hk) (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, eval₂_C, val_eq_phi_of_mem3 z (hk a)]
    rfl
  | add p q hp hq =>
    rw [map_add, mem_and_val_add z (aeval_mem hk hy p) (aeval_mem hk hy q), hp, hq, eval₂_add]
  | mul_X p l hp =>
    rw [map_mul, aeval_X, mem_and_val_mul z (aeval_mem hk hy p) (hy l), hp, eval₂_mul, eval₂_X]

theorem finite_place_scaled_val_aeval_le_one [NumberField F] (w : FinitePlace F) (R : ℕ) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : ∀ m, w ((R : F) * baseFieldHom2 z hk (p.coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (z.val (aeval y p)) ≤ 1 := by
  letI : Algebra k F := (baseFieldHom2 z hk).toAlgebra
  have h := SimultaneousNonintegrality.finite_place_mul_aeval_le_one w (R : F) p (fun l => z.val (y l)) hp hw
  rw [val_aeval2 hk hy, ← map_mul]
  exact h

theorem val_aeval_sum_mul {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    z.val (aeval y (∑ i, a i * τ i)) = ∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i)) := by
  rw [val_aeval2 hk hy, eval₂_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval₂_mul, val_aeval2 hk hy, val_aeval2 hk hy]

end Point

theorem exists_aeval_sum_mul_of_mem_sup_ker {k K : Type} [Field k] [Field K] [Algebra k K] {r : ℕ} {y : Fin (r + 1) → K}
    {ι' : Type} [Fintype ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {p : MvPolynomial (Fin (r + 1)) k}
    (hp : p ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval y : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) :
    ∃ a : ι' → MvPolynomial (Fin (r + 1)) k, aeval y p = aeval y (∑ i, a i * τ i) := by
  obtain ⟨q, hq, κ, hκ, rfl⟩ := Submodule.mem_sup.1 hp
  obtain ⟨a, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 hq
  exact ⟨a, by rw [map_add, RingHom.mem_ker.1 hκ, add_zero]⟩


end ArithmeticResults.LogCotangent2.LocalCodimensionTwoReduction
