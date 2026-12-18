/- Reading edition
Establishes multiplicative closure of regularity at chart primes and shifts chart elements
outside a prime without changing derivations to prove that the determinant matrix of
locally regular differentials is a logarithmic form.
-/

module
public import P.AdditionalResults.G.GeneralizedAbcAndLogarithmicPairBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.NoNumberFieldSpecialisation
open StatementData

namespace LogFormDeterminant

variable {P : Pair} {b : Fin (P.M + 1)} {q : PrimeSpectrum (P.chart2 b)}

theorem regularAt_of_mem_chart {y : P.K} (hy : y ∈ P.chart2 b) : P.RegularAt2 b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem regularAt_mul2 {y z : P.K} (hy : P.RegularAt2 b q y) (hz : P.RegularAt2 b q z) :
    P.RegularAt2 b q (y * z) := by
  obtain ⟨s, hs, hsy⟩ := hy
  obtain ⟨t, ht, htProp⟩ := hz
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have e : ((s * t : P.chart2 b) : P.K) * (y * z) = (s * y) * (t * z) := by push_cast; ring
  rw [e]
  exact mul_mem hsy htProp

theorem regularAt_prod {ι : Type*} (s : Finset ι) (f : ι → P.K) (hf : ∀ i ∈ s, P.RegularAt2 b q (f i)) :
    P.RegularAt2 b q (∏ i ∈ s, f i) :=
  Finset.prod_induction f _ (fun _ _ => regularAt_mul2) (regularAt_of_mem_chart (one_mem _)) hf

theorem exists_notMem_prime_same_deriv (x : P.chart2 b) :
    ∃ w : P.chart2 b, w ∉ q.asIdeal ∧ ∀ D : Derivation ℚ P.K P.K, D w = D x := by
  by_cases hx : x ∈ q.asIdeal
  · refine ⟨1 + x, fun h => ?_, fun D => by simp⟩
    have h1 : (1 : P.chart2 b) ∈ q.asIdeal := by simpa using q.asIdeal.sub_mem h hx
    exact (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top h1
  · exact ⟨x, hx, fun _ => rfl⟩

theorem unitOff_of_notMem_prime {w : P.chart2 b} (hw : w ∉ q.asIdeal) : P.UnitOff2 b q w := by
  have h0 : (w : P.K) ≠ 0 := fun h => hw (by rw [show w = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  refine ⟨h0, fun j => ⟨0, ?_, ⟨w, hw, ?_⟩⟩⟩
  · simpa using regularAt_of_mem_chart (q := q) w.2
  · rw [pow_zero, one_mul, mul_inv_cancel₀ h0]
    exact one_mem _

end LogFormDeterminant

open LogFormDeterminant in
theorem isLogForm_det_of_local_regular (P : Pair) (h : Fin P.n → Derivation ℚ P.K P.K → P.K)
    (hloc : ∀ b (q : PrimeSpectrum (P.chart2 b)) i, ∃ (t : ℕ) (R s : Fin t → P.K),
      (∀ a, P.RegularAt2 b q (R a)) ∧ (∀ a, s a ∈ P.chart2 b) ∧ ∀ D, h i D = ∑ a, R a * D (s a)) :
    P.IsLogForm2 1 0 (Matrix.of fun i j => h i (P.basisOfQDerivations j)).det := by
  intro b q
  choose t R s hR hs hD using hloc b q
  choose w hw hwMem using fun i a => exists_notMem_prime_same_deriv (q := q) (⟨s i a, hs i a⟩ : P.chart2 b)
  have h0 : ∀ i a, (w i a : P.K) ≠ 0 := fun i a h =>
    hw i a (by rw [show w i a = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  let c : (i : Fin P.n) → Fin (t i) → P.K := fun i a => R i a * w i a
  let l : (i : Fin P.n) → Fin (t i) → Fin P.n → P.K := fun i a j => P.basisOfQDerivations j (w i a) / w i a
  have hEntriesExpand : (fun i j => h i (P.basisOfQDerivations j)) = fun i => ∑ a, c i a • l i a := by
    funext i j
    rw [hD, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, c, l]
    rw [← hwMem i a, mul_assoc, mul_div_cancel₀ _ (h0 i a)]
  have hDetExpand : (Matrix.of fun i j => h i (P.basisOfQDerivations j)).det =
      ∑ τ : (i : Fin P.n) → Fin (t i), (∏ i, c i (τ i)) * P.logJacobian2 fun i => (w i (τ i) : P.K) := by
    change (Matrix.detRowAlternating (n := Fin P.n) (R := P.K)).toMultilinearMap (fun i j => h i (P.basisOfQDerivations j)) = _
    rw [hEntriesExpand, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    rfl
  let e := Fintype.equivFin ((i : Fin P.n) → Fin (t i))
  refine ⟨_, fun a => ∏ i, c i (e.symm a i), fun a _ i => (w i (e.symm a i) : P.K), fun a => ?_,
    fun a _ i => unitOff_of_notMem_prime (hw _ _), ?_⟩
  · exact regularAt_prod _ _ fun i _ => regularAt_mul2 (hR i _) (regularAt_of_mem_chart (w i _).2)
  · rw [pow_zero, div_one, hDetExpand, ← e.symm.sum_comp]
    simp

end ArithmeticResults.LogCotangent2.NoNumberFieldSpecialisation
