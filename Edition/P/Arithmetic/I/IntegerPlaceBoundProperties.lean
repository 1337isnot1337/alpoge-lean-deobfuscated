/- Reading edition
P.M32194 · Which side of the maximum gives the local bound?

For a positive integer N, w.bound N is the larger of w.norm N and its reciprocal.
At an infinite place the norm is N^m ≥ 1, with m = 1 for a real place and 2 for
a complex place. At a finite place the norm lies in (0,1], so the bound is its reciprocal
(source lines 11–29). This fixed choice at each place explains why the bound is
at least 1 and multiplicative on positive integers (lines 31–41).

At a finite place over the prime ideal 𝔭, write Q for the size of the residue field.
If 𝔭 occurs with exponent r in (N), the bound is Q^r. A bound different from 1
forces r ≥ 1, so its logarithm is at least w.logNorm2 = log Q (lines 48–65).
-/

module
public import P.Arithmetic.S.SmoothProperVarietiesAndHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.ProductFormulaProperties
open NumberField Module ArithmeticCore.Complete2

variable {F : Type} [Field F] [NumberField F]
private lemma finitePlace_natCast_le_one (v : FinitePlace F) (n : ℕ) : v (n : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  simpa using FinitePlace.norm_le_one F v.maximalIdeal (n : 𝓞 F)

private lemma finite_place_pnat_cast_pos (v : FinitePlace F) (N : ℕ+) : 0 < v ((N : ℕ) : F) :=
  FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr N.ne_zero)

private lemma bound_infinite_place (v : InfinitePlace F) (N : ℕ+) :
    IndexSet.bound (Sum.inl v : IndexSet F) N = ((N : ℕ) : ℝ) ^ v.mult := by
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) ^ v.mult :=
    one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  simp only [IndexSet.bound, IndexSet.norm, InfinitePlace.map_natCast]
  exact max_eq_left ((inv_le_one_of_one_le₀ h1).trans h1)

private lemma bound_finite_place (v : FinitePlace F) (N : ℕ+) :
    IndexSet.bound (Sum.inr v : IndexSet F) N = (v ((N : ℕ) : F))⁻¹ := by
  have h0 := finite_place_pnat_cast_pos v N
  have h1 := finitePlace_natCast_le_one v (N : ℕ)
  simp only [IndexSet.bound, IndexSet.norm]
  exact max_eq_right (h1.trans (one_le_inv₀ h0 |>.mpr h1))

theorem one_le_bound2 (w : IndexSet F) (N : ℕ+) : 1 ≤ w.bound N := by
  rcases w with v | v
  · rw [bound_infinite_place]
    exact one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr N.ne_zero)
  · rw [bound_finite_place]
    exact (one_le_inv₀ (finite_place_pnat_cast_pos v N)).mpr (finitePlace_natCast_le_one v _)

theorem bound_mul (w : IndexSet F) (N N' : ℕ+) : w.bound (N * N') = w.bound N * w.bound N' := by
  rcases w with v | v
  · simp only [bound_infinite_place, PNat.mul_coe, Nat.cast_mul, mul_pow]
  · simp only [bound_finite_place, PNat.mul_coe, Nat.cast_mul, map_mul, mul_inv]

theorem logNorm_nonneg (w : IndexSet F) : 0 ≤ w.logNorm2 := by
  rcases w with v | v
  · exact le_rfl
  · exact Real.log_natCast_nonneg _

theorem log_norm_le_log_bound_of_ne_one (w : IndexSet F) (N : ℕ+) (h : w.bound N ≠ 1) :
    w.logNorm2 ≤ Real.log (w.bound N) := by
  rcases w with v | v
  · exact Real.log_nonneg (one_le_bound2 _ N)
  · rw [bound_finite_place] at h ⊢
    have hN : ((N : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
    have key := FinitePlace.apply_mul_absNorm_pow_eq_one v hN
    simp only [map_natCast] at key
    set m := multiplicity v.maximalIdeal.asIdeal (Ideal.span {((N : ℕ) : 𝓞 F)})
    have hm : m ≠ 0 := by
      rintro hm
      rw [hm, pow_zero, mul_one] at key
      exact h (by rw [key, inv_one])
    have hinv : (v ((N : ℕ) : F))⁻¹ = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ m :=
      inv_eq_of_mul_eq_one_right key
    have hA : (1 : ℝ) ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by
      exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal).le
    rw [hinv]
    exact Real.log_le_log (by linarith) (le_self_pow₀ hA hm)
end ArithmeticCore.Complete2.ProductFormulaProperties
