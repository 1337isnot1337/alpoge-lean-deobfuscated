/- Reading edition
Bounds binomial matrix entries by 3^r and row transforms by 3^r times the total bound. It
records union and monotonicity bounds for probabilities and shows a bounded independent
shift wraps modulo N with probability ≤ b/N.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.OffsetEmbeddingComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

variable {Φ : Type} {r : ℕ}

theorem abs_binomialMatrix_le {r : ℕ} {u : ℤ} (hu : |u| ≤ 2) (i l : Fin (r + 1)) :
    |pascalShiftMatrix r u i l| ≤ 3 ^ r := by
  have h2 : (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) ≤ 3 ^ (l : ℕ) := by
    by_cases hIL : (i : ℕ) ≤ l
    · have hs := add_pow (2 : ℕ) 1 (l : ℕ)
      simp only [one_pow, mul_one, Nat.cast_id] at hs
      have hm : (l : ℕ) - i ∈ Finset.range ((l : ℕ) + 1) := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m => 2 ^ m * (l : ℕ).choose m) (fun _ _ => Nat.zero_le _) hm
      rw [Nat.choose_symm hIL] at this
      calc (l : ℕ).choose i * 2 ^ ((l : ℕ) - i) = 2 ^ ((l : ℕ) - i) * (l : ℕ).choose i := by ring
        _ ≤ _ := this
        _ = 3 ^ (l : ℕ) := by rw [← hs]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hIL)]
  have h3 : 3 ^ (l : ℕ) ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp l.isLt)
  simp only [pascalShiftMatrix]
  rw [abs_mul, abs_pow, Nat.abs_cast]
  calc ((l : ℕ).choose i : ℤ) * |u| ^ ((l : ℕ) - i) ≤ ((l : ℕ).choose i : ℤ) * 2 ^ ((l : ℕ) - i) := by
        gcongr
    _ ≤ 3 ^ r := by exact_mod_cast h2.trans h3

theorem abs_rowTransform_le {r : ℕ} (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2) (x : Fin (r + 1) → ℤ)
    (b : Fin (r + 1) → ℝ) (hx : ∀ l, 0 ≤ x l ∧ (x l : ℝ) ≤ b l) (l : Fin (r + 1)) :
    |(rowTransform v x l : ℝ)| ≤ 3 ^ r * ∑ l', b l' := by
  have hb : ∀ l', 0 ≤ b l' := fun l' => le_trans (by exact_mod_cast (hx l').1) (hx l').2
  cases v with
  | none =>
    simp only [rowTransform, Function.comp_apply]
    rw [abs_of_nonneg (by exact_mod_cast (hx _).1)]
    calc (x (Fin.rev l) : ℝ) ≤ b (Fin.rev l) := (hx _).2
      _ ≤ ∑ l', b l' := Finset.single_le_sum (fun l' _ => hb l') (Finset.mem_univ _)
      _ ≤ 3 ^ r * ∑ l', b l' :=
        le_mul_of_one_le_left (Finset.sum_nonneg fun l' _ => hb l') (one_le_pow₀ (by norm_num))
  | some u =>
    simp only [rowTransform, binomialMatrix, Matrix.mulVec, dotProduct]
    rw [Int.cast_sum]
    simp only [Int.cast_mul]
    calc |∑ l', ((pascalShiftMatrix r u l l' : ℤ) : ℝ) * x l'| ≤ ∑ l', |((pascalShiftMatrix r u l l' : ℤ) : ℝ) * x l'| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l', 3 ^ r * b l' := Finset.sum_le_sum fun l' _ => by
          rw [abs_mul, abs_of_nonneg (a := (x l' : ℝ)) (by exact_mod_cast (hx l').1)]
          have ht : |((pascalShiftMatrix r u l l' : ℤ) : ℝ)| ≤ 3 ^ r := by exact_mod_cast abs_binomialMatrix_le (hWitness u rfl) l l'
          exact mul_le_mul ht (hx l').2 (by exact_mod_cast (hx l').1) (by positivity)
      _ = 3 ^ r * ∑ l', b l' := by rw [Finset.mul_sum]

theorem transform_rows_add (v : IntegralProjectivePoint) (x y : Φ × Fin (r + 1) → ℤ) :
    transformRows v (x + y) = transformRows v x + transformRows v y := by
  funext p
  cases v <;> simp [transformRows, rowTransform, binomialMatrix, Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]

theorem prob_mono16 {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B :=
  measureReal_mono (fun ω hω => h ω hω)

theorem prob_exists_le_sum5 {ι : Type} [Fintype ι] (E : ι → SampleDomain → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  have h : {ω | ∃ i, E i ω} = ⋃ i ∈ (Finset.univ : Finset ι), {ω | E i ω} := by ext ω; simp
  unfold prob
  rw [h]
  exact measureReal_biUnion_finset_le _ _

theorem prob_or_le_add6 (A B : SampleDomain → Prop) : prob (fun ω => A ω ∨ B ω) ≤ prob A + prob B :=
  measureReal_union_le {ω | A ω} {ω | B ω}

theorem prob_wraps_le {N : ℕ} [NeZero N] {X : SampleDomain → ZMod N} {V : SampleDomain → ℤ} (hX : Uniform2 X) (hi : Indep X V) {b : ℝ}
    (hb : ∀ ω, |(V ω : ℝ)| ≤ b) :
    prob (fun ω => (((X ω + ((V ω : ℤ) : ZMod N)).val : ℕ) : ℤ) ≠ ((X ω).val : ℤ) + V ω) ≤ b / N :=
  AuxiliaryTheory.PrimeCoordinates.FiniteProbability.shift_wraparound_prob_le hX hi hb

end ZetaTheory.GradedFlag.OffsetEmbeddingComparison
