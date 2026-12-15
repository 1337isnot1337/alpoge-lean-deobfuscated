/- Reading edition
Defines size through a bounded integer polynomial numerator after clearing a denominator
power and derives bounds for subtraction, multiplication, finite sums and determinants.
-/

module
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.FormalSize
open MvPolynomial ArithmeticCore.V.Vojta

variable {ι T F : Type} [Field F] {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}

variable (w J) in
def Sized2 (N b : ℕ) (f : MvPowerSeries T F) : Prop :=
  ∃ A : MvPolynomial ι ℤ, Bounded2 b A ∧ f * aeval w J ^ N = aeval w A

theorem Sized2.mono {N b b' : ℕ} {f : MvPowerSeries T F} (h : Sized2 w J N b f) (hb : b ≤ b') :
    Sized2 w J N b' f := by
  obtain ⟨A, hA, he⟩ := h
  exact ⟨A, Bounded2.mono hb hA, he⟩

theorem sized_aeval_of_bounded {b : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 b P) :
    Sized2 w J 0 b (aeval w P) :=
  ⟨P, hP, by simp⟩

theorem Sized2.sub2 {N b : ℕ} {f f' : MvPowerSeries T F} (h : Sized2 w J N b f)
    (h' : Sized2 w J N b f') : Sized2 w J N (b + 1) (f - f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', hFactor52⟩ := h'
  exact ⟨A - A', Bounded2.sub2 hA hA', by rw [sub_mul, he, hFactor52, map_sub]⟩

theorem Sized2.mul {N N' b b' : ℕ} {f f' : MvPowerSeries T F} (h : Sized2 w J N b f)
    (h' : Sized2 w J N' b' f') : Sized2 w J (N + N') (b + b') (f * f') := by
  obtain ⟨A, hA, he⟩ := h
  obtain ⟨A', hA', hFactor52⟩ := h'
  refine ⟨A * A', Bounded2.mul hA hA', ?_⟩
  rw [map_mul, ← he, ← hFactor52, pow_add]
  ring

theorem Sized2.sum2 {κ : Type} {N b : ℕ} (s : Finset κ) {f : κ → MvPowerSeries T F}
    (h : ∀ i ∈ s, Sized2 w J N b (f i)) : Sized2 w J N (b + s.card) (∑ i ∈ s, f i) := by
  classical
  choose A hA using h
  let B : κ → MvPolynomial ι ℤ := fun i ↦ if hi : i ∈ s then A i hi else 0
  have hB : ∀ i (hi : i ∈ s), B i = A i hi := fun i hi ↦ by simp [B, hi]
  refine ⟨∑ i ∈ s, B i, Bounded2.sum2 s B fun i hi ↦ ?_, ?_⟩
  · rw [hB i hi]
    exact (hA i hi).1
  · rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hB i hi]
    exact (hA i hi).2

theorem Sized2.det {κ : Type} [Fintype κ] [DecidableEq κ] {N b : ℕ}
    {M : Matrix κ κ (MvPowerSeries T F)} (h : ∀ i j, Sized2 w J N b (M i j)) :
    Sized2 w J (Fintype.card κ * N) (Fintype.card κ * (b + Fintype.card κ)) M.det := by
  choose A hA using h
  refine ⟨(Matrix.of A).det, Bounded2.det (Matrix.of A) fun i j ↦ (hA i j).1, ?_⟩
  have hM : aeval w J ^ N • M =
      (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] MvPowerSeries T F).mapMatrix (Matrix.of A) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, smul_eq_mul, AlgHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, mul_comm]
    exact (hA i j).2
  rw [AlgHom.map_det, ← hM, Matrix.det_smul]
  ring

end ArithmeticResults.GeneratedCotangent2.FormalSize
