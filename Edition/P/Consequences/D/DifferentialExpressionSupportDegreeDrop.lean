/- Reading edition
Tracks polynomial degrees through formal power series operations to show that the
differential expression lowers the coefficient degree bound from m − 1 to m − 2.
-/

module
public import P.Consequences.F.FormalSchwarzianCoefficientVariation

@[expose] public section

namespace ArithmeticResults

open PowerSeries

private def CoeffDegreeBound (p : (Polynomial ℚ)⟦X⟧) (e : ℤ) : Prop :=
  ∀ m i : ℕ, (m : ℤ) + e < i → (coeff m p).coeff i = 0

private lemma CoeffDegreeBound.mono {p : (Polynomial ℚ)⟦X⟧} {e f : ℤ} (hp : CoeffDegreeBound p e) (h : e ≤ f) :
    CoeffDegreeBound p f :=
  fun m i hi => hp m i (by omega)

private lemma CoeffDegreeBound.add {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : CoeffDegreeBound p e) (hq : CoeffDegreeBound q e) :
    CoeffDegreeBound (p + q) e := by
  intro m i hi
  rw [map_add, Polynomial.coeff_add, hp m i hi, hq m i hi, add_zero]

private lemma CoeffDegreeBound.sub2 {p q : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : CoeffDegreeBound p e) (hq : CoeffDegreeBound q e) :
    CoeffDegreeBound (p - q) e := by
  intro m i hi
  rw [map_sub, Polynomial.coeff_sub, hp m i hi, hq m i hi, sub_zero]

private lemma CoeffDegreeBound.mul {p q : (Polynomial ℚ)⟦X⟧} {e f g : ℤ} (hp : CoeffDegreeBound p e) (hq : CoeffDegreeBound q f)
    (h : e + f ≤ g) : CoeffDegreeBound (p * q) g := by
  intro m i hi
  rw [coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun y hy => ?_
  have hy' := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
  by_cases h1 : (x.1 : ℤ) + e < y.1
  · rw [hp _ _ h1, zero_mul]
  · rw [hq x.2 y.2 (by omega), mul_zero]

private lemma CoeffDegreeBound.one2 : CoeffDegreeBound 1 0 := by
  intro m i hi
  rw [coeff_one]
  split_ifs
  · exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma CoeffDegreeBound.pow {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : CoeffDegreeBound p e) (n : ℕ) {g : ℤ}
    (h : (n : ℤ) * e ≤ g) : CoeffDegreeBound (p ^ n) g := by
  induction n generalizing g with
  | zero => exact CoeffDegreeBound.one2.mono (by simpa using h)
  | succ n ih =>
    rw [pow_succ]
    exact (ih le_rfl).mul hp (by push_cast at h ⊢; linarith)

private lemma CoeffDegreeBound.C_C (q : ℚ) : CoeffDegreeBound (C (Polynomial.C q)) 0 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_C, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma CoeffDegreeBound.C_X : CoeffDegreeBound (C (Polynomial.X : Polynomial ℚ)) 1 := by
  intro m i hi
  rw [coeff_C]
  split_ifs
  · rw [Polynomial.coeff_X, ite_eq_right_iff.2 fun h => absurd h (by omega)]
  · rfl

private lemma CoeffDegreeBound.X : CoeffDegreeBound (X : (Polynomial ℚ)⟦X⟧) (-1) := by
  intro m i hi
  rw [coeff_X]
  split_ifs with hm
  · subst hm
    exact Polynomial.coeff_one.trans (ite_eq_right_iff.2 fun h => absurd h (by omega))
  · rfl

private lemma CoeffDegreeBound.derivative2 {p : (Polynomial ℚ)⟦X⟧} {e : ℤ} (hp : CoeffDegreeBound p e) :
    CoeffDegreeBound (d⁄dX p) (e + 1) := by
  intro m i hi
  rw [coeff_derivative]
  have hc : ((m : Polynomial ℚ) + 1) = Polynomial.C ((m : ℚ) + 1) := by simp
  rw [hc, Polynomial.coeff_mul_C, hp (m + 1) i (by push_cast; omega), zero_mul]

private lemma CoeffDegreeBound.ofNat2 (k : ℕ) [k.AtLeastTwo] :
    CoeffDegreeBound (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) 0 := by
  have h : (OfNat.ofNat k : (Polynomial ℚ)⟦X⟧) = C (Polynomial.C (OfNat.ofNat k : ℚ)) := by
    rw [map_ofNat Polynomial.C k, map_ofNat C k]
  rw [h]
  exact CoeffDegreeBound.C_C _

theorem differential_expr_coeff_vanishes {s r₁ r₀ : ℚ} {ψ : (Polynomial ℚ)⟦X⟧}
    (hψ : ∀ m i, m ≤ i → (coeff m ψ).coeff i = 0) :
    ∀ m i, m ≤ i + 1 → (coeff m (schwarzianResidual2 (Polynomial.C s) (Polynomial.C r₁)
      (Polynomial.C r₀) Polynomial.X ψ)).coeff i = 0 := by
  have h0 : CoeffDegreeBound ψ (-1) := fun m i hi => hψ m i (by omega)
  have h1 := h0.derivative2
  have h2 := h1.derivative2
  have h3 := h2.derivative2
  have hXs : CoeffDegreeBound (X + C (Polynomial.C s)) 0 :=
    (CoeffDegreeBound.X.mono (by norm_num)).add (CoeffDegreeBound.C_C s)
  have hB : CoeffDegreeBound (X ^ 2 * (X + C (Polynomial.C s)) ^ 2) (-2) :=
    (CoeffDegreeBound.X.pow 2 le_rfl).mul (hXs.pow 2 le_rfl) (by norm_num)
  have hu : CoeffDegreeBound (C Polynomial.X * ψ) 0 := CoeffDegreeBound.C_X.mul h0 (by norm_num)
  have hY : CoeffDegreeBound (ψ ^ 2 * (C Polynomial.X * ψ + C (Polynomial.C s)) ^ 2) (-2) :=
    (h0.pow 2 le_rfl).mul ((hu.add (CoeffDegreeBound.C_C s)).pow 2 le_rfl) (by norm_num)
  have hA : CoeffDegreeBound (2 * d⁄dX ψ * d⁄dX (d⁄dX (d⁄dX ψ)) - 3 * d⁄dX (d⁄dX ψ) ^ 2) 2 :=
    ((((CoeffDegreeBound.ofNat2 2).mul h1 (g := 0) (by norm_num)).mul h3 (by norm_num))).sub2
      ((CoeffDegreeBound.ofNat2 3).mul (h2.pow 2 le_rfl) (by norm_num))
  have hR : CoeffDegreeBound ((C Polynomial.X * ψ) ^ 2 + C (Polynomial.C r₁) * (C Polynomial.X * ψ) +
      C (Polynomial.C r₀)) 0 :=
    ((hu.pow 2 (g := 0) (by norm_num)).add
      ((CoeffDegreeBound.C_C r₁).mul hu (g := 0) (by norm_num))).add (CoeffDegreeBound.C_C r₀)
  have hR' : CoeffDegreeBound (X ^ 2 + C (Polynomial.C r₁) * X + C (Polynomial.C r₀)) 0 :=
    (((CoeffDegreeBound.X.pow 2 (g := 0) (by norm_num)).add
      ((CoeffDegreeBound.C_C r₁).mul CoeffDegreeBound.X (g := 0) (by norm_num))).add
      (CoeffDegreeBound.C_C r₀))
  have hD : CoeffDegreeBound (schwarzianResidual2 (Polynomial.C s) (Polynomial.C r₁) (Polynomial.C r₀)
      Polynomial.X ψ) (-2) := by
    unfold schwarzianResidual2
    refine ((hA.mul hB (g := 0) (by norm_num)).mul hY (g := -2) (by norm_num)).add
      (((h1.pow 4 (g := 0) (by norm_num)).mul hR (g := 0) (by norm_num)).mul hB
        (by norm_num)) |>.sub2 ?_
    exact ((h1.pow 2 (g := 0) (by norm_num)).mul hR' (g := 0) (by norm_num)).mul hY
      (by norm_num)
  intro m i hi
  exact hD m i (by omega)

end ArithmeticResults
