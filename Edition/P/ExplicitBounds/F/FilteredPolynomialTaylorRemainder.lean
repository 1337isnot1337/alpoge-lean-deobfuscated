/- Reading edition
Uses monomial induction and additivity to bound polynomial evaluations and first-order
Taylor remainders in a monotone filtration in terms of total degree.
-/

import Q.AdditionalResults.W.WittAuxiliaryPolynomialSetup

noncomputable section

namespace ArithBounds

open MvPolynomial WittAuxiliary

variable {Λ W σ : Type} [CommRing Λ] [CommRing W] [Fintype σ]

private def firstOrderRemainder (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

private def TaylorFiltrationBounds (c : Λ →+* W) (Ψ : Filtration2 W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) : Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    firstOrderRemainder c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : Filtration2 W} {κ δ : ℕ} {a h : σ → W}

private theorem TaylorFiltrationBounds.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : TaylorFiltrationBounds c Ψ κ δ a h d P) (hQ : TaylorFiltrationBounds c Ψ κ δ a h d Q) :
    TaylorFiltrationBounds c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

private theorem TaylorFiltrationBounds.zero5 (d : ℕ) : TaylorFiltrationBounds c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

private theorem TaylorFiltrationBounds.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e)
    {P : MvPolynomial σ Λ} (hP : TaylorFiltrationBounds c Ψ κ δ a h d P) :
    TaylorFiltrationBounds c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := by gcongr
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

private theorem taylor_filtration_bounds_const (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    TaylorFiltrationBounds c Ψ κ δ a h 0 (C r) :=
  ⟨by simpa using hc r, fun k => by simp, by simp [firstOrderRemainder]⟩

private theorem TaylorFiltrationBounds.X_mul (hΨ : Monotone Ψ.F)
    (hMem33 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) {d : ℕ} {Q : MvPolynomial σ Λ}
    (hQ : TaylorFiltrationBounds c Ψ κ δ a h d Q) (i : σ) :
    TaylorFiltrationBounds c Ψ κ δ a h (d + 1) (X i * Q) := by
  classical
  obtain ⟨hE, hD, hR⟩ := hQ
  obtain ⟨ha, hhi⟩ := hMem33 i
  have up {x : W} {m n : ℤ} (hx : x ∈ Ψ.F m) (hmn : m ≤ n) : x ∈ Ψ.F n := hΨ hmn hx
  have hderiv k : eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_mul,
      eval₂_X, add_comm]
    by_cases hki : k = i <;> simp [hki, Ne.symm]
  have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
      eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
    simp only [hderiv, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Finset.mul_sum, mul_assoc]
  have hMulXExpansion : firstOrderRemainder c a h (X i * Q) =
      (a i + h i) * firstOrderRemainder c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
    simp only [firstOrderRemainder, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsum, eval₂_mul, eval₂_X,
      Pi.add_apply]
    ring
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · rw [hMulXExpansion]
    refine add_mem (up (Ψ.mul (add_mem ha (up hhi (by linarith))) hR) (by push_cast; linarith)) ?_
    exact up (Ψ.mul hhi (sum_mem fun k _ => Ψ.mul (hD k) (hMem33 k).2)) (by push_cast; linarith)

private theorem taylor_filtration_bounds_monomial (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (hMem33 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    TaylorFiltrationBounds c Ψ κ δ a h m.degree (monomial m r) := by
  induction m using Finsupp.induction with
  | zero => simpa [← C_apply] using taylor_filtration_bounds_const hc r
  | single_add i b f _ hb ih =>
    clear hb
    rw [monomial_single_add, map_add, Finsupp.degree_single, add_comm b]
    induction b with
    | zero => simpa using ih
    | succ b ihb => simpa [pow_succ', mul_assoc, ← add_assoc] using ihb.X_mul hΨ hMem33 i

theorem filtered_eval_and_taylor_remainder {Λ W σ : Type} [CommRing Λ] [CommRing W] [Fintype σ]
    (c : Λ →+* W) (Ψ : Filtration2 W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ)
    (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0) (hMem33 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    (hP : P.totalDegree ≤ g) :
    eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
      eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈
        Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ)) := by
  have hP' : TaylorFiltrationBounds c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ _ (fun _ _ => TaylorFiltrationBounds.add) (.zero5 g) fun m hm => ?_
    exact (taylor_filtration_bounds_monomial hΨ hc hMem33 m _).mono hΨ ((le_totalDegree hm).trans hP)
  exact ⟨by exact_mod_cast hP'.1, by exact_mod_cast hP'.2.2⟩

end ArithBounds
