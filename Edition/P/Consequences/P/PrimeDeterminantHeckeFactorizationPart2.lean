/- Reading edition
Factors every two-dimensional integer matrix of prime determinant as an element of SL2(ℤ)
times a standard Hecke representative.
-/

module
public import P.Consequences.F.FrobeniusConditionAndFrickeInputsPart3

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma exists_sl_mul_eq_hecke_matrix {l : ℕ} (hl : l.Prime) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hM : M.det = l) : ∃ (δ : SL(2, ℤ)) (B : Option (Fin l)), δ.1 * M = heckeMatrix l B := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℤ, M = !![a, b; c, d] :=
    ⟨_, _, _, _, Matrix.eta_fin_two M⟩
  rw [Matrix.det_fin_two_of] at hM
  obtain ⟨a₀, ha⟩ := Int.gcd_dvd_left a c
  obtain ⟨c₀, hc⟩ := Int.gcd_dvd_right a c
  have hBezout := Int.gcd_eq_gcd_ab a c
  set g := Int.gcd a c with hg
  set x := Int.gcdA a c
  set y := Int.gcdB a c
  have hLowerBound : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne_zero
  have hg0 : (g : ℤ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at ha hc
    rw [ha, hc] at hM
    exact hLowerBound (by linarith)
  have hunit : x * a₀ + y * c₀ = 1 := by
    apply mul_left_cancel₀ hg0
    rw [mul_one]
    nth_rewrite 2 [hBezout]
    rw [ha, hc]
    ring
  have hs : (g : ℤ) * (a₀ * d - b * c₀) = l := by
    rw [← hM, ha, hc]
    ring
  have hgl : g ∣ l := by
    have : (g : ℤ) ∣ (l : ℤ) := ⟨_, hs.symm⟩
    exact_mod_cast this
  let δ₀ : SL(2, ℤ) := ⟨!![x, y; -c₀, a₀], by rw [Matrix.det_fin_two_of]; linarith⟩
  have hδ₀ : δ₀.1 * !![a, b; c, d] = !![(g : ℤ), x * b + y * d; 0, a₀ * d - b * c₀] := by
    have hZeroAux : x * a + y * c = g := by linear_combination -hBezout
    have hAux2 : -c₀ * a + a₀ * c = 0 := by linear_combination (-c₀) * ha + a₀ * hc
    have hEleven : -c₀ * b + a₀ * d = a₀ * d - b * c₀ := by ring
    rw [show δ₀.1 = !![x, y; -c₀, a₀] from rfl, Matrix.mul_fin_two, hZeroAux, hAux2, hEleven]
  rcases hl.eq_one_or_self_of_dvd g hgl with h1 | h1
  ·
    have hsAux7 : a₀ * d - b * c₀ = l := by rw [h1] at hs; simpa using hs
    set t := x * b + y * d
    have hlPos : (0 : ℤ) < l := by exact_mod_cast hl.pos
    have hPos12 : 0 ≤ t % l := Int.emod_nonneg t hLowerBound
    have hLe3 : t % l < l := Int.emod_lt_of_pos t hlPos
    let T : SL(2, ℤ) := ⟨!![1, -(t / l); 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    refine ⟨T * δ₀, some ⟨(t % l).toNat, by omega⟩, ?_⟩
    rw [show (T * δ₀).1 = T.1 * δ₀.1 from rfl, Matrix.mul_assoc, hδ₀, h1, hsAux7]
    have hCongr3 : t % l = t - l * (t / l) := Int.emod_def t l
    have hcomm : (l : ℤ) * (t / l) = t / l * l := mul_comm _ _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    omega
  ·
    have hsAux7 : a₀ * d - b * c₀ = 1 := by
      rw [h1] at hs
      exact mul_left_cancel₀ hLowerBound (by rw [hs, mul_one])
    set t := x * b + y * d
    let T : SL(2, ℤ) := ⟨!![1, -t; 0, 1], by rw [Matrix.det_fin_two_of]; ring⟩
    refine ⟨T * δ₀, none, ?_⟩
    rw [show (T * δ₀).1 = T.1 * δ₀.1 from rfl, Matrix.mul_assoc, hδ₀, h1, hsAux7]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [T, heckeMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem exists_eq_sl_mul_hecke_matrix {l : ℕ} (hl : l.Prime) (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : A.det = l) : ∃ (γ : SL(2, ℤ)) (b : Option (Fin l)), A = γ.1 * heckeMatrix l b := by
  obtain ⟨δ, b, h⟩ := exists_sl_mul_eq_hecke_matrix hl A hA
  refine ⟨δ⁻¹, b, ?_⟩
  have hδ : (δ⁻¹ : SL(2, ℤ)).1 * δ.1 = 1 := congrArg Subtype.val (inv_mul_cancel δ)
  rw [← h, ← Matrix.mul_assoc, hδ, Matrix.one_mul]

end ArithmeticResults
