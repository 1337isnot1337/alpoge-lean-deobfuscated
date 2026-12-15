/- Reading edition
Derives elementary lower bounds for growth functions, such as linear, quadratic, cubic and
factorial bounds, and combines them into the explicit inequalities needed for lifted
growth functions.
-/

module
public import P.AbelianHeights.L.LargePrimeFrobeniusReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat TensorProduct

private lemma add_two_pow_le_growth {G : ℕ → ℕ} (hG : Good G) {x k : ℕ} (hk : k ≤ x + 2) : (x + 2) ^ k ≤ G x :=
  (Nat.pow_le_pow_right (by omega) hk).trans (hG.2 x)

private lemma two_mul_add_two_le_growth2 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 2 * x + 2 ≤ G x :=
  le_trans (by nlinarith) (add_two_pow_le_growth hG (x := x) (k := 2) (by omega))

private lemma sq_cube_le_growth {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : 2 * x ^ 2 ≤ G x ∧ x ^ 3 ≤ G x := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have h := add_two_pow_le_growth hG (x := x) (k := 3) (by omega)
    exact ⟨le_trans (by nlinarith) h, le_trans (Nat.pow_le_pow_left (by omega) 3) h⟩

private lemma factorial_le_growth4 {G : ℕ → ℕ} (hG : Good G) (x : ℕ) : x ! ≤ G x :=
  (Nat.factorial_le_pow x).trans <| (Nat.pow_le_pow_left (by omega) x).trans <|
    (Nat.pow_le_pow_right (by omega) (by omega : x ≤ x + 2)).trans (hG.2 x)

theorem lift_bounds_combined {G G' : ℕ → ℕ} (hLift51 : Lift G G') {g s N badLocus rank orderBound4 N₀ : ℕ} (hgs : g ≤ s)
    (hN : N ∣ (G s)!) (hBadDvd : badLocus ∣ (G s)!) (hrank : rank ≤ G s) (hScaledEq2 : orderBound4 ≤ G s) (hN₀ : N₀ ∣ N) :
    (g + rank) * (orderBound4 + 2 + (g - 1)) ≤ G' s ∧
      max (max (badLocusFactorialBound G s N badLocus) (max N₀ N)) ((g + rank) * (orderBound4 + 2 + (g - 1)) + s * s) ≤ G' s := by
  obtain ⟨hG, hGProp⟩ := hLift51
  have hle : ∀ x, x ≤ G x := fun x => by have := two_mul_add_two_le_growth2 hG x; omega
  have hMono : ∀ {m n : ℕ}, m ≤ n → G^[m] s ≤ G^[n] s := fun h =>
    Function.monotone_iterate_of_id_le (fun x => hle x) h s
  have hIter8 : G^[8] s ≤ G' s := (hMono (by norm_num)).trans (hGProp s)
  have hTwoG : 2 * G s + 2 ≤ G^[2] s := two_mul_add_two_le_growth2 hG (G s)
  have hs : s ≤ G s := hle s
  have hW : (g + rank) * (orderBound4 + 2 + (g - 1)) ≤ G^[2] s * G^[2] s :=
    Nat.mul_le_mul (by omega) (by omega)
  have hss : s * s ≤ G^[2] s * G^[2] s := Nat.mul_le_mul (by omega) (by omega)
  have hWs : (g + rank) * (orderBound4 + 2 + (g - 1)) + s * s ≤ G^[8] s := by
    have h3 : 2 * G^[2] s ^ 2 ≤ G^[3] s := (sq_cube_le_growth hG (G^[2] s)).1
    calc _ ≤ G^[2] s * G^[2] s + G^[2] s * G^[2] s := Nat.add_le_add hW hss
      _ = 2 * G^[2] s ^ 2 := by ring
      _ ≤ G^[3] s := h3
      _ ≤ G^[8] s := hMono (by norm_num)
  have hfac : 0 < (G s)! := Nat.factorial_pos _
  have hNLeFact : N ≤ (G s)! := Nat.le_of_dvd hfac hN
  have hBadLeFact : badLocus ≤ (G s)! := Nat.le_of_dvd hfac hBadDvd
  have hNPos : 0 < N := Nat.pos_of_ne_zero fun h => by
    subst h; exact hfac.ne' (zero_dvd_iff.1 hN)
  have hN0Le : N₀ ≤ N := Nat.le_of_dvd hNPos hN₀
  have hFactLe2 : (G s)! ≤ G^[7] s := (factorial_le_growth4 hG (G s)).trans (hMono (by norm_num : 2 ≤ 7))
  have hc : G (2 * G (G (2 * G s ^ 2))) ≤ G^[6] s := by
    have h1 : 2 * G s ^ 2 ≤ G^[2] s := (sq_cube_le_growth hG (G s)).1
    have h2 : G (G (2 * G s ^ 2)) ≤ G^[4] s := hG.1 (hG.1 h1)
    have h5 : 2 * G^[4] s ≤ G^[5] s := le_trans (by omega) (two_mul_add_two_le_growth2 hG (G^[4] s))
    exact hG.1 ((Nat.mul_le_mul_left 2 h2).trans h5)
  have hcf : (G (2 * G (G (2 * G s ^ 2))))! ≤ G^[7] s := (factorial_le_growth4 hG _).trans (hG.1 hc)
  have hRouteLe : badLocusFactorialBound G s N badLocus ≤ G^[8] s := by
    have hy : G^[7] s ^ 3 ≤ G^[8] s := (sq_cube_le_growth hG (G^[7] s)).2
    calc badLocusFactorialBound G s N badLocus ≤ G^[7] s * G^[7] s * G^[7] s := by
          unfold badLocusFactorialBound
          exact Nat.mul_le_mul (Nat.mul_le_mul (hNLeFact.trans hFactLe2) (hBadLeFact.trans hFactLe2)) hcf
      _ = G^[7] s ^ 3 := by ring
      _ ≤ G^[8] s := hy
  have hFactLe : (G s)! ≤ G^[8] s := hFactLe2.trans (hMono (by norm_num))
  refine ⟨(le_trans (Nat.le_add_right _ _) hWs).trans hIter8, ?_⟩
  exact (max_le (max_le hRouteLe (max_le (hN0Le.trans (hNLeFact.trans hFactLe)) (hNLeFact.trans hFactLe))) hWs).trans hIter8

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
