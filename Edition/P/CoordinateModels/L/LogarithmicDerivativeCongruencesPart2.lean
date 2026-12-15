/- Reading edition
Defines when a polynomial has a given logarithmic derivative modulo Xᴺ, proving stability
under products, powers, ring maps and substitutions, a uniqueness criterion in
characteristic zero, and truncated ghost-series lemmas.
-/

module
public import Mathlib

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.PadicLift
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def IsLogDerivMod (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem IsLogDerivMod.congr (h : IsLogDerivMod N F L) (hL : X ^ N ∣ L - L') : IsLogDerivMod N F L' := by
  unfold IsLogDerivMod at *; convert dvd_add h (dvd_mul_of_dvd_right hL F) using 1; ring

theorem IsLogDerivMod.one2 : IsLogDerivMod N (1 : T[X]) 0 := ⟨0, by simp⟩

theorem IsLogDerivMod.mul (h : IsLogDerivMod N F L) (h' : IsLogDerivMod N G L') : IsLogDerivMod N (F * G) (L + L') := by
  unfold IsLogDerivMod at *; rw [derivative_mul]
  convert dvd_add (dvd_mul_of_dvd_right h G) (dvd_mul_of_dvd_right h' F) using 1; ring

theorem IsLogDerivMod.abelianProd {ι : Type*} (s : Finset ι) {F L : ι → T[X]}
    (h : ∀ i ∈ s, IsLogDerivMod N (F i) (L i)) :
    IsLogDerivMod N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact IsLogDerivMod.one2
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem IsLogDerivMod.pow (h : IsLogDerivMod N F L) (m : ℕ) : IsLogDerivMod N (F ^ m) (m * L) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact IsLogDerivMod.one2
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul h

private theorem map_logDeriv_residual (f : T →+* T') :
    X * derivative (F.map f) - F.map f * L.map f = (X * derivative F - F * L).map f := by
  simp [derivative_map]

theorem IsLogDerivMod.map (h : IsLogDerivMod N F L) (f : T →+* T') : IsLogDerivMod N (F.map f) (L.map f) := by
  rw [IsLogDerivMod, map_logDeriv_residual]
  simpa using Polynomial.map_dvd f h

theorem IsLogDerivMod.of_map_injective (f : T →+* T') (hf : Function.Injective f)
    (h : IsLogDerivMod N (F.map f) (L.map f)) : IsLogDerivMod N F L := by
  rw [IsLogDerivMod, map_logDeriv_residual] at h
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [map_zero, ← coeff_map]; exact X_pow_dvd_iff.1 h m hm

theorem IsLogDerivMod.comp (h : IsLogDerivMod N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    IsLogDerivMod N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  set S : T[X] := C c * X ^ (r + 1) with hS
  have hDerivS : X * derivative S = ((r + 1 : ℕ) : T[X]) * S := by
    rw [hS, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
    ring
  have e : X * derivative (F.comp S) - F.comp S * (((r + 1 : ℕ) : T[X]) * L.comp S) =
      ((r + 1 : ℕ) : T[X]) * (X * derivative F - F * L).comp S := by
    simp only [derivative_comp, sub_comp, mul_comp, X_comp]
    linear_combination (derivative F).comp S * hDerivS
  rw [IsLogDerivMod, e, hD, mul_comp, pow_comp, X_comp]
  have hX : X ∣ S := dvd_mul_of_dvd_right (dvd_pow_self X hq) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX N) _) _

theorem coeff_X_mul_derivative (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; exact mul_comm _ _

theorem IsLogDerivMod.X_pow_dvd_sub [NoZeroDivisors T] [CharZero T] (h : IsLogDerivMod N F L) (h' : IsLogDerivMod N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hE : IsLogDerivMod N (F - G) L := by
    unfold IsLogDerivMod at *; rw [derivative_sub]; convert dvd_sub h h' using 1; ring
  refine X_pow_dvd_iff.2 fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hs : ((F - G) * L).coeff m = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun indexPair4 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos indexPair4.2 with h2 | h2
    · rw [h2, hL, mul_zero]
    · rw [ih indexPair4.1 (by omega) (by omega), zero_mul]
  have hc := X_pow_dvd_iff.1 hE m hm
  rw [coeff_sub, coeff_X_mul_derivative, hs, sub_zero] at hc
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [coeff_sub, h0, sub_self]
  · exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 hpos.ne')

def cut2 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem coeff_truncSeries (a : ℕ → T) {m : ℕ} (hm : m < N) : (cut2 a N).coeff m = a m := by
  rw [cut2, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [hm]

theorem map_truncSeries (a : ℕ → T) (f : T →+* T') : (cut2 a N).map f = cut2 (fun i => f (a i)) N := by
  simp only [cut2, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem truncSeries_succ (a : ℕ → T) : cut2 a (N + 1) = cut2 a N + C (a N) * X ^ N := by
  simp only [cut2, Finset.sum_range_succ]

theorem isLogDerivMod_of_recurrence {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ indexPair4 ∈ Finset.HasAntidiagonal.antidiagonal m, a indexPair4.1 * L.coeff indexPair4.2) :
    IsLogDerivMod N (cut2 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, coeff_X_mul_derivative, coeff_truncSeries a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun indexPair4 hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij; rw [coeff_truncSeries a (by omega)]

variable {p : ℕ}

variable (p) in
def ghostLogSeries (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem map_ghostLogSeries (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (ghostLogSeries p w J).map f = ghostLogSeries p (fun j => f (w j)) J := by
  simp only [ghostLogSeries, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem ghostLogSeries_coeff_zero (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (ghostLogSeries p w J).coeff 0 = 0 := by
  rw [ghostLogSeries, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow]; simp [hp, (pow_ne_zero j hp).symm]

theorem ghostLogSeries_sub_dvd (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (hIndexJ : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ ghostLogSeries p w J - ghostLogSeries p w J' := by
  have key : ∀ {A B : ℕ}, N ≤ p ^ A → A ≤ B → X ^ N ∣ ghostLogSeries p w B - ghostLogSeries p w A := by
    intro A B hA hAB
    rw [ghostLogSeries, ghostLogSeries, ← Finset.sum_range_add_sum_Ico _ hAB, add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow X ?_) _
    exact hA.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_Ico.1 hj).1)
  rcases le_total J J' with hle | hle
  · rw [← neg_sub, dvd_neg]; exact key hIndexJ hle
  · exact key hJ' hle

end AuxiliaryTheory.CoordinateModels.WittPolynomials.PadicLift
