/- Reading edition
Computes the order-six stabilizer of ρ in SL2(ℤ) by classifying the integer solutions of
a²+ac+c²=1.
-/

module
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma coe_rho_eq : (UpperHalfPlane.ρ : ℂ) = ⟨-1 / 2, √3 / 2⟩ := rfl

private lemma smul_rho_eq_iff_entries (g : SL(2, ℤ)) :
    g • UpperHalfPlane.ρ = UpperHalfPlane.ρ ↔ g 0 1 = -g 1 0 ∧ g 1 1 = g 0 0 + g 1 0 := by
  have hDetAux4 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  rw [← UpperHalfPlane.coe_inj, coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  generalize g 0 0 = a, g 0 1 = b, g 1 0 = c, g 1 1 = d at hDetAux4 ⊢
  have hs : (0 : ℝ) < √3 := by positivity
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hden : (c : ℂ) * (UpperHalfPlane.ρ : ℂ) + d ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [coe_rho_eq, add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, zero_re,
      add_im, mul_im, add_zero, zero_im, mul_eq_zero, Int.cast_eq_zero, div_eq_zero_iff,
      Nat.ofNat_nonneg, sqrt_eq_zero, OfNat.ofNat_ne_zero, or_self, or_false] at h1 h2
    subst h2
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h1
    subst h1
    simp at hDetAux4
  rw [div_eq_iff hden, Complex.ext_iff]
  simp only [coe_rho_eq, add_re, mul_re, intCast_re, intCast_im, zero_mul, sub_zero, add_im, mul_im,
    add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ((a : ℝ) - (d - c)) * √3 = 0 := by linear_combination 2 * h2
    have ha : (a : ℝ) - (d - c) = 0 := (mul_eq_zero.mp h3).resolve_right hs.ne'
    have hb : (b : ℝ) + c = 0 := by linear_combination h1 + (1 / 2) * ha - ((c : ℝ) / 4) * hsq
    constructor
    · exact_mod_cast (eq_neg_of_add_eq_zero_left hb)
    · have : (d : ℝ) = a + c := by linear_combination -ha
      exact_mod_cast this
  · rintro ⟨rfl, rfl⟩
    push_cast
    constructor
    · linear_combination ((c : ℝ) / 4) * hsq
    · ring

private lemma quadratic_norm_one_iff_mem {a c : ℤ} :
    a ^ 2 + a * c + c ^ 2 = 1 ↔
      (a, c) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)} : Finset (ℤ × ℤ)) := by
  constructor
  · intro h
    have hA7 : -1 ≤ a := by nlinarith [sq_nonneg (a + 2 * c)]
    have haAux6 : a ≤ 1 := by nlinarith [sq_nonneg (a + 2 * c)]
    have hc1 : -1 ≤ c := by nlinarith [sq_nonneg (2 * a + c)]
    have hcBound3 : c ≤ 1 := by nlinarith [sq_nonneg (2 * a + c)]
    interval_cases a <;> interval_cases c <;> simp_all
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num

theorem card_stabilizer_rho :
    Nat.card {g : SL(2, ℤ) // g • UpperHalfPlane.ρ = UpperHalfPlane.ρ} = 6 := by
  let S : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}
  let e : {g : SL(2, ℤ) // g • UpperHalfPlane.ρ = UpperHalfPlane.ρ} ≃ {p : ℤ × ℤ // p ∈ S} :=
    { toFun := fun g => ⟨(g.1 0 0, g.1 1 0), by
        have hDetAux4 : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
          have := g.1.det_coe
          rwa [Matrix.det_fin_two] at this
        obtain ⟨hb, hd⟩ := (smul_rho_eq_iff_entries g.1).mp g.2
        rw [hb, hd] at hDetAux4
        exact quadratic_norm_one_iff_mem.mp (by linear_combination hDetAux4)⟩
      invFun := fun p => ⟨⟨!![p.1.1, -p.1.2; p.1.2, p.1.1 + p.1.2], by
          rw [Matrix.det_fin_two_of]
          linear_combination quadratic_norm_one_iff_mem.mpr p.2⟩,
        (smul_rho_eq_iff_entries _).mpr (by simp)⟩
      left_inv := fun g => by
        obtain ⟨hb, hd⟩ := (smul_rho_eq_iff_entries g.1).mp g.2
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [hb, hd]
      right_inv := fun p => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

end ArithmeticResults
