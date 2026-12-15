/- Reading edition
Represents projective line points by vectors, uses a 2×2 determinant form to detect
equality and track matrix action, and proves GL2 acts triply transitively on distinct
points.
-/

module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ProjectiveLineAction

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem rep_infty : rep (∞ : OnePoint K) = ![1, 0] := rfl
@[simp] theorem rep_coe (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def wedge2 (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem cross_rep_eq_zero_iff {s t : OnePoint K} : wedge2 (rep s) (rep t) = 0 ↔ s = t := by
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [wedge2, sub_eq_zero]

theorem cross_smul_left (r : K) (x y : Fin 2 → K) : wedge2 (r • x) y = r * wedge2 x y := by
  simp only [wedge2, Pi.smul_apply, smul_eq_mul]
  ring

theorem cross_mulVec (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    wedge2 (M *ᵥ x) (M *ᵥ y) = M.det * wedge2 x y := by
  simp only [wedge2, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem exists_mulVec_rep_eq_smul (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep : ∀ c : OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩

theorem smul_eq_of_mulVec_rep {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := exists_mulVec_rep_eq_smul γ c
  have hw : wedge2 (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, cross_smul_left]
    simp [wedge2, mul_comm]
  rw [cross_smul_left] at hw
  exact cross_rep_eq_zero_iff.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem exists_gl_map_infty_zero_one {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : wedge2 (rep s) (rep t) ≠ 0 := fun h => h₁ (cross_rep_eq_zero_iff.1 h)
  have ha : wedge2 (rep u) (rep t) ≠ 0 := fun h => h₃ (cross_rep_eq_zero_iff.1 h).symm
  have hb : wedge2 (rep s) (rep u) ≠ 0 := fun h => h₂ (cross_rep_eq_zero_iff.1 h)
  set a := wedge2 (rep u) (rep t) with ha'
  set b := wedge2 (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have hDetNeZero : M.det ≠ 0 := by
    have : M.det = a * b * wedge2 (rep s) (rep t) := by
      simp only [M, det_fin_two_of, wedge2]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hDetNeZero, smul_eq_of_mulVec_rep (r := a) ?_,
    smul_eq_of_mulVec_rep (r := b) ?_, smul_eq_of_mulVec_rep (r := wedge2 (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', wedge2] <;> ring

theorem exists_gl_map_three_points {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := exists_gl_map_infty_zero_one h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := exists_gl_map_infty_zero_one h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end AuxiliaryTheory.PrimeCoordinates.ProjectiveLineAction
