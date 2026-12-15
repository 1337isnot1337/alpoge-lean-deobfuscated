import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Tactic.Ring

/-!
# Sending three points to three points

We prescribe the images of ∞ and 0 by choosing the directions of the two columns.
The image of 1 then prescribes the direction of their sum.
-/

open Matrix
open scoped OnePoint

noncomputable section
namespace ProjectiveTriples

variable {K : Type*} [Field K]

-- Project 11 · P.M55535 · lines 14–24
def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem rep_infty : rep (∞ : OnePoint K) = ![1, 0] := rfl
@[simp] theorem rep_coe (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

/-- Determinant of the matrix with columns x and y. -/
def bracket (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem bracket_eq_zero_iff {s t : OnePoint K} : bracket (rep s) (rep t) = 0 ↔ s = t := by
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;>
    simp [bracket, sub_eq_zero]

-- Project 11 · P.M55535 · lines 26–33
theorem bracket_smul (r : K) (x y : Fin 2 → K) :
    bracket (r • x) y = r * bracket x y := by
  simp only [bracket, Pi.smul_apply, smul_eq_mul]
  ring

theorem bracket_mulVec (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    bracket (M *ᵥ x) (M *ᵥ y) = M.det * bracket x y := by
  simp only [bracket, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

-- Project 11 · P.M55535 · lines 65–81 · adapted
/-- Cramer's rule without division. This identity picks the two column scales. -/
theorem scaled_sum (x y z : Fin 2 → K) :
    bracket z y • x + bracket x z • y = bracket x y • z := by
  ext i
  fin_cases i <;> simp [bracket] <;> ring

variable [DecidableEq K]

-- Project 11 · P.M55535 · lines 37–48
/-- Acting on a representative can change its normalization by a nonzero factor. -/
theorem image_rep (g : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ g.val *ᵥ rep c = r • rep (g • c) := by
  have lift (p : OnePoint K) :
      ∃ h, OnePoint.equivProjectivization K p = Projectivization.mk K (rep p) h := by
    induction p using OnePoint.rec
    · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
    · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨_, hc⟩ := lift c
  obtain ⟨_, hg⟩ := lift (g • c)
  rw [OnePoint.equivProjectivization_smul, hc, Projectivization.smul_mk,
    Projectivization.mk_eq_mk_iff] at hg
  obtain ⟨r, hr⟩ := hg
  exact ⟨r, r.ne_zero, hr.symm⟩

-- Project 11 · P.M55535 · lines 50–57
theorem image_of_rep {g : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : g.val *ᵥ rep c = r • rep d) : g • c = d := by
  obtain ⟨a, ha, he⟩ := image_rep g c
  apply bracket_eq_zero_iff.mp
  have hz : a * bracket (rep (g • c)) (rep d) = 0 := by
    rw [← bracket_smul, ← he, h, bracket_smul, bracket_eq_zero_iff.mpr rfl, mul_zero]
  exact (mul_eq_zero.mp hz).resolve_left ha

-- Project 11 · P.M55535 · lines 59–81 · adapted
theorem from_standard {s t u : OnePoint K} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u) :
    ∃ g : GL (Fin 2) K, g • (∞ : OnePoint K) = s ∧ g • ((0 : K) : OnePoint K) = t ∧
      g • ((1 : K) : OnePoint K) = u := by
  let a := bracket (rep u) (rep t)
  let b := bracket (rep s) (rep u)
  let M : Matrix (Fin 2) (Fin 2) K :=
    !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have det_ne : M.det ≠ 0 := by
    have det_eq : M.det = a * b * bracket (rep s) (rep t) := by
      simp only [M, det_fin_two_of, bracket]
      ring
    rw [det_eq]
    exact mul_ne_zero (mul_ne_zero (mt bracket_eq_zero_iff.mp htu.symm)
      (mt bracket_eq_zero_iff.mp hsu)) (mt bracket_eq_zero_iff.mp hst)
  -- The standard representatives are e₁, e₂ and e₁ + e₂.
  have first : M *ᵥ rep (∞ : OnePoint K) = a • rep s := by
    ext i
    fin_cases i <;> simp [M]
  have second : M *ᵥ rep ((0 : K) : OnePoint K) = b • rep t := by
    ext i
    fin_cases i <;> simp [M]
  have third : M *ᵥ rep ((1 : K) : OnePoint K) = bracket (rep s) (rep t) • rep u := by
    have one : rep ((1 : K) : OnePoint K) =
        rep (∞ : OnePoint K) + rep ((0 : K) : OnePoint K) := by
      ext i
      fin_cases i <;> simp
    rw [one, mulVec_add, first, second]
    exact scaled_sum _ _ _
  exact ⟨GeneralLinearGroup.mkOfDetNeZero M det_ne, image_of_rep first,
    image_of_rep second, image_of_rep third⟩

-- Project 11 · P.M55535 · lines 83–88
theorem map_triple {s t u s' t' u' : OnePoint K} (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hst' : s' ≠ t') (hsu' : s' ≠ u') (htu' : t' ≠ u') :
    ∃ g : GL (Fin 2) K, g • s = s' ∧ g • t = t' ∧ g • u = u' := by
  obtain ⟨source, rfl, rfl, rfl⟩ := from_standard hst hsu htu
  obtain ⟨target, rfl, rfl, rfl⟩ := from_standard hst' hsu' htu'
  exact ⟨target * source⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end ProjectiveTriples
