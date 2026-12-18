/- Reading edition
P.M67296 · Cayley-type rational transforms and eigenvalue-avoiding parameters

Develops general complex-matrix helpers for `P.M30260` (and the quantitative refinement in
`P.M14378`). Retained public names shared with downstream importers are noted below.

1. Conjugation invariance and a rank-drop bound (source lines 10–30).
   · `IsPlaneNorm W K K'` (10; retained name): `∀ X ∈ W, K * X * K' ∈ W`, closed under
     composition `IsPlaneNorm.mul` (12–13).
   · `one_add_smul_inverse_pair` (14–18): if `ad_X` preserves `W`, `X * X = 0` and `Z ∈ W`, then
     `(1 + t • X) * Z * (1 + (-t) • X) = Z + t • [X, Z] + (t * t / 2) • [X, [X, Z]]` lies in `W`.
   · `growthRate` (19–30; retained name): if a linear functional `φ : (ι → ℂ) →ₗ[ℂ] ℂ` separates
     elements of `ker M ∩ range N` (`M *ᵥ (N *ᵥ x) = 0 → φ (N *ᵥ x) = 0 → N *ᵥ x = 0`), then
     `N.rank ≤ (M * N).rank + 1`, by rank-nullity on the paired map into `range (M * N) × ℂ`.

2. Cayley-type one-parameter family (32–53).
   · `levelStepCount c u Y := 1 + (2 * u / (1 + c * u ^ 2) : ℂ) • (Y + (u : ℂ) • (Y * Y))` (32;
     retained name, written `C c u Y`). For `0 < c` and `Y ^ 3 = -(c : ℂ) • Y`, this equals
     the Cayley transform `(1 + u Y)(1 - u Y)⁻¹`.
   · `conj_levelStep_of_semiconj` (33–34): `T * Y = Y' * T → T * C c u Y = C c u Y' * T`.
   · Assuming `0 < c`:
     - `den` (37): `(1 + c * u ^ 2 : ℂ) ≠ 0` for all `u : ℚ`.
     - `levelStep_mul_neg_eq_one` (38–42): if `Y * (Y * Y) = -(c : ℂ) • Y`, then
       `C c u Y * C c u (-Y) = 1`.
     - `levelStep_preserves_submodule` (43–53): if `ad_X` and `ad_Z` preserve `W`, `X * X = 0`,
       `Z * Z = 0`, and `X * (Z * X) = X`, then conjugation by `C c u (X - c • Z)` and
       `C c u (-(X - c • Z))` preserves `W` in both directions. Proved by factoring `C c u (X - c • Z)`
       as `(1 + u • X) * (1 - (c * 2u / (1 + c u²)) • Z) * (1 + u • X)` (and similarly with `-u`)
       and applying `one_add_smul_inverse_pair`.

3. Choosing `u : ℚ` to control fourth powers (54–126).
   `gen` assumes `0 < c`, `Y * (Y * Y) = -(c : ℂ) • Y`, `G * G' = 1`, and `Y * G = G * Y`, and
   finds `u : ℚ` such that for every `Z : weights5 ι`:
     (G * C c u Y) ^ 4 * Z = Z * (G * C c u Y) ^ 4  →  Y * Z = Z * Y,
     (G * C c u Y) ^ 4 * Z = Z                      →  Y * Z = 0.
   Pick `ω : ℂ` with `ω ^ 2 = -c` (56–58; so `1 ± u * ω ≠ 0` for `u : ℚ`, 59). The map
   `u ↦ (1 + u * ω) / (1 - u * ω)` is injective on `ℚ`. Thus some `u` gives a value `ζ` with `ζ ^ 8`
   outside `{t ^ j | j ∈ [-2, 2]}` for all eigenvalues `t` of `Θ * mulRight (G' ^ 4)` and
   `Θ := mulLeft (G ^ 4)` (60–66). The three spectral projectors `π a` (`a ∈ {0, 1, -1}`, 68–86)
   sum to `1`, commute with every `T` commuting with `Y`, and satisfy `Y * π a = (a * ω) • π a`
   and `C c u Y * π a = ζ ^ a • π a`. For `n ∈ {-2, -1, 1, 2}`, `ζ ^ (4 * n)` cannot be an
   eigenvalue of either operator (since `t ^ (2 / n) = ζ ^ 8`, 99–103). Splitting `Z` by
   `π a * Z * π b` (106–118) forces `a ≠ b` blocks to vanish (via `n = b - a`), and splitting
   `Z` by `π a * Z` (119–126) forces `a ≠ 0` blocks to vanish (via `n = -a`).

P.M14378 takes `u = (k : ℚ)` for a natural number `k ≤ 80 * (card ι)²`.
-/

import P.PureShimura.S.SpanLieClosureAndSimplicity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)} {i : Fin r}
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X Y Z G G' K K' : weights5 ι} {W : Submodule ℂ (weights5 ι)} {c : ℝ}

def IsPlaneNorm (W : Submodule ℂ (weights5 ι)) (K K' : weights5 ι) : Prop := ∀ X ∈ W, K * X * K' ∈ W
omit [DecidableEq ι] in
theorem IsPlaneNorm.mul (a : IsPlaneNorm W G G') (b : IsPlaneNorm W K K') : IsPlaneNorm W (G * K) (K' * G') := fun X m => by
  simpa only [mul_assoc] using a _ (b X m)
theorem one_add_smul_inverse_pair (a : HasLocalProductExpansion X W) (b : X * X = 0) (t : ℂ) : IsPlaneNorm W (1 + t • X) (1 + -t • X) := fun Z m => by
  convert add_mem (add_mem m (W.smul_mem t (a Z m))) (W.smul_mem (t * t / 2) (a _ (a Z m))) using 1
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, b, ← mul_assoc X X,
    zero_mul, mul_zero]
  module
theorem growthRate (M N : weights5 ι) (φ : (ι → ℂ) →ₗ[ℂ] ℂ) (h : ∀ x, M *ᵥ N *ᵥ x = 0 → φ (N *ᵥ x) = 0 → N *ᵥ x = 0) :
    N.rank ≤ (M * N).rank + 1 := by
  let L := (M * N).mulVecLin.rangeRestrict.prod (φ ∘ₗ N.mulVecLin)
  have a : LinearMap.ker L ≤ LinearMap.ker N.mulVecLin := fun x m =>
    h x ((mulVec_mulVec _ _ _).trans (congrArg (·.1.1) m)) (congrArg (·.2) m)
  have := Submodule.finrank_mono a
  have := L.finrank_range_add_finrank_ker
  have := N.mulVecLin.finrank_range_add_finrank_ker
  have := (LinearMap.range L).finrank_le
  rw [Module.finrank_prod, Module.finrank_self] at this
  unfold Matrix.rank
  omega

def levelStepCount (c : ℝ) (u : ℚ) (Y : weights5 ι) : weights5 ι := 1 + (2 * u / (1 + c * u ^ 2) : ℂ) • (Y + (u : ℂ) • (Y * Y))
theorem conj_levelStep_of_semiconj {T Y' : weights5 ι} (u : ℚ) (h : T * Y = Y' * T) : T * levelStepCount c u Y = levelStepCount c u Y' * T :=
  ((SemiconjBy.one_right T).add_right (((SemiconjBy.add_right h ((SemiconjBy.mul_right h h).smul_right _))).smul_right _)).eq
variable (c0 : 0 < c)
include c0
theorem den (u : ℚ) : (1 + c * u ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + c * u ^ 2 : ℝ) ≠ 0)
theorem levelStep_mul_neg_eq_one (h : Y * (Y * Y) = -(c : ℂ) • Y) (u : ℚ) : levelStepCount c u Y * levelStepCount c u (-Y) = 1 := by
  have := div_mul_cancel₀ (2 * u : ℂ) (den c0 u)
  simp only [levelStepCount, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_neg, neg_mul, h]
  generalize (2 * u / (1 + c * u ^ 2) : ℂ) = y at this
  match_scalars <;> grind
theorem levelStep_preserves_submodule (a : HasLocalProductExpansion X W) (b : HasLocalProductExpansion Z W) (a1 : X * X = 0) (b1 : Z * Z = 0) (e : X * (Z * X) = X) (u : ℚ) :
    IsPlaneNorm W (levelStepCount c u (X - (c : ℂ) • Z)) (levelStepCount c u (-(X - (c : ℂ) • Z))) ∧ IsPlaneNorm W (levelStepCount c u (-(X - (c : ℂ) • Z))) (levelStepCount c u (X - (c : ℂ) • Z)) := by
  have := div_mul_cancel₀ (2 * u : ℂ) (den c0 u)
  constructor
  on_goal 1 => convert (one_add_smul_inverse_pair a a1 u).mul ((one_add_smul_inverse_pair b b1 (-(c * (2 * u / (1 + c * u ^ 2))))).mul (one_add_smul_inverse_pair a a1 u)) using 1
  on_goal 3 => convert (one_add_smul_inverse_pair a a1 (-u)).mul ((one_add_smul_inverse_pair b b1 (c * (2 * u / (1 + c * u ^ 2)))).mul (one_add_smul_inverse_pair a a1 (-u))) using 1
  all_goals
    simp only [levelStepCount, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_neg,
      neg_mul, a1, b1, e]
    generalize (2 * u / (1 + c * u ^ 2) : ℂ) = y at this
    match_scalars <;> grind
theorem gen (h : Y * (Y * Y) = -(c : ℂ) • Y) (i : G * G' = 1) (g : Y * G = G * Y) : ∃ u : ℚ,
    (∀ Z, (G * levelStepCount c u Y) ^ 4 * Z = Z * (G * levelStepCount c u Y) ^ 4 → Y * Z = Z * Y) ∧ ∀ Z : weights5 ι, (G * levelStepCount c u Y) ^ 4 * Z = Z → Y * Z = 0 := by
  obtain ⟨ω, o⟩ := IsAlgClosed.exists_pow_nat_eq (-c : ℂ) two_pos
  replace o := neg_eq_iff_eq_neg.1 o.symm
  have hOmegaNe : ω ≠ 0 := fun z => c0.ne' (by simpa [z] using o)
  have d : ∀ u : ℚ, 1 + u * ω ≠ 0 ∧ 1 - u * ω ≠ 0 := fun u => mul_ne_zero_iff.1 (ne_of_eq_of_ne (by rw [o]; ring) (den c0 u))
  let Θ : Module.End ℂ (weights5 ι) := LinearMap.mulLeft ℂ (G ^ 4)
  obtain ⟨u, hu⟩ := ((((((Θ * LinearMap.mulRight ℂ (G' ^ 4)).finite_hasEigenvalue.union Θ.finite_hasEigenvalue).image2
    (fun (t : ℂ) (j : ℤ) => t ^ j) (Set.finite_Icc (-2) 2)).preimage' (f := fun z : ℂ => z ^ 8) fun t _ =>
      (Polynomial.nthRoots 8 t).finite_toSet.subset fun z => (Polynomial.mem_nthRoots (by norm_num)).2)).preimage
    (f := fun u : ℚ => (1 + u * ω) / (1 - u * ω)) fun u _ v _ e => by
      rw [div_eq_div_iff (d u).2 (d v).2] at e
      exact_mod_cast mul_right_cancel₀ hOmegaNe (by linear_combination e / 2 : u * ω = v * ω)).exists_notMem
  have z0 := div_ne_zero (d u).1 (d u).2
  obtain ⟨π, p1, p2, hPi⟩ : ∃ π : ℤ → weights5 ι, ∑ a ∈ {0, 1, -1}, π a = 1 ∧ (∀ a T, T * Y = Y * T → T * π a = π a * T) ∧
      ∀ a ∈ ({0, 1, -1} : Finset ℤ), Y * π a = (a * ω) • π a ∧ levelStepCount c u Y * π a = ((1 + u * ω) / (1 - u * ω)) ^ a • π a := by
    refine ⟨fun a => (1 - a ^ 2 : ℂ) • 1 + (a / (2 * ω) : ℂ) • Y + ((3 * a ^ 2 - 2) / (2 * ω ^ 2) : ℂ) • (Y * Y), ?_, fun a T k =>
      ((((Commute.one_right T).smul_right _).add_right (Commute.smul_right k _)).add_right
        ((Commute.mul_right k k).smul_right _)).eq, fun a m => ?_⟩
    · rw [sum_insert (by simp), sum_pair (by simp)]
      match_scalars <;> field_simp <;> ring
    simp only [mem_insert, mem_singleton] at m
    refine (fun k => ⟨k, ?_⟩) ?_
    swap
    · have := div_mul_cancel₀ (2 * u : ℂ) (den c0 u)
      rw [levelStepCount, add_mul, one_mul, smul_mul_assoc, add_mul, smul_mul_assoc, mul_assoc Y, k, mul_smul_comm, k, smul_smul, smul_smul,
        ← add_smul, smul_smul]
      rw [show ∀ (x : weights5 ι) (t : ℂ), x + t • x = (1 + t) • x from fun x t => by module]
      generalize (2 * u / (1 + c * u ^ 2) : ℂ) = y at this
      congr 1
      rcases m with rfl | rfl | rfl <;> simp [eq_div_iff, d u] <;> grind
    · simp only [mul_add, mul_one, mul_smul_comm, h, o]
      rcases m with rfl | rfl | rfl <;> match_scalars <;> field_simp <;> ring
  simp only [Set.mem_preimage] at hu
  generalize (1 + u * ω) / (1 - u * ω) = ζ at hu hPi z0
  have c1 : Commute G (levelStepCount c u Y) := conj_levelStep_of_semiconj u g.symm
  have c2 := fun a => p2 a _ (conj_levelStep_of_semiconj (c := c) u (rfl : Y * Y = _)).symm
  have hCommG : ∀ a, Commute G (π a) := fun a => p2 a _ g.symm
  have k : ∀ a ∈ ({0, 1, -1} : Finset ℤ), π a * (G * levelStepCount c u Y) ^ 4 = ζ ^ (4 * a) • (G ^ 4 * π a) ∧
      (G * levelStepCount c u Y) ^ 4 * π a = ζ ^ (4 * a) • (π a * G ^ 4) := fun a m => by
    rw [← (((hCommG a).mul_left (c2 a)).pow_left 4).eq, ← ((hCommG a).pow_left 4).eq, and_self, c1.mul_pow, mul_assoc, mul_comm 4 a,
      _root_.zpow_mul]
    simp only [pow_succ (levelStepCount c u Y), pow_zero, one_mul, mul_assoc, (hPi a m).2, mul_smul_comm, smul_smul]
    congr 1
    rw [zpow_ofNat]; ring
  have ev : ∀ (L : Module.End ℂ (weights5 ι)) (n : ℤ) Z, L = Θ * LinearMap.mulRight ℂ (G' ^ 4) ∨ L = Θ → n ≠ 0 → -2 ≤ n → n ≤ 2 →
      L Z = ζ ^ (4 * n) • Z → Z = 0 := fun L n Z l n0 n1 hnLeTwo e => by_contra fun z => hu ⟨_, l.imp
    (· ▸ Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, z⟩)
    (· ▸ Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, z⟩), 2 / n,
      by interval_cases n <;> simp, by simp only [← _root_.zpow_mul]; interval_cases n <;> first | rfl | contradiction⟩
  have hPowEq : G ^ 4 * G' ^ 4 = 1 := by rw [← Commute.mul_pow (i.trans (mul_eq_one_comm.1 i).symm), i, one_pow]
  refine ⟨u, fun Z e => ?_, fun Z e => ?_⟩
  · rw [← one_mul Z, ← mul_one (1 * Z), ← p1, sum_mul, sum_mul_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun a m => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun b n => ?_
    rw [mul_assoc _ _ Y, ← p2 b Y rfl, (hPi b n).1, ← mul_assoc, ← mul_assoc, (hPi a m).1, smul_mul_assoc, smul_mul_assoc, mul_smul_comm]
    by_cases q : b = a
    · rw [q]
    have : π a * (G * levelStepCount c u Y) ^ 4 * Z * π b * G' ^ 4 = π a * Z * ((G * levelStepCount c u Y) ^ 4 * π b) * G' ^ 4 := by
      simp only [mul_assoc (π a), e, mul_assoc Z]
    rw [(k a m).1, (k b n).2] at this
    rw [ev _ (b - a) (π a * Z * π b) (.inl rfl) (sub_ne_zero.2 q) (by simp at m n; omega) (by simp at m n; omega) (by
      rw [mul_sub, zpow_sub₀ z0, div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ (zpow_ne_zero _ z0)]
      simpa [Θ, mul_assoc, hPowEq] using this), smul_zero, smul_zero]
  · rw [← one_mul Z, ← p1, sum_mul, mul_sum]
    refine sum_eq_zero fun a m => ?_
    rw [← mul_assoc, (hPi a m).1, smul_mul_assoc]
    by_cases q : a = 0
    · simp [q]
    rw [ev _ (-a) (π a * Z) (.inr rfl) (neg_ne_zero.2 q) (by simp at m; omega) (by simp at m; omega) (by
      rw [mul_neg, _root_.zpow_neg, eq_inv_smul_iff₀ (zpow_ne_zero _ z0)]
      simpa [Θ, ← mul_assoc, (k a m).1] using congrArg (π a * ·) e), smul_zero]

end PureShimura2.LieFrameReduction
