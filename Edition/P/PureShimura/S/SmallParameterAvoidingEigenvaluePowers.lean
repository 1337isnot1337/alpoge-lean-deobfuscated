/- Reading edition
P.M14378 · Choosing a small integer `u` so `(f u) ^ 8` avoids eigenvalue powers

Adds a quantitative bound on the rational parameter `u` from `P.M67296.gen`, together with a
witness lemma that every root shifts at least one element of `s` inside `s`.

1. Counting forbidden parameters (`exists_rat_not_eigenpower`, source lines 8–25).
   Let `ι` be finite of size `N := Fintype.card ι`, let `L, L' : Module.End ℂ (weights5 ι)`, and
   let `f : ℚ → ℂ` be injective. The matrix space `weights5 ι` has dimension `N * N`, so the
   characteristic polynomials of `L` and `L'` have at most `N * N` distinct roots each (`≤ 2 N²`
   eigenvalues in total, 12–15). Together with the `5` integers `j ∈ Icc (-2 : ℤ) 2` and at most
   `8` eighth roots of each `t ^ j` (via `Polynomial.nthRoots 8`), at most `2 N² * 5 * 8 = 80 N²`
   complex numbers `z` have `z ^ 8 = t ^ j` for some eigenvalue `t` of `L` or `L'` and
   `-2 ≤ j ≤ 2`. Since `f` is injective, `{f k | k ∈ Finset.range (80 * (N * N) + 1)}` has size
   `80 N² + 1`, so some `k ≤ 80 * (N * N)` gives `u = (k : ℚ)` with `(u : ℂ) = k` such that
   `f u` avoids all such `z` (16–25).

2. Root-shift witness in `s` (`WeightStringData.modularAction`, 26–38).
   Retained name (shared with a downstream importer; it is a witness lemma, not a modular action).
   For any root `b` in `I`, there exist `p q : s` with `q.1 = p.1 + b`. Pick `i` with
   `0 < b i * (A *ᵥ b) i` (`firstRadius.ex`) and `m ∈ s` with `wt A ϖ m i = 1`
   (`exists_mem_wt_apply_eq_one`, P.M45373). Comparing `m` and `m + Pi.single i 1` shows some
   `p ∈ s` has `b ⬝ᵥ wt A ϖ p ≠ 0` (30–34); `WeightStringData.up` then supplies either `p + b ∈ s`
   (when the pairing is `1`) or `p + (-b) ∈ s` (when it is `-1`, 35–38).

3. Quantitative version of `P.M67296.gen` (`primeToPTorsion_of_core_inputs`, 39–111).
   Retained name (shared with downstream importers; unrelated to torsion). Under the same hypotheses
   as `gen` in P.M67296 (`0 < c`, `Y * (Y * Y) = -(c : ℂ) • Y`, `G * G' = 1`, `Y * G = G * Y`),
   replaces the bare `exists_notMem` choice with `exists_rat_not_eigenpower` applied to
   `Θ * LinearMap.mulRight ℂ (G' ^ 4)` and `Θ := LinearMap.mulLeft ℂ (G ^ 4)` along the injective
   Cayley map `u ↦ (1 + u * ω) / (1 - u * ω)` (where `ω ^ 2 = -c`, 42–51). The spectral-projector
   argument of P.M67296 (53–111) then yields `u : ℚ` satisfying both
   `∃ k ≤ 80 * (Fintype.card ι * Fintype.card ι), (u : ℂ) = k` and the same two conclusions:
   `(G * levelStepCount c u Y) ^ 4` commuting with `Z` implies `Y * Z = Z * Y`, and fixing `Z`
   implies `Y * Z = 0`.
-/

import P.PureShimura.B.BoundedConjugatorPairConstruction

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset

theorem exists_rat_not_eigenpower {ι : Type} [Fintype ι] [DecidableEq ι] (L L' : Module.End ℂ (weights5 ι)) {f : ℚ → ℂ} (h : Function.Injective f) : ∃ u : ℚ,
    (∃ k ≤ 80 * (Fintype.card ι * Fintype.card ι), (u : ℂ) = k) ∧
    f u ^ 8 ∉ Set.image2 (fun (t : ℂ) (j : ℤ) => t ^ j) ({t | L.HasEigenvalue t} ∪ {t | L'.HasEigenvalue t}) (Set.Icc (-2) 2) := by
  classical
  have c : ∀ L : Module.End ℂ (weights5 ι), #L.charpoly.roots.toFinset ≤ Fintype.card ι * Fintype.card ι ∧
      ∀ t, L.HasEigenvalue t → t ∈ L.charpoly.roots.toFinset := fun L => ⟨(Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (by simp [L.charpoly_natDegree, Module.finrank_matrix])), fun t a => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots L.charpoly_monic.ne_zero).2 ((L.hasEigenvalue_iff_isRoot_charpoly t).1 a))⟩
  obtain ⟨_, u, v⟩ := exists_mem_notMem_of_card_lt_card (t := (range (80 * (Fintype.card ι * Fintype.card ι) + 1)).image fun k : ℕ => f k)
    (s := ((L.charpoly.roots.toFinset ∪ L'.charpoly.roots.toFinset) ×ˢ Icc (-2 : ℤ) 2).biUnion fun p =>
      (Polynomial.nthRoots 8 (p.1 ^ p.2)).toFinset) ((card_biUnion_le_card_mul _ _ 8 fun p _ => (Multiset.toFinset_card_le _).trans
        (Polynomial.card_nthRoots _ _)).trans_lt (by
      have := (card_union_le _ _).trans (add_le_add (c L).1 (c L').1)
      rw [card_image_of_injective (f := fun k : ℕ => f k) _ (h.comp Nat.cast_injective), card_range, card_product, show #(Icc (-2 : ℤ) 2) = 5 from rfl]
      omega))
  obtain ⟨k, n, rfl⟩ := mem_image.1 u
  exact ⟨k, ⟨k, Nat.lt_succ_iff.1 (mem_range.1 n), Rat.cast_natCast k⟩, fun ⟨t, a, j, b, e⟩ => v (mem_biUnion.2 ⟨(t, j), mem_product.2
    ⟨mem_union.2 (a.imp ((c L).2 t) ((c L').2 t)), mem_Icc.2 b⟩, Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots (by norm_num)).2 e.symm)⟩)⟩
theorem WeightStringData.modularAction {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ b : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)} (w : WeightStringData A ϖ s col)
    (h : firstRadius A I b) : ∃ p q : s, q.1 = p.1 + b := by
  obtain ⟨i, -, o⟩ := h.ex
  obtain ⟨m, a, e⟩ := w.exists_mem_wt_apply_eq_one i
  obtain ⟨p, u, v⟩ : ∃ p ∈ s, b ⬝ᵥ wt A ϖ p ≠ 0 := by
    by_contra! k
    have := k _ (w.hStepMem m a i)
    rw [w.weight_add2, dotProduct_sub, k m a, w.expTwoPiIDeriv, e] at this
    exact right_ne_zero_of_mul o.ne' (by omega)
  obtain ⟨x, y⟩ := w.up h u
  by_cases d : b ⬝ᵥ wt A ϖ p = 1
  · exact ⟨⟨p, u⟩, ⟨_, x.2 d⟩, rfl⟩
  · exact ⟨⟨_, (w.up h.neg2 u).1.2 (by rw [neg_dotProduct]; omega)⟩, ⟨p, u⟩, (neg_add_cancel_right p b).symm⟩
theorem primeToPTorsion_of_core_inputs {ι : Type} [Fintype ι] [DecidableEq ι] {Y G G' : weights5 ι} {c : ℝ} (c0 : 0 < c) (h : Y * (Y * Y) = -(c : ℂ) • Y) (i : G * G' = 1) (g : Y * G = G * Y) : ∃ u : ℚ,
    (∃ k ≤ 80 * (Fintype.card ι * Fintype.card ι), (u : ℂ) = k) ∧
    (∀ Z, (G * levelStepCount c u Y) ^ 4 * Z = Z * (G * levelStepCount c u Y) ^ 4 → Y * Z = Z * Y) ∧ ∀ Z : weights5 ι, (G * levelStepCount c u Y) ^ 4 * Z = Z → Y * Z = 0 := by
  obtain ⟨ω, o⟩ := IsAlgClosed.exists_pow_nat_eq (-c : ℂ) two_pos
  replace o := neg_eq_iff_eq_neg.1 o.symm
  have hOmegaNe : ω ≠ 0 := fun z => c0.ne' (by simpa [z] using o)
  have d : ∀ u : ℚ, 1 + u * ω ≠ 0 ∧ 1 - u * ω ≠ 0 := fun u => mul_ne_zero_iff.1 (ne_of_eq_of_ne (by rw [o]; ring) (den c0 u))
  let Θ : Module.End ℂ (weights5 ι) := LinearMap.mulLeft ℂ (G ^ 4)
  obtain ⟨u, u0, hu⟩ := exists_rat_not_eigenpower (Θ * LinearMap.mulRight ℂ (G' ^ 4)) Θ
    (f := fun u : ℚ => (1 + u * ω) / (1 - u * ω)) fun u v e => by
      beta_reduce at e
      rw [div_eq_div_iff (d u).2 (d v).2] at e
      exact_mod_cast mul_right_cancel₀ hOmegaNe (by linear_combination e / 2 : u * ω = v * ω)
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
  beta_reduce at hu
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
  refine ⟨u, u0, fun Z e => ?_, fun Z e => ?_⟩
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
