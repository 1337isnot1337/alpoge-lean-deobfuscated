/- Reading edition
Shows minuscule weights vanish for G2, F4 and E8 and that weight sets are abelian for
types A, B and C by describing roots and fundamental orbits through explicit coordinate
interval patterns.
-/

import Mathlib
import P.PureShimura.L.LieLatticeHodgeSpecifications
import P.PureShimura.C.CartanMatrixClassificationCases
set_option autoImplicit false
namespace PureShimura2.Lie
open Matrix

section
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem orbit_step_of_eq {A : Matrix ι ι ℤ} {ϖ m : ι → ℤ} (h : IsInvariantFamily A ϖ m) (i : ι) (m' : ι → ℤ)
    (e : m + Pi.single i ((ϖ - m ᵥ* A) i) = m') : IsInvariantFamily A ϖ m' := e ▸ IsInvariantFamily.s m i h

theorem root_single (A : Matrix ι ι ℤ) (i : ι) : LocalChartData3 A (Pi.single i 1) :=
  ⟨i, 0, IsInvariantFamily.z, by simp⟩

theorem orbit_reindex {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {ϖ m : ι → ℤ} (h : IsInvariantFamily M ϖ m) : IsInvariantFamily X (ϖ ∘ e.symm) (m ∘ e.symm) := by
  induction h with
  | z => exact IsInvariantFamily.z
  | s m i h ih =>
    have hWitness : ∀ j, ((m ∘ e.symm) ᵥ* X) (e j) = (m ᵥ* M) j := by
      intro j
      simp only [vecMul, dotProduct, Function.comp_apply]
      rw [← e.sum_comp]
      simp [hX]
    have key : (m + Pi.single i ((ϖ - m ᵥ* M) i)) ∘ e.symm
        = m ∘ e.symm + Pi.single (e i) ((ϖ ∘ e.symm - (m ∘ e.symm) ᵥ* X) (e i)) := by
      funext a
      obtain ⟨j, rfl⟩ := e.surjective a
      by_cases hj : j = i
      · subst hj; simp [hWitness]
      · simp [Pi.single_apply, hj, e.injective.ne hj]
    rw [key]; exact IsInvariantFamily.s _ _ ih

theorem root_reindex {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {v : ι → ℤ} (h : LocalChartData3 M v) : LocalChartData3 X (v ∘ e.symm) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨e i, m ∘ e.symm, ?_, ?_⟩
  · have h1 := orbit_reindex e hX hm
    have h2 : M i ∘ e.symm = X (e i) := by
      funext a; obtain ⟨j, rfl⟩ := e.surjective a; simp [hX]
    rwa [h2] at h1
  · funext a; obtain ⟨j, rfl⟩ := e.surjective a
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj, e.injective.ne hj]

theorem dotProduct_comp_equiv (e : ι ≃ κ) (v μ : κ → ℤ) : (v ∘ e) ⬝ᵥ (μ ∘ e) = v ⬝ᵥ μ := by
  simp only [dotProduct, Function.comp_apply]
  exact e.sum_comp (fun a => v a * μ a)

theorem minuscule_reindex {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {μ : κ → ℤ} (h : isMinuscule X μ) : isMinuscule M (μ ∘ e) := by
  intro v hWitness
  have h1 := h _ (root_reindex e hX hWitness)
  have h2 : (v ∘ e.symm) ⬝ᵥ μ = v ⬝ᵥ (μ ∘ e) := by
    rw [← dotProduct_comp_equiv e (v ∘ e.symm) μ]; simp [Function.comp_def]
  rwa [h2] at h1

theorem abelian_of_reindex {M : Matrix ι ι ℤ} {X : Matrix κ κ ℤ} (e : ι ≃ κ) (hX : ∀ a b, X (e a) (e b) = M a b)
    {𝓜 : Set (ι → ℤ)} {𝓝 : Set (κ → ℤ)} (hExistsAux : ∀ μ ∈ 𝓜, μ ∘ e.symm ∈ 𝓝) (h : Ab X 𝓝) : Ab M 𝓜 := by
  obtain ⟨ϖ, ⟨h0, hW⟩, hT⟩ := h
  refine ⟨ϖ ∘ e, ⟨?_, ?_⟩, ?_⟩
  · intro hz; apply h0; funext a
    simpa using congrFun hz (e.symm a)
  · exact minuscule_reindex e (fun a b => by simp [hX]) hW
  · intro μ hμ m m' hm hm'
    have e1 : (ϖ ∘ e) ∘ e.symm = ϖ := by funext a; simp
    have h1 := orbit_reindex e hX hm
    have h2 := orbit_reindex e hX hm'
    rw [e1] at h1 h2
    have t := hT _ (hExistsAux μ hμ) _ _ h1 h2
    have e2 : (m ∘ e.symm - m' ∘ e.symm) ⬝ᵥ (μ ∘ e.symm) = (m - m') ⬝ᵥ μ := by
      rw [← dotProduct_comp_equiv e.symm (m - m') μ]; rfl
    rwa [e2] at t
end

open CartanMatrix

theorem minuscule_G2_eq_zero (μ : Fin 2 → ℤ) (h : isMinuscule G₂ μ) : μ = 0 := by
  have s0 := h _ (root_single G₂ 0)
  have s1 := h _ (root_single G₂ 1)
  have hRoot20 := h ![2, 3] ⟨0, ![-1, -3], orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -3] (by decide)) 0 ![-1, -3] (by decide), by decide⟩
  have r1 := h ![1, 3] ⟨0, ![0, -3], orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -3] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 hRoot20 r1
  simp at s0 s1 hRoot20 r1
  obtain ⟨z0, hOneLeZ2⟩ : μ 0 = 0 ∧ μ 1 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with hMuZero | hMuZero | hMuZero <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with hMuOne | hMuOne | hMuOne <;>
    omega
  funext j
  fin_cases j <;> simp [z0, hOneLeZ2]

theorem minuscule_F4_eq_zero (μ : Fin 4 → ℤ) (h : isMinuscule F₄ μ) : μ = 0 := by
  have s0 := h _ (root_single F₄ 0)
  have s1 := h _ (root_single F₄ 1)
  have s2 := h _ (root_single F₄ 2)
  have hF4Three := h _ (root_single F₄ 3)
  have hRoot20 := h ![1, 3, 4, 2] ⟨0, ![0, -3, -4, -2], orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide), by decide⟩
  have r1 := h ![2, 3, 4, 2] ⟨0, ![-1, -3, -4, -2], orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide)) 1 ![0, -3, -4, -2] (by decide)) 0 ![-1, -3, -4, -2] (by decide), by decide⟩
  have r2 := h ![1, 2, 4, 2] ⟨0, ![0, -2, -4, -2], orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide)) 2 ![0, -2, -4, -2] (by decide), by decide⟩
  have hRoot1222 := h ![1, 2, 2, 2] ⟨0, ![0, -2, -2, -2], orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide)) 3 ![0, -2, -2, -2] (by decide), by decide⟩
  have hRoot1122 := h ![1, 1, 2, 2] ⟨0, ![0, -1, -2, -2], orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 3 ![0, -1, -2, -2] (by decide), by decide⟩
  have hRoot0122 := h ![0, 1, 2, 2] ⟨1, ![0, 0, -2, -2], orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 2 ![0, 0, -2, 0] (by decide)) 3 ![0, 0, -2, -2] (by decide), by decide⟩
  have hRoot1220 := h ![1, 2, 2, 0] ⟨0, ![0, -2, -2, 0], orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide)) 1 ![0, -2, -2, 0] (by decide), by decide⟩
  have hRoot1120 := h ![1, 1, 2, 0] ⟨0, ![0, -1, -2, 0], orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -1, 0, 0] (by decide)) 2 ![0, -1, -2, 0] (by decide), by decide⟩
  have hRoot0120 := h ![0, 1, 2, 0] ⟨1, ![0, 0, -2, 0], orbit_step_of_eq (IsInvariantFamily.z) 2 ![0, 0, -2, 0] (by decide), by decide⟩
  have hRoot1100 := h ![1, 1, 0, 0] ⟨0, ![0, -1, 0, 0], orbit_step_of_eq (IsInvariantFamily.z) 1 ![0, -1, 0, 0] (by decide), by decide⟩
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, abs_le] at s0 s1 s2 hF4Three hRoot20 r1 r2 hRoot1222 hRoot1122 hRoot0122 hRoot1220 hRoot1120 hRoot0120 hRoot1100
  simp at s0 s1 s2 hF4Three hRoot20 r1 r2 hRoot1222 hRoot1122 hRoot0122 hRoot1220 hRoot1120 hRoot0120 hRoot1100
  obtain ⟨z0, hOneLeZ2, hMuTwo2, hMuThree2⟩ : μ 0 = 0 ∧ μ 1 = 0 ∧ μ 2 = 0 ∧ μ 3 = 0 := by
    rcases (show μ 0 = -1 ∨ μ 0 = 0 ∨ μ 0 = 1 by omega) with hMuZero | hMuZero | hMuZero <;>
    rcases (show μ 1 = -1 ∨ μ 1 = 0 ∨ μ 1 = 1 by omega) with hMuOne | hMuOne | hMuOne <;>
    rcases (show μ 2 = -1 ∨ μ 2 = 0 ∨ μ 2 = 1 by omega) with hMuTwo | hMuTwo | hMuTwo <;>
    rcases (show μ 3 = -1 ∨ μ 3 = 0 ∨ μ 3 = 1 by omega) with hMuThree | hMuThree | hMuThree <;>
    omega
  funext j
  fin_cases j <;> simp [z0, hOneLeZ2, hMuTwo2, hMuThree2]

section FixesCombinedOffsets
open CartanMatrix

theorem single_vecMul_eq_row {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) (i : ι) :
    Pi.single i 1 ᵥ* M = M i := by
  funext j; simp [vecMul, dotProduct, Pi.single_apply]

theorem root_reflect {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {v : ι → ℤ}
    (h : LocalChartData3 M v) (k : ι) : LocalChartData3 M (v - Pi.single k ((v ᵥ* M) k)) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  refine ⟨i, _, IsInvariantFamily.s m k hm, ?_⟩
  rw [sub_vecMul, single_vecMul_eq_row, sub_sub]

def coordOrZero {N : ℕ} (v : Fin N → ℤ) (p : ℕ) : ℤ := if h : p < N then v ⟨p, h⟩ else 0

theorem apply_eq_coordOrZero {N : ℕ} (v : Fin N → ℤ) (j : Fin N) : v j = coordOrZero v j.val := by
  simp [coordOrZero, j.isLt]

theorem sum_ite_eq_coordOrZero {N : ℕ} (v : Fin N → ℤ) (p : ℕ) :
    ∑ j : Fin N, (if j.val = p then v j else 0) = coordOrZero v p := by
  unfold coordOrZero
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem ⟨p, h⟩ (Finset.mem_univ _)]
    · simp
    · intro b _ hb; simp only [ite_eq_right_iff]; intro hb'; exact absurd (Fin.ext hb') hb
  · apply Finset.sum_eq_zero; intro j _; have := j.isLt
    simp only [ite_eq_right_iff]; intro hj; omega

theorem coordOrZero_sub_single {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    coordOrZero (v - Pi.single k c) p = coordOrZero v p - if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold coordOrZero
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem coordOrZero_add_single {N : ℕ} (v : Fin N → ℤ) (k : Fin N) (c : ℤ) (p : ℕ) :
    coordOrZero (v + Pi.single k c) p = coordOrZero v p + if p = k.val then c else 0 := by
  have hk := k.isLt
  unfold coordOrZero
  by_cases h1 : p < N
  · simp [h1, Pi.single_apply, Fin.ext_iff]
  · simp only [h1, dite_false]; rw [if_neg (by omega)]; simp

theorem coordOrZero_interval {N : ℕ} (s : ℤ) (a b p : ℕ) :
    coordOrZero (fun j : Fin N => if a ≤ j.val ∧ j.val < b then s else 0) p
      = if a ≤ p ∧ p < b ∧ p < N then s else 0 := by
  unfold coordOrZero; by_cases h : p < N <;> simp [h]

theorem vecMul_typeA_apply {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* A N) k = 2 * coordOrZero v k.val - (if 0 < k.val then coordOrZero v (k.val - 1) else 0)
      - coordOrZero v (k.val + 1) := by
  have e : (v ᵥ* A N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [A, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then coordOrZero v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, sum_ite_eq_coordOrZero]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq_coordOrZero, sum_ite_eq_coordOrZero, e2]

def isSignedInterval (N : ℕ) (x : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ s : ℤ, a < b ∧ b ≤ N ∧ (s = 1 ∨ s = -1) ∧
  ∀ p, x p = if a ≤ p ∧ p < b then s else 0

theorem signedInterval_reflect {N : ℕ} {x : ℕ → ℤ} (h : isSignedInterval N x) (k : ℕ) (hk : k < N) :
    isSignedInterval N (fun p => x p - if p = k then 2 * x k - (if 0 < k then x (k - 1) else 0) - x (k + 1) else 0) := by
  obtain ⟨a, b, s, hab, hNonneg49, hs, hx⟩ := h
  simp only [hx]
  by_cases c1 : k + 1 = a
  · exact ⟨a - 1, b, s, by omega, hNonneg49, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k = b
  · exact ⟨a, b + 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases finiteness_branch_of_auxiliary_results : k = a ∧ k + 1 = b
  · exact ⟨a, b, -s, hab, hNonneg49, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases slotLabels : k = a
  · exact ⟨a + 1, b, s, by omega, hNonneg49, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases widthFactor : k + 1 = b
  · exact ⟨a, b - 1, s, by omega, by omega, hs, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨a, b, s, hab, hNonneg49, hs, fun p => by dsimp only; split_ifs <;> omega⟩

theorem typeA_root_signedInterval {N : ℕ} {v : Fin N → ℤ} (h : LocalChartData3 (A N) v) : isSignedInterval N (coordOrZero v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨i.val, i.val + 1, 1, by omega, by omega, by omega, fun p => ?_⟩
    unfold coordOrZero
    by_cases h1 : p < N <;> simp [h1, Pi.single_apply, Fin.ext_iff] <;> (try split_ifs) <;> omega
  | s m k hm ih =>
    have e1 : A N i - m ᵥ* A N = (Pi.single i 1 - m) ᵥ* A N := by rw [sub_vecMul, single_vecMul_eq_row]
    rw [e1, ← sub_sub]
    have := signedInterval_reflect ih k.val k.isLt
    convert this using 1; funext p; rw [coordOrZero_sub_single, vecMul_typeA_apply]

def isPrefixIndicator (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ b ≤ N, ∀ p, y p = if p < b then 1 else 0

theorem prefixIndicator_step {N : ℕ} {y : ℕ → ℤ} (h : isPrefixIndicator N y) (k : ℕ) (hk : k < N) :
    isPrefixIndicator N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0) - y (k + 1))) else 0) := by
  obtain ⟨b, hb, hy⟩ := h
  simp only [hy]
  by_cases c1 : k = b
  · exact ⟨b + 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  by_cases c2 : k + 1 = b
  · exact ⟨b - 1, by omega, fun p => by dsimp only; split_ifs <;> omega⟩
  · exact ⟨b, hb, fun p => by dsimp only; split_ifs <;> omega⟩

theorem typeA_orbit_prefix {N : ℕ} {m : Fin N → ℤ}
    (h : IsInvariantFamily (A N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : isPrefixIndicator N (coordOrZero m) := by
  induction h with
  | z => exact ⟨0, by omega, fun p => by simp [coordOrZero]⟩
  | s m k hm ih =>
    have := prefixIndicator_step ih k.val k.isLt
    convert this using 1; funext p
    simp only [coordOrZero_add_single, Pi.sub_apply, vecMul_typeA_apply]

theorem typeA_interval_root_aux {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 1 + d ≤ N →
    LocalChartData3 (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < a + 1 + d then 1 else 0)
  | 0, hN => by
    have := root_single (A N) ⟨a, by omega⟩
    convert this using 1; funext j
    simp only [Pi.single_apply, Fin.ext_iff, Fin.val_mk]; split_ifs <;> omega
  | d + 1, hN => by
    have := root_reflect (typeA_interval_root_aux (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
    convert this using 1; funext j
    rw [Pi.sub_apply, vecMul_typeA_apply]
    simp only [coordOrZero_interval, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
    split_ifs <;> omega

theorem typeA_interval_root {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b ≤ N) :
    LocalChartData3 (A N) (fun j : Fin N => if a ≤ j.val ∧ j.val < b then 1 else 0) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact typeA_interval_root_aux a d hb

theorem typeA_abelian (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (hMem100 : ∀ μ ∈ 𝓜, isMinuscule (A N) μ) :
    Ab (A N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [A_transpose]
    intro v hWitness
    obtain ⟨a, b, s, hab, hNonneg49, hs, hx⟩ := typeA_root_signedInterval hWitness
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq_coordOrZero, hx, abs_le]; split_ifs <;> omega
  · intro μ hμ m m' hm hm'
    obtain ⟨b, hb, hx⟩ := typeA_orbit_prefix hm
    obtain ⟨b', hb', hx'⟩ := typeA_orbit_prefix hm'
    have hM := hMem100 μ hμ
    rcases lt_trichotomy b' b with hlt | heq | hgt
    · have e : m - m' = fun j : Fin N => if b' ≤ j.val ∧ j.val < b then 1 else 0 := by
        funext j; rw [Pi.sub_apply, apply_eq_coordOrZero m, apply_eq_coordOrZero m', hx, hx']; split_ifs <;> omega
      rw [e]; exact (le_abs_self _).trans (hM _ (typeA_interval_root b' b hlt hb))
    · subst heq
      have e : m - m' = 0 := by
        funext j; rw [Pi.sub_apply, apply_eq_coordOrZero m, apply_eq_coordOrZero m', hx, hx']; simp
      rw [e, zero_dotProduct]; norm_num
    · have e : m - m' = -(fun j : Fin N => if b ≤ j.val ∧ j.val < b' then 1 else 0) := by
        funext j; rw [Pi.sub_apply, Pi.neg_apply, apply_eq_coordOrZero m, apply_eq_coordOrZero m', hx, hx']
        split_ifs <;> omega
      rw [e, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ (typeA_interval_root b b' hgt hb'))

end FixesCombinedOffsets

section ThreeCirclesBound
open CartanMatrix

theorem coordOrZero_of_fun {N : ℕ} (f : ℕ → ℤ) (p : ℕ) :
    coordOrZero (fun j : Fin N => f j.val) p = if p < N then f p else 0 := by
  unfold coordOrZero; split_ifs <;> rfl

theorem vecMul_typeC_apply {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* C N) k = 2 * coordOrZero v k.val - (if 0 < k.val then coordOrZero v (k.val - 1) else 0)
      - (if k.val + 2 = N then 2 * coordOrZero v (k.val + 1) else coordOrZero v (k.val + 1)) := by
  have hk := k.isLt
  have e : (v ᵥ* C N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0)
      - (if k.val + 2 = N then 2 else 1) * (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [C, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then coordOrZero v (k.val - 1) else 0) := by
    by_cases h : 0 < k.val <;> simp [h, sum_ite_eq_coordOrZero]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_ite_eq_coordOrZero, sum_ite_eq_coordOrZero, e2]
  split_ifs <;> ring

theorem vecMul_typeB_apply {N : ℕ} (v : Fin N → ℤ) (k : Fin N) :
    (v ᵥ* B N) k = 2 * coordOrZero v k.val
      - (if 0 < k.val then (if k.val + 1 = N then 2 * coordOrZero v (k.val - 1) else coordOrZero v (k.val - 1)) else 0)
      - coordOrZero v (k.val + 1) := by
  have hk := k.isLt
  have e : (v ᵥ* B N) k = ∑ j : Fin N, (2 * (if j.val = k.val then v j else 0)
      - (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0)
      - (if j.val = k.val + 1 then v j else 0)) := by
    simp only [vecMul, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj := j.isLt
    simp only [B, of_apply, Fin.ext_iff]
    split_ifs <;> omega
  have e2 : (∑ j : Fin N, (if 0 < k.val then (if k.val + 1 = N then 2 else 1) * (if j.val = k.val - 1 then v j else 0) else 0))
      = (if 0 < k.val then (if k.val + 1 = N then 2 * coordOrZero v (k.val - 1) else coordOrZero v (k.val - 1)) else 0) := by
    by_cases h : 0 < k.val
    · simp only [h, if_true]; rw [← Finset.mul_sum, sum_ite_eq_coordOrZero]; split_ifs <;> ring
    · simp [h]
  rw [e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_ite_eq_coordOrZero, sum_ite_eq_coordOrZero, e2]

theorem root_reflect_of_eq {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f g : ℕ → ℤ}
    (h : LocalChartData3 X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : (fun j : Fin N => g j.val) = (fun j : Fin N => f j.val) - Pi.single k (((fun j : Fin N => f j.val) ᵥ* X) k)) :
    LocalChartData3 X (fun j : Fin N => g j.val) := e ▸ root_reflect h k

def hasUnitIncrements (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, -1 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem unitIncrements_reflect {N : ℕ} {y : ℕ → ℤ} (h : hasUnitIncrements N y) (k : ℕ) (hk : k < N) :
    hasUnitIncrements N (fun p => y p - if p = k then 2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases hLtN : p + 1 < N
      · have h3 := hd (p + 1) hLtN
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem typeB_root_unitIncrements {N : ℕ} {v : Fin N → ℤ} (h : LocalChartData3 (B N) v) : hasUnitIncrements N (coordOrZero v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · unfold coordOrZero; rw [dif_neg (by omega)]
    · have e : ∀ q, coordOrZero (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
        intro q; unfold coordOrZero
        by_cases h1 : q < N
        · simp [h1, Pi.single_apply, Fin.ext_iff]
        · simp only [h1, dite_false]; rw [if_neg (by omega)]
      rw [e, e]; split_ifs <;> omega
  | s m k hm ih =>
    have e1 : B N i - m ᵥ* B N = (Pi.single i 1 - m) ᵥ* B N := by rw [sub_vecMul, single_vecMul_eq_row]
    rw [e1, ← sub_sub]
    have := unitIncrements_reflect ih k.val k.isLt
    convert this using 1; funext p; rw [coordOrZero_sub_single, vecMul_typeB_apply]

def isTypeCOrbitShape (N : ℕ) (y : ℕ → ℤ) : Prop :=
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = if p < a then 1 else 0) ∨
  (∃ a, a + 1 ≤ N ∧ ∀ p, y p = (if p < a then 1 else 2) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0))

theorem typeCOrbitShape_step {N : ℕ} {y : ℕ → ℤ} (h : isTypeCOrbitShape N y) (k : ℕ) (hk : k < N) :
    isTypeCOrbitShape N (fun p => y p + if p = k then ((if k = 0 then 1 else 0)
      - (2 * y k - (if 0 < k then y (k - 1) else 0)
        - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)))) else 0) := by
  rcases h with ⟨a, ha, hy⟩ | ⟨a, ha, hy⟩
  · have hyPos := hy k; have hPrev5 := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k = a ∧ a + 1 < N
    · exact Or.inl ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k = a
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases finiteness_branch_of_auxiliary_results : k + 1 = a
    · exact Or.inl ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
  · have hyPos := hy k; have hPrev5 := hy (k - 1); have y2 := hy (k + 1)
    by_cases c1 : k + 1 = N ∧ a + 1 = N
    · exact Or.inl ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩
    by_cases c2 : k + 1 = a
    · exact Or.inr ⟨a - 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    by_cases finiteness_branch_of_auxiliary_results : k = a ∧ a + 1 < N
    · exact Or.inr ⟨a + 1, by omega, fun p => by have := hy p; dsimp only; omega⟩
    · exact Or.inr ⟨a, ha, fun p => by have := hy p; dsimp only; omega⟩

theorem typeC_orbit_shape {N : ℕ} (hN : 0 < N) {m : Fin N → ℤ}
    (h : IsInvariantFamily (C N) (fun j : Fin N => if j.val = 0 then 1 else 0) m) : isTypeCOrbitShape N (coordOrZero m) := by
  induction h with
  | z => exact Or.inl ⟨0, by omega, fun p => by simp [coordOrZero]⟩
  | s m k hm ih =>
    have := typeCOrbitShape_step ih k.val k.isLt
    convert this using 1; funext p
    simp only [coordOrZero_add_single, Pi.sub_apply, vecMul_typeC_apply]

theorem root_reflect_of_coord_eq {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : LocalChartData3 X (fun j : Fin N => f j.val)) (k : Fin N)
    (e : ∀ p, p < N → g p = f p - if p = k.val then ((fun j : Fin N => f j.val) ᵥ* X) k else 0) :
    LocalChartData3 X (fun j : Fin N => g j.val) := by
  have := root_reflect h k
  convert this using 1
  funext j; rw [e j.val j.isLt]; simp [Pi.single_apply, Fin.ext_iff]

theorem root_congr_coord {N : ℕ} {X : Matrix (Fin N) (Fin N) ℤ} {f : ℕ → ℤ} (g : ℕ → ℤ)
    (h : LocalChartData3 X (fun j : Fin N => f j.val)) (e : ∀ p, p < N → f p = g p) :
    LocalChartData3 X (fun j : Fin N => g j.val) := by
  convert h using 1; funext j; exact (e j.val j.isLt).symm

def unitAt (i p : ℕ) : ℤ := if p = i then 1 else 0

def intervalIndicator2 (a b p : ℕ) : ℤ := if a ≤ p ∧ p < b then 1 else 0

theorem root_unitAt {N : ℕ} (X : Matrix (Fin N) (Fin N) ℤ) (i : ℕ) (hi : i < N) :
    LocalChartData3 X (fun j : Fin N => unitAt i j.val) := by
  convert root_single X ⟨i, hi⟩ using 1; funext j; simp [unitAt, Pi.single_apply, Fin.ext_iff]

theorem typeC_interval_root_aux {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    LocalChartData3 (C N) (fun j : Fin N => intervalIndicator2 a (a + 1 + d) j.val)
  | 0, hN => root_congr_coord _ (root_unitAt (C N) a (by omega)) (fun p _ => by simp only [unitAt, intervalIndicator2]; omega)
  | d + 1, hN => root_reflect_of_coord_eq (N := N) (f := intervalIndicator2 a (a + 1 + d)) _ (typeC_interval_root_aux (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [vecMul_typeC_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, intervalIndicator2]; omega)

theorem typeC_interval_root {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) :
    LocalChartData3 (C N) (fun j : Fin N => intervalIndicator2 a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact typeC_interval_root_aux a d (by omega)

def typeCLongProfile (N a b : ℕ) (p : ℕ) : ℤ :=
  (if a ≤ p then 1 else 0) + (if b ≤ p then 1 else 0) - (if N ≤ p + 1 then 1 else 0) - (if N ≤ p then 1 else 0)

theorem typeC_long_root_base {N : ℕ} (hN : 2 ≤ N) : LocalChartData3 (C N) (fun j : Fin N => typeCLongProfile N (N - 2) (N - 1) j.val) :=
  root_reflect_of_coord_eq (N := N) (f := unitAt (N - 2)) _ (root_unitAt (C N) (N - 2) (by omega)) ⟨N - 1, by omega⟩
    (fun p hp => by rw [vecMul_typeC_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, typeCLongProfile, unitAt]; omega)

theorem typeC_long_root_left_aux {N : ℕ} : ∀ d : ℕ, d + 2 ≤ N →
    LocalChartData3 (C N) (fun j : Fin N => typeCLongProfile N (N - 2 - d) (N - 1) j.val)
  | 0, hN => root_congr_coord _ (typeC_long_root_base (N := N) hN) (fun p _ => by simp only [typeCLongProfile, unitAt]; omega)
  | d + 1, hN => root_reflect_of_coord_eq (N := N) (f := typeCLongProfile N (N - 2 - d) (N - 1)) _ (typeC_long_root_left_aux (N := N) d (by omega)) ⟨N - 2 - (d + 1), by omega⟩
      (fun p hp => by rw [vecMul_typeC_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, typeCLongProfile]; omega)

theorem typeC_long_root_right_aux {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N →
    LocalChartData3 (C N) (fun j : Fin N => typeCLongProfile N a (N - 1 - d) j.val)
  | 0, hN => root_congr_coord _ (typeC_long_root_left_aux (N := N) (N - 2 - a) (by omega)) (fun p _ => by simp only [typeCLongProfile, unitAt]; omega)
  | d + 1, hN => root_reflect_of_coord_eq (N := N) (f := typeCLongProfile N a (N - 1 - d)) _ (typeC_long_root_right_aux (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [vecMul_typeC_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, typeCLongProfile]; omega)

theorem typeC_long_root_diag_aux {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N →
    LocalChartData3 (C N) (fun j : Fin N => typeCLongProfile N (N - 1 - d) (N - 1 - d) j.val)
  | 0, hN => root_congr_coord _ (root_unitAt (C N) (N - 1) (by omega)) (fun p _ => by simp only [typeCLongProfile, unitAt]; omega)
  | d + 1, hN => root_reflect_of_coord_eq (N := N) (f := typeCLongProfile N (N - 1 - d) (N - 1 - d)) _ (typeC_long_root_diag_aux (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [vecMul_typeC_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, typeCLongProfile]; omega)

theorem typeC_long_root {N : ℕ} (a b : ℕ) (ha : a + 1 ≤ N) (hb : b + 1 ≤ N) :
    LocalChartData3 (C N) (fun j : Fin N => typeCLongProfile N a b j.val) := by
  rcases lt_trichotomy a b with h | h | h
  · exact root_congr_coord _ (typeC_long_root_right_aux (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [typeCLongProfile, unitAt]; omega)
  · subst h
    exact root_congr_coord _ (typeC_long_root_diag_aux (N := N) (N - 1 - a) (by omega)) (fun p _ => by simp only [typeCLongProfile, unitAt]; omega)
  · exact root_congr_coord _ (typeC_long_root_right_aux (N := N) b (N - 1 - a) (by omega)) (fun p _ => by simp only [typeCLongProfile, unitAt]; omega)

theorem typeC_abelian (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (hMem100 : ∀ μ ∈ 𝓜, isMinuscule (C N) μ) :
    Ab (C N) 𝓜 := by
  refine ⟨fun j => if j.val = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨0, hN⟩; simp at this
  · rw [C_transpose]
    intro v hWitness
    obtain ⟨_, hd⟩ := typeB_root_unitIncrements hWitness
    have := hd 0 hN
    simp only [dotProduct, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq_coordOrZero, abs_le]; simpa using this
  · intro μ hμ m m' hm hm'
    have hM := hMem100 μ hμ
    have use : ∀ f : ℕ → ℤ, LocalChartData3 (C N) (fun j : Fin N => f j.val) →
        (m - m' = (fun j : Fin N => f j.val) ∨ m - m' = -(fun j : Fin N => f j.val)) → (m - m') ⬝ᵥ μ ≤ 1 := by
      intro f hf h
      rcases h with h | h
      · rw [h]; exact (le_abs_self _).trans (hM _ hf)
      · rw [h, neg_dotProduct]; exact (neg_le_abs _).trans (hM _ hf)
    have zero : m - m' = 0 → (m - m') ⬝ᵥ μ ≤ 1 := fun h => by rw [h, zero_dotProduct]; norm_num
    have ex : ∀ f : ℕ → ℤ, (∀ p, p < N → coordOrZero m p - coordOrZero m' p = f p) → m - m' = fun j : Fin N => f j.val := by
      intro f hf; funext j; rw [Pi.sub_apply, apply_eq_coordOrZero m, apply_eq_coordOrZero m', hf _ j.isLt]
    have norm_exp_div_two_mul : ∀ f : ℕ → ℤ, (∀ p, p < N → coordOrZero m p - coordOrZero m' p = -f p) →
        m - m' = -(fun j : Fin N => f j.val) := by
      intro f hf; funext j; rw [Pi.sub_apply, Pi.neg_apply, apply_eq_coordOrZero m, apply_eq_coordOrZero m', hf _ j.isLt]
    rcases typeC_orbit_shape hN hm with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩ <;>
      rcases typeC_orbit_shape hN hm' with ⟨b, hb, hx'⟩ | ⟨b, hb, hx'⟩
    · rcases lt_trichotomy b a with h | h | h
      · exact use _ (typeC_interval_root b a h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold intervalIndicator2; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, apply_eq_coordOrZero m, apply_eq_coordOrZero m', hx, hx']; simp)
      · exact use _ (typeC_interval_root a b h (by omega)) (Or.inr (norm_exp_div_two_mul _ fun p _ => by rw [hx, hx']; unfold intervalIndicator2; omega))
    · exact use _ (typeC_long_root b a hb ha) (Or.inr (norm_exp_div_two_mul _ fun p _ => by rw [hx, hx']; unfold typeCLongProfile; omega))
    · exact use _ (typeC_long_root a b ha hb) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold typeCLongProfile; omega))
    · rcases lt_trichotomy a b with h | h | h
      · exact use _ (typeC_interval_root a b h (by omega)) (Or.inl (ex _ fun p _ => by rw [hx, hx']; unfold intervalIndicator2; omega))
      · subst h; exact zero (by funext j; rw [Pi.sub_apply, apply_eq_coordOrZero m, apply_eq_coordOrZero m', hx, hx']; simp)
      · exact use _ (typeC_interval_root b a h (by omega)) (Or.inr (norm_exp_div_two_mul _ fun p _ => by rw [hx, hx']; unfold intervalIndicator2; omega))

end ThreeCirclesBound

section DimensionBounds
open CartanMatrix

theorem coordOrZero_sub {N : ℕ} (v w : Fin N → ℤ) (p : ℕ) : coordOrZero (v - w) p = coordOrZero v p - coordOrZero w p := by
  unfold coordOrZero; split_ifs <;> simp

def isTypeCRootShape (N : ℕ) (y : ℕ → ℤ) : Prop := ∃ a b : ℕ, ∃ hNeAB hbStep : ℤ, a < N ∧ b < N ∧ (hNeAB = 1 ∨ hNeAB = -1) ∧
  (hbStep = 1 ∨ hbStep = -1) ∧ (a ≠ b ∨ hNeAB = hbStep) ∧ ∀ p, y p = if p + 1 < N then
    (if a ≤ p then hNeAB else 0) + (if b ≤ p then hbStep else 0) else if p + 1 = N then (hNeAB + hbStep) / 2 else 0

theorem typeCRootShape_reflect {N : ℕ} {y : ℕ → ℤ} (h : isTypeCRootShape N y) (k : ℕ) (hk : k < N) :
    isTypeCRootShape N (fun p => y p - if p = k then 2 * y k - (if 0 < k then y (k - 1) else 0)
      - (if k + 2 = N then 2 * y (k + 1) else y (k + 1)) else 0) := by
  obtain ⟨a, b, hNeAB, hbStep, ha, hb, hsa, hSign8, hab, hy⟩ := h
  have hyPos := hy k; have hPrev5 := hy (k - 1); have y2 := hy (k + 1)
  have hSwapExists : ∀ c : ℕ, ∃ c', (c = k ∧ c' = k + 1) ∨ (c = k + 1 ∧ c' = k) ∨ (c ≠ k ∧ c ≠ k + 1 ∧ c' = c) := by
    intro c
    by_cases h1 : c = k
    · exact ⟨k + 1, Or.inl ⟨h1, rfl⟩⟩
    by_cases h2 : c = k + 1
    · exact ⟨k, Or.inr (Or.inl ⟨h2, rfl⟩)⟩
    exact ⟨c, Or.inr (Or.inr ⟨h1, h2, rfl⟩)⟩
  have hSignFlipExists : ∀ (c : ℕ) (s : ℤ), ∃ s' : ℤ, (c = k ∧ s' = -s) ∨ (c ≠ k ∧ s' = s) := by
    intro c s
    by_cases h1 : c = k
    · exact ⟨-s, Or.inl ⟨h1, rfl⟩⟩
    · exact ⟨s, Or.inr ⟨h1, rfl⟩⟩
  by_cases hLtN : k + 1 < N
  · obtain ⟨a', ha'⟩ := hSwapExists a
    obtain ⟨b', hb'⟩ := hSwapExists b
    refine ⟨a', b', hNeAB, hbStep, by omega, by omega, hsa, hSign8, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega
  · obtain ⟨sa', hAbsABound⟩ := hSignFlipExists a hNeAB
    obtain ⟨sbWitness, hAbsBBound⟩ := hSignFlipExists b hbStep
    refine ⟨a, b, sa', sbWitness, ha, hb, by omega, by omega, by omega, fun p => ?_⟩
    have := hy p; dsimp only; omega

theorem typeC_root_shape {N : ℕ} {v : Fin N → ℤ} (h : LocalChartData3 (C N) v) : isTypeCRootShape N (coordOrZero v) := by
  obtain ⟨i, m, hm, rfl⟩ := h
  induction hm with
  | z =>
    have := i.isLt
    have e : ∀ q, coordOrZero (Pi.single i 1 - 0 : Fin N → ℤ) q = if q = i.val then 1 else 0 := by
      intro q; unfold coordOrZero
      by_cases h1 : q < N
      · simp [h1, Pi.single_apply, Fin.ext_iff]
      · simp only [h1, dite_false]; rw [if_neg (by omega)]
    by_cases h1 : i.val + 1 < N
    · exact ⟨i.val, i.val + 1, 1, -1, by omega, h1, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
    · exact ⟨i.val, i.val, 1, 1, by omega, by omega, by omega, by omega, by omega, fun p => by rw [e]; omega⟩
  | s m k hm ih =>
    have e1 : C N i - m ᵥ* C N = (Pi.single i 1 - m) ᵥ* C N := by rw [sub_vecMul, single_vecMul_eq_row]
    rw [e1, ← sub_sub]
    have := typeCRootShape_reflect ih k.val k.isLt
    convert this using 1; funext p; rw [coordOrZero_sub_single, vecMul_typeC_apply]

def hasMonotoneUnitSteps (N : ℕ) (y : ℕ → ℤ) : Prop := (∀ p, N ≤ p → y p = 0) ∧
  ∀ p < N, 0 ≤ y p - (if 0 < p then y (p - 1) else 0) ∧ y p - (if 0 < p then y (p - 1) else 0) ≤ 1

theorem monotoneUnitSteps_step {N : ℕ} {y : ℕ → ℤ} (h : hasMonotoneUnitSteps N y) (k : ℕ) (hk : k < N) :
    hasMonotoneUnitSteps N (fun p => y p + if p = k then ((if k + 1 = N then 1 else 0) - (2 * y k
      - (if 0 < k then (if k + 1 = N then 2 * y (k - 1) else y (k - 1)) else 0) - y (k + 1))) else 0) := by
  obtain ⟨hz, hd⟩ := h
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · dsimp only; rw [hz p hp, if_neg (by omega)]; ring
  · dsimp only
    have h2 := hd k hk
    by_cases c1 : p = k
    · subst c1
      by_cases hLtN : p + 1 < N
      · have h3 := hd (p + 1) hLtN
        simp only [Nat.add_sub_cancel, show 0 < p + 1 from by omega, if_true] at h3
        split_ifs at h2 ⊢ <;> omega
      · have h4 := hz (p + 1) (by omega)
        rw [h4]; split_ifs at h2 ⊢ <;> omega
    by_cases c2 : p = k + 1
    · subst c2
      simp only [Nat.add_sub_cancel, show 0 < k + 1 from by omega, if_true]
      split_ifs at h2 ⊢ <;> omega
    · have h1 := hd p hp
      rw [if_neg c1]
      by_cases c0 : 0 < p
      · rw [if_pos c0, if_neg (show p - 1 ≠ k by omega)]; rw [if_pos c0] at h1; omega
      · rw [if_neg c0]; rw [if_neg c0] at h1; omega

theorem typeB_orbit_monotone {N : ℕ} {m : Fin N → ℤ}
    (h : IsInvariantFamily (B N) (fun j : Fin N => if j.val + 1 = N then 1 else 0) m) : hasMonotoneUnitSteps N (coordOrZero m) := by
  induction h with
  | z => exact ⟨fun p _ => by simp [coordOrZero], fun p _ => by simp [coordOrZero]⟩
  | s m k hm ih =>
    have := monotoneUnitSteps_step ih k.val k.isLt
    convert this using 1; funext p
    simp only [coordOrZero_add_single, Pi.sub_apply, vecMul_typeB_apply]

def doubleTailIndicator (N a b p : ℕ) : ℤ := intervalIndicator2 a N p + intervalIndicator2 b N p

theorem typeB_tail_root_aux {N : ℕ} : ∀ d : ℕ, d + 1 ≤ N → LocalChartData3 (B N) (fun j : Fin N => intervalIndicator2 (N - 1 - d) N j.val)
  | 0, hN => root_congr_coord _ (root_unitAt (B N) (N - 1) (by omega)) (fun p _ => by simp only [unitAt, intervalIndicator2]; omega)
  | d + 1, hN => root_reflect_of_coord_eq (N := N) (f := intervalIndicator2 (N - 1 - d) N) _ (typeB_tail_root_aux (N := N) d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [vecMul_typeB_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, intervalIndicator2]; omega)

theorem typeB_tail_root {N : ℕ} (i : ℕ) (hi : i < N) : LocalChartData3 (B N) (fun j : Fin N => intervalIndicator2 i N j.val) :=
  root_congr_coord _ (typeB_tail_root_aux (N := N) (N - 1 - i) (by omega)) (fun p _ => by simp only [intervalIndicator2]; omega)

theorem typeB_interval_root_aux {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → LocalChartData3 (B N) (fun j : Fin N => intervalIndicator2 a (a + 1 + d) j.val)
  | 0, hN => root_congr_coord _ (root_unitAt (B N) a (by omega)) (fun p _ => by simp only [unitAt, intervalIndicator2]; omega)
  | d + 1, hN => root_reflect_of_coord_eq (N := N) (f := intervalIndicator2 a (a + 1 + d)) _ (typeB_interval_root_aux (N := N) a d (by omega)) ⟨a + 1 + d, by omega⟩
      (fun p hp => by rw [vecMul_typeB_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, intervalIndicator2]; omega)

theorem typeB_interval_root {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b + 1 ≤ N) : LocalChartData3 (B N) (fun j : Fin N => intervalIndicator2 a b j.val) := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  exact typeB_interval_root_aux a d (by omega)

theorem typeB_double_tail_root_aux {N : ℕ} (a : ℕ) : ∀ d : ℕ, a + 2 + d ≤ N → LocalChartData3 (B N) (fun j : Fin N => doubleTailIndicator N a (N - 1 - d) j.val)
  | 0, hN => root_reflect_of_coord_eq (N := N) (f := intervalIndicator2 a (N - 1)) _ (typeB_interval_root (N := N) a (N - 1) (by omega) (by omega)) ⟨N - 1, by omega⟩
      (fun p hp => by rw [vecMul_typeB_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, intervalIndicator2, doubleTailIndicator]; omega)
  | d + 1, hN => root_reflect_of_coord_eq (N := N) (f := doubleTailIndicator N a (N - 1 - d)) _ (typeB_double_tail_root_aux (N := N) a d (by omega)) ⟨N - 1 - (d + 1), by omega⟩
      (fun p hp => by rw [vecMul_typeB_apply]; simp only [coordOrZero_of_fun]; simp only [Fin.val_mk, intervalIndicator2, doubleTailIndicator]; omega)

theorem typeB_double_tail_root {N : ℕ} (a b : ℕ) (hab : a < b) (hb : b < N) : LocalChartData3 (B N) (fun j : Fin N => doubleTailIndicator N a b j.val) :=
  root_congr_coord _ (typeB_double_tail_root_aux (N := N) a (N - 1 - b) (by omega)) (fun p _ => by simp only [doubleTailIndicator, intervalIndicator2]; omega)

theorem typeB_abelian (N : ℕ) (hN : 0 < N) (𝓜 : Set (Fin N → ℤ)) (hMem100 : ∀ μ ∈ 𝓜, isMinuscule (B N) μ) :
    Ab (B N) 𝓜 := by
  refine ⟨fun j => if j.val + 1 = N then 1 else 0, ⟨?_, ?_⟩, ?_⟩
  · intro h; have := congrFun h ⟨N - 1, by omega⟩; simp [show N - 1 + 1 = N by omega] at this
  · rw [B_transpose]
    intro v hWitness
    obtain ⟨a, b, hNeAB, hbStep, ha, hb, hsa, hSign8, hab, hy⟩ := typeC_root_shape hWitness
    have e : v ⬝ᵥ (fun j : Fin N => if j.val + 1 = N then (1 : ℤ) else 0) = coordOrZero v (N - 1) := by
      rw [← sum_ite_eq_coordOrZero]
      simp only [dotProduct, mul_ite, mul_one, mul_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      by_cases h : j.val + 1 = N
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    rw [e, hy, abs_le]; omega
  · intro μ hμ m m' hm hm'
    have hM := hMem100 μ hμ
    set F : ℕ → ℤ := fun i => (fun j : Fin N => intervalIndicator2 i N j.val) ⬝ᵥ μ with hFDef
    have hE : ∀ i, i < N → |F i| ≤ 1 := fun i hi => hM _ (typeB_tail_root i hi)
    have hD : ∀ i j, i < j → j < N → |F i - F j| ≤ 1 := by
      intro i j hij hj
      have e : F i - F j = (fun q : Fin N => intervalIndicator2 i j q.val) ⬝ᵥ μ := by
        simp only [hFDef]; rw [← sub_dotProduct]; congr 1; funext q
        have := q.isLt; simp only [Pi.sub_apply, intervalIndicator2]; omega
      rw [e]; exact hM _ (typeB_interval_root i j hij (by omega))
    have hP : ∀ i j, i < j → j < N → |F i + F j| ≤ 1 := by
      intro i j hij hj
      have e : F i + F j = (fun q : Fin N => doubleTailIndicator N i j q.val) ⬝ᵥ μ := by
        simp only [hFDef]; rw [← add_dotProduct]; rfl
      rw [e]; exact hM _ (typeB_double_tail_root i j hij hj)
    have hFVanishLarge : ∀ p, N ≤ p → F p = 0 := by
      intro p hp
      have e : (fun q : Fin N => intervalIndicator2 p N q.val) = 0 := by
        funext q; have := q.isLt; simp only [Pi.zero_apply, intervalIndicator2]; omega
      simp only [hFDef]; rw [e, zero_dotProduct]
    have hμ' : ∀ j : Fin N, μ j = F j.val - F (j.val + 1) := by
      intro j
      have e : (fun q : Fin N => intervalIndicator2 j.val N q.val) - (fun q : Fin N => intervalIndicator2 (j.val + 1) N q.val) = Pi.single j 1 := by
        funext q; have := q.isLt; have := j.isLt
        simp only [Pi.sub_apply, intervalIndicator2, Pi.single_apply, Fin.ext_iff]; omega
      simp only [hFDef]; rw [← sub_dotProduct, e, single_dotProduct, one_mul]
    obtain ⟨_, hd⟩ := typeB_orbit_monotone hm
    obtain ⟨_, hd'⟩ := typeB_orbit_monotone hm'
    by_cases hAllZero2 : ∀ i, i < N → F i = 0
    · have e : μ = 0 := by
        funext j; rw [hμ' j, hAllZero2 j.val j.isLt]
        by_cases h : j.val + 1 < N
        · rw [hAllZero2 _ h]; simp
        · rw [hFVanishLarge _ (by omega)]; simp
      rw [e, dotProduct_zero]; norm_num
    · push_neg at hAllZero2
      obtain ⟨i0, hI0Lt, hNonzero⟩ := hAllZero2
      have hε : F i0 = 1 ∨ F i0 = -1 := by have := hE i0 hI0Lt; rw [abs_le] at this; omega
      have hFZeroOther : ∀ j, j < N → j ≠ i0 → F j = 0 := by
        intro j hj hji
        rcases lt_or_gt_of_ne hji with h | h
        · have h1 := hD j i0 h hI0Lt; have h2 := hP j i0 h hI0Lt; rw [abs_le] at h1 h2; omega
        · have h1 := hD i0 j h hj; have h2 := hP i0 j h hj; rw [abs_le] at h1 h2; omega
      have hFIte : ∀ p, F p = if p = i0 then F i0 else 0 := by
        intro p
        by_cases hp : p < N
        · by_cases h : p = i0
          · subst h; simp
          · rw [if_neg h]; exact hFZeroOther p hp h
        · rw [hFVanishLarge p (by omega), if_neg (by omega)]
      have hMuEq : μ = fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0) := by
        funext j; rw [hμ' j, hFIte j.val, hFIte (j.val + 1)]
      have key : (m - m') ⬝ᵥ (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
          = F i0 * (coordOrZero (m - m') i0 - (if 0 < i0 then coordOrZero (m - m') (i0 - 1) else 0)) := by
        have t1 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val = i0 then F i0 else 0) = F i0 * coordOrZero (m - m') i0 := by
          simp only [dotProduct, mul_ite, mul_zero]
          rw [← sum_ite_eq_coordOrZero, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        have t2 : (m - m') ⬝ᵥ (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0)
            = F i0 * (if 0 < i0 then coordOrZero (m - m') (i0 - 1) else 0) := by
          simp only [dotProduct, mul_ite, mul_zero]
          by_cases h0 : 0 < i0
          · rw [if_pos h0, ← sum_ite_eq_coordOrZero, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by
              by_cases h : j.val + 1 = i0
              · rw [if_pos h, if_pos (by omega)]; ring
              · rw [if_neg h, if_neg (by omega), mul_zero]
          · simp only [h0, if_false, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by rw [if_neg (by omega)]
        have e : (fun j : Fin N => (if j.val = i0 then F i0 else 0) - (if j.val + 1 = i0 then F i0 else 0))
            = (fun j : Fin N => if j.val = i0 then F i0 else 0) - (fun j : Fin N => if j.val + 1 = i0 then F i0 else 0) := rfl
        rw [e, dotProduct_sub, t1, t2]; ring
      have a1 := hd i0 hI0Lt
      have a2 := hd' i0 hI0Lt
      rw [hMuEq, key, coordOrZero_sub, coordOrZero_sub]
      rcases hε with h | h <;> rw [h] <;> omega

end DimensionBounds

section CartanSection
open CartanMatrix

theorem minuscule_sub_column {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ} {μ : ι → ℤ}
    (h : isMinuscule M μ) (k : ι) : isMinuscule M (μ - μ k • fun j => M j k) := by
  intro v hWitness
  have h1 := h _ (root_reflect hWitness k)
  have e : (v - Pi.single k ((v ᵥ* M) k)) ⬝ᵥ μ = v ⬝ᵥ (μ - μ k • fun j => M j k) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_smul, single_dotProduct, smul_eq_mul, vecMul]
    ring
  rwa [e] at h1

theorem minuscule_E8_eq_zero (μ : Fin 8 → ℤ) (h : isMinuscule E₈ μ) : μ = 0 := by
  have hbStep : ∀ μ : Fin 8 → ℤ, isMinuscule E₈ μ → ∀ i, |μ i| ≤ 1 := fun μ h i => by
    simpa [single_dotProduct] using h _ (root_single E₈ i)
  have hθ : LocalChartData3 E₈ ![2, 3, 4, 6, 5, 4, 3, 2] := ⟨0, ![-1, -3, -4, -6, -5, -4, -3, -2], orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (orbit_step_of_eq (IsInvariantFamily.z) 2 ![0, 0, -1, 0, 0, 0, 0, 0] (by decide)) 3 ![0, 0, -1, -1, 0, 0, 0, 0] (by decide)) 1 ![0, -1, -1, -1, 0, 0, 0, 0] (by decide)) 4 ![0, -1, -1, -1, -1, 0, 0, 0] (by decide)) 3 ![0, -1, -1, -2, -1, 0, 0, 0] (by decide)) 2 ![0, -1, -2, -2, -1, 0, 0, 0] (by decide)) 5 ![0, -1, -2, -2, -1, -1, 0, 0] (by decide)) 4 ![0, -1, -2, -2, -2, -1, 0, 0] (by decide)) 3 ![0, -1, -2, -3, -2, -1, 0, 0] (by decide)) 1 ![0, -2, -2, -3, -2, -1, 0, 0] (by decide)) 6 ![0, -2, -2, -3, -2, -1, -1, 0] (by decide)) 5 ![0, -2, -2, -3, -2, -2, -1, 0] (by decide)) 4 ![0, -2, -2, -3, -3, -2, -1, 0] (by decide)) 3 ![0, -2, -2, -4, -3, -2, -1, 0] (by decide)) 2 ![0, -2, -3, -4, -3, -2, -1, 0] (by decide)) 0 ![-1, -2, -3, -4, -3, -2, -1, 0] (by decide)) 7 ![-1, -2, -3, -4, -3, -2, -1, -1] (by decide)) 6 ![-1, -2, -3, -4, -3, -2, -2, -1] (by decide)) 5 ![-1, -2, -3, -4, -3, -3, -2, -1] (by decide)) 4 ![-1, -2, -3, -4, -4, -3, -2, -1] (by decide)) 3 ![-1, -2, -3, -5, -4, -3, -2, -1] (by decide)) 1 ![-1, -3, -3, -5, -4, -3, -2, -1] (by decide)) 2 ![-1, -3, -4, -5, -4, -3, -2, -1] (by decide)) 3 ![-1, -3, -4, -6, -4, -3, -2, -1] (by decide)) 4 ![-1, -3, -4, -6, -5, -3, -2, -1] (by decide)) 5 ![-1, -3, -4, -6, -5, -4, -2, -1] (by decide)) 6 ![-1, -3, -4, -6, -5, -4, -3, -1] (by decide)) 7 ![-1, -3, -4, -6, -5, -4, -3, -2] (by decide), by decide⟩
  have hw : ∀ k : Fin 8, (![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ fun j => E₈ j k) = 1 := by decide
  have bound : ∀ μ : Fin 8 → ℤ, isMinuscule E₈ μ → ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ 620 := by
    intro μ hμ
    have := hbStep μ hμ
    have t0 := this 0; have t1 := this 1; have t2 := this 2; have hEstimate13 := this 3
    have zilber_pink_of_orthogonal_to_both := this 4; have all_statements_of_orthogonal_to_both := this 5; have both_finiteness_of_orthogonality := this 6; have hRow3 := this 7
    rw [abs_le] at t0 t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both all_statements_of_orthogonal_to_both both_finiteness_of_orthogonality hRow3
    simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp
    omega
  have step : ∀ μ : Fin 8 → ℤ, isMinuscule E₈ μ → μ ≠ 0 → ∃ μ' : Fin 8 → ℤ, isMinuscule E₈ μ' ∧ μ' ≠ 0 ∧
      ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ' = ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ + 1 := by
    intro μ hμ hNonzero
    by_cases hdom : ∀ k, 0 ≤ μ k
    · exfalso
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hNonzero
      have r := hμ _ hθ
      have := hbStep μ hμ
      have t0 := this 0; have t1 := this 1; have t2 := this 2; have hEstimate13 := this 3
      have zilber_pink_of_orthogonal_to_both := this 4; have all_statements_of_orthogonal_to_both := this 5; have both_finiteness_of_orthogonality := this 6; have hRow3 := this 7
      have d0 := hdom 0; have d1 := hdom 1; have d2 := hdom 2; have d3 := hdom 3
      have hDomFour := hdom 4; have hDomFive := hdom 5; have hDomSix := hdom 6; have hDomSeven := hdom 7
      rw [abs_le] at t0 t1 t2 hEstimate13 zilber_pink_of_orthogonal_to_both all_statements_of_orthogonal_to_both both_finiteness_of_orthogonality hRow3 r
      simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero] at r
      simp at r
      fin_cases k <;> simp at hk <;> omega
    · push_neg at hdom
      obtain ⟨k, hk⟩ := hdom
      have hLtN := hbStep μ hμ k
      rw [abs_le] at hLtN
      refine ⟨μ - μ k • fun j => E₈ j k, minuscule_sub_column hμ k, ?_, ?_⟩
      · intro h0
        have h1 := congrFun h0 k
        have h2 : E₈ k k = 2 := E_diag 8 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2, Pi.zero_apply] at h1
        omega
      · rw [dotProduct_sub, dotProduct_smul, hw k, smul_eq_mul]; omega
  have key : ∀ d : ℕ, ∀ μ : Fin 8 → ℤ, isMinuscule E₈ μ → μ ≠ 0 →
      620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ ≤ d → False := by
    intro d
    induction d with
    | zero =>
      intro μ hμ hNonzero hd
      obtain ⟨μ', h1, _, h3⟩ := step μ hμ hNonzero
      have := bound μ' h1
      omega
    | succ d ih =>
      intro μ hμ hNonzero hd
      obtain ⟨μ', h1, h2, h3⟩ := step μ hμ hNonzero
      exact ih μ' h1 h2 (by push_cast at hd ⊢; omega)
  by_contra hNonzero
  exact key (620 - ![46, 68, 91, 135, 110, 84, 57, 29] ⬝ᵥ μ).toNat μ h hNonzero (Int.self_le_toNat _)

end CartanSection

section baseMultiplicity
open CartanMatrix

theorem dichotomy_of_classification_B_C (hD : CartanClassification)
    (hB : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, isMinuscule (B N) μ) → Ab (B N) 𝓜)
    (hC : ∀ N, 0 < N → ∀ 𝓜 : Set (Fin N → ℤ), (∀ μ ∈ 𝓜, isMinuscule (C N) μ) → Ab (C N) 𝓜) : MinusculeAbelianDichotomy := by
  intro r M 𝓜 hM hMem100 ⟨hMuSpec, hμ0, hNonzero⟩
  cases r with
  | zero => exact absurd (funext fun i => i.elim0) hNonzero
  | succ k =>
    have pull : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        ∀ a b, X (e a) (e b) = M a b := by
      intro s X e he a b; subst he; simp [reindex_apply]
    have push : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s),
        (∀ a b, X (e a) (e b) = M a b) → ∀ μ, isMinuscule M μ → isMinuscule X (μ ∘ e.symm) := by
      intro s X e hX μ hμ
      exact minuscule_reindex (M := X) (X := M) e.symm (fun a b => by rw [← hX (e.symm a) (e.symm b)]; simp) hμ
    have hReindexInv : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ 𝓝 : Set (Fin s → ℤ), (∀ μ ∈ 𝓝, isMinuscule X μ) → Ab X 𝓝) → Ab M 𝓜 := by
      intro s X e he hX
      have hX' := pull X e he
      exact abelian_of_reindex e hX' (𝓝 := (fun μ => μ ∘ e.symm) '' 𝓜) (fun μ hμ => ⟨μ, hμ, rfl⟩)
        (hX _ (by rintro _ ⟨μ, hμ, rfl⟩; exact push X e hX' μ (hMem100 μ hμ)))
    have hReindexInv2 : ∀ {s : ℕ} (X : Matrix (Fin s) (Fin s) ℤ) (e : Fin (k + 1) ≃ Fin s), reindex e e M = X →
        (∀ μ, isMinuscule X μ → μ = 0) → False := by
      intro s X e he hX
      apply hNonzero
      have h0 := hX _ (push X e (pull X e he) hMuSpec (hMem100 hMuSpec hμ0))
      funext a; simpa using congrFun h0 (e a)
    rcases hD k M hM with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨h3, e, he⟩ | hCaseSix | h7 | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
    · exact Or.inl (hReindexInv _ e he (typeA_abelian _ (by omega)))
    · exact Or.inl (hReindexInv _ e he (hB _ (by omega)))
    · exact Or.inl (hReindexInv _ e he (hC _ (by omega)))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, e, he⟩))
    · exact Or.inr (Or.inl hCaseSix)
    · exact Or.inr (Or.inr (Or.inl h7))
    · exact (hReindexInv2 _ e he minuscule_E8_eq_zero).elim
    · exact (hReindexInv2 _ e he minuscule_F4_eq_zero).elim
    · exact (hReindexInv2 _ e he minuscule_G2_eq_zero).elim

theorem dichotomy_of_classification (hD : CartanClassification) : MinusculeAbelianDichotomy := dichotomy_of_classification_B_C hD typeB_abelian typeC_abelian

theorem minuscule_abelian_dichotomy : MinusculeAbelianDichotomy := dichotomy_of_classification PureShimura2.LT.cartan_matrix_classification

end baseMultiplicity

end PureShimura2.Lie
