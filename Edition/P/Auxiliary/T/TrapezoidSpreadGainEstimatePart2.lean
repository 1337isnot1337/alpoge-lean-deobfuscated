/- Reading edition
Proves the spread gain property for trapezoid configurations by combining convexity in the
height parameter with strip configuration estimates, giving a gain coefficient reduced by
a term of order one over L.
-/

module

public import P.Auxiliary.S.StripConfigurationReplicaLowerBoundPart2

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Measure2
open Flat (halfSupportIntegral)

theorem growth_of_quadratic_lower_bound {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (X v)] {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
      G.val (mkLabeled T y) + c * halfSupportIntegral k - C * halfSupportIntegral k ^ 2 ≤
        G.val (mkLabeled (replicate3 T A) fun p => y p.1 + k p.2)) :
    HasSpreadGain G T y c := by
  intro A _ _ _ k
  have h0 : G.val (mkLabeled (replicate3 T A) fun p => y p.1) ≤ G.val (mkLabeled T y) := by
    rw [replicated_val_eq_quotient_value, val_eq_support_quotient_value]
    exact quotient_value_le_of_factorization G _ fun p => Or.inr ⟨p.1, rfl, le_rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 < C * halfSupportIntegral k ^ 2 + 1 := by positivity
  obtain ⟨τ, hTauPos, hτ1, hTauMulLeEps⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ * (C * halfSupportIntegral k ^ 2 + 1) ≤ ε :=
    ⟨_, lt_min one_pos (div_pos hε hD), min_le_left _ _, (le_div_iff₀ hD).1 (min_le_right _ _)⟩
  have hConvex3 := (G.convexOn_val (replicate3 T A)).2 (Set.mem_univ fun p : V × A => y p.1)
    (Set.mem_univ fun p : V × A => y p.1 + k p.2) (sub_nonneg.2 hτ1) hTauPos.le (sub_add_cancel 1 τ)
  have hy : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
      fun p => y p.1 + τ • k p.2 := by
    funext p; simp only [Pi.add_apply, Pi.smul_apply]; module
  simp only [hy, smul_eq_mul] at hConvex3
  have hk := h A fun a => τ • k a
  rw [halfSupport_smul k hTauPos.le] at hk
  nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hτ1)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem triangle_value_le_of_one_le (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) ≤ (L - 1) * logFiberCard T (.inl true) + logFiberCard T (.inl false) +
      layerIntegral T ξ + logFiberCard T (.inl false) * Y ^ 2 / 4 := by
  have hy : Function.update (trapezoidPositions ξ 1) (.inl true) !₂[0, L] = trapezoidPositions ξ L := by
    funext v; rcases v with (_ | _) | e <;> simp [trapezoidPositions]
  classical
  have hm := G.move T (trapezoidPositions ξ 1) (.inl true) !₂[0, L]
    {a : X (.inl true) | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx, rfl⟩
  have hd : dist (trapezoidPositions ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    rw [EuclideanSpace.dist_eq]
    simp [trapezoidPositions, Fin.sum_univ_two]
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [hy, G.distEq, hd] at hm
  change _ ≤ _ + logFiberCard T (.inl true) * (L - 1) at hm
  have hAtOne := triangle_value_le_envelope_cost h G one_pos
  norm_num at hAtOne
  linarith

private theorem triangle_value_convex_height (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (mkLabeled T (trapezoidPositions ξ L)) ≤
      η * G.val (mkLabeled T (trapezoidPositions ξ (L / 2))) + L / 2 * G.val (mkLabeled T (trapezoidPositions ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by linarith
  have hConvex3 := (G.convexOn_val T).2 (Set.mem_univ (trapezoidPositions ξ (L / 2)))
    (Set.mem_univ (trapezoidPositions ξ (L + η))) (div_nonneg hη hs.le)
    (div_nonneg (by linarith : (0 : ℝ) ≤ L / 2) hs.le) (by field_simp <;> ring)
  have hy : (η / (L / 2 + η)) • trapezoidPositions ξ (L / 2) +
      (L / 2 / (L / 2 + η)) • trapezoidPositions ξ (L + η) = trapezoidPositions ξ L := by
    funext v; ext i
    rcases v with (_ | _) | e <;> fin_cases i <;> simp [trapezoidPositions] <;> field_simp <;> ring
  simp only [hy, smul_eq_mul, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at hConvex3
  linarith

section sum
variable (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (hLogFiberLe2 : logFiberCard T (.inl false) ≤ logFiberCard T (.inl true) + δ) (hQ : ∀ s, logFiberCard T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logFiberCard T (.inl true) + layerIntegral T ξ - D ≤ G.val (mkLabeled T (trapezoidPositions ξ L)))
include h hL hQ hf

include hLogFiberLe2 in
private theorem triangle_value_increment_ge {η : ℝ} (hη : 0 ≤ η) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) + (logFiberCard T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (mkLabeled T (trapezoidPositions ξ (L + η))) := by
  have hc := triangle_value_convex_height (T := T) (ξ := ξ) (L := L) G (by linarith) hη
  have ho := triangle_value_le_of_one_le h G (L := L / 2) (by linarith)
  have e : L / 2 * (2 * ((D + δ + Q / 4) / L)) * η = (D + δ + Q / 4) * η := by
    field_simp <;> ring
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < L / 2)
  nlinarith [hQ false]

private theorem adjusted_top_support_le_origin (hQNonneg : 0 ≤ Q) :
    logFiberCard T (.inl true) - (D + Q / 8) / L ≤ logFiberCard T (.inl false) := by
  have hLPos8 : 0 < L := by linarith
  have hi := triangle_value_le_envelope_cost h G hLPos8
  have h1 : logFiberCard T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [hQ false, mul_nonneg (sub_nonneg.2 hL) hQNonneg]
  by_contra hc
  have := mul_lt_mul_of_pos_left (not_le.1 hc) hLPos8
  linarith [div_mul_cancel₀ (D + Q / 8) hLPos8.ne']

include hLogFiberLe2 in
private theorem replicated_value_quadratic_lower (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A]
    {k : A → EuclideanPlane} {q : A} {ϖ : ℝ} (hk : StripConfiguration k q ϖ) (hExistsZero : ∃ a, k a 1 = 0) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) + (logFiberCard T (.inl true) - 4 * (D + δ + Q) / L) * halfSupportIntegral k -
        logFiberCard T (.inl true) / L * halfSupportIntegral k ^ 2 ≤
      G.val (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2) := by
  obtain ⟨a, ha⟩ := hExistsZero
  obtain ⟨b, hb⟩ := hk.left
  have hLPos8 : 0 < L := by linarith
  have ho := log_support_card_nonneg T (.inl true)
  have hQNonneg := (mul_nonneg ho (sq_nonneg Y)).trans (hQ true)
  have hV := halfSupport_nonneg k
  have hd : ∀ i j n, k i n - k j n ≤ halfSupportIntegral k := fun i j n => by
    rw [halfSupport_eq_halfPerimeter]
    exact (le_abs_self _).trans ((PiLp.dist_apply_le _ _ n).trans
      (dist_le_halfPerimeter (Set.finite_range k).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩))
  have hKOneLeHalfIntegral : k q 1 ≤ halfSupportIntegral k := by linarith [hd q a 1]
  have hVarpiLe4 : ϖ ≤ halfSupportIntegral k := by linarith [hd q b 0, hk.right]
  have hwV : lowerHalfSupportIntegral k ≤ halfSupportIntegral k := by linarith [upper_add_lower_eq k, coord_le_upper k q, (hk.box q).2.2]
  have hLogFiberCoeffEq : (upperHalfSupportIntegral k + lowerHalfSupportIntegral k) * logFiberCard T (.inl true) = halfSupportIntegral k * logFiberCard T (.inl true) := by
    rw [upper_add_lower_eq]
  have hY : (Y / L) ^ 2 * logFiberCard T (.inl true) ≤ Q / L / 2 := by
    rw [div_div, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (pow_pos hLPos8 2) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right (hQ true) (by linarith : (0 : ℝ) ≤ L * 2),
      mul_nonneg (mul_nonneg hLPos8.le (sub_nonneg.2 hL)) hQNonneg]
  linarith [translated_tensor_value_lower_bound h G hk hLPos8, triangle_value_increment_ge h G hL hLogFiberLe2 hQ hf (hk.box q).2.2,
    mul_le_mul_of_nonneg_left (adjusted_top_support_le_origin h G hL hQ hf hQNonneg) (by linarith [neg_coord_le_lower k a] : 0 ≤ lowerHalfSupportIntegral k),
    mul_le_mul_of_nonneg_left hwV (div_nonneg (by linarith : 0 ≤ D + Q / 8) hLPos8.le),
    mul_le_mul_of_nonneg_left hKOneLeHalfIntegral (div_nonneg (by linarith : 0 ≤ D + δ + Q / 4) hLPos8.le),
    mul_le_mul_of_nonneg_left hY hV,
    mul_le_mul_of_nonneg_left hVarpiLe4 (mul_nonneg (div_nonneg ho hLPos8.le) hV),
    mul_nonneg (div_nonneg (by linarith : 0 ≤ D + 2 * δ + 23 * Q / 8) hLPos8.le) hV,
    show halfSupportIntegral k * (ϖ / L) * logFiberCard T (.inl true) = logFiberCard T (.inl true) / L * halfSupportIntegral k * ϖ by ring,
    show 4 * (D + δ + Q) / L * halfSupportIntegral k = 2 * ((D + δ + Q / 4) / L) * halfSupportIntegral k + (D + Q / 8) / L * halfSupportIntegral k +
      halfSupportIntegral k * (Q / L / 2) + (D + 2 * δ + 23 * Q / 8) / L * halfSupportIntegral k by ring]

include hLogFiberLe2 in
theorem triangle_growth_of_error_bounds (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    HasSpreadGain G T (trapezoidPositions ξ L) (logFiberCard T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine growth_of_quadratic_lower_bound (C := logFiberCard T (.inl true) / L)
    (div_nonneg (log_support_card_nonneg _ _) (by linarith)) fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨m, hm⟩ := Finite.exists_min fun a => k a 1
  have hs := replicated_value_quadratic_lower h G hL hLogFiberLe2 hQ hf hD hδ (k := fun a => k a + !₂[-k q 0, -k m 1]) (q := q)
    (ϖ := k q 0 - k b 0) ⟨fun a => ⟨by simp; linarith [hb a], by simp; linarith [hq a],
      by simp; linarith [hm a]⟩, ⟨b, by simp; ring⟩, by simp⟩ ⟨m, by simp⟩
  have ht := G.val_translate (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2) !₂[-k q 0, -k m 1]
  change G.val (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2 + _) = _ at ht
  simp only [add_assoc] at ht
  rwa [halfSupport_translate, ht] at hs

end sum

end AuxiliaryTheory.PlanarValuation.Measure2
