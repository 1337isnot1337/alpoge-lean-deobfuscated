/- Reading edition
Uses convexity to turn quadratic lower bounds into spread gain. For chained symmetric data
on a trapezoid of height L ≥ 2, the gain loses 4(D + δ + Q)/L under the stated error bounds.
-/

module

public import P.Auxiliary.S.StripGeometryTensorValuationBound

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
open Flat (halfSupportIntegral)

theorem growth_of_quadratic_lower_bound {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [Nonempty V] [∀ v, Fintype (X v)]
    {G : Flat} {T : (∀ v, X v) → ℚ} {y : V → EuclideanPlane} {c C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (k : A → EuclideanPlane),
      G.val (mkLabeled T y) + c * halfSupportIntegral k - C * halfSupportIntegral k ^ 2 ≤ G.val (mkLabeled (replicate3 T A) fun p => y p.1 + k p.2)) :
    HasSpreadGain G T y c := by
  intro A _ _ _ k
  have start : G.val (mkLabeled (replicate3 T A) fun p => y p.1) ≤ G.val (mkLabeled T y) := by
    rw [replicated_val_eq_quotient_value, val_eq_support_quotient_value]
    exact quotient_value_le_of_factorization G _ fun p => .inr ⟨p.1, rfl, le_rfl⟩
  have key : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → G.val (mkLabeled T y) + c * halfSupportIntegral k ≤
      G.val (mkLabeled (replicate3 T A) fun p => y p.1 + k p.2) + τ * (C * halfSupportIntegral k ^ 2) := fun τ h0 h1 => by
    have conv := (G.convexOn_val (replicate3 T A)).2 (Set.mem_univ fun p => y p.1) (Set.mem_univ fun p => y p.1 + k p.2)
      (sub_nonneg.2 h1) h0.le (sub_add_cancel 1 τ)
    have e : ((1 - τ) • fun p : V × A => y p.1) + (τ • fun p : V × A => y p.1 + k p.2) =
        fun p => y p.1 + τ • k p.2 := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    have small := h A fun a => τ • k a
    rw [halfSupport_smul k h0.le] at small
    simp only [e, smul_eq_mul] at conv
    refine le_of_mul_le_mul_left ?_ h0
    nlinarith [mul_le_mul_of_nonneg_left start (sub_nonneg.2 h1)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < C * halfSupportIntegral k ^ 2 + 1 := by positivity
  refine (key (min 1 (ε / (C * halfSupportIntegral k ^ 2 + 1))) (lt_min one_pos (div_pos hε hpos)) (min_le_left ..)).trans ?_
  have h1 := (le_div_iff₀ hpos).1 (min_le_right 1 (ε / (C * halfSupportIntegral k ^ 2 + 1)))
  linarith [lt_min one_pos (div_pos hε hpos)]

variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem triangle_value_le_of_one_le (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L : ℝ} (hL : 1 ≤ L) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) ≤ (L - 1) * logCoordSupportCard T (.inl true) + logCoordSupportCard T (.inl false) + layerIntegral T ξ +
      logCoordSupportCard T (.inl false) * Y ^ 2 / 4 := by
  classical
  have move := G.move T (trapezoidPositions ξ 1) (.inl true) !₂[0, L] {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩
  have e : Function.update (trapezoidPositions ξ 1) (.inl true) !₂[0, L] = trapezoidPositions ξ L := by
    funext v
    rcases v with (_ | _) | e <;> simp [trapezoidPositions]
  have hd : dist (trapezoidPositions ξ 1 (.inl true)) !₂[0, L] = L - 1 := by
    simp [trapezoidPositions, EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.2 hL)]
  rw [e, G.distEq, hd] at move
  have hUnitHeightValLe := triangle_value_le_envelope_cost h G one_pos
  unfold logCoordSupportCard at hUnitHeightValLe ⊢
  linarith

private theorem triangle_value_convex_height (G : Flat) {L η : ℝ} (hL : 0 < L) (hη : 0 ≤ η) :
    (L / 2 + η) * G.val (mkLabeled T (trapezoidPositions ξ L)) ≤
      η * G.val (mkLabeled T (trapezoidPositions ξ (L / 2))) + L / 2 * G.val (mkLabeled T (trapezoidPositions ξ (L + η))) := by
  have hs : 0 < L / 2 + η := by positivity
  have conv := (G.convexOn_val T).2 (Set.mem_univ (trapezoidPositions ξ (L / 2))) (Set.mem_univ (trapezoidPositions ξ (L + η)))
    (div_nonneg hη hs.le) (div_nonneg (half_pos hL).le hs.le) (by field_simp; ring)
  have e : (η / (L / 2 + η)) • trapezoidPositions ξ (L / 2) + (L / 2 / (L / 2 + η)) • trapezoidPositions ξ (L + η) =
      trapezoidPositions ξ L := by
    ext ((_ | _) | e) i <;> fin_cases i <;> simp [trapezoidPositions] <;> field_simp <;> ring
  simp only [e, smul_eq_mul] at conv
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hs] at conv
  linarith

section sum
variable (h : ChainedSymmetricConfig T ξ Y Γ ρ) (G : Flat) {L D δ Q : ℝ} (hL : 2 ≤ L)
  (hLogFiberLe : logCoordSupportCard T (.inl false) ≤ logCoordSupportCard T (.inl true) + δ) (hQ : ∀ s, logCoordSupportCard T (.inl s) * Y ^ 2 ≤ Q)
  (hf : L * logCoordSupportCard T (.inl true) + layerIntegral T ξ - D ≤ G.val (mkLabeled T (trapezoidPositions ξ L)))
include h hL hQ hf

include hLogFiberLe in
private theorem triangle_value_increment_ge {η : ℝ} (hη : 0 ≤ η) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) + (logCoordSupportCard T (.inl true) - 2 * ((D + δ + Q / 4) / L)) * η ≤
      G.val (mkLabeled T (trapezoidPositions ξ (L + η))) := by
  have hLPos3 : 0 < L := by linarith
  have hHalfScaleValueLe : G.val (mkLabeled T (trapezoidPositions ξ (L / 2))) ≤
      G.val (mkLabeled T (trapezoidPositions ξ L)) - L / 2 * logCoordSupportCard T (.inl true) + L * ((D + δ + Q / 4) / L) := by
    rw [mul_div_cancel₀ _ hLPos3.ne']
    linarith [triangle_value_le_of_one_le h G (L := L / 2) (by linarith), hQ false]
  refine le_of_mul_le_mul_left ?_ (half_pos hLPos3)
  linarith [triangle_value_convex_height (T := T) (ξ := ξ) G hLPos3 hη, mul_le_mul_of_nonneg_left hHalfScaleValueLe hη]

private theorem adjusted_top_support_le_origin (hQNonneg : 0 ≤ Q) : logCoordSupportCard T (.inl true) - (D + Q / 8) / L ≤ logCoordSupportCard T (.inl false) := by
  have hLPos3 : 0 < L := by linarith
  have h1 : logCoordSupportCard T (.inl false) * Y ^ 2 / (4 * L) ≤ Q / 8 :=
    div_le_div₀ hQNonneg (hQ false) (by norm_num) (by linarith)
  rw [sub_le_comm, le_div_iff₀ hLPos3]
  linarith [triangle_value_le_envelope_cost h G hLPos3]

include hLogFiberLe in
private theorem replicated_value_quadratic_lower (hD : 0 ≤ D) (hδ : 0 ≤ δ) {A : Type} [Fintype A] [DecidableEq A] {k : A → EuclideanPlane} {q : A}
    {ϖ : ℝ} (hk : StripConfiguration k q ϖ) (hZeroY : ∃ a, k a 1 = 0) :
    G.val (mkLabeled T (trapezoidPositions ξ L)) + (logCoordSupportCard T (.inl true) - 4 * (D + δ + Q) / L) * halfSupportIntegral k -
        logCoordSupportCard T (.inl true) / L * halfSupportIntegral k ^ 2 ≤ G.val (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2) := by
  have hLPos3 : 0 < L := by linarith
  have hout := log_support_card_nonneg T (.inl true)
  have hQNonneg : 0 ≤ Q := (mul_nonneg hout (sq_nonneg Y)).trans (hQ true)
  have hη := (hk.box q).2.2
  have hsplit := upper_add_lower_eq k
  have hCoordLeUpper := coord_le_upper k q
  have hLowerNonneg : 0 ≤ lowerHalfSupportIntegral k := by simpa [hZeroY.choose_spec] using neg_coord_le_lower k hZeroY.choose
  have hV := halfSupport_nonneg k
  have hϖ : ϖ ≤ halfSupportIntegral k := by
    obtain ⟨a, ha⟩ := hk.left
    have h1 := PiLp.dist_apply_le (k q) (k a) 0
    rw [hk.right, ha, Real.dist_eq, zero_sub, neg_neg, abs_of_nonneg hk.nonneg2] at h1
    exact h1.trans (halfSupport_eq_halfPerimeter k ▸ dist_le_halfPerimeter (Set.finite_range k).isBounded ⟨q, rfl⟩ ⟨a, rfl⟩)
  have e1 : (D + δ + Q / 4) / L * k q 1 ≤ (D + δ + Q / 4) / L * halfSupportIntegral k := by gcongr; linarith
  have e2 : (D + Q / 8) / L * lowerHalfSupportIntegral k ≤ (D + Q / 8) / L * halfSupportIntegral k := by gcongr; linarith
  have hYRatioSqTermLe : halfSupportIntegral k * (Y / L) ^ 2 * logCoordSupportCard T (.inl true) ≤ Q / 2 / L * halfSupportIntegral k := by
    have : logCoordSupportCard T (.inl true) * Y ^ 2 / L / L ≤ Q / 2 / L := by gcongr; exact hQ true
    calc _ = logCoordSupportCard T (.inl true) * Y ^ 2 / L / L * halfSupportIntegral k := by ring
      _ ≤ _ := by gcongr
  have hWidthTermLeSq : halfSupportIntegral k * (ϖ / L) * logCoordSupportCard T (.inl true) ≤ logCoordSupportCard T (.inl true) / L * halfSupportIntegral k ^ 2 :=
    calc _ ≤ halfSupportIntegral k * (halfSupportIntegral k / L) * logCoordSupportCard T (.inl true) := by gcongr
      _ = _ := by ring
  have total : (2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L) * halfSupportIntegral k ≤ 4 * (D + δ + Q) / L * halfSupportIntegral k := by
    have : 2 * ((D + δ + Q / 4) / L) + (D + Q / 8) / L + Q / 2 / L = (3 * D + 2 * δ + 9 * Q / 8) / L := by ring
    rw [this]
    gcongr
    linarith
  have hIntegralMulSplit : halfSupportIntegral k * logCoordSupportCard T (.inl true) = (upperHalfSupportIntegral k + lowerHalfSupportIntegral k) * logCoordSupportCard T (.inl true) := by rw [hsplit]
  linarith [translated_tensor_value_lower_bound h G hk hLPos3, triangle_value_increment_ge h G hL hLogFiberLe hQ hf hη,
    mul_le_mul_of_nonneg_left (adjusted_top_support_le_origin h G hL hQ hf hQNonneg) hLowerNonneg]

include hLogFiberLe in
theorem triangle_growth_of_error_bounds (hD : 0 ≤ D) (hδ : 0 ≤ δ) :
    HasSpreadGain G T (trapezoidPositions ξ L) (logCoordSupportCard T (.inl true) - 4 * (D + δ + Q) / L) := by
  refine growth_of_quadratic_lower_bound (C := logCoordSupportCard T (.inl true) / L) (div_nonneg (log_support_card_nonneg ..) (by linarith))
    fun A _ _ _ k => ?_
  obtain ⟨q, hq⟩ := Finite.exists_max fun a => k a 0
  obtain ⟨l, hl⟩ := Finite.exists_min fun a => k a 0
  obtain ⟨b, hb⟩ := Finite.exists_min fun a => k a 1
  let c : EuclideanPlane := !₂[-k q 0, -k b 1]
  have hk : StripConfiguration (fun a => k a + c) q (k q 0 - k l 0) :=
    ⟨fun a => by simp [c, hq a, hl a, hb a], ⟨l, by simp [c]; ring⟩, by simp [c]⟩
  have h1 := replicated_value_quadratic_lower h G hL hLogFiberLe hQ hf hD hδ hk ⟨b, by simp [c]⟩
  have h2 := G.val_translate (mkLabeled (replicate3 T A) fun p => trapezoidPositions ξ L p.1 + k p.2) c
  simp only [halfSupport_translate, ← add_assoc] at h1
  exact h1.trans h2.le

end sum

end AuxiliaryTheory.PlanarValuation.SupportQuotientGeometry
