/- Reading edition
Proves convergence of normalized orbit heights, canonical height scaling under iteration
and invariance under rescaling, then derives the degree balance statement from smallness.
-/

import P.AdditionalResults.H.HeightReductionAndTensorCriteria
import P.AdditionalResults.S.SlowHeightGrowthSetProperties
set_option autoImplicit false

namespace DerivationHeights.S
open Filter
variable {K : Type} [Field K] [NumberField K] {N e : ℕ} (f : SupportingContext.ProjectiveEndomorphism K N e)

theorem conv (e2 : 2 ≤ e) (x : Fin (N + 1) → K) : Tendsto (fun n => Height.logHeight (f.act2^[n] x) / (e : ℝ) ^ n) atTop (nhds (f.canonicalHeight8 x)) := by
  obtain ⟨C, h⟩ := ArithmeticBackground.homogeneous_map_height_estimate f.F e f.hom f.hTrivialZero
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  refine (cauchySeq_of_le_geometric_two (C := 2 * C) fun n => ?_).tendsto_limUnder
  rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', ← mul_div_mul_left (Height.logHeight (f.act2^[n] x)) _ (by linarith : (e : ℝ) ≠ 0),
    ← pow_succ', ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < e ^ (n + 1)), mul_div_cancel_left₀ _ two_ne_zero]
  exact div_le_div₀ ((abs_nonneg _).trans (h 0)) (h _) (by positivity) ((pow_le_pow_left₀ zero_le_two e1 n).trans
    (pow_le_pow_right₀ (by linarith) n.le_succ))
theorem canon_iterate (e2 : 2 ≤ e) (x : Fin (N + 1) → K) (m : ℕ) : f.canonicalHeight8 (f.act2^[m] x) = e ^ m * f.canonicalHeight8 x := by
  refine tendsto_nhds_unique (conv f e2 _) ((((tendsto_add_atTop_iff_nat m).2 (conv f e2 x)).const_mul _).congr fun n => ?_)
  have : (e : ℝ) ≠ 0 := by positivity
  rw [Function.iterate_add_apply, pow_add]
  field_simp
theorem canon_smul (x : Fin (N + 1) → K) {c : K} (h : c ≠ 0) : f.canonicalHeight8 (c • x) = f.canonicalHeight8 x := by
  have : ∀ n, f.act2^[n] (c • x) = c ^ e ^ n • f.act2^[n] x := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', pow_succ, pow_mul]; exact f.toHomogeneousSelfMap2.arithmeticAction_smul_apply _ _
  simp only [SupportingContext.ProjectiveEndomorphism.canonicalHeight8, this, Height.logHeight_smul_eq_logHeight _ (pow_ne_zero _ h)]
omit [NumberField K] in
theorem iterate_ne_zero {x : Fin (N + 1) → K} (h : x ≠ 0) (n : ℕ) : f.act2^[n] x ≠ 0 :=
  n.rec h fun n a => Function.iterate_succ_apply' f.act2 n x ▸ f.toHomogeneousSelfMap2.arithmeticAction_ne_zero a

theorem height_gap_and_subgroup_count : DegreeBalanceFromSmall := fun h N δ d d2 => (h N δ d d2).elim fun B h =>
  ⟨((B + 1) * δ ^ B)⁻¹, by positivity, fun K _ _ f k x x0 hxBound => not_lt.1 fun l => by
    have d1 : (1 : ℝ) ≤ δ := Nat.one_le_cast.2 (by omega)
    have i : Function.Injective fun j : Fin (B + 1) => Projectivization.mk K _ (iterate_ne_zero f x0 j) :=
      Function.Injective.of_lt_imp_ne fun a b r e => ((Projectivization.mk_eq_mk_iff' K _ _ _ _).1 e.symm).elim fun c e => hxBound ⟨a, b, c, r, e.symm⟩
    have := (i.encard_range.ge.trans (Set.encard_le_encard (Set.range_subset_iff.2 fun j => ?_))).trans (h K f k)
    · simp only [ENat.card_eq_coe_fintype_card, Fintype.card_fin, Nat.cast_le] at this
      omega
    obtain ⟨c, e⟩ := Projectivization.exists_smul_eq_mk_rep K _ (iterate_ne_zero f x0 j)
    rw [Set.mem_setOf_eq, ← e, Units.smul_def, canon_smul f _ c.ne_zero, canon_iterate f d2, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left l.le (by positivity)).trans (mul_inv_le_one_of_le₀ ?_ (by positivity))
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ d1 j.is_le) (by positivity) (by positivity)⟩

end DerivationHeights.S
