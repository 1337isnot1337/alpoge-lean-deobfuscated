/- Reading edition
Combines effective compactness, polynomial normal forms, uniform witness bounds and model
transfer to obtain computable bounds for witnesses to definable predicates.
-/

import P.AdditionalResults.F.FieldFormulaBoundPrinciples

set_option autoImplicit false
noncomputable section
namespace FieldClosureComparison.EffectiveFieldBounds
open MvPolynomial
def shiftOdd (φ : hFLe3) : hFLe3 := .reindex2 id (fun _ i => 2 * i + 1) .id (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) .snd)).to₂ φ
theorem satisfies_odd_reindex_interleave (K : Type) [Field K] (φ : hFLe3) (n : ℕ) (e e' : ℕ → K) : (shiftOdd φ).IsSaturated2 K n (interleave2 e e') ↔ φ.IsSaturated2 K n e' := by
  show φ.IsSaturated2 K n (fun i => interleave2 e e' (2 * i + 1)) ↔ _
  rw [show (fun i => interleave2 e e' (2 * i + 1)) = e' from _root_.funext fun i => by rw [interleave2, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]]
def existsForallDual (φ : hFLe3) : hFLe3 := .not (.ex (shiftOdd (.all (.not φ))))
theorem satisfies_uniform_bound_iff (K : Type) [Field K] (φ : hFLe3) (k W : ℕ) (e : ℕ → K) : (existsForallDual φ).IsSaturated2 K (Nat.pair k W) e ↔ ∀ e', ∃ w < W, φ.IsSaturated2 K (Nat.pair k w) e' := by
  show (¬ ∃ e', (shiftOdd (.all (.not φ))).IsSaturated2 K _ (interleave2 e e')) ↔ _
  simp only [satisfies_odd_reindex_interleave]
  simp [hFLe3.IsSaturated2]
theorem satisfies_zero_iff_complex (hDegreeFactorBound : PolynomialNormalForm) (φ : hFLe3) (n : ℕ) (K : Type) [Field K] [IsAlgClosed K] [CharZero K] : φ.IsSaturated2 K n 0 ↔ φ.IsSaturated2 ℂ n 0 := by
  obtain ⟨T, h⟩ := hDegreeFactorBound φ n
  simp only [h K, h ℂ, aeval_zero, eq_intCast, ne_eq, Int.cast_eq_zero]
theorem numeral_standard (j : ℕ) : numeral (EffectiveCompactness.hExponentPos sortCarrier) j = j := (Nat.succ_iterate 0 j).trans (zero_add j)

theorem computable_witness_bound_of_principles : WitnessBoundFromCompactness := by
  rintro computable_bound_principle hDegreeFactorBound hCompact2 rep kerFixedField abs P ⟨φ, hφ⟩ tot
  have : ∀ s, Nonempty (sortCarrier s) := fun s => by cases s <;> infer_instance
  let badLocus : ℕ → ℕ → Prop := fun k B => ∀ W < B, ¬ (existsForallDual φ).IsSaturated2 ℂ (Nat.pair k W) 0
  have scaledBound3 := EffectiveCompactness.AdmissibleSubspaceSequence.hd (sortCarrier := sortCarrier) [.n, .n] .n
  have baseSpan_pow_le_heightBound := (EffectiveCompactness.AdmissibleSubspaceSequence.hd (sortCarrier := sortCarrier) [.n] .n).hTLeL .n
  have hLim2 := ((EffectiveCompactness.AdmissibleSubspaceSequence.hd (sortCarrier := sortCarrier) [] .n).hTLeL .n).hTLeL .n
  have F := ((EffectiveCompactness.IsFormula.polynomial_independence_lift_of_ratios badLocus hLim2 baseSpan_pow_le_heightBound).and ((EffectiveCompactness.IsFormula.polynomial_independence_lift_of_ratios (· < ·) scaledBound3 baseSpan_pow_le_heightBound).and (EffectiveCompactness.IsFormula.polynomial_independence_lift_of_ratios ((existsForallDual φ).IsSaturated2 ℂ) (EffectiveCompactness.AdmissibleSubspaceSequence.ap (c := .n) Nat.pair hLim2 scaledBound3) (EffectiveCompactness.AdmissibleSubspaceSequence.congr3 _ .e 0)))).not.all.all.all
  have E : EffectiveCompactness.consistentBlockSum fun M : termModel => ∀ x B W, ¬ (M.polynomial_independence_lift_of_ratios (a := .n) (b := .n) badLocus x B ∧ M.polynomial_independence_lift_of_ratios (a := .n) (b := .n) (· < ·) W B ∧
      M.polynomial_independence_lift_of_ratios (a := .n) (b := .e) ((existsForallDual φ).IsSaturated2 ℂ) (M.ap (a := .n) (b := .n) (c := .n) Nat.pair x W) (M.congr3 (a := .e) 0)) := ⟨_, F, fun x B W h => h.1 W h.2.1 h.2.2, fun _ h => h⟩
  obtain ⟨G, g, hG⟩ := computable_bound_principle DownIndex sortCarrier .n (0 : ℕ) (fun a _ : ℕ => a + 1) (· < ·) badLocus (((E.conj2 (rep.1 _ Primrec₂.natPair)).conj2 (kerFixedField.conj2 (abs (existsForallDual φ)))).mono (by
    rintro M ⟨⟨a, b⟩, ⟨⟨K, eventually_sizeParams_of_large_radius, c1, c2⟩, -⟩, d⟩ k B h u
    obtain ⟨W, hW⟩ := hCompact2 (shiftOdd φ) (Nat.pair k) 0 fun e => (tot k e).imp fun w v => (satisfies_odd_reindex_interleave ℂ φ _ 0 e).2 ((hφ (k, w) e).1 v)
    refine a (numeral M k) B (numeral M (W + 1)) ⟨u, h _, ?_⟩
    rw [b, d K eventually_sizeParams_of_large_radius, satisfies_uniform_bound_iff, ← satisfies_uniform_bound_iff _ φ k _ 0, satisfies_zero_iff_complex hDegreeFactorBound, satisfies_uniform_bound_iff]
    exact fun e => (hW e).imp fun w v => ⟨Nat.lt_succ_of_le v.1, (satisfies_odd_reindex_interleave ℂ φ _ 0 e).1 v.2⟩))
  refine ⟨G, g, fun k e => by_contra fun n => hG k (G k + 1) (fun j h => (congrArg (fun x : ℕ => x < G k + 1) (numeral_standard j)).mpr (Nat.lt_succ_of_le h)) ((congrArg (badLocus · (G k + 1)) (numeral_standard k)).mpr fun W h v => n ?_)⟩
  obtain ⟨w, hWidthBound, two_mul_dist_le_of_geodesics⟩ := (satisfies_uniform_bound_iff ℂ φ k W 0).1 v e
  exact ⟨w, by omega, (hφ (k, w) e).2 two_mul_dist_le_of_geodesics⟩
end FieldClosureComparison.EffectiveFieldBounds
