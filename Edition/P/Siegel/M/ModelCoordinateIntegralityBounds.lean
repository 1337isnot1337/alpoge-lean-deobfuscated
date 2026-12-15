/- Reading edition
Proves that model coordinates lie in the integral closure, bounds their complex absolute
values under evaluations, and bounds minimal polynomial degrees and index weights of
adjoined elements.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
import P.Siegel.I.IntegralHullHeightBounds

set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.I
open MvPolynomial
open Siegel2.FrobeniusProjectiveFiltration

section
variable {σ L : Type} [Field L] [CharZero L] {m X Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L}
  {ev : integralClosureSubring T →+* ℂ}

theorem coord_mem_integralClosure (h : ImportedModel S X Z T ξ ev N) (i) : ξ i ∈ integralClosureSubring T := by
  have := mul_mem (rat_mem_rational_hull T (N : ℚ)⁻¹) (h.hs i).mem_adjoin
  rwa [Rat.cast_inv, Rat.cast_natCast, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 h.pos.ne')] at this

theorem norm_eval_coord_le (h : ImportedModel S X Z T ξ ev N) (φ : integralClosureSubring T →+* ℂ) {ρ : ℝ} (h1 : 1 ≤ ρ)
    (h2 : ∀ i, ‖val φ (T i)‖ ≤ ρ) (i) : ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := by
  have := (h.hs i).2 φ ρ h1 h2
  rw [val_mul52 φ (natCast_mem _ N) (coord_mem_integralClosure h i), norm_mul] at this
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simpa using Nat.succ_le_of_lt h.pos)).trans this

theorem minpoly_natDegree_le_finrank_adjoin {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] {a}
    (ha : a ∈ IntermediateField.adjoin K (Set.range ξ)) :
    (minpoly K a).natDegree ≤ Module.finrank K (IntermediateField.adjoin K (Set.range ξ)) := by
  have := IntermediateField.finiteDimensional_adjoin (K := K) (S := Set.range ξ) fun x _ =>
    (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact (congrArg Polynomial.natDegree (IntermediateField.minpoly_eq
    (⟨a, ha⟩ : IntermediateField.adjoin K (Set.range ξ)))).ge.trans
    (minpoly.natDegree_le _)

theorem filtrationScore_le_genericInner (h : ImportedModel S X Z T ξ ev N) {a} (ha : a ∈ IntermediateField.adjoin (baseKernel T) (Set.range ξ)) :
    indexWeight T a ≤ X := by
  have := h.basis.isAlgebraic_field
  exact (minpoly_natDegree_le_finrank_adjoin ha).trans h.rank

end

theorem rel (p1 : FrobeniusProjectiveFiltration.hMulBound6) (st : FrobeniusProjectiveFiltration.vanishingCriterion) : BoundedSeminormKernelGenerators := fun m => ⟨5, fun σ _ L _ _ _ S X Y Z T ξ ev N h y2 hX hDataZ f hf e => by
  have a1 := coord_mem_integralClosure h
  have v : ∀ φ : integralClosureSubring T →+* ℂ, val φ (N ^ Y * aeval ξ f) = N ^ Y * aeval (fun i => val φ (ξ i)) f := fun φ => by
    rw [val_mul52 φ (pow_mem (natCast_mem _ N) _) (aeval_mem _ a1 f), valuation_pow2 φ (natCast_mem _ N),
      val_aeval6 φ a1]
    simp
  have hMulYLe := Nat.mul_le_mul_right Y hX
  have hXMulSumLeZ : X * (X * Y + (Y + X * Y) + 1) ≤ Z := (Nat.mul_le_mul hX (show _ ≤ Y ^ 4 by
    have := Nat.mul_le_mul_right (Y * Y) (Nat.mul_le_mul y2 y2)
    nlinarith)).trans (pow_succ' Y 4 ▸ hDataZ)
  refine (mul_eq_zero.1 (st σ L T h.basis ℂ ev (N ^ Y * aeval ξ f) (X * Y) (X * Y + (Y + X * Y)) X Z h.indep
    ⟨?_, fun φ ρ h1 h2 => ?_⟩ (filtrationScore_le_genericInner h (mul_mem (pow_mem (natCast_mem _ N) _) (aeval_mem _ (fun i =>
      IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)) f))) ((Nat.mul_le_mul_left X (by omega)).trans hXMulSumLeZ) hXMulSumLeZ
    (by rw [v, funext h.ev_eq_matrix_expression, e, mul_zero]))).resolve_left
      (pow_ne_zero _ (Nat.cast_ne_zero.2 h.pos.ne'))
  · rw [aeval_def, eval₂_eq, Finset.mul_sum]
    refine sum_mem fun μ hμ => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((le_totalDegree hμ).trans (p1 _ f _ _ hf).1)
    rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
      (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h.hs i).1 _)
  · have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1))
      (norm_eval_coord_le h φ h1 h2)
    rw [v, norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc,
      mul_assoc, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _)
      (by positivity)⟩

theorem boundedPoly_prod {ι σ : Type} (s : Finset ι) (k : ι → σ) : HasPermutationExpansion (∏ c ∈ s, X (k c)) s.card 1 :=
  fun t ρ _ h => by
    simp only [map_prod, aeval_X, norm_prod, one_mul, ← Finset.prod_const]
    gcongr with c
    exact h _

theorem relation_transfer (r : BoundedSeminormKernelGenerators) : TypePreservedUnderSpecialization := fun g M m => by
  obtain ⟨c, H⟩ := r m
  refine ⟨(2 * g + 2) * c, fun σ _ L _ _ _ S X Z T ξ ev N I t h hXBound hDataZ => ?_⟩
  obtain ⟨Y, hFourPowAddOneLeY, y2, hYPowLeZ⟩ : ∃ Y, 4 ^ g + 1 ≤ Y ∧ X + 1 ≤ Y ∧ Y ^ c ≤ Z := by
    have a1 : 4 ^ g ≤ X ^ (2 * g) := pow_mul X 2 g ▸ Nat.pow_le_pow_left (by nlinarith) g
    have a2 := Nat.one_le_pow g 4 (by norm_num)
    have a3 : X + 2 ≤ X ^ 2 := by nlinarith
    have := Nat.mul_le_mul a1 a3
    exact ⟨X ^ (2 * g + 2), by rw [pow_add]; nlinarith, by rw [pow_add]; nlinarith, pow_mul X _ c ▸ hDataZ⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, HasPermutationExpansion f D B → HasPermutationExpansion f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) hYPowLeZ _ (((p.mono d le_rfl).sub2 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := HasPermutationExpansion.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := q.1
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (boundedPoly_prod T I.u)) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (boundedPoly_prod T I.u')) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub2 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub2 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨baseSet, baseParam, hBaseSpec, h1, h2, h3, h4, q⟩
    refine ⟨baseSet, baseParam, hBaseSpec, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u c₁)) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (HasPermutationExpansion.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := hBaseSpec c
      have := hBaseSpec c₁
      simpa using K ((x (I.u c)).pow (a c₁)) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

end Siegel2.uniformHeightOrSubspace.I
