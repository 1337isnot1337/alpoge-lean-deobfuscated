/- Reading edition
Bounds valuations of roots of monic polynomials by coefficient bounds, finds common
denominators with controlled height, constructs valuations for rational function fields,
and records finite generation facts for intermediate fields.
-/

import Mathlib
set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

noncomputable section
namespace UniformBounds2.AdaptedBasisValuations
open Polynomial Set IntermediateField

theorem valuation_root_le_of_coeff_le {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {p : K[X]} (m : p.Monic) {w : K}
    (r : p.eval w = 0) {M : Γ} (hMOne5 : 1 ≤ M) (h : ∀ i < p.natDegree, v (p.coeff i) ≤ M) : v w ≤ M := by
  refine not_lt.1 fun c => ?_
  have hOneLtV : 1 < v w := hMOne5.trans_lt c
  have hVPos := zero_lt_one.trans hOneLtV
  rw [m.as_sum, eval_add, eval_pow, eval_X, eval_finset_sum, add_eq_zero_iff_eq_neg] at r
  have := v.map_sum_lt (s := Finset.range p.natDegree) (f := fun i => eval w (C (p.coeff i) * X ^ i))
    (pow_pos hVPos p.natDegree).ne' fun i hi => by
      rw [eval_mul, eval_C, eval_pow, eval_X, map_mul, map_pow]
      have hi := Finset.mem_range.1 hi
      refine (mul_lt_mul_of_pos_right ((h i hi).trans_lt c) (pow_pos hVPos i)).trans_le ?_
      rw [← pow_succ']
      exact pow_le_pow_right₀ hOneLtV.le hi
  rw [← v.map_neg, ← r, map_pow] at this
  exact lt_irrefl _ this

section level2
variable {k K : Type} [Field k] [Field K] [Algebra k K] (H : ∀ O : ValuationSubring K, O.ValueGroup) (H1 : ∀ O, 1 ≤ H O)
  {S : Set K} (hS : ∀ O : ValuationSubring K, ∀ s ∈ S, O.valuation s ≤ H O)
include H1 hS

theorem valuation_le_pow_of_mem_adjoin {a : K} (m : a ∈ Algebra.adjoin k S) :
    ∃ l : ℕ, ∀ O : ValuationSubring K, (∀ c, algebraMap k K c ∈ O) → O.valuation a ≤ H O ^ l := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact ⟨1, fun O _ => (pow_one (H O)).symm ▸ hS O x m⟩
  | algebraMap c => exact ⟨0, fun O o => (pow_zero (H O)).symm ▸ (O.valuation_le_one_iff _).2 (o c)⟩
  | add x y _ _ a b =>
    obtain ⟨l, a⟩ := a
    obtain ⟨l', b⟩ := b
    exact ⟨l + l', fun O o => O.valuation.map_add_le ((a O o).trans (pow_le_pow_right₀ (H1 O) (Nat.le_add_right _ _)))
      ((b O o).trans (pow_le_pow_right₀ (H1 O) (Nat.le_add_left _ _)))⟩
  | mul x y _ _ a b =>
    obtain ⟨l, a⟩ := a
    obtain ⟨l', b⟩ := b
    exact ⟨l + l', fun O o => by
      rw [map_mul, pow_add]
      exact mul_le_mul' (a O o) (b O o)⟩

theorem exists_denominator_valuation_bound {y : K} (a : IsAlgebraic (adjoin k S) y) : ∃ d ≠ (0 : K), ∃ l : ℕ, ∀ O : ValuationSubring K,
    (∀ c, algebraMap k K c ∈ O) → O.valuation d ≤ H O ^ l ∧ O.valuation d * O.valuation y ≤ H O ^ l := by
  obtain ⟨d, d0, p, m, r⟩ := (isAlgebraic_adjoin_iff.1 a).exists_integral_multiple
  choose l hl using fun i => valuation_le_pow_of_mem_adjoin H H1 hS (p.coeff i).2
  obtain ⟨l', hl'⟩ := valuation_le_pow_of_mem_adjoin H H1 hS d.2
  refine ⟨d, fun e => d0 (Subtype.ext e), l' + ∑ i ∈ Finset.range p.natDegree, l i, fun O o =>
    ⟨(hl' O o).trans (pow_le_pow_right₀ (H1 O) (Nat.le_add_right _ _)), ?_⟩⟩
  rw [← map_mul]
  refine valuation_root_le_of_coeff_le O.valuation (m.map (algebraMap _ K)) ((eval_map _ _).trans r) (one_le_pow₀ (H1 O)) fun i hi => ?_
  rw [m.natDegree_map] at hi
  rw [coeff_map]
  exact (hl i O o).trans (pow_le_pow_right₀ (H1 O) ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hi)).trans (Nat.le_add_left _ _)))

theorem exists_common_denominator_bound2 {κ : Type} [Fintype κ] {x : κ → K} (a : ∀ i, IsAlgebraic (adjoin k S) (x i)) : ∃ d ≠ (0 : K), ∃ l : ℕ,
    ∀ O : ValuationSubring K, (∀ c, algebraMap k K c ∈ O) →
      O.valuation d * max 1 (Finset.univ.sup fun i => O.valuation (x i)) ≤ H O ^ l := by
  classical
  choose d d0 l h using fun i => exists_denominator_valuation_bound H H1 hS (a i)
  refine ⟨∏ i, d i, Finset.prod_ne_zero_iff.2 fun i _ => d0 i, ∑ i, l i, fun O o => ?_⟩
  have e : max 1 (Finset.univ.sup fun i => O.valuation (x i)) ≤ ∏ i, max 1 (O.valuation (x i)) :=
    max_le (Finset.one_le_prod' fun _ _ => le_max_left _ _) (Finset.sup_le fun i m => (le_max_right 1 _).trans
      (Finset.single_le_prod' (f := fun i => max 1 (O.valuation (x i))) (fun _ _ => le_max_left _ _) m))
  refine (mul_le_mul_right e _).trans ?_
  rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun i _ => ?_
  rcases max_choice 1 (O.valuation (x i)) with q | q <;> rw [q]
  · exact (mul_one _).trans_le (h i O o).1
  · exact (h i O o).2
end level2

section rat
variable {K L : Type} [Field K] [Field L] [Algebra K L]

open IsDedekindDomain in
theorem exists_dvr_of_prime_poly {s : L} (tr : Transcendental K s) (top : adjoin K {s} = ⊤) {p : K[X]} (hp : Prime p) :
    ∃ O : ValuationSubring L, IsDiscreteValuationRing O ∧ (∀ a : K[X], aeval s a ∈ O) ∧ O.valuation (aeval s p) < 1 ∧
      (∀ b : K[X], ¬p ∣ b → O.valuation (aeval s b) = 1) ∧
        ∀ u ∈ O, ∀ δ : Derivation K L L, O.valuation (δ u) ≤ O.valuation (δ s) := by
  let _ : Algebra K[X] L := (aeval s : K[X] →ₐ[K] L).toRingHom.toAlgebra
  have : FaithfulSMul K[X] L := (faithfulSMul_iff_algebraMap_injective _ _).2 (transcendental_iff_injective.1 tr)
  have : IsFractionRing K[X] L := .of_field K[X] L fun z => (mem_adjoin_simple_iff K z).1 (top ▸ mem_top)
  obtain ⟨v, mm⟩ : ∃ v : HeightOneSpectrum K[X], ∀ {b}, b ∈ v.asIdeal ↔ p ∣ b :=
    ⟨⟨Ideal.span {p}, (Ideal.span_singleton_prime hp.ne_zero).2 hp, by simpa using hp.ne_zero⟩, Ideal.mem_span_singleton⟩
  have m : ∀ a : K[X], aeval s a ∈ v.valuationSubringAtPrime L := fun a => (algebraMap K[X] (v.valuationSubringAtPrime L) a).2
  have u : ∀ b : K[X], ¬p ∣ b → (v.valuationSubringAtPrime L).valuation (aeval s b) = 1 := fun b n =>
    (ValuationSubring.valuation_eq_one_iff _ (algebraMap K[X] (v.valuationSubringAtPrime L) b)).1
      ((IsLocalization.AtPrime.isUnit_to_map_iff _ v.asIdeal b).2 fun q => n (mm.1 q))
  refine ⟨v.valuationSubringAtPrime L, IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain K[X] v.ne_bot _, m,
    (ValuationSubring.valuation_lt_one_iff _ (algebraMap K[X] (v.valuationSubringAtPrime L) p)).1
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff _ v.asIdeal p).2 (mm.2 dvd_rfl)), u, ?_⟩
  rintro _ ⟨a, b, hb, rfl⟩ δ
  have i : (aeval s b)⁻¹ ∈ v.valuationSubringAtPrime L := (ValuationSubring.valuation_le_one_iff _ _).1 (by
    rw [map_inv₀, u b fun q => hb (mm.2 q), inv_one])
  refine (ValuationSubring.valuation_le_iff _ _ _).2 ⟨⟨_, add_mem (mul_mem (m a) (mul_mem (neg_mem (pow_mem i 2))
    (m (derivative b)))) (mul_mem i (m (derivative a)))⟩, ?_⟩
  show _ = δ (aeval s a * (aeval s b)⁻¹)
  rw [δ.leibniz, δ.leibniz_inv, δ.map_aeval, δ.map_aeval]
  simp only [smul_eq_mul]
  ring

theorem no_uniform_derivation_valuation_bound {t : L} (tr : Transcendental K t) (top : adjoin K {t} = ⊤) (δ : Derivation K L L) (d1 : δ t = 1) {m : ℕ}
    (m0 : 0 < m) {g : L} (hNe48 : g ≠ 0) (H : ∀ O : ValuationSubring L, IsDiscreteValuationRing O →
      (∀ c, algebraMap K L c ∈ O) → ∃ u ∈ O, O.valuation g ≤ O.valuation (δ u) ^ m) : False := by
  obtain ⟨P, Q, e⟩ := (mem_adjoin_simple_iff K g).1 (top ▸ mem_top)
  have q0 : aeval t Q ≠ 0 := fun z => hNe48 (by rw [e, z, div_zero])
  obtain ⟨P, Q, c, hRelPrime, rfl, rfl⟩ := UniqueFactorizationMonoid.exists_reduced_factors' P Q fun z => q0 (by rw [z, map_zero])
  rw [map_mul] at q0
  rw [map_mul, map_mul, mul_div_mul_left _ _ (left_ne_zero_of_mul q0), eq_div_iff (right_ne_zero_of_mul q0)] at e
  by_cases u : IsUnit Q
  · obtain ⟨Q', q⟩ := u.exists_right_inv
    have e' : g = aeval t (P * Q') := by rw [map_mul, ← e, mul_assoc, ← map_mul, q, map_one, mul_one]
    have t0 : t ≠ 0 := fun z => tr (z ▸ isAlgebraic_zero)
    obtain ⟨O, hValSubring2, o, l, un, de⟩ := exists_dvr_of_prime_poly (s := t⁻¹) (fun h => tr (IsAlgebraic.inv_iff.1 h)) (eq_top_iff.2 (top ▸
      adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K t⁻¹)))) prime_X
    rw [aeval_X] at l
    obtain ⟨w, hw, b⟩ := H O hValSubring2 fun c => aeval_C (R := K) t⁻¹ c ▸ o _
    have d := de w hw δ
    rw [δ.leibniz_inv, d1, smul_eq_mul, mul_one, Valuation.map_neg, map_pow] at d
    have g1 := b.trans_lt (pow_lt_one' (d.trans_lt (pow_lt_one' l two_ne_zero)) m0.ne')
    have r := un (P * Q').reverse fun x => hNe48 (by
      rw [X_dvd_iff, coeff_zero_reverse, leadingCoeff_eq_zero] at x
      rw [e', x, map_zero])
    let _ := invertibleOfNonzero t0
    have s := eval₂_reverse_mul_pow (algebraMap K L) t (P * Q')
    rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← e'] at s
    rw [← s, map_mul, r, one_mul, map_pow] at g1
    rw [map_inv₀] at l
    exact absurd g1 (not_lt.2 (one_le_pow₀ ((inv_lt_one₀ (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 t0))).1 l).le))
  · obtain ⟨p, hIrred, Q, rfl⟩ := WfDvdMonoid.exists_irreducible_factor u fun z => q0 (by rw [z, map_zero, mul_zero])
    obtain ⟨O, hValSubring2, o, l, un, de⟩ := exists_dvr_of_prime_poly tr top hIrred.prime
    obtain ⟨w, hw, b⟩ := H O hValSubring2 fun c => aeval_C (R := K) t c ▸ o _
    have d := de w hw δ
    rw [d1, map_one] at d
    have r := un P fun x => hIrred.not_isUnit (hRelPrime x (dvd_mul_right _ _))
    rw [← e, map_mul, map_mul, map_mul] at r
    exact ((mul_le_of_le_one_left' (b.trans (pow_le_one' d m))).trans_lt ((mul_le_of_le_one_right'
      ((O.valuation_le_one_iff _).2 (o Q))).trans_lt l)).ne r

theorem isTranscendenceBasis_singleton {t : L} (tr : Transcendental K t) (top : adjoin K {t} = ⊤) : IsTranscendenceBasis K fun _ : Unit => t := by
  refine (algebraicIndependent_unique_type_iff.2 tr).isTranscendenceBasis_iff_isAlgebraic.2
    ⟨fun y => isAlgebraic_adjoin_iff.1 ?_⟩
  have : y ∈ adjoin K (range fun _ : Unit => t) := by
    rw [range_const, top]
    exact mem_top
  exact isAlgebraic_algebraMap (⟨y, this⟩ : adjoin K (range fun _ : Unit => t))
end rat

section cmp
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem fg_top_iff_fg (A : IntermediateField k L) : (⊤ : IntermediateField k A).FG ↔ A.FG := fg_top_iff.trans essFiniteType_iff

theorem isTranscendenceBasis_empty : IsTranscendenceBasis k (Fin.elim0 : Fin 0 → (⊥ : IntermediateField k L)) := by
  refine algebraicIndependent_empty_type.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
  obtain ⟨c, rfl⟩ := (botEquiv k L).symm.surjective y
  rw [botEquiv_symm, IsScalarTower.algebraMap_apply k (Algebra.adjoin k (range (Fin.elim0 : Fin 0 → (⊥ : IntermediateField k L))))]
  exact isAlgebraic_algebraMap _

theorem exists_algebra_sup_fg_and_isAlgebraic (A B : IntermediateField k L) (a : A.FG) (b : B.FG) : ∃ (_ : Algebra A (A ⊔ B :)) (_ : IsScalarTower k A (A ⊔ B :))
    (j : B →ₐ[k] (A ⊔ B :)), (⊤ : IntermediateField A (A ⊔ B :)).FG ∧ Algebra.IsAlgebraic (adjoin A (range j)) (A ⊔ B :) := by
  let _ : Algebra A (A ⊔ B :) := (IntermediateField.inclusion (le_sup_left : A ≤ A ⊔ B)).toRingHom.toAlgebra
  have t : IsScalarTower k A (A ⊔ B :) := .of_algebraMap_eq fun _ => rfl
  refine ⟨_, t, IntermediateField.inclusion le_sup_right, ?_, ⟨fun y => ?_⟩⟩
  · have := essFiniteType_iff.2 (fg_sup a b)
    exact fg_top_iff.2 (Algebra.EssFiniteType.of_comp k A _)
  · have h : A ⊔ B ≤ ((adjoin A (range (IntermediateField.inclusion (le_sup_right : B ≤ A ⊔ B)))).restrictScalars k).map (A ⊔ B).val :=
      sup_le (fun x m => ⟨algebraMap A _ ⟨x, m⟩, (adjoin A _).algebraMap_mem _, rfl⟩)
        fun x m => ⟨IntermediateField.inclusion le_sup_right ⟨x, m⟩, subset_adjoin A _ ⟨_, rfl⟩, rfl⟩
    obtain ⟨x, m, e⟩ := h y.2
    obtain rfl : x = y := Subtype.ext e
    exact isAlgebraic_algebraMap (⟨x, m⟩ : adjoin A (range (IntermediateField.inclusion (le_sup_right : B ≤ A ⊔ B))))
end cmp

end UniformBounds2.AdaptedBasisValuations
