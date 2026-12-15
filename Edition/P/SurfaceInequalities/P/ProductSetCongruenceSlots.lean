/- Reading edition
Relates congruence divisors of product sets to sums of closures, proves multiplicative
recursion and membership in joined rays, and establishes slot indices by induction on
finitely supported exponents.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K F J : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]
  [Algebra F K] [Fintype J] {t : Ω} {x : K} {y : F} {B : RationalDivisor K →ₗ[ℚ] RationalDivisor K →ₗ[ℚ] ℝ} [IsAlgClosed K]
  {S₀ : Finset F} {S : J → Finset F}

omit [Algebra Ω F] in
theorem congruence_equiv_sum (h : ∀ j, HasNonzero2 (S j)) (α : J →₀ ℕ) : MutuallyComparable L Ω (level2 K S₀ S α) (finsetDivisor K S₀ + finsetDivisor K (∏ j, S j ^ α j)) :=
  fun V hV => by rw [level2, divisorValue_add, divisorValue_add, mono_comparable_valClosure_prod h α V hV]

omit [Algebra Ω F] in
theorem mem_joinedRays_of_mem_prods (h₀ : HasNonzero2 S₀) (h : ∀ j, HasNonzero2 (S j)) (α : J →₀ ℕ) {V : ValuationSubring K} (hV : Over L Ω V) {s : F}
    (hs : s ∈ productSet2 S₀ S α) : s ∈ boundedElements F (level2 K S₀ S α) V := by
  have n := HasNonzero2.prod13 Finset.univ fun j _ => (h j).pow (α j)
  have := valuation_le_budget_valClosure (h₀.mul n) V hs
  rwa [budget_valClosure_mul h₀ n, ← divisorValue_add, ← congruence_equiv_sum h α V hV] at this

theorem prods_add_single (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    productSet2 S₀ S (α + Finsupp.single j 1) = productSet2 S₀ S α * S j := by
  simp only [productSet2, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_assoc]
  congr 2
  rw [Finset.prod_eq_single j (fun i _ h => by simp [h]) (by simp)]
  simp

omit [IsAlgClosed K] in
theorem productDivisor_add_single (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) (j : J) :
    level2 K S₀ S (α + Finsupp.single j 1) = level2 K S₀ S α + finsetDivisor K (S j) := by
  rw [level2, level2, mono_add, mono_single_one, add_assoc]

theorem slotIndex_of_congruence [IsCurveFunctionField Ω F] (hArithmetic3 : CurveDivisorFacts) {E : RationalDivisor K → Divisor2 Ω F} {l : RationalDivisor K → Place5 Ω F → NormalizedPlace L t → ℝ≥0}
    (hL : Loc y B E l) (h : ∀ j, IsAdmissible9 Ω S₀ (S j)) (j : J) (α : J →₀ ℕ) : IsHighDegreeRepresentable L t y B (level2 K S₀ S α) := by
  have n := HasNonzero2.prod13 Finset.univ fun j _ => (h j).2.1.pow (α j)
  have s := congruence_equiv_sum (L := L) (Ω := Ω) (K := K) (S₀ := S₀) (fun j => (h j).2.1) α
  have d := ((towerSubmodules_valClosure (h j).1).add (towerSubmodules_valClosure n)).congr s
  refine ⟨d, ?_⟩
  rw [hL.deg _ d, (hL.add _ _ _ (towerSubmodules_valClosure (h j).1) (towerSubmodules_valClosure n) s).1, (hL.cl _ (h j).1).1, (hL.cl _ n).1, Divisor2.degree_add3]
  have h1 := ((hArithmetic3 Ω F).1 _ n).2.1
  have h2 := (h j).2.2.2
  exact_mod_cast by omega

omit [Fintype J] in
theorem finsupp_induction_add_single {p : (J →₀ ℕ) → Prop} (h0 : p 0) (h : ∀ α j, p α → p (α + Finsupp.single j 1)) (α : J →₀ ℕ) :
    p α := by
  induction α using Finsupp.induction₂ with
  | zero => exact h0
  | add_single j n α _ hn ih =>
    clear hn
    induction n with
    | zero => simpa using ih
    | succ n ih' => rw [Finsupp.single_add, ← add_assoc]; exact h _ j ih'

end

theorem stage_value_bound : StageValueReduction := by
  intro _ hArithmetic3 hLocal hFiltrationPair hSetAux L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := hLocal L Ω K t x ht hx B hB F y hy
  have hSBound : ∀ j, HasNonzero2 (S j) := fun j => (hW j).2.1
  choose a Z hData29 hmem using fun j => hFiltrationPair L Ω K t x ht hx B hB F y hy E l hL (S j) (hSBound j) (hW j).2.2.2.1 J S hSBound
  choose C hC using fun j => hSetAux L Ω K t x ht hx B hB F y hy E l hL S₀ (S j) (a j) (Z j) (hW j) (hData29 j)
  obtain ⟨C', hC'⟩ := (Set.finite_range fun j => C j + scaledIntersection Ω y B (finsetDivisor K S₀) (finsetDivisor K (S j)) -
    scaledIntersection Ω y B (finsetDivisor K (S j)) (finsetDivisor K (S j)) / 2).bddAbove
  refine ⟨C', fun j => ?_⟩
  obtain ⟨c, hc⟩ := (hData29 j).2.1
  refine ⟨c, a j, hc, fun α β hβ ν ν' U U' hI hr hI' hm hH => ?_⟩
  have e := productDivisor_add_single (K := K) S₀ S α j
  rw [← hβ] at e
  obtain ⟨h1, h2⟩ := hC j _ _ _ (HasNonzero2.prod13 Finset.univ fun j _ => (hSBound j).pow (β j)) (slotIndex_of_congruence hArithmetic3 hL hW j α)
    (fun V _ => by rw [e]) (congruence_equiv_sum hSBound β) ν ν' U U' hI hr hI' hm hH
  refine ⟨h1, ?_⟩
  have h3 := hmem j β
  have h4 := hC' ⟨j, rfl⟩
  have e' : level2 K S₀ S α = finsetDivisor K S₀ + mono (fun j => finsetDivisor K (S j)) β - finsetDivisor K (S j) := eq_sub_of_add_eq e.symm
  rw [e', level2]
  generalize mono (fun j => finsetDivisor K (S j)) β = R at h3 ⊢
  simp only [scaledIntersection, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hB.symm (finsetDivisor K (S j)) R,
    hB.symm (finsetDivisor K (S j)) (finsetDivisor K S₀)] at h3 h4 ⊢
  linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
