/- Reading edition
Provides unit rescaling of generic linear combinations and an identity summing a function
over a reduced divisor of points, used to assemble a local statement.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas
import P.SurfaceInequalities.M.MeanValueClosureProperties

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

namespace EquivariantFiltrationPair

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem exists_unit_scaling (b : NormalizedPlace L t) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : ∃ c : Ω, c ≠ 0 ∧ b.1 c = 1 ∧
    ∀ V : ValuationSubring F, (∀ a, b.1 a ≤ 1 → algebraMap Ω F a ∈ V) →
      ∃ i, ∃ a ∈ V, ∑ i, mapConstant Ω (l i) * s i = c • (a * s i ^ 1) := by
  refine ⟨1, one_ne_zero, map_one _, fun V hV => ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => V.valuation (s i)) ⟨i₀, Finset.mem_univ _⟩
  have hp : s i ≠ 0 :=
    (map_ne_zero _).1 (lt_of_lt_of_le (zero_lt_iff.2 ((map_ne_zero _).2 hi₀)) (hi i₀ (Finset.mem_univ _))).ne'
  refine ⟨i, ∑ e, mapConstant Ω (l e) * (s e / s i), sum_mem fun e _ => mul_mem (hV _ (b.valuation_algebra_map_le_one12 _))
    ((V.valuation_le_one_iff _).1 ?_), by simp [Finset.sum_mul, mul_assoc, hp]⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hi e (Finset.mem_univ _)) zero_le'

theorem sum_single_sum_eq (Z : Finset (Place5 Ω F)) (g : Place5 Ω F → ℝ) :
    (∑ P ∈ Z, Finsupp.single P 1 : Divisor2 Ω F).sum (fun P k => (k : ℝ) * g P) = ∑ P ∈ Z, g P := by
  rw [← Finsupp.sum_finset_sum_index (by simp) (by simp [add_mul])]
  simp

end EquivariantFiltrationPair

theorem filtration_pair_exists : FiltrationPairReduction := by
  intro ⟨hC, hA⟩ hHyp hK hG L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL S hS hd J _ R hR
  have := hx.closed
  have hm := hA.mean L Ω t ht
  choose Q hQSpec41 hQProp5 using fun j => (hB.saturated_of_lift_base F y hy _ _ hS.coe_ne_zero2).final_consequence _ _ (hR j).coe_ne_zero2
  obtain ⟨c, a, Z, c1, rfl, hZSpec, hZBound⟩ := hG L Ω K t x ht hx F S hS hd (Finset.univ.biUnion Q) (by simp [hQSpec41])
  obtain ⟨s1, -, s2⟩ := (hHyp Ω F).1 S hS
  have h1 : ∀ b : NormalizedPlace L t, sectionGauge (fun s : S => (s : F)) 1 b.1 (∑ s : S, mapConstant Ω (c s) * (s : F)) = 1 := fun b => by
    refine IsLeast.csInf_eq ⟨EquivariantFiltrationPair.exists_unit_scaling b hS.coe_ne_zero2 c, ?_⟩
    rintro _ ⟨e, -, rfl, he⟩
    obtain ⟨P, hP⟩ := hZBound b
    obtain ⟨V, v1, v2⟩ := hK L Ω K t x ht hx F P b
    obtain ⟨i, u, hu, e1⟩ := he (V.comap (algebraMap F K)) fun a ha => by
      have := v1 a ha
      rwa [IsScalarTower.algebraMap_apply Ω F K] at this
    obtain ⟨u1, hu1⟩ := (v2 u).1 hu
    have hOrderNonneg := order_nonneg_of_mem hC (s1 i i.2) P
    have u4 : b.1 (P.val (i * P.uniformizer5 ^ divisorOfFinset Ω S P)) ≤ localizationAt (fun s : S => (s : F)) P b.1 := by
      rw [(s2 P).1, zpow_neg, ← div_eq_mul_inv]
      exact Finset.le_sup (f := fun s : S => b.1 (P.val (s / P.uniformizer5 ^ low (fun s : S => (s : F)) P)))
        (Finset.mem_univ i)
    rw [e1, pow_one, smul_mul_assoc, mul_assoc, P.val_smul2 hC e (by simpa using P.bounded_mul67 hC.existence3 u1 hOrderNonneg),
      P.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul u1 hOrderNonneg, map_mul, map_mul] at hP
    have h0 := (hL.size _ (towerSubmodules_valClosure hS) P).apply_pos b
    rw [(hL.cl S hS).2] at h0
    refine le_of_mul_le_mul_right ?_ h0
    rw [one_mul]
    exact hP.symm.trans_le (mul_le_mul_right ((mul_le_of_le_one_left' hu1).trans u4) _)
  have h2 : ∀ j, scaledIntersection Ω y B (finsetDivisor K (R j)) (finsetDivisor K S) = -∑ P ∈ Z, mean2 fun b => size2 (l (finsetDivisor K (R j)) P b) := fun j => by
    have := (hQProp5 j c (fun z hz => c1 z (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hz⟩)) _ rfl).2.2
    rw [show poleDivisor Ω (fun s : S => (s : F)) = divisorOfFinset Ω S from rfl, hZSpec.2.2, EquivariantFiltrationPair.sum_single_sum_eq] at this
    simp only [vectorDegree, h1, neg_log_one, first_moment_zero hA ht, zero_mul, add_zero, negativeFirstMoment, ← (hL.cl _ (hR j)).2,
      Finset.sum_neg_distrib] at this
    exact this
  refine ⟨_, Z, hZSpec, fun α => ?_⟩
  have h3 : ∀ P, (mean2 fun b => size2 (l (finsetDivisor K (∏ j, R j ^ α j)) P b)) =
      ∑ j, α j * mean2 fun b => size2 (l (finsetDivisor K (R j)) P b) := fun P => by
    have mul : ∀ T T' : Finset F, HasNonzero2 T → HasNonzero2 T' → (mean2 fun b => size2 (l (finsetDivisor K (T * T')) P b)) =
        (mean2 fun b => size2 (l (finsetDivisor K T) P b)) + mean2 fun b => size2 (l (finsetDivisor K T') P b) := fun T T' h h' => by
      have z := hL.size _ (towerSubmodules_valClosure h) P
      have z' := hL.size _ (towerSubmodules_valClosure h') P
      rw [(hL.add _ _ _ (towerSubmodules_valClosure h) (towerSubmodules_valClosure h') fun V _ => by rw [budget_valClosure_mul h h', divisorValue_add]).2,
        ← hm.linear2.add _ _ z.2 z'.2]
      exact congrArg _ (funext fun b => neg_log_mul (z.apply_pos b).ne' (z'.apply_pos b).ne')
    have one : (mean2 fun b => size2 (l (finsetDivisor K (1 : Finset F)) P b)) = 0 := by simpa using mul 1 1 hasNonzero_one hasNonzero_one
    have pow : ∀ T : Finset F, HasNonzero2 T → ∀ n : ℕ, (mean2 fun b => size2 (l (finsetDivisor K (T ^ n)) P b)) =
        n * mean2 fun b => size2 (l (finsetDivisor K T) P b) := fun T h n => by
      induction n with
      | zero => simpa using one
      | succ n ih => rw [pow_succ, mul _ _ (h.pow n) h, ih]; push_cast; ring
    induction (Finset.univ : Finset J) using Finset.induction_on with
    | empty => simpa using one
    | insert j A hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, mul _ _ ((hR j).pow _) (HasNonzero2.prod13 _ fun i _ => (hR i).pow _),
        ih, pow _ (hR j)]
  simp only [h3]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib, scaledIntersection, mono, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← mul_neg, ← h2, scaledIntersection, map_smul, LinearMap.smul_apply, Rat.smul_def, Rat.cast_natCast]
  ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
