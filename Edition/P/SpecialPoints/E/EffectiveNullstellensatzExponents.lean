/- Reading edition
Defines the exponent sequence a(n+1) = 7a(n) + 2, proves an effective Nullstellensatz
denominator bound with that exponent by induction, and bounds it by tower functions to
derive local homogeneous map bounds.
-/

import Mathlib
import P.SpecialPoints.E.EffectiveResidueSeparationStatements
import P.PureShimura.E.EffectiveArithmeticNullstellensatz

set_option autoImplicit false
namespace PureShimuraBounds2.EffectiveResidueSeparation.CoordPolynomial
open Polynomial Siegel2.FrobeniusProjectiveFiltration PureShimura2.H.EffectiveNullstellensatz4

def exponentSeq : ℕ → ℕ
  | 0 => 1
  | n + 1 => 7 * exponentSeq n + 2

theorem nullstellensatz_bound_holds : ∀ n, NullstellensatzDenominatorBound n (exponentSeq n)
  | 0 => PureShimura2.H.EffectiveNullstellensatz4.base_proof
  | n + 1 => PureShimura2.H.EffectiveNullstellensatz4.nullstellensatzDenominatorBound_succ (nullstellensatz_bound_holds n)

theorem exponentSeq_succ_le (n : ℕ) : exponentSeq n + 1 ≤ 2 * 7 ^ n := by
  induction n with
  | zero => simp [exponentSeq]
  | succ n ih => rw [exponentSeq, pow_succ]; omega

theorem five_mul_exponentSeq_le_tower {n R : ℕ} (hR : 65536 ≤ R) (hn : n ≤ R) : 5 * exponentSeq n ≤ GrowthBounds.E 2 R := by
  have a1 := exponentSeq_succ_le n
  have a2 : 7 ^ n ≤ 16 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have a3 : 5 * exponentSeq n ≤ 2 ^ (4 * (n + 1)) := by
    rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num, pow_succ]
    omega
  have hFourLePow : 4 * (n + 1) ≤ 2 ^ R := by
    have := GrowthBounds.square_le_bound (x := R) hR
    nlinarith
  have hTowerLe : 2 ^ 2 ^ R ≤ GrowthBounds.E 2 R := by
    refine le_trans ?_ (GrowthBounds.E_mono_index (show 1 ≤ 2 by norm_num) R)
    change 2 ^ 2 ^ R ≤ GrowthBounds.E (0 + 1) R
    rw [GrowthBounds.E_succ, GrowthBounds.E_zero]
    refine le_trans ?_ (GrowthBounds.tower_mono_height (show 2 ≤ R by omega) R)
    exact le_of_eq rfl
  exact a3.trans ((Nat.pow_le_pow_right two_pos hFourLePow).trans hTowerLe)

theorem exists_bounded_nat_mem_all_primes {n c : ℕ} (h : NullstellensatzDenominatorBound n c) : ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Fin n → L) (κ : Type) [Fintype κ]
    (x : κ → L) (Y : ℕ), IsTranscendenceBasis ℚ T → 2 ≤ Y → Fintype.card κ ≤ Y → (∀ i, Siegel2.FrobeniusProjectiveFiltration.diagonalEqualizer T (x i) Y (2 ^ Y)) →
    Module.finrank (Siegel2.FrobeniusProjectiveFiltration.baseKernel T) (IntermediateField.adjoin (Siegel2.FrobeniusProjectiveFiltration.baseKernel T) (Set.range x)) ≤ Y → (∀ φ : Siegel2.FrobeniusProjectiveFiltration.integralClosureSubring T →+* ℂ, ∃ i, Siegel2.FrobeniusProjectiveFiltration.val φ (x i) ≠ 0) →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ (5 * c) ∧ ∀ 𝔪 : Ideal (Siegel2.FrobeniusProjectiveFiltration.integralHull T), 𝔪.IsPrime → (∀ i h, ⟨x i, h⟩ ∈ 𝔪) → (N : Siegel2.FrobeniusProjectiveFiltration.integralHull T) ∈ 𝔪 :=
  fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (Siegel2.FrobeniusProjectiveFiltration.baseKernel T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (Siegel2.FrobeniusProjectiveFiltration.baseKernel T) (Set.range x)
  haveI : FiniteDimensional (Siegel2.FrobeniusProjectiveFiltration.baseKernel T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have hxMem : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have hwLe : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have hEqualizer : ∀ a, Siegel2.FrobeniusProjectiveFiltration.diagonalEqualizer T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (Siegel2.FrobeniusProjectiveFiltration.diagonalEqualizer.sum2 _ fun i _ => ((Siegel2.FrobeniusProjectiveFiltration.diagonalEqualizer.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (pow_le_two_pow_bounds hY a (hwLe i) hκ).1) (by positivity))).mono le_rfl (pow_le_two_pow_bounds hY a le_rfl hκ).2
  have y2 : ∀ a, indexWeight T (y a) ≤ Y := fun a => by
    haveI : Module.Free (Siegel2.FrobeniusProjectiveFiltration.baseKernel T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (hxMem i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have hValLinear : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      Siegel2.FrobeniusProjectiveFiltration.val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * Siegel2.FrobeniusProjectiveFiltration.val φ (v i) := fun F _ A φ v hvMem a => by
    rw [val_sum12 φ _ fun i _ => mul_mem (natCast_mem _ _) (hvMem i)]
    exact Finset.sum_congr rfl fun i _ => by rw [val_mul52 φ (natCast_mem _ _) (hvMem i), val_natCast2, Nat.cast_pow]
  choose p p1 p2 hStep16 hCoeffBound34 using fun a => everyAtom.monic_relation_bound _ L T hT (y a) (hEqualizer a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, HasPermutationExpansion ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (hCoeffBound34 a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (hEqualizer a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have hCoeffNonzero : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (BoxAuxIndex.projective_height_properties _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := exists_bounded_coeffs_det_ne_zero (Fin.val_injective.comp (Fintype.equivFin κ).injective) hwLe
      (Finset.univ.image fun (ι : E →ₐ[Siegel2.FrobeniusProjectiveFiltration.baseKernel T] L) i => Siegel2.FrobeniusProjectiveFiltration.val φ (ι ⟨x i, hxMem i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (Siegel2.FrobeniusProjectiveFiltration.baseKernel T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (BoxAuxIndex.projective_height_properties _ L T hT ℂ).2 φ ((p a).map (intPolyEval T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact aeval_mem _ (var_mem_rational_hull T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show Siegel2.FrobeniusProjectiveFiltration.val φ (intPolyEval T _) = _ from val_aeval6 φ (var_mem_rational_hull T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := minpoly_map_eq_prod_conjugates (K := Siegel2.FrobeniusProjectiveFiltration.baseKernel T) (y a)
    rw [hStep16, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ Siegel2.FrobeniusProjectiveFiltration.integralClosureSubring T) => rational_hull_map (g : L →+* L) (alg_equiv_fixes_var g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((val_of_cleared_denominator _ (h1 i).mem_adjoin).trans (val_of_cleared_denominator φ (g1 _ (h1 i).mem_adjoin)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (hValLinear ℂ _ φ _ (fun i => g1 _ (h1 i).mem_adjoin) a).symm.trans r2
  obtain ⟨N, n1, neg_one_zpow_mul_self3, hBound42⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 hCoeffNonzero
  refine ⟨N, n1, pow_mul Y 5 c ▸ neg_one_zpow_mul_self3, fun 𝔪 hIdeal hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (Siegel2.FrobeniusProjectiveFiltration.integralHull T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have hKerIff : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (Siegel2.FrobeniusProjectiveFiltration.integralHull T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (hKerIff _).1 ((map_natCast ψ N).trans (hBound42 _ (fun i => Siegel2.FrobeniusProjectiveFiltration.val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (intPolyEval T) (y a) = 0 := by rw [← eval_map, hStep16, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, intPolyEval T ((p a).coeff k) ∈ Siegel2.FrobeniusProjectiveFiltration.integralHull T := fun k => aeval_mem _ (var_mem_integral_hull T) _
  have hValZero : Siegel2.FrobeniusProjectiveFiltration.val ψ (y a) = 0 := (hValLinear _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [val_of_cleared_denominator ψ (h1 i).1, (hKerIff _).2 (hx i _), mul_zero])
  have hValEq := congrArg (Siegel2.FrobeniusProjectiveFiltration.val ψ) e1
  rw [eval₂_eq_sum_range, val_sum12 ψ _ fun k _ => mul_mem (e2 k) (pow_mem (hEqualizer a).1 k), Finset.sum_range_succ'] at hValEq
  simp only [val_mul52 ψ (e2 _) (pow_mem (hEqualizer a).1 _), valuation_pow2 ψ (hEqualizer a).1, hValZero] at hValEq
  rw [← val_aeval6 ψ (var_mem_integral_hull T)]
  simpa using hValEq

theorem local_homogeneous_map_bounds : PolynomialGrowthBound2 := fun n R hR hn L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  obtain ⟨N, n1, neg_one_zpow_mul_self3, hBound42⟩ := exists_bounded_nat_mem_all_primes (nullstellensatz_bound_holds n) L T κ x Y hT hY hκ h1 h2 h3
  exact ⟨N, n1, neg_one_zpow_mul_self3.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (five_mul_exponentSeq_le_tower hR hn))), hBound42⟩

end PureShimuraBounds2.EffectiveResidueSeparation.CoordPolynomial
