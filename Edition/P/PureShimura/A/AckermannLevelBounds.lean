/- Reading edition
Proves two schedule statements by exhibiting Ackermann-scaled level power operators
bounding polynomial degrees and indices.
-/

import P.SpecialPoints.P.PowerBoundsAndBoundedGaloisFields
import P.PureShimura.D.DifferentialAndWronskianJetBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.AuxiliaryAlgebra
open Polynomial PureShimuraBounds2.heightSubmodule.WeightedSlTwoNormEstimate
open PureShimuraBounds2.K (levelPowerOperator le_affineLineGrading_of_le hcLe3)
theorem growth_main : PureShimuraBounds2.heightSubmodule.BoundedExistenceStatement := fun r f b dg cf hf hd => by
  classical
  have : levelPowerOperator (hcLe3 b) f.natDegree 0 := ⟨dg⟩
  have : levelPowerOperator (hcLe3 b) (f.coeff 0).natAbs 0 := ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (cf 0))⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (Bool → Fin f.natDegree) = n := ⟨_, rfl⟩
  have : levelPowerOperator (hcLe3 b) n 1 := ⟨hn ▸ le_affineLineGrading_of_le _ _ _⟩
  obtain ⟨R, hRNonzero, hRBound, hREval⟩ := exists_root_difference_poly hf hd cf hn
  obtain ⟨c, _, hc₀⟩ : hMeasureEq (hcLe3 b) 9 fun U => n.factorial * (U + 2 * r) ^ n := frameCoordinateAndSubspaceBounds.ex (by
    repeat' with_reducible first
      | exact frameCoordinateAndSubspaceBounds.const (le_affineLineGrading_of_le _ _ _) | exact frameCoordinateAndSubspaceBounds.id2 | apply frameCoordinateAndSubspaceBounds.add | apply frameCoordinateAndSubspaceBounds.mul | refine frameCoordinateAndSubspaceBounds.pow ?_ (le_affineLineGrading_of_le _ _ _))
  have hc := fun U h u e => (hRBound U h e).trans (hc₀ U u)
  obtain ⟨T, _, hT⟩ : ∃ T : ℕ, levelPowerOperator (hcLe3 b) T 9 ∧ ∀ h : ℤ, T ≤ h.natAbs → R.eval h ≠ 0 ∧ f.divX.eval h ≠ 0 :=
    ⟨n * (2 * r) + r + 2, ⟨le_affineLineGrading_of_le _ _ _⟩, fun h e => ⟨fun z => by have := hREval h z; omega, fun z => by
      have := (PureShimuraBounds2.K.everyAtom.algebraic_height_properties r _ (PureShimuraBounds2.K.P.height_bound_map (Int.castRingHom ℂ) (z := h) ⟨f.divX, fun e => hd.ne' (by
        rw [divX_eq_zero_iff.1 e, natDegree_C]), natDegree_divX_le.trans dg, fun i => coeff_divX (p := f) ▸ cf _,
          (congrFun (coe_aeval_eq_eval h) _).trans z⟩)).1
      rw [eq_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs] at this
      have : h.natAbs ≤ r + 1 := by exact_mod_cast this
      omega⟩⟩
  obtain ⟨c', lc, hc'⟩ : hMeasureEq (hcLe3 b) 30 fun Z => (T * (4 * Z) + 2) ^ (c * 4) + ((f.coeff 0).natAbs + T + 1) + T * (4 * Z) := frameCoordinateAndSubspaceBounds.ex (by
    repeat' with_reducible first
      | exact frameCoordinateAndSubspaceBounds.const (le_affineLineGrading_of_le _ _ _) | exact frameCoordinateAndSubspaceBounds.id2 | apply frameCoordinateAndSubspaceBounds.add | apply frameCoordinateAndSubspaceBounds.mul | refine frameCoordinateAndSubspaceBounds.pow ?_ (le_affineLineGrading_of_le _ _ _))
  refine ⟨c', lc.le, fun Z N hZ hZN hN => by_contra fun H => ?_⟩
  specialize hc (T * (4 * Z) + 2)
  specialize hc' Z hZ
  have hEvalNatAbsLe : ∀ h : ℤ, h.natAbs ≤ 4 * Z → (R.eval (T * h)).natAbs ≤ (T * (4 * Z) + 2) ^ c := fun h e =>
    hc _ (Nat.le_add_left _ _) (by rw [Int.natAbs_mul]; exact (Nat.mul_le_mul_left T e).trans (Nat.le_add_right _ _))
  have hEvalBoundPos : 0 < (T * (4 * Z) + 2) ^ c := by positivity
  simp only [pow_mul] at hc'
  generalize (T * (4 * Z) + 2) ^ c = U at hc' hEvalNatAbsLe hEvalBoundPos
  let a := fun i : ℕ => U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i
  let F := fun i => (f.eval (a i : ℤ)).natAbs
  have hFLower : ∀ i, U ^ 4 + 1 ≤ F i := fun i => by
    have h1 := Nat.le_mul_of_pos_right (a i) (Int.natAbs_pos.2 (hT (a i) (by simp only [a, Int.natAbs_natCast]; omega)).2)
    have h2 := congrArg (eval (a i : ℤ)) (X_mul_divX_add f)
    have h3 := Int.natAbs_mul (a i) (f.divX.eval (a i : ℤ))
    rw [eval_add, eval_mul, eval_X, eval_C] at h2
    have h4 : a i = U ^ 4 + ((f.coeff 0).natAbs + T + 1) + T * i := rfl
    rw [Int.natAbs_natCast] at h3
    simp only [F, ← h2]
    omega
  have hFNeZero : ∀ i, F i ≠ 0 := fun i => (Nat.succ_pos _).trans_le (hFLower i) |>.ne'
  let S := Finset.range Z ∪ N.natAbs.primeFactors
  have S1 : S.card ≤ 2 * Z := by
    have h1 : 2 ^ N.natAbs.primeFactors.card ≤ 2 ^ Z := (Finset.pow_card_le_prod _ id 2 fun p hp =>
      (Nat.prime_of_mem_primeFactors hp).two_le).trans ((Nat.le_of_dvd (Int.natAbs_pos.2 hZN) (Nat.prod_primeFactors_dvd _)).trans
        (by rw [← Int.ofNat_le, Int.natCast_natAbs]; exact_mod_cast hN))
    have h2 := Finset.card_union_le (Finset.range Z) N.natAbs.primeFactors
    rw [Nat.pow_le_pow_iff_right one_lt_two] at h1
    rw [Finset.card_range] at h2
    exact h2.trans (by omega)
  have hPrimeNotDvd : ∀ p, p.Prime → p ∉ S → ∀ i < 4 * Z, ¬ p ∣ F i := fun p hp hS i hi e => H ⟨p, a i, hp,
    not_lt.1 fun c => hS (Finset.mem_union_left _ (Finset.mem_range.2 c)), fun c => hS (Finset.mem_union_right _
      (hp.mem_primeFactors (Int.natCast_dvd.1 c) (Int.natAbs_ne_zero.2 hZN))), by
        rw [Nat.abs_cast]
        exact_mod_cast (Nat.add_le_add_left (Nat.mul_le_mul_left T hi.le) _).trans hc', Int.natAbs_ne_zero.1 (hFNeZero i), Int.natCast_dvd.2 e⟩
  choose j hFirstCond hSum8 using fun p : ℕ => Finset.exists_max_image (Finset.range (4 * Z)) (fun i => (F i).factorization p)
    ⟨0, Finset.mem_range.2 (by omega)⟩
  let W := (Finset.Icc (-(4 * Z) : ℤ) (4 * Z)).erase 0
  have hEvalNatAbsNeZero : ∀ h ≠ 0, (R.eval (T * h : ℤ)).natAbs ≠ 0 := fun h e => Int.natAbs_ne_zero.2 (hT _ (by
    rw [Int.natAbs_mul]; exact Nat.le_mul_of_pos_right T (Int.natAbs_pos.2 e))).1
  have hEvalProdNeZero := Finset.prod_ne_zero_iff.2 fun h (e : h ∈ W) => hEvalNatAbsNeZero h (Finset.mem_erase.1 e).1
  have hProdDvdEvalProd : ∏ i ∈ Finset.range (4 * Z) \ S.image j, F i ∣ ∏ h ∈ W, (R.eval (T * h : ℤ)).natAbs := by
    refine (Nat.factorization_prime_le_iff_dvd (Finset.prod_ne_zero_iff.2 fun i _ => hFNeZero i) hEvalProdNeZero).1 fun p hp => ?_
    rw [Nat.factorization_prod_apply fun i _ => hFNeZero i, Nat.factorization_prod_apply fun h e => hEvalNatAbsNeZero h (Finset.mem_erase.1 e).1]
    by_cases hS : p ∈ S
    swap
    · exact (Finset.sum_eq_zero fun i hi => Nat.factorization_eq_zero_of_not_dvd
        (hPrimeNotDvd p hp hS i (Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1))).trans_le (Nat.zero_le _)
    have ne : ∀ i ∈ Finset.range (4 * Z) \ S.image j, (i : ℤ) - j p ≠ 0 := fun i hi e =>
      (Finset.mem_sdiff.1 hi).2 (Finset.mem_image.2 ⟨p, hS, by omega⟩)
    refine (Finset.sum_le_sum (g := fun i : ℕ => (R.eval (T * ((i : ℤ) - j p))).natAbs.factorization p) fun i hi => ?_).trans
      ((Finset.sum_image (f := fun h => (R.eval (T * h : ℤ)).natAbs.factorization p) (g := fun i : ℕ => (i : ℤ) - j p)
        fun i _ i' _ e => by simpa using e).ge.trans (Finset.sum_le_sum_of_subset (Finset.image_subset_iff.2 fun i hi => ?_)))
    · have := hRNonzero _ (a i) (a (j p)) (Int.natCast_dvd.2 (Nat.ordProj_dvd (F i) p)) (Int.natCast_dvd.2
        ((hp.pow_dvd_iff_le_factorization (hFNeZero _)).2 (hSum8 p i (Finset.mem_sdiff.1 hi).1)))
      rw [show (a i : ℤ) - a (j p) = T * (i - j p) by simp only [a]; push_cast; ring] at this
      exact (hp.pow_dvd_iff_le_factorization (hEvalNatAbsNeZero _ (ne i hi))).1 (Int.natCast_dvd.1 this)
    · have h1 := Finset.mem_range.1 (Finset.mem_sdiff.1 hi).1
      have h2 := Finset.mem_range.1 (hFirstCond p)
      exact Finset.mem_erase.2 ⟨ne i hi, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩
  have c1 : 2 * Z ≤ (Finset.range (4 * Z) \ S.image j).card := by
    have h1 := Finset.le_card_sdiff (S.image j) (Finset.range (4 * Z))
    have h2 := Finset.card_image_le (s := S) (f := j)
    rw [Finset.card_range] at h1
    omega
  have c2 : W.card = 4 * (2 * Z) := by
    rw [Finset.card_erase_of_mem (Finset.mem_Icc.2 ⟨by omega, by omega⟩), Int.card_Icc]
    omega
  refine (Nat.pow_lt_pow_left (Nat.lt_succ_self (U ^ 4)) (n := 2 * Z) (by omega)).not_ge
    ((Nat.pow_le_pow_right (Nat.succ_pos _) c1).trans ((Finset.pow_card_le_prod _ _ _ fun i _ => hFLower i).trans
      ((Nat.le_of_dvd hEvalProdNeZero.bot_lt hProdDvdEvalProd).trans ((Finset.prod_le_pow_card _ _ U fun h e => hEvalNatAbsLe h ?_).trans_eq (by rw [c2, pow_mul])))))
  have := Finset.mem_Icc.1 (Finset.mem_erase.1 e).2
  omega
end PureShimura2.H.AuxiliaryAlgebra

namespace PureShimura2.heightSubmodule.ExpansionCoefficientBounds
open Matrix PureShimura2.N PureShimura2.N.PowerSeriesHeightBounds Siegel2.FrobeniusProjectiveFiltration PureShimuraBounds2.heightSubmodule.WeightedSlTwoNormEstimate
open Finsupp (degree single)
open PureShimuraBounds2.K (levelPowerOperator le_affineLineGrading_of_le hcLe3)
theorem index_level_bound_holds : PureShimuraBounds2.heightSubmodule.WronskianJetSizeBound := fun r k N j b l => by
  have : levelPowerOperator (hcLe3 b) N 0 := ⟨le_of_add_le_left l⟩
  have : levelPowerOperator (hcLe3 b) j 0 := ⟨le_of_add_le_right l⟩
  obtain ⟨c, lc, hc⟩ : hMeasureEq (hcLe3 b) 30 fun X =>
    (2 * X + X + (N + 1).factorial) * (1 + (((((1 + 1) * N + 1) * j + (1 + 2 * X) + 1) * (N + 1) + 1) +
    ((1 + 1) * (N + 1) + 1 + 1) * (j - 1) + 1)) := frameCoordinateAndSubspaceBounds.ex (by
    repeat' with_reducible first
      | exact frameCoordinateAndSubspaceBounds.const (le_affineLineGrading_of_le _ _ _) | exact frameCoordinateAndSubspaceBounds.id2 | apply frameCoordinateAndSubspaceBounds.add | apply frameCoordinateAndSubspaceBounds.mul | refine frameCoordinateAndSubspaceBounds.pow ?_ (nb _ _ _))
  refine ⟨c, lc.le, fun A _ _ R κ ι φ ψ T z M H h1 h2 => ?_⟩
  have m1 : M + 1 ≤ M + H + 2 ∧ H ≤ M + H + 2 ∧ 2 ≤ M + H + 2 := by omega
  generalize M + H + 2 = X at m1
  obtain ⟨D, d1, d2, d3, hCommonBound⟩ : ∃ D, (N + 1).factorial ≤ D ∧ 2 ^ M ∣ D ∧ D ≤ 2 ^ (2 * X + X + (N + 1).factorial) ∧
      ∀ a ∈ R.towerCombinationSystem φ (M + 1) ∪ {x | x = z ∨ ∃ g a b, x = T g a b}, isBoundedDatum k (D ^ 1) a := by
    obtain ⟨D, a1, a2, a3⟩ := exists_bounded_denominator_of_sizeAtMost h2
    refine ⟨D * 2 ^ M * (N + 1).factorial, Nat.le_mul_of_pos_left _ (by positivity), (dvd_mul_left _ _).mul_right _, ?_,
      fun a ha => (a3 a ha).up ⟨_, by rw [pow_one, mul_assoc]⟩ (by positivity)⟩
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (a2.trans (Nat.pow_le_pow_right two_pos (by omega)))
      (Nat.pow_le_pow_right two_pos (by omega))) Nat.lt_two_pow_self.le
  have d0 := (Nat.factorial_pos _).trans_le d1
  have hPhiBound : ∀ i, LaurentPoly k R 1 (M + 1) (D ^ 1) (φ i) := fun i => expansionBound_one_iff.2 fun w hw => hCommonBound _ (.inl ⟨i, w, hw, rfl⟩)
  have hTEntryBound : ∀ g a b, isBoundedDatum k (D ^ 1) (T g a b) := fun g a b => hCommonBound _ (.inr (.inr ⟨g, a, b, rfl⟩))
  have hScaledPsiBound : ∀ g i, LaurentPoly k R 1 (M + 1) (D ^ (((1 + 1) * N + 1) * j + (1 + 2 * X))) ((T g).det ^ j • ψ g (φ i)) := fun g i => by
    rw [pow_add, pow_mul]
    exact (expansionBound_one_iff.2 fun w hw => isBoundedDatum.le (pow_add D _ _ ▸ isBoundedDatum_jets_sub (h1 g) (hTEntryBound g) (N.le_succ.trans ((Nat.self_le_factorial _).trans d1)) w _
      fun u c => expansionBound_one_iff.1 (hPhiBound i) u (c.trans_le hw)) d0 (by omega)).smul ((isBoundedDatum_det ((Nat.factorial_le N.le_succ).trans d1) (hTEntryBound g)).pow j)
  refine sizeAtMost_of_isBoundedDatum (pow_pos d0 _) ((Nat.pow_le_pow_left d3 _).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right two_pos (hc X m1.2.2)))) ?_
  rintro _ (⟨i, w, hw, rfl⟩ | ⟨p, w, hw, rfl⟩)
  · exact (expansionBound_one_iff.1 (hPhiBound i) w (hw.trans M.le_succ)).le d0 le_self_add
  · rw [pow_add]
    refine expansionBound_one_iff.1 (((weighted_jet_bound_wronskian_det (fun i => ?_) d1 d2).mul ((weighted_jet_bound_wronskian_det (fun i => hPhiBound _) d1 d2).pow d0 one_pos d2 _) d0 one_pos d2).smul
      (hCommonBound z (.inr (.inl rfl)))) w hw
    rw [Function.update_apply]
    split_ifs
    exacts [hScaledPsiBound _ _, (hPhiBound _).le d0 one_pos (by omega)]
end PureShimura2.heightSubmodule.ExpansionCoefficientBounds
