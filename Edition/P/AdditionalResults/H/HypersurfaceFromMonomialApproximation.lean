/- Reading edition
Combines regularization, approximation of monomial values, and a determinant criterion to
find a large subset satisfying a nonzero polynomial equation of controlled degree.
-/

import Mathlib
import P.AdditionalResults.P.PfaffianCountingProofFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PfaffianCounting.H

open Filter Topology Finset
open MvPolynomial (monomial)

theorem box {ι : Type} [Fintype ι] [DecidableEq ι] (J : Finset ι) (d : ℕ) : ∃ B : Finset (ι →₀ ℕ), #B = d ^ #J ∧
    ∀ β ∈ B, (∀ i ∉ J, β i = 0) ∧ ∑ i, β i ≤ #J * d := by
  refine ⟨(Fintype.piFinset fun i => if i ∈ J then range d else {0}).map Finsupp.equivFunOnFinite.symm.toEmbedding, ?_, fun β h' => ?_⟩
  · simp [apply_ite card]
  obtain ⟨β, h, rfl⟩ := mem_map.1 h'
  have z : ∀ i ∉ J, β i = 0 := fun i a => by simpa [a] using Fintype.mem_piFinset.1 h i
  exact ⟨z, (sum_subset (subset_univ J) fun i _ => z i).ge.trans (sum_le_card_nsmul _ _ _ fun i a =>
    le_of_lt (by simpa [a] using Fintype.mem_piFinset.1 h i))⟩

theorem hundred_le_lam {t m M : ℕ} (h : 16 ≤ t) (h4 : t ^ 4 ≤ 2 ^ t) (hm : (m + 1) ^ 2 ≤ t) (hM : M ≤ t) :
    t ^ (m + 1) * (256 * M ^ 2 * (2 * t) ^ m) ^ (2 * m) ≤ 2 ^ 2 ^ t := by
  have a : 256 * M ^ 2 * (2 * t) ^ m ≤ t ^ 2 * t ^ 2 * (t ^ 2) ^ m := by gcongr <;> nlinarith
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a _)).trans ?_
  rw [← pow_mul, ← pow_add, ← pow_add, ← pow_mul, ← pow_add]
  refine (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (le_trans ?_ h4)))
  rw [pow_succ' t 3]
  exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul h (Nat.mul_le_mul h (le_refl t))])

theorem hypersurface_of_approx_and_det : ThetaAlgebraicityFromTorsion → LocalIntegrality2 → DeterminantCriterion → GramDeterminantAndGenerationBounds → LargeSubsetVanishingRelations := by
  intro alg hGeneric det reg c K ι _ _ S e L g orthSet l T P ok hg hGood T1 hl e1 hS h
  obtain ⟨hFramework, -, hGenericPt, up, -⟩ := K.out ok
  have hAlgSpec := fun D => (alg.1 ι L S D).2.2.2.2.1
  obtain ⟨hDegree, dg⟩ := ((alg.1 ι L S S).2.2.2.2.2.2.2 hGenericPt).1 g hg
  obtain ⟨B, hBCard, hBSpec⟩ := box (insert l orthSet) (2 * e ^ #orthSet)
  rw [card_insert_of_notMem hl] at hBCard hBSpec
  generalize hm : #orthSet = m at *
  have n1 : (m + 1) * (2 * e ^ m) ≤ (2 * e) ^ (m + 1) := by
    rw [mul_pow, pow_succ 2, mul_assoc]
    exact Nat.mul_le_mul Nat.lt_two_pow_self (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right e1 m.le_succ))
  have hTwoEPow : (2 * e) ^ (m + 1) ≤ S := (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow two_ne_zero _)).trans hS
  have hBLeS : #B ≤ S := hBCard.trans_le ((Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ m.succ_pos).trans n1) _).trans
    ((pow_mul _ _ _).ge.trans (sq (m + 1) ▸ hS)))
  have hMSq : (m + 1) ^ 2 ≤ S := (Nat.lt_pow_self (by omega)).le.trans hS
  obtain ⟨κ, hκ⟩ : ∃ κ, κ + 1 = e ^ (m + 1) := ⟨_, Nat.succ_pred_eq_of_pos (pow_pos e1 _)⟩
  have hKappaLeS : κ + 1 ≤ S := hκ.trans_le ((Nat.pow_le_pow_left (by omega) _).trans hTwoEPow)
  have hBLower : 2 * (κ + 1) ^ m ≤ #B := by
    rw [hκ, hBCard, mul_pow, ← pow_mul, ← pow_mul, mul_comm m]
    exact Nat.mul_le_mul_right _ (Nat.le_self_pow m.succ_ne_zero 2)
  have hBPos : 0 < #B := lt_of_lt_of_le (by positivity) hBLower
  have t1 : S + S ≤ slotDegree (m + c) (S + S) := (alg.2.2 0 _ _ _).2.1 (Nat.zero_le _) le_rfl
  have t2 : 2 ^ 2 ^ slotDegree (m + c) (S + S) ≤ slotDegree (m + c + 3) S := ((alg.2.2 (m + c + 2) _ _ (slotDegree 1 S)).2.1 le_rfl
    (le_trans (by nlinarith [Nat.pow_le_pow_left hFramework 3]) ((alg.2.2 0 0 S 0).2.2 hFramework))).trans_eq (alg.2.2 (m + c + 2) 1 S 0).1
  replace t2 := (hundred_le_lam (by omega) ((alg.2.2 0 0 _ 0).2.2 (by omega)) (m := m) (M := #B) (by omega) (by omega)).trans t2
  obtain ⟨τ, hTauOne, hTauPowK, hTauPowM⟩ : ∃ τ : ℝ, 1 ≤ τ ∧ τ ^ (κ + 1) = (T ^ ((m + 1) * (2 * e ^ m))) ^ 2 ∧ τ ^ (2 * (m + 1)) = T ^ (8 * (m + 1 : ℝ) ^ 2 / e) := by
    have e0 : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    refine ⟨T ^ (4 * (m + 1 : ℝ) / e), Real.one_le_rpow T1 (by positivity), ?_, ?_⟩ <;> rw [← Real.rpow_mul_natCast (by positivity)]
    · rw [← pow_mul, ← Real.rpow_natCast, hκ]; congr 1; push_cast; field_simp; ring
    · congr 1; push_cast; ring
  have hTPowGe := one_le_pow₀ (n := (m + 1) * (2 * e ^ m)) T1
  have hProdBound : ∀ p ∈ P, ∀ β ∈ B, |∏ i, p i ^ β i| ≤ T ^ ((m + 1) * (2 * e ^ m)) ∧ ∃ k : ℤ, ∏ i, p i ^ β i = k := fun p hp β b => by
    choose k k1_2 k2 using fun i => show ∃ k : ℤ, p i ^ β i = k ∧ |p i ^ β i| ≤ T ^ β i from (em (i ∈ insert l orthSet)).elim (fun a =>
      ((h p hp).2.2 i a).2.elim fun k d => ⟨k ^ β i, by rw [d, Int.cast_pow], (abs_pow _ _).trans_le
        (pow_le_pow_left₀ (abs_nonneg _) ((h p hp).2.2 i a).1 _)⟩) fun a => ⟨1, by simp [(hBSpec β b).1 i a]⟩
    exact ⟨(abs_prod _ _).trans_le ((prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => k2 i).trans ((prod_pow_eq_pow_sum _ _ _).trans_le
      (pow_le_pow_right₀ T1 (hBSpec β b).2))), ∏ i, k i, by simp [k1_2]⟩
  generalize T ^ ((m + 1) * (2 * e ^ m)) = U at *
  obtain ⟨F, hF⟩ : ∃ F : B → hasGraphSizeBound ι, F = fun β x => (2 * U)⁻¹ * ∏ i, x i ^ β.1 i := ⟨_, rfl⟩
  have hFHalf : ∀ p ∈ P, ∀ β, |F β p| ≤ 1 / 2 := fun p hp β => by
    rw [hF, abs_mul, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]; linarith [(hProdBound p hp β β.2).1]
  obtain ⟨t, ht⟩ : ∃ t, slotDegree (m + c) (S + S) = t := ⟨_, rfl⟩
  have hBOne2 : (1 : ℝ) ≤ #B := by exact_mod_cast hBPos
  have hTwoTPow : (1 : ℝ) ≤ (2 * t) ^ m := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ 2 * t))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 256 * #B ^ 2 * (2 * t) ^ m := ⟨_, rfl⟩
  have hC256 : 256 ≤ C := by rw [hC, mul_assoc]; exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hBOne2) hTwoTPow)
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, (2 * t) ^ m * (C * τ)⁻¹ ^ (κ + 1) = ε := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [← hε]; positivity
  have hEpsSmall : ε * (#B * U) ^ 2 ≤ 1 / 256 := by
    rw [← hε, inv_pow, mul_pow C, hTauPowK, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    exact le_of_eq_of_le (by rw [hC]; ring) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_self_pow₀ (by linarith) κ.succ_ne_zero) (sq_nonneg U)) (by norm_num))
  have hEpsLe := (le_mul_of_one_le_right ε0.le (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hBOne2 hTPowGe))).trans hEpsSmall
  obtain ⟨δ, hδ, δ0⟩ := (((eventually_all_finset P).2 fun p _ => show ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ x, dist x p < δ → ∀ β, |F β x - F β p| < ε from
    (Metric.eventually_nhds_iff.1 (eventually_all.2 fun β => Metric.continuousAt_iff'.1 (by rw [hF]; fun_prop : Continuous (F β)).continuousAt ε ε0)).elim
      fun r a => Eventually.mono (Ioo_mem_nhdsGT a.1) fun δ b x d => a.2 (d.trans b.2)).and self_mem_nhdsWithin).exists
  obtain ⟨c0, pt, hp⟩ := reg ι g orthSet P δ hDegree hGood δ0 fun p a => ⟨(h p a).1, (h p a).2.1⟩
  replace hδ := fun p a => hδ p a _ (hp p a).1
  obtain ⟨P', ⟨p1, p2⟩, V, v1, v2⟩ := hGeneric c K m ι _ B (S + S) κ (C * τ)⁻¹ L _ orthSet F pt P ⟨up _ le_self_add, fun i => by
      split_ifs
      · simpa using hAlgSpec _ (.X i) (by rw [MvPolynomial.totalDegree_X]; omega)
      · exact sub_mem (dg i) (show (fun _ => c0 i) ∈ _ by simpa using hAlgSpec _ (.C (c0 i)) (by simp)),
    fun p a => ⟨fun i b => (if_neg b).trans (sub_eq_zero.2 ((hp p a).2.1 i b)), (hp p a).2.2⟩⟩ ⟨by rw [Fintype.card_coe]; omega, fun β => by
      simpa [hF, MvPolynomial.eval_monomial, Finsupp.prod_fintype] using hAlgSpec (S + S) (monomial β.1 (2 * U)⁻¹)
        ((MvPolynomial.totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le ((hBSpec _ β.2).2.trans (by omega)))),
    fun p a β => by linarith [abs_sub_abs_le_abs_sub (F β (pt p)) (F β p), hδ p a β, hFHalf p a β]⟩ hm (by omega) (by positivity)
    ((inv_le_comm₀ (by positivity) (by norm_num)).2 (by nlinarith))
  rw [ht] at p2 v2 t2
  rw [hε] at v2
  obtain ⟨a, a0, ha⟩ := det _ B _ (ε + ε) (2 * U) (fun p β => F β p) (fun _ => 2 * U) P' ⟨V, v1, fun p a => (v2 p a).imp fun v b => ⟨b.1, fun β =>
      (abs_sub_le _ (F β (pt p)) _).trans (add_le_add ((abs_sub_comm _ _).trans_le (hδ p (p1 a) β).le) (b.2 β))⟩⟩
    (by rwa [Fintype.card_coe]) (by rwa [Fintype.card_coe]) (fun _ => ⟨by linarith, le_rfl⟩)
    (fun p a β => ⟨(hFHalf p (p1 a) β).trans (by norm_num), (hProdBound p (p1 a) β β.2).2.imp fun k d => by rw [hF, ← d]; field_simp⟩)
    (by rw [Fintype.card_coe]; nlinarith)
  refine ⟨P', ⟨p1, p2.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩, ∑ β : B, monomial β.1 (a β * (2 * U)⁻¹), fun d => a0 (funext fun β => ?_),
    MvPolynomial.totalDegree_finsetSum_le fun β _ => (MvPolynomial.totalDegree_monomial_le _ _).trans
      ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le ((hBSpec _ β.2).2.trans n1)), fun i b => ?_, fun p b => ?_⟩
  · rw [inv_pow, div_inv_eq_mul, mul_pow, ← mul_assoc, ← hTauPowM, hC]
    exact mul_le_mul (by exact_mod_cast t2) (pow_le_pow_right₀ hTauOne (by omega)) (by positivity) (Nat.cast_nonneg _)
  · simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Subtype.coe_inj, (one_pos.trans_le hTPowGe).ne'] using congrArg (·.coeff β.1) d
  · obtain ⟨d, d1, d2⟩ := (MvPolynomial.mem_vars i).1 b
    obtain ⟨β, -, d3⟩ := mem_biUnion.1 (MvPolynomial.support_sum d1)
    exact not_not.1 (mt ((hBSpec _ β.2).1 i) (mem_singleton.1 (MvPolynomial.support_monomial_subset d3) ▸ Finsupp.mem_support_iff.1 d2))
  · simpa only [hF, map_sum, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, mul_assoc] using ha p b

end PfaffianCounting.H
