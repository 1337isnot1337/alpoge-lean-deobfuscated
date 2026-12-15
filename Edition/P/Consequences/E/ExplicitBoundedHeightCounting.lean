/- Reading edition
Bounds the number of elements of bounded logarithmic height in a number field by
enumerating scaled roots of integer polynomials with bounded degree and coefficients.
-/

module
public import P.Consequences.N.NorthcottCountBound
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace ArithmeticResults

open Height Module Polynomial Finset

private lemma norm_embedding_le_mul_height {F : Type} [Field F] [NumberField F]
    (φ : F →+* ℂ) (x : F) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq]
  set w := NumberField.InfinitePlace.mk φ
  have hw : w x = ‖φ x‖ := NumberField.InfinitePlace.apply φ x
  have h1 : ‖φ x‖ ≤ max (w x) 1 ^ w.mult := by
    rw [← hw]
    exact (le_max_left _ _).trans
      (le_self_pow₀ (le_max_right _ _) NumberField.InfinitePlace.mult_ne_zero)
  have h2 : max (w x) 1 ^ w.mult ≤
      ∏ v : NumberField.InfinitePlace F, max (v x) 1 ^ v.mult := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
    refine le_mul_of_one_le_left (by positivity) ?_
    exact Finset.one_le_prod₀ fun v _ ↦ one_le_pow₀ (le_max_right _ _)
  have h3 : (1 : ℝ) ≤ ∏ᶠ v : NumberField.FinitePlace F, max (v x) 1 :=
    one_le_finprod fun _ ↦ le_max_right ..
  calc ‖φ x‖ ≤ ∏ v : NumberField.InfinitePlace F, max (v x) 1 ^ v.mult := h1.trans h2
    _ ≤ _ := le_mul_of_one_le_right
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (le_max_of_le_right zero_le_one) _) h3

private noncomputable def polynomialOfCoefficients {d : ℕ} (f : Fin (d + 1) → ℤ) : ℤ[X] :=
  ∑ i : Fin (d + 1), monomial (i : ℕ) (f i)

private lemma polynomial_of_coeffs_degree_le {d : ℕ} (f : Fin (d + 1) → ℤ) :
    (polynomialOfCoefficients f).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ ↦
    (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.isLt)

private lemma polynomial_of_coeffs_eq_self {d : ℕ} {p : ℤ[X]} (hp : p.natDegree ≤ d) :
    polynomialOfCoefficients (fun i : Fin (d + 1) ↦ p.coeff i) = p := by
  rw [polynomialOfCoefficients, Fin.sum_univ_eq_sum_range (fun i ↦ monomial i (p.coeff i)) (d + 1)]
  exact (as_sum_range' p (d + 1) (Nat.lt_succ_of_le hp)).symm

private lemma exp_nat_le_three_pow (J : ℕ) : Real.exp J ≤ (3 : ℝ) ^ J := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_nonneg 1) Real.exp_one_lt_three.le J

private noncomputable def scaledRootCandidates (F : Type) [Field F] [DecidableEq F] (d J C : ℕ) :
    Finset F :=
  (Icc (1 : ℕ) (3 ^ J)).biUnion fun n ↦
    (Fintype.piFinset fun _ : Fin (d + 1) ↦ Icc (-(C : ℤ)) C).biUnion fun f ↦
      ((polynomialOfCoefficients f).aroots F).toFinset.image (· / (n : F))

private lemma scaled_root_candidates_card_le (F : Type) [Field F] [DecidableEq F] (d J C : ℕ) :
    (scaledRootCandidates F d J C).card ≤ 3 ^ J * (d * (2 * C + 1) ^ (d + 1)) := by
  have hI : ((C : ℤ) + 1 - -(C : ℤ)).toNat = 2 * C + 1 := by omega
  calc (scaledRootCandidates F d J C).card
      ≤ (Icc (1 : ℕ) (3 ^ J)).card *
          ((Fintype.piFinset fun _ : Fin (d + 1) ↦ Icc (-(C : ℤ)) C).card * d) := by
        refine card_biUnion_le_card_mul _ _ _ fun n _ ↦ ?_
        refine card_biUnion_le_card_mul _ _ d fun f _ ↦ ?_
        refine card_image_le.trans (Multiset.toFinset_card_le _ |>.trans ?_)
        rw [aroots_def]
        exact (card_roots' _).trans ((natDegree_map_le).trans (polynomial_of_coeffs_degree_le f))
    _ = 3 ^ J * (d * (2 * C + 1) ^ (d + 1)) := by
        rw [Nat.card_Icc, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin,
          Int.card_Icc, hI, Nat.add_sub_cancel]
        ring

private lemma mem_scaled_roots_of_height_le {F : Type} [Field F] [NumberField F] [DecidableEq F] {d J : ℕ}
    (hd : finrank ℚ F = d) {t : F} (ht : logHeight₁ t ≤ J) :
    t ∈ scaledRootCandidates F d J (2 ^ d * 9 ^ (d * J)) := by
  obtain ⟨n, hNPos, hnle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ t
  have hH : mulHeight₁ t ≤ (3 : ℝ) ^ J := by
    rw [logHeight₁_eq_log_mulHeight₁, Real.log_le_iff_le_exp (mulHeight₁_pos t)] at ht
    exact ht.trans (exp_nat_le_three_pow J)
  have hn3 : n ≤ 3 ^ J := by exact_mod_cast hnle.trans hH
  set s := (n : F) * t with hsDef2
  have hnorm : ∀ φ : F →+* ℂ, ‖φ s‖ ≤ (9 : ℝ) ^ J := fun φ ↦ by
    rw [hsDef2, map_mul, map_natCast, norm_mul, Complex.norm_natCast,
      show (9 : ℝ) ^ J = 3 ^ J * 3 ^ J by rw [← mul_pow]; norm_num]
    exact mul_le_mul (hnle.trans hH) ((norm_embedding_le_mul_height φ t).trans hH)
      (norm_nonneg _) (by positivity)
  have hq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
  have hMinpolyDegLe : (minpoly ℤ s).natDegree ≤ d := by
    rw [← (minpoly.monic hint).natDegree_map (algebraMap ℤ ℚ), ← hq, ← hd]
    exact minpoly.natDegree_le s
  have hcoeff (i : ℕ) : |((minpoly ℤ s).coeff i : ℝ)| ≤ ((2 ^ d * 9 ^ (d * J) : ℕ) : ℝ) := by
    have h := NumberField.Embeddings.coeff_bdd_of_norm_le hnorm i
    rw [hq, coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, hd,
      max_eq_left (one_le_pow₀ (by norm_num)), ← pow_mul] at h
    refine h.trans ?_
    push_cast
    rw [mul_comm, mul_comm J d]
    gcongr
    exact_mod_cast Nat.choose_le_two_pow d (d / 2)
  simp only [scaledRootCandidates, mem_biUnion, mem_Icc, Fintype.mem_piFinset, mem_image,
    Multiset.mem_toFinset]
  refine ⟨n, ⟨Nat.one_le_iff_ne_zero.mpr hNPos, hn3⟩, fun i ↦ (minpoly ℤ s).coeff i,
    fun i ↦ ?_, s, ?_, ?_⟩
  · have h := hcoeff i
    rw [← Int.cast_abs] at h
    have h' : |(minpoly ℤ s).coeff i| ≤ ((2 ^ d * 9 ^ (d * J) : ℕ) : ℤ) := by exact_mod_cast h
    exact abs_le.mp h'
  · rw [polynomial_of_coeffs_eq_self hMinpolyDegLe, mem_aroots]
    exact ⟨minpoly.ne_zero hint, minpoly.aeval ℤ s⟩
  · rw [hsDef2, mul_div_cancel_left₀ t (by exact_mod_cast hNPos)]

theorem bounded_height_cardinality_bound : BoundedHeightCountHolds := by
  intro d J F _ _ hd
  classical
  have hsub : {t : F | logHeight₁ t ≤ J} ⊆
      (scaledRootCandidates F d J (2 ^ d * 9 ^ (d * J)) : Set F) := fun t ht ↦ mem_scaled_roots_of_height_le hd ht
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  refine Nat.cast_le.mpr ((scaled_root_candidates_card_le F d J _).trans_eq ?_)
  rw [boundedHeightCount, pow_succ 2 d]
  ring_nf

end ArithmeticResults
