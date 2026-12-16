/- Reading edition
Builds an integer-weighted auxiliary polynomial in eight variables, proves its
coefficient, homogeneity, support and nonvanishing facts, and combines Siegel-type
counting and norm estimates to establish the generic point model statement.
-/

import Mathlib
import P.AdditionalResults.M.MonomialSpansAndCountingStatements
import P.AdditionalResults.E.ExponentTupleCountingBounds
import P.AdditionalResults.P.ProjectionStatementAssembly
import P.AdditionalResults.C.CauchyTaylorFoundations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularUnlikelyIntersections.H.AuxiliaryPolynomialProof

open MvPolynomial Finset Metric

noncomputable section





def weightedMonomialSum (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) : MvPolynomial (Fin 8) ℂ :=
  ∑ β ∈ B, monomial (Finsupp.equivFunOnFinite.symm β) (w β : ℂ)

theorem coeff_weightedMonomialSum_of_mem (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (β : Fin 8 → ℕ)
    (hβ : β ∈ B) : (weightedMonomialSum B w).coeff (Finsupp.equivFunOnFinite.symm β) = (w β : ℂ) := by
  unfold weightedMonomialSum
  rw [coeff_sum, Finset.sum_eq_single β]
  · simp [coeff_monomial]
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (Finsupp.equivFunOnFinite.symm.injective h)
  · intro h; exact absurd hβ h

theorem weightedMonomialSum_ne_zero (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (h : ∃ β ∈ B, w β ≠ 0) :
    weightedMonomialSum B w ≠ 0 := by
  obtain ⟨β, hβ, hw⟩ := h
  intro h0
  have := coeff_weightedMonomialSum_of_mem B w β hβ
  rw [h0] at this
  exact hw (by simpa using this.symm)

theorem weightedMonomialSum_isHomogeneous (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    (weightedMonomialSum (supportedTuples J D) w).IsHomogeneous D := by
  unfold weightedMonomialSum
  apply IsHomogeneous.sum
  intro β hβ
  apply isHomogeneous_monomial
  simp only [supportedTuples, Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [Finsupp.degree_eq_sum]
  simpa using hβ.1

theorem weightedMonomialSum_mem_supported (J : Finset (Fin 8)) (D : ℕ) (w : (Fin 8 → ℕ) → ℤ) :
    weightedMonomialSum (supportedTuples J D) w ∈ supported ℂ (J : Set (Fin 8)) := by
  unfold weightedMonomialSum
  refine Subalgebra.sum_mem _ fun β hβ => ?_
  simp only [supportedTuples, Finset.mem_filter] at hβ
  rw [monomial_eq]
  refine Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) ?_
  refine Subalgebra.prod_mem _ fun j hj => Subalgebra.pow_mem _ (X_mem_supported.2 ?_) _
  by_contra hIndexJ
  rw [Finsupp.mem_support_iff] at hj
  exact hj (by simpa using hβ.2 j hIndexJ)

theorem eval_weightedMonomialSum_intCast (B : Finset (Fin 8 → ℕ)) (w : (Fin 8 → ℕ) → ℤ) (y : Fin 8 → ℤ) :
    eval (fun j => (y j : ℂ)) (weightedMonomialSum B w) = ((∑ β ∈ B, w β * ∏ j, y j ^ β j : ℤ) : ℂ) := by
  unfold weightedMonomialSum
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype]
  · simp
  · intro i; simp

theorem one_le_epsilonCeil (ε : ℝ) (hε : 0 < ε) : 1 ≤ inverseEpsCeil ε := by
  unfold inverseEpsCeil
  exact Nat.lt_ceil.mpr (by rw [Nat.cast_zero]; positivity)

theorem degreeParam_add_one_eq (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) :
    auxDegree3 δ' ε + 1 = 2 ^ 26 * δ' ^ 8 * inverseEpsCeil ε := by
  unfold auxDegree3
  have h1 := one_le_epsilonCeil ε hε
  have : 0 < 2 ^ 26 * δ' ^ 8 * inverseEpsCeil ε :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos (by omega) 8)) (by omega)
  omega

theorem scaled_card_le_monomial_card (hGrowth31 : lowRankCountBound) (h1b : supportedCountLower) (δ' : ℕ) (ε : ℝ) (hδ : 1 ≤ δ') (hε : 0 < ε) (z : ℕ)
    (hz3 : 3 ≤ z) (hzLe2 : z ≤ 8) (J : Finset (Fin 8)) (hIndexJ : J.card = z) :
    8 * (inverseEpsCeil ε * (auxDegree3 δ' ε + 1)) * (IntegralChangeOfBasis (z - 2) δ' (degreeBound20 δ' ε)).card ≤
      (supportedTuples J (degreeBound20 δ' ε)).card := by
  have he := degreeParam_add_one_eq δ' ε hδ hε
  have hB := h1b J (auxDegree3 δ' ε) (by rw [← Finset.card_pos, hIndexJ]; omega)
  have hG := hGrowth31 (z - 2) δ' (degreeBound20 δ' ε) (by omega) (by omega) hδ
  have hD : degreeBound20 δ' ε + 1 ≤ 8 * (auxDegree3 δ' ε + 1) := by unfold degreeBound20; omega
  rw [hIndexJ] at hB
  obtain ⟨k, rfl⟩ : ∃ k, z = k + 3 := ⟨z - 3, by omega⟩
  have hk : k ≤ 5 := by omega
  rw [show k + 3 - 2 - 1 = k by omega] at hG
  rw [show k + 3 - 1 = k + 2 by omega] at hB
  have hKey20 : 8 ^ k ≤ 8 ^ 5 := Nat.pow_le_pow_right (by norm_num) hk
  set E := auxDegree3 δ' ε
  set h := inverseEpsCeil ε
  calc 8 * (h * (E + 1)) * (IntegralChangeOfBasis (k + 3 - 2) δ' (degreeBound20 δ' ε)).card
      ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (degreeBound20 δ' ε + 1) ^ k) := Nat.mul_le_mul_left _ hG
    _ ≤ 8 * (h * (E + 1)) * (2 ^ 8 * δ' ^ 8 * (8 * (E + 1)) ^ k) := by gcongr
    _ = 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ k * (E + 1) ^ (k + 1) := by rw [mul_pow]; ring
    _ ≤ 8 * 2 ^ 8 * (δ' ^ 8 * h) * 8 ^ 5 * (E + 1) ^ (k + 1) := by gcongr
    _ = (E + 1) * (E + 1) ^ (k + 1) := by rw [he]; ring
    _ = (E + 1) ^ (k + 2) := by ring
    _ ≤ _ := by unfold degreeBound20; exact hB





theorem exists_small_integer_linear_combination {ι K : Type} [Fintype K] [DecidableEq ι] (B : Finset ι) (c : K → ι → ℂ)
    (coeffBound : ℝ) (hc : ∀ k, ∀ β ∈ B, ‖c k β‖ ≤ coeffBound) (X : ℕ) (hX : 1 ≤ X)
    (hcard : (2 * (⌈(X : ℝ) * (B.card * X * coeffBound)⌉₊ + 1) + 1) ^ (2 * Fintype.card K) <
      (X + 1) ^ B.card) :
    ∃ w : ι → ℤ, (∃ β ∈ B, w β ≠ 0) ∧ (∀ β, |w β| ≤ X) ∧
      ∀ k, ‖∑ β ∈ B, (w β : ℂ) * c k β‖ ≤ 2 / X := by
  classical
  set N : ℕ := ⌈(X : ℝ) * (B.card * X * coeffBound)⌉₊ + 1 with hN
  let S : (↥B → Fin (X + 1)) → K → ℂ := fun v k => ∑ β : ↥B, (((v β : ℕ) : ℂ)) * c k β
  let part : Bool → ℂ → ℝ := fun b z => if b then z.re else z.im
  let f : (↥B → Fin (X + 1)) → K × Bool → ℤ := fun v pairIdx2 => ⌊(X : ℝ) * part pairIdx2.2 (S v pairIdx2.1)⌋
  have hXLe : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hS : ∀ v k, ‖S v k‖ ≤ B.card * X * coeffBound := by
    intro v k
    calc ‖S v k‖ ≤ ∑ β : ↥B, ‖(((v β : ℕ) : ℂ)) * c k β‖ := norm_sum_le _ _
      _ ≤ ∑ _β : ↥B, (X : ℝ) * coeffBound := by
          refine Finset.sum_le_sum fun β _ => ?_
          rw [norm_mul, Complex.norm_natCast]
          have h1 : ((v β : ℕ) : ℝ) ≤ X := by exact_mod_cast Nat.lt_succ_iff.mp (v β).isLt
          have h2 := hc k β.1 β.2
          calc ((v β : ℕ) : ℝ) * ‖c k β‖ ≤ X * ‖c k β‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ ≤ X * coeffBound := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B.card * X * coeffBound := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
  have hPartLe : ∀ b z, |part b z| ≤ ‖z‖ := by
    intro b z; cases b
    · exact Complex.abs_im_le_norm z
    · exact Complex.abs_re_le_norm z
  have hmaps : Set.MapsTo f (Finset.univ : Finset (↥B → Fin (X + 1)))
      (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N) := by
    intro v _
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro pairIdx2
    rw [Finset.mem_Icc]
    have hp := (abs_le.mp ((hPartLe pairIdx2.2 (S v pairIdx2.1)).trans (hS v pairIdx2.1)))
    have hc1 : (X : ℝ) * (B.card * X * coeffBound) ≤ ⌈(X : ℝ) * (B.card * X * coeffBound)⌉₊ := Nat.le_ceil _
    have hXPos5 : (0 : ℝ) ≤ X := by positivity
    constructor
    · have := Int.sub_one_lt_floor ((X : ℝ) * part pairIdx2.2 (S v pairIdx2.1))
      have h3 : (X : ℝ) * (-(B.card * X * coeffBound)) ≤ X * part pairIdx2.2 (S v pairIdx2.1) :=
        mul_le_mul_of_nonneg_left hp.1 hXPos5
      have h4 : (-(N : ℤ) : ℝ) < ⌊(X : ℝ) * part pairIdx2.2 (S v pairIdx2.1)⌋ := by
        push_cast [hN]; linarith
      exact_mod_cast h4.le
    · have h3 : (X : ℝ) * part pairIdx2.2 (S v pairIdx2.1) ≤ X * (B.card * X * coeffBound) :=
        mul_le_mul_of_nonneg_left hp.2 hXPos5
      have h5 : (⌊(X : ℝ) * part pairIdx2.2 (S v pairIdx2.1)⌋ : ℝ) ≤ (N : ℤ) := by
        have := Int.floor_le ((X : ℝ) * part pairIdx2.2 (S v pairIdx2.1))
        push_cast [hN]; linarith
      exact_mod_cast h5
  have hct : (Fintype.piFinset fun _ : K × Bool => Finset.Icc (-(N : ℤ)) N).card <
      (Finset.univ : Finset (↥B → Fin (X + 1))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      Fintype.card_prod, Fintype.card_bool]
    have : (N + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [this, mul_comm (Fintype.card K) 2]
    exact hcard
  obtain ⟨v, -, v', -, hNe, hfe⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hct hmaps
  let w : ι → ℤ := fun β => if h : β ∈ B then ((v ⟨β, h⟩ : ℕ) : ℤ) - ((v' ⟨β, h⟩ : ℕ) : ℤ) else 0
  refine ⟨w, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.mp hNe
    refine ⟨b.1, b.2, ?_⟩
    simp only [w, dif_pos b.2]
    intro h0
    apply hb
    apply Fin.ext
    have : ((v b : ℕ) : ℤ) = ((v' b : ℕ) : ℤ) := by simpa using sub_eq_zero.mp h0
    exact_mod_cast this
  · intro β
    simp only [w]
    split_ifs with h
    · have h1 := Nat.lt_succ_iff.mp (v ⟨β, h⟩).isLt
      have h2 := Nat.lt_succ_iff.mp (v' ⟨β, h⟩).isLt
      rw [abs_le]; constructor <;> omega
    · simp
  · intro k
    have hsum : ∑ β ∈ B, (w β : ℂ) * c k β = S v k - S v' k := by
      rw [← Finset.sum_coe_sort B]
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [w, dif_pos β.2]
      push_cast; ring
    rw [hsum]
    have hXPos5 : (0 : ℝ) < X := by positivity
    have key : ∀ b, |part b (S v k - S v' k)| < 1 / X := by
      intro b
      have hf := congrFun hfe (k, b)
      simp only [f] at hf
      have := Int.abs_sub_lt_one_of_floor_eq_floor hf
      rw [← mul_sub] at this
      have hl : part b (S v k) - part b (S v' k) = part b (S v k - S v' k) := by
        cases b <;> simp [part]
      rw [hl, abs_mul, abs_of_pos hXPos5] at this
      rw [lt_div_iff₀ hXPos5]; linarith
    have h1 := key true
    have h2 := key false
    simp only [part, if_true, Bool.false_eq_true, if_false] at h1 h2
    calc ‖S v k - S v' k‖ ≤ |(S v k - S v' k).re| + |(S v k - S v' k).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 2 / X := by rw [show (2 : ℝ) / X = 1 / X + 1 / X by ring]; linarith





theorem norm_sum_mul_le_of_power_series_approx {ι : Type} (B Γ : Finset ι) (n : ℕ) (w : ι → ℤ) (lp conicParam thirdTerm : ι → ℂ)
    (φv : ι → ι → ℂ) (a : ι → ι → ℕ → ℂ) (τ R : ℂ) (e rhoBound2 Y X coeffBound ε0 : ℝ)
    (he : ∀ β ∈ B, ‖thirdTerm β - ∑ γ ∈ Γ, φv β γ * conicParam γ‖ ≤ e)
    (hρ : ∀ β ∈ B, ∀ γ ∈ Γ, ‖φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l‖ ≤ rhoBound2)
    (hY : ∀ γ ∈ Γ, ‖conicParam γ‖ ≤ Y) (hw : ∀ β ∈ B, |(w β : ℝ)| ≤ X) (hLpBound : ∀ β ∈ B, ‖lp β‖ ≤ coeffBound)
    (hτ : ‖τ / R‖ ≤ 1) (hR : R ≠ 0) (hΛ : 0 ≤ coeffBound) (hYNonneg : 0 ≤ Y)
    (hL : ∀ γ ∈ Γ, ∀ l ∈ range n, ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖ ≤ ε0) :
    ‖∑ β ∈ B, (w β : ℂ) * lp β * thirdTerm β‖ ≤
      Γ.card * n * (Y * ε0) + B.card * (X * coeffBound * (e + Γ.card * (rhoBound2 * Y))) := by
  set Q : ℂ := ∑ γ ∈ Γ, ∑ l ∈ range n,
    conicParam γ * (τ / R) ^ l * ∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l) with hQDef
  have hQ : ‖Q‖ ≤ Γ.card * n * (Y * ε0) := by
    calc ‖Q‖ ≤ ∑ γ ∈ Γ, ∑ l ∈ range n, Y * ε0 := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ hγ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l hl => ?_)
          rw [norm_mul, norm_mul, norm_pow]
          have h1 := hY γ hγ
          have h2 := hL γ hγ l hl
          have h3 : ‖τ / R‖ ^ l ≤ 1 := pow_le_one₀ (norm_nonneg _) hτ
          have h4 : 0 ≤ ε0 := (norm_nonneg _).trans h2
          calc ‖conicParam γ‖ * ‖τ / R‖ ^ l * ‖∑ β ∈ B, (w β : ℂ) * (lp β * a β γ l * R ^ l)‖
              ≤ Y * 1 * ε0 := by gcongr
            _ = Y * ε0 := by ring
      _ = Γ.card * n * (Y * ε0) := by
          rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul]
          ring
  have hQ' : Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ∑ γ ∈ Γ, (∑ l ∈ range n, a β γ l * τ ^ l) * conicParam γ := by
    have hG : ∀ β γ l, conicParam γ * (τ / R) ^ l * ((w β : ℂ) * (lp β * a β γ l * R ^ l)) =
        (w β : ℂ) * lp β * (a β γ l * τ ^ l * conicParam γ) := by
      intro β γ l
      rw [div_pow]
      have : R ^ l ≠ 0 := pow_ne_zero _ hR
      field_simp
    calc Q = ∑ γ ∈ Γ, ∑ l ∈ range n, ∑ β ∈ B, (w β : ℂ) * lp β * (a β γ l * τ ^ l * conicParam γ) := by
          rw [hQDef]
          refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun β _ => hG β γ l
      _ = ∑ γ ∈ Γ, ∑ β ∈ B, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * conicParam γ) :=
          Finset.sum_congr rfl fun γ _ => Finset.sum_comm
      _ = ∑ β ∈ B, ∑ γ ∈ Γ, ∑ l ∈ range n, (w β : ℂ) * lp β * (a β γ l * τ ^ l * conicParam γ) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
  have hdiff : ∑ β ∈ B, (w β : ℂ) * lp β * thirdTerm β - Q = ∑ β ∈ B, (w β : ℂ) * lp β *
      ((thirdTerm β - ∑ γ ∈ Γ, φv β γ * conicParam γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * conicParam γ) := by
    rw [hQ', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  have hTermBound : ∀ β ∈ B, ‖(w β : ℂ) * lp β *
      ((thirdTerm β - ∑ γ ∈ Γ, φv β γ * conicParam γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * conicParam γ)‖ ≤
        X * coeffBound * (e + Γ.card * (rhoBound2 * Y)) := by
    intro β hβ
    rw [norm_mul, norm_mul, Complex.norm_intCast]
    have h2 : ‖∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * conicParam γ‖ ≤
        Γ.card * (rhoBound2 * Y) := by
      have hKey20 : ∑ γ ∈ Γ, ‖(φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * conicParam γ‖ ≤
          ∑ gammaIdx ∈ Γ, rhoBound2 * Y := by
        refine Finset.sum_le_sum fun γ hγ => ?_
        rw [norm_mul]
        exact mul_le_mul (hρ β hβ γ hγ) (hY γ hγ) (norm_nonneg _)
          ((norm_nonneg _).trans (hρ β hβ γ hγ))
      rw [Finset.sum_const, nsmul_eq_mul] at hKey20
      exact (norm_sum_le _ _).trans hKey20
    have h3 := norm_add_le (thirdTerm β - ∑ γ ∈ Γ, φv β γ * conicParam γ)
      (∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * conicParam γ)
    have h4 : ‖(thirdTerm β - ∑ γ ∈ Γ, φv β γ * conicParam γ) +
        ∑ γ ∈ Γ, (φv β γ - ∑ l ∈ range n, a β γ l * τ ^ l) * conicParam γ‖ ≤
          e + Γ.card * (rhoBound2 * Y) := h3.trans (add_le_add (he β hβ) h2)
    have h5 := hw β hβ
    have hBetaBound := hLpBound β hβ
    have hXPos5 : 0 ≤ X := (abs_nonneg _).trans h5
    have h7 : |(w β : ℝ)| * ‖lp β‖ ≤ X * coeffBound :=
      mul_le_mul h5 hBetaBound (norm_nonneg _) hXPos5
    exact mul_le_mul h7 h4 (norm_nonneg _) (mul_nonneg hXPos5 hΛ)
  have hP : ‖∑ β ∈ B, (w β : ℂ) * lp β * thirdTerm β - Q‖ ≤
      B.card * (X * coeffBound * (e + Γ.card * (rhoBound2 * Y))) := by
    rw [hdiff]
    have hSumLe := Finset.sum_le_sum hTermBound
    rw [Finset.sum_const, nsmul_eq_mul] at hSumLe
    exact (norm_sum_le _ _).trans hSumLe
  calc ‖∑ β ∈ B, (w β : ℂ) * lp β * thirdTerm β‖
      = ‖Q + (∑ β ∈ B, (w β : ℂ) * lp β * thirdTerm β - Q)‖ := by rw [add_sub_cancel]
    _ ≤ ‖Q‖ + ‖∑ β ∈ B, (w β : ℂ) * lp β * thirdTerm β - Q‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hQ hP



theorem siegel_pigeonhole_count_lt (X cardB e : ℕ) (coeffBound : ℝ) (hΛ : 0 ≤ coeffBound) (hX1 : 1 ≤ X)
    (hX : 2 * (cardB : ℝ) * coeffBound + 6 ≤ X) (hB : 4 * e ≤ cardB) (hB1 : 1 ≤ cardB) :
    (2 * (⌈(X : ℝ) * (cardB * X * coeffBound)⌉₊ + 1) + 1) ^ e < (X + 1) ^ cardB := by
  rcases Nat.eq_zero_or_pos e with h0 | hpos
  · subst h0
    rw [pow_zero]
    exact Nat.one_lt_pow (by omega) (by omega)
  · have hXLe : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hc : (⌈(X : ℝ) * (cardB * X * coeffBound)⌉₊ : ℝ) < (X : ℝ) * (cardB * X * coeffBound) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h3 : (X : ℝ) ^ 3 ≤ ((X :     ℝ) + 1) ^ 4 := by
      calc (X : ℝ) ^ 3 ≤ ((X : ℝ)     + 1) ^ 3 := by gcongr; linarith
        _ ≤ ((X : ℝ) + 1) ^ 4 := pow_le_pow_right₀    (by linarith) (by norm_num)
    have h4 : (X : ℝ) ^ 2 * (2 * cardB * coeffBound + 6) ≤ (X : ℝ) ^ 3 := by
      rw [show (X : ℝ) ^ 3 = (X :     ℝ) ^ 2 * X by ring]
      exact mul_le_mul_of_nonneg_left hX (by positivity)
    have h5 : (1 : ℝ) ≤ (X : ℝ) ^     2 := one_le_pow₀ hXLe
    have hlt : ((2 * (⌈(X : ℝ) * (cardB * X * coeffBound)⌉₊ + 1) + 1 : ℕ) : ℝ) < (((X + 1) ^ 4 : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hlt' : 2 * (⌈(X : ℝ) * (cardB * X * coeffBound)⌉₊ + 1) + 1 < (X + 1) ^ 4 := by exact_mod_cast hlt
    calc (2 * (⌈(X : ℝ) * (cardB * X * coeffBound)⌉₊ + 1) + 1) ^ e < ((X + 1) ^ 4) ^ e :=
          Nat.pow_lt_pow_left hlt'    (by omega)
      _ = (X + 1) ^ (4 * e) := by     rw [← pow_mul]
      _ ≤ (X + 1) ^ cardB := Nat.pow_le_pow_right (by omega) hB

theorem monomial_eq_scale_mul_normalized (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (hLamGe : ∀ j, 1 ≤ lam j) (u : ℂ)
    (β : Fin 8 → ℕ) : monomialEval4 (x u) β = (∏ j, ((lam j : ℝ) : ℂ) ^ β j) * scaledMonomial2 x lam u β := by
  unfold monomialEval4 scaledMonomial2
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have : ((lam j : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]; linarith [hLamGe j]
  rw [← mul_pow, mul_div_cancel₀ _ this]

theorem norm_prod_pow_le_pow_total_degree (lam : Fin 8 → ℝ) (Λ : ℝ) (hLamGe : ∀ j, 1 ≤ lam j ∧ lam j ≤ Λ) (D : ℕ)
    (β : Fin 8 → ℕ) (hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D) :
    ‖∏ j, ((lam j : ℝ) : ℂ) ^ β j‖ ≤ Λ ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hβ
  rw [norm_prod, ← hβ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [(hLamGe j).1])]
  exact pow_le_pow_left₀ (by linarith [(hLamGe j).1]) (hLamGe j).2 _

theorem norm_normalizedMonomial_le (x : ℂ → Fin 8 → ℤ) (lam : Fin 8 → ℝ) (hLamGe : ∀ j, 1 ≤ lam j) (u : ℂ) (T : ℝ)
    (hx : ∀ j, |(x u j : ℝ)| ≤ T) (D : ℕ) (γ : Fin 8 → ℕ)
    (hγ : γ ∈ Finset.Nat.antidiagonalTuple 8 D) : ‖scaledMonomial2 x lam u γ‖ ≤ T ^ D := by
  rw [Finset.Nat.mem_antidiagonalTuple] at hγ
  unfold scaledMonomial2
  rw [norm_prod, ← hγ, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) fun j _ => ?_
  rw [norm_pow, norm_div, Complex.norm_real, Complex.norm_intCast,
    Real.norm_of_nonneg (by linarith [hLamGe j] : (0 : ℝ) ≤ lam j)]
  refine pow_le_pow_left₀ (div_nonneg (abs_nonneg _) (by linarith [hLamGe j])) ?_ _
  exact (div_le_self (abs_nonneg _) (hLamGe j)).trans (hx j)

theorem small_errors_le (scaleT scaleY IsTaylorDominated η coeffBound g b nn A mm : ℝ) (hT : 0 < scaleT) (hY : IsTaylorDominated * (2 / scaleY) = 2 / scaleT)
    (hDataZ : scaleY * (IsTaylorDominated * η) = 1 / scaleT) (hg : g ≤ A) (hb : b ≤ A) (hg0 : 0 ≤ g)
    (hnNonneg : 0 ≤ nn) (hΛ : 0 ≤ coeffBound) (hm : 0 ≤ mm) (hANonneg7 : 0 ≤ A)
    (hC : 2 * nn * A + A * coeffBound * (1 + 4 * mm) + 2 * A * A * coeffBound + 2 * A * coeffBound + 6 < scaleT) :
    g * nn * (IsTaylorDominated * (2 / scaleY)) + b * (scaleY * coeffBound * ((1 + 4 * mm) * η * IsTaylorDominated + g * (2 * η * IsTaylorDominated))) < 1 := by
  have h0 : g * nn * (IsTaylorDominated * (2 / scaleY)) + b * (scaleY * coeffBound * ((1 + 4 * mm) * η * IsTaylorDominated + g * (2 * η * IsTaylorDominated))) =
      g * nn * (2 / scaleT) + b * (coeffBound * ((1 + 4 * mm) + 2 * g) * (scaleY * (IsTaylorDominated * η))) := by
    rw [hY]; ring
  rw [h0, hDataZ]
  have h1 : g * nn * (2 / scaleT) + b * (coeffBound * ((1 + 4 * mm) + 2 * g) * (1 / scaleT)) =
      (2 * g * nn + b * coeffBound * (1 + 4 * mm) + 2 * b * g * coeffBound) / scaleT := by
    field_simp; ring
  rw [h1, div_lt_one hT]
  have h2 : 2 * g * nn ≤ 2 * A * nn := by gcongr
  have h3 : b * coeffBound * (1 + 4 * mm) ≤ A * coeffBound * (1 + 4 * mm) := by gcongr
  have h4 : 2 * b * g * coeffBound ≤ 2 * A * A * coeffBound := by gcongr
  have h5 : 0 ≤ 2 * A * coeffBound := by positivity
  nlinarith


theorem generic_point_models_holds : EqualizerValuationBound := by
  intro δ' m ε hδ hε
  obtain ⟨Λ, hLambdaGe, hΛ, hLambdaSpec5, H⟩ := projection_statement_holds δ' m hδ
  set D := degreeBound20 δ' ε with hDDef
  set n := inverseEpsCeil ε * (auxDegree3 δ' ε + 1) with hnEq2
  set A : ℕ := (Finset.Nat.antidiagonalTuple 8 D).card with hADef
  set C0 : ℝ := 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D + 2 * A * Λ ^ D + 6
    with hCNonneg
  have hLambdaPowNonneg : 0 ≤ Λ ^ D := pow_nonneg (by linarith) _
  refine ⟨hLambdaGe / 2, by positivity, ⌈C0⌉₊ + 1, ?_⟩
  intro z x T U c t ch hz3 hzLe2 hm hTBound hxScale hrel hClosed
  have hC0LtT : C0 < (T : ℝ) := by
    have h1 := Nat.le_ceil C0
    have h2 : ((⌈C0⌉₊ + 1 : ℕ) : ℝ) ≤ T := by exact_mod_cast hTBound
    push_cast at h2; linarith
  have hANonneg7 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hSumNonneg16 : (0 : ℝ) ≤ 2 * n * A + A * Λ ^ D * (1 + 4 * m) + 2 * A * A * Λ ^ D := by
    positivity
  have hSixLeC0 : 6 ≤ C0 := by
    have : (0 : ℝ) ≤ 2 * A * Λ ^ D := by positivity
    rw [hCNonneg]; linarith
  have hOneLeTReal : (1 : ℝ) ≤ T := by linarith
  have hOneLeT : 1 ≤ T := by exact_mod_cast hOneLeTReal
  set R : ℝ := hLambdaGe / 2 with hRDef
  have hR : 0 < R := by positivity
  have hrp : (T : ℝ) ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeTReal (by linarith)
  have hTPowNonneg : 0 ≤ (T : ℝ) ^ (-ε) := Real.rpow_nonneg (by linarith) _
  set η : ℝ := (T : ℝ) ^ (-(2 * (D : ℝ) + 2)) with hEtaDef
  have hη : η = 1 / (T : ℝ) ^ (2 * D + 2) := by
    rw [hEtaDef, Real.rpow_neg (by linarith), one_div]
    congr 1
    rw [show (2 * (D : ℝ) + 2) = ((2 * D + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hTPos : (0 : ℝ) < T := by linarith
  have hEtaNonneg : 0 ≤ η := by rw [hη]; positivity
  have hScaledLe : R * (T : ℝ) ^ (-ε) ≤ R := by
    have := mul_le_mul_of_nonneg_left hrp hR.le
    rwa [mul_one] at this
  have hScaledNonneg : 0 ≤ R * (T : ℝ) ^ (-ε) := mul_nonneg hR.le hTPowNonneg
  obtain ⟨lam, hLamGe, hLamApprox⟩ := H z x T U c (hLambdaGe / 2 * (T : ℝ) ^ (-ε) / 2) η t ch hz3 hzLe2 hm hxScale hrel
    hClosed (by rw [← hRDef]; linarith)
  have hLamGe2 : ∀ j, 1 ≤ lam j := fun j => (hLamGe j).1
  intro J hIndexJ
  have hCardJ : J.card = z := by omega
  set B := supportedTuples J D with hBDef
  set Γ := IntegralChangeOfBasis (z - 2) δ' D with hGammaDef
  have hBSubset : B ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hGammaSubset : Γ ⊆ Finset.Nat.antidiagonalTuple 8 D := Finset.filter_subset _ _
  have hBA : (B.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card hBSubset
  have hGammaCardLe : (Γ.card : ℝ) ≤ A := by exact_mod_cast Finset.card_le_card hGammaSubset
  set n' := (2 * D + 2) * T with hn'
  have hExistsPhi : ∀ β : Fin 8 → ℕ, ∃ φ : (Fin 8 → ℕ) → ℂ → ℂ,
      β ∈ Finset.Nat.antidiagonalTuple 8 D →
        (∀ γ, DifferentiableOn ℂ (φ γ) (ball 0 hLambdaGe)) ∧
        (∀ w ∈ ball (0 : ℂ) hLambdaGe, ∑ γ ∈ Γ, ‖φ γ w‖ ≤ 1) ∧
        ∀ u ∈ U, ‖scaledMonomial2 x lam u β - ∑ γ ∈ Γ, φ γ (t u) * scaledMonomial2 x lam u γ‖ ≤
          ((1 / 2 : ℝ) ^ n' + 4 * m * η) * (T : ℝ) ^ D := by
    intro β
    by_cases hβ : β ∈ Finset.Nat.antidiagonalTuple 8 D
    · obtain ⟨φ, h⟩ := hLamApprox D n' β hβ
      exact ⟨φ, fun _ => h⟩
    · exact ⟨fun _ _ => 0, fun h => absurd h hβ⟩
  choose φ hφ using hExistsPhi
  have hCoeffBound : ∀ β ∈ B, ∀ γ ∈ Γ, ∀ l : ℕ, ‖ModularUnlikelyIntersections.taylorCoeff l (φ β γ) 0‖ * R ^ l ≤ 1 := by
    intro β hβ γ hγ l
    obtain ⟨hd, hs, -⟩ := hφ β (hBSubset hβ)
    refine ModularUnlikelyIntersections.A.cauchy_coeff_estimate (φ β γ) 0 R 1 hR ?_ ?_ l
    · apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hR.ne']
      exact (hd γ).mono (closedBall_subset_ball (by rw [hRDef]; linarith))
    · intro w hw
      have hw' : w ∈ ball (0 : ℂ) hLambdaGe :=
        closedBall_subset_ball (by rw [hRDef]; linarith) hw
      exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
  set lp : (Fin 8 → ℕ) → ℂ := fun β => ∏ j, ((lam j : ℝ) : ℂ) ^ β j with hLpDef2
  set cc : ↥Γ × Fin n → (Fin 8 → ℕ) → ℂ := fun k β =>
    lp β * ModularUnlikelyIntersections.taylorCoeff (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ) with hCcDef
  have hcc : ∀ k, ∀ β ∈ B, ‖cc k β‖ ≤ Λ ^ D := by
    intro k β hβ
    rw [hCcDef]
    show ‖lp β * ModularUnlikelyIntersections.taylorCoeff (k.2 : ℕ) (φ β k.1) 0 * ((R : ℂ)) ^ (k.2 : ℕ)‖ ≤ Λ ^ D
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have h1 := norm_prod_pow_le_pow_total_degree lam Λ hLamGe D β (hBSubset hβ)
    have h2 := hCoeffBound β hβ k.1 k.1.2 k.2
    calc ‖lp β‖ * ‖ModularUnlikelyIntersections.taylorCoeff (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)
        = ‖lp β‖ * (‖ModularUnlikelyIntersections.taylorCoeff (k.2 : ℕ) (φ β k.1) 0‖ * R ^ (k.2 : ℕ)) := by ring
      _ ≤ Λ ^ D * 1 := mul_le_mul h1 h2 (by positivity) hLambdaPowNonneg
      _ = Λ ^ D := mul_one _
  have hMainBound2 := scaled_card_le_monomial_card lowRank_count_holds supported_count_holds δ' ε hδ hε z hz3 hzLe2 J hCardJ
  have hB1 : 1 ≤ B.card := by
    have := supportedTuples_nonempty J (by rw [← Finset.card_pos, hCardJ]; omega) (auxDegree3 δ' ε)
    exact Finset.card_pos.mpr this
  set X : ℕ := T ^ (D + 1) with hXDef10
  have hX1 : 1 ≤ X := Nat.one_le_pow _ _ (by omega)
  have hXLe : (X : ℝ) = (T : ℝ) ^ (D + 1) := by rw [hXDef10]; push_cast; rfl
  have hTLeX : (T : ℝ) ≤ X := by rw [hXLe]; exact le_self_pow₀ hOneLeTReal (by omega)
  have hcard : (2 * (⌈(X : ℝ) * (B.card * X * Λ ^ D)⌉₊ + 1) + 1) ^
      (2 * Fintype.card (↥Γ × Fin n)) < (X + 1) ^ B.card := by
    refine siegel_pigeonhole_count_lt X B.card _ (Λ ^ D) hLambdaPowNonneg hX1 ?_ ?_ hB1
    · have : 2 * (B.card : ℝ) * Λ ^ D ≤ 2 * A * Λ ^ D := by gcongr
      have hEq := hC0LtT
      rw [hCNonneg] at hEq
      linarith
    · rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
      calc 4 * (2 * (Γ.card * n)) = 8 * n * Γ.card := by ring
        _ ≤ B.card := hMainBound2
  obtain ⟨w, hw0, hwBound, hwSpec⟩ := exists_small_integer_linear_combination B cc (Λ ^ D) hcc X hX1 hcard
  refine ⟨weightedMonomialSum B w, weightedMonomialSum_ne_zero B w hw0, weightedMonomialSum_isHomogeneous J D w, weightedMonomialSum_mem_supported J D w, ?_⟩
  intro u hu
  rw [eval_weightedMonomialSum_intCast]
  set P : ℤ := ∑ β ∈ B, w β * ∏ j, x u j ^ β j with hPEq
  have hPc : (P : ℂ) = ∑ β ∈ B, (w β : ℂ) * lp β * scaledMonomial2 x lam u β := by
    rw [hPEq]; push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [mul_assoc, ← monomial_eq_scale_mul_normalized x lam hLamGe2 u β]
    rfl
  have htu : ‖t u‖ ≤ R * (T : ℝ) ^ (-ε) / 2 := hClosed.1 u hu
  have hNormDivLe : ‖t u‖ / R ≤ (T : ℝ) ^ (-ε) := by
    rw [div_le_iff₀ hR, mul_comm]; linarith
  have hDegLe : 2 * (D : ℝ) + 2 ≤ ε * n := by
    have h1 : (16 : ℝ) / ε ≤ inverseEpsCeil ε := Nat.le_ceil _
    have h2 : (16 : ℝ) ≤ ε * inverseEpsCeil ε := by rw [div_le_iff₀ hε] at h1; linarith
    rw [hnEq2, hDDef]
    unfold degreeBound20
    push_cast
    have h3 : (0 : ℝ) ≤ auxDegree3 δ' ε := Nat.cast_nonneg _
    have h4 : 16 * ((auxDegree3 δ' ε : ℝ) + 1) ≤ ε * inverseEpsCeil ε * ((auxDegree3 δ' ε : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right h2 (by linarith)
    have h5 : ε * ((inverseEpsCeil ε : ℝ) * ((auxDegree3 δ' ε : ℝ) + 1)) = ε * inverseEpsCeil ε * ((auxDegree3 δ' ε : ℝ) + 1) := by ring
    rw [h5]; linarith
  have hrn : (‖t u‖ / R) ^ n ≤ η := by
    calc (‖t u‖ / R) ^ n ≤ ((T : ℝ) ^ (-ε)) ^ n :=
          pow_le_pow_left₀ (by positivity) hNormDivLe _
      _ = (T : ℝ) ^ (-ε * n) := (Real.rpow_mul_natCast (by linarith) _ _).symm
      _ ≤ η := by
          rw [hEtaDef]
          exact Real.rpow_le_rpow_of_exponent_le hOneLeTReal (by linarith)
  have hHalfPowLe : (1 / 2 : ℝ) ^ n' ≤ η := by
    rw [hη, one_div_pow]
    apply one_div_le_one_div_of_le (by positivity)
    have h1 : T ^ (2 * D + 2) ≤ 2 ^ n' := by
      rw [hn', pow_mul']
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
    exact_mod_cast h1
  have hEstimate := norm_sum_mul_le_of_power_series_approx B Γ n w lp (fun γ => scaledMonomial2 x lam u γ) (fun β => scaledMonomial2 x lam u β)
    (fun β γ => φ β γ (t u)) (fun β γ l => ModularUnlikelyIntersections.taylorCoeff l (φ β γ) 0) (t u) (R : ℂ)
    ((1 + 4 * m) * η * (T : ℝ) ^ D) (2 * η) ((T : ℝ) ^ D) X (Λ ^ D) (2 / X)
    (fun β hβ => ((hφ β (hBSubset hβ)).2.2 u hu).trans (by
      have : (0 : ℝ) ≤ (T : ℝ) ^ D := by positivity
      have hExpand : (1 + 4 * (m : ℝ)) * η = η + 4 * m * η := by ring
      rw [hExpand]
      exact mul_le_mul_of_nonneg_right (by linarith) this))
    (fun β hβ γ hγ => by
      obtain ⟨hd, hs, -⟩ := hφ β (hBSubset hβ)
      have hdc : DiffContOnCl ℂ (φ β γ) (ball 0 R) := by
        apply DifferentiableOn.diffContOnCl
        rw [closure_ball 0 hR.ne']
        exact (hd γ).mono (closedBall_subset_ball (by rw [hRDef]; linarith))
      have hb : ∀ w ∈ closedBall (0 : ℂ) R, ‖φ β γ w‖ ≤ 1 := by
        intro w hw
        have hw' : w ∈ ball (0 : ℂ) hLambdaGe :=
          closedBall_subset_ball (by rw [hRDef]; linarith) hw
        exact (Finset.single_le_sum (fun γ' _ => norm_nonneg (φ β γ' w)) hγ).trans (hs w hw')
      have hDistLe : ‖t u - 0‖ ≤ R / 2 := by rw [sub_zero]; linarith
      have h := ModularUnlikelyIntersections.A.taylor_remainder_estimate (φ β γ) 0 R 1 hR hdc hb n (t u) hDistLe
      simp only [sub_zero] at h
      calc _ ≤ 2 * 1 * (‖t u‖ / R) ^ n := h
        _ ≤ 2 * η := by linarith)
    (fun γ hγ => norm_normalizedMonomial_le x lam hLamGe2 u T (hxScale u hu) D γ (hGammaSubset hγ))
    (fun β _ => by
      have := hwBound β
      have h2 : |(w β : ℝ)| ≤ ((X : ℤ) : ℝ) := by exact_mod_cast this
      simpa using h2)
    (fun β hβ => norm_prod_pow_le_pow_total_degree lam Λ hLamGe D β (hBSubset hβ))
    (by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]; linarith)
    (by rw [Complex.ofReal_ne_zero]; exact hR.ne') hLambdaPowNonneg (by positivity)
    (fun γ hγ l hl => by
      have := hwSpec (⟨γ, hγ⟩, ⟨l, Finset.mem_range.mp hl⟩)
      simpa [hCcDef] using this)
  have hP1 : ‖(P : ℂ)‖ < 1 := by
    rw [hPc]
    refine lt_of_le_of_lt hEstimate ?_
    have hY : (T : ℝ) ^ D * (2 / X) = 2 / T := by
      rw [hXLe, pow_succ]; field_simp
    have hDataZ : (X : ℝ) * ((T : ℝ) ^ D * η) = 1 / T := by
      rw [hXLe, hη]; field_simp; ring
    rw [hCNonneg] at hC0LtT
    exact small_errors_le T X ((T : ℝ) ^ D) η (Λ ^ D) Γ.card B.card n A m hTPos hY hDataZ hGammaCardLe hBA
      (Nat.cast_nonneg _) hnNonneg hLambdaPowNonneg hm0 hANonneg7 hC0LtT
  have hP0 : P = 0 := by
    rw [Complex.norm_intCast] at hP1
    have : |P| < 1 := by exact_mod_cast hP1
    exact Int.abs_lt_one_iff.mp this
  rw [hP0, Int.cast_zero]

end

end ModularUnlikelyIntersections.H.AuxiliaryPolynomialProof

namespace ModularUnlikelyIntersections.H

theorem generic_point_models : ModularUnlikelyIntersections.H.EqualizerValuationBound := AuxiliaryPolynomialProof.generic_point_models_holds

end ModularUnlikelyIntersections.H
