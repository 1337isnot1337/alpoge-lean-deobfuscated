/- Reading edition
Proves the smallness reduction from kernel series expansions and rational row estimates
using ultrametric finite-sum bounds, p-adic place comparisons, an elementary exponential
inequality, and summation rearrangement.
-/

import P.Arithmetic.T.TangentBoundsPipelineStatements

noncomputable section

namespace ArithmeticCore.TangentBounds

open NumberField Matrix ArithmeticCore.V ArithmeticCore.V.AbcCriteria.Compatibility
open Fintype (card)

namespace SmallOfKernelExpansion

variable {F : Type} [Field F] [NumberField F]

lemma val_sum_le_log_card {α : Type} (w : FinitePlace F) (s : Finset α) (f : α → F) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, w (f i) ≤ r) : w (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans (max_le (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

lemma finite_place_sum_lt_one {α : Type} (w : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ i ∈ s, w (f i) < 1) : w (∑ i ∈ s, f i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (w.add_le _ _).trans_lt (max_lt (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

lemma scaled_kernel_sum_div_eq {Φ τ : Type} [Fintype Φ] [Fintype τ] (N : ℕ) (x : F) (hx : x ≠ 0) (ℓ : τ → F) (m : Φ → τ → ℚ)
    (e : Matrix τ τ ℚ) (γ : Φ → F) (hγ : ∀ b, ℓ b = ∑ φ, γ φ * (m φ b : F)) (a : τ) :
    ((N : F) * ∑ b, (e a b : F) * (x * ℓ b)) / x = ∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ) := by
  have hM : ∀ φ, (((e *ᵥ m φ) a : ℚ) : F) = ∑ b, (e a b : F) * (m φ b : F) := fun φ => by
    rw [show (e *ᵥ m φ) a = ∑ b, e a b * m φ b from rfl, Rat.cast_sum]
    simp only [Rat.cast_mul]
  calc ((N : F) * ∑ b, (e a b : F) * (x * ℓ b)) / x = ∑ b, (N : F) * (e a b : F) * ℓ b := by
        rw [Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun b _ => by rw [div_eq_iff hx]; ring
    _ = ∑ b, ∑ φ, (N : F) * (e a b : F) * (γ φ * (m φ b : F)) :=
        Finset.sum_congr rfl fun b _ => by rw [hγ b, Finset.mul_sum]
    _ = ∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun φ _ => ?_
        rw [hM φ, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

lemma nat_cast_le_exp (n : ℕ) : (n : ℝ) ≤ Real.exp n := by
  linarith [Real.add_one_le_exp (n : ℝ)]

lemma finite_place_le_one_of_padic_norm_le_one {w : FinitePlace F} {q : Nat.Primes} {n : ℕ}
    (hw : ∀ x : ℚ, w (x : F) = ((padicNorm q x : ℚ) : ℝ) ^ n) {x : ℚ} (hx : padicNorm q x ≤ 1) :
    w (x : F) ≤ 1 := by
  rw [hw]
  exact pow_le_one₀ (by exact_mod_cast padicNorm.nonneg x) (by exact_mod_cast hx)

lemma prime_eq_of_finite_place_lt_one {w : FinitePlace F} {q q' : Nat.Primes} {n : ℕ}
    (hw : ∀ x : ℚ, w (x : F) = ((padicNorm q' x : ℚ) : ℝ) ^ n) (hq : w ((q : ℕ) : F) < 1) : q' = q := by
  haveI := Fact.mk q'.2
  have h := hw ((q : ℕ) : ℚ)
  rw [Rat.cast_natCast] at h
  rw [h] at hq
  have hlt : padicNorm (q' : ℕ) ((q : ℕ) : ℚ) < 1 := by
    by_contra hNegOne2
    have h1 : padicNorm (q' : ℕ) ((q : ℕ) : ℚ) = 1 :=
      le_antisymm (by exact_mod_cast padicNorm.of_nat (p := (q' : ℕ)) (q : ℕ)) (not_lt.1 hNegOne2)
    rw [h1] at hq
    simp at hq
  rw [padicNorm.nat_lt_one_iff] at hlt
  exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq q'.2 q.2).1 hlt)

lemma padic_val_rat_eq_zero_of_norm_eq_one {q : Nat.Primes} {x : ℚ} (hx : x ≠ 0) (h : padicNorm q x = 1) :
    padicValRat q x = 0 := by
  haveI := Fact.mk q.2
  rw [padicNorm.eq_zpow_of_nonzero hx] at h
  have hq : (1 : ℚ) < (q : ℕ) := by exact_mod_cast q.2.one_lt
  exact neg_eq_zero.1 ((zpow_eq_one_iff_right₀ (by positivity) hq.ne').1 h)

end SmallOfKernelExpansion

open SmallOfKernelExpansion in
theorem kernel_small_reduction : KernelSmallReduction := by
  intro hP F ι Φ τ _ _ _ _ _ N E Λ x ℓ f m e hN hx hf hE hUpperEstimate hExp
  obtain ⟨hLocal, hloc⟩ := hUpperEstimate
  obtain ⟨hMapPow, hNhdsWithin, hw, -⟩ := hP F
  refine ⟨fun v a l => ?_, fun q => ?_⟩
  · dsimp only
    obtain ⟨γ, hγ, hGammaEq⟩ := (hExp l).1 v
    rw [scaled_kernel_sum_div_eq N (x l) (hx l) (ℓ l) m e γ hγ a]
    have hValBound : ∀ φ, v ((N : F) * γ φ * ((e *ᵥ m φ) a : ℚ)) ≤ N * N * Real.exp Λ := fun φ => by
      rw [map_mul, map_mul, InfinitePlace.map_natCast, InfinitePlace.map_ratCast, ← Rat.norm_cast_real,
        Real.norm_eq_abs]
      gcongr
      exacts [hGammaEq φ, hLocal φ a]
    calc v (∑ φ, (N : F) * γ φ * ((e *ᵥ m φ) a : ℚ))
        ≤ ∑ φ, v ((N : F) * γ φ * ((e *ᵥ m φ) a : ℚ)) := v.1.sum_le _ _
      _ ≤ ∑ _φ : Φ, (N : ℝ) * N * Real.exp Λ := Finset.sum_le_sum fun φ _ => hValBound φ
      _ = card Φ * (N * N * Real.exp Λ) := by simp
      _ ≤ Real.exp (card Φ) * (Real.exp N * Real.exp N * Real.exp Λ) := by
        gcongr <;> exact nat_cast_le_exp _
      _ = Real.exp (Λ + 2 * N + card Φ) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  · obtain ⟨ρ, hRhoAux, hMapSpec, hRhoAux2⟩ := hloc q
    refine ⟨ρ, hMapSpec, fun w hwq l => ?_⟩
    dsimp only
    obtain ⟨γ, hγ, hGammaEqW⟩ := (hExp l).2 w
    obtain ⟨hn, hwr, -, -⟩ := hw w
    have hqw := prime_eq_of_finite_place_lt_one hwr hwq
    subst hqw
    have hPadicLe : ∀ r : ℚ, padicNorm (hMapPow w) r ≤ 1 → w (r : F) ≤ 1 := fun r hr => finite_place_le_one_of_padic_norm_le_one hwr hr
    have hint : ∀ z : ℤ, w (z : F) ≤ 1 := fun z => by
      simpa using hPadicLe z (padicNorm.of_int z)
    by_cases hNotDvd25 : hMapPow w ∈ E
    · refine ⟨0, by simp, fun _ => by simp, fun a => ?_⟩
      rw [scaled_kernel_sum_div_eq N (x l) (hx l) (ℓ l) m e γ (fun b => (hγ b)) a, hRhoAux hNotDvd25]
      simp only [Pi.zero_apply, Rat.cast_zero, mul_zero, zero_mul, sub_zero]
      refine val_sum_le_log_card w _ _ zero_le_one fun φ _ => ?_
      rw [map_mul]
      refine mul_le_one₀ (hGammaEqW φ).1 (by positivity) (hPadicLe _ ?_)
      simpa [hRhoAux hNotDvd25] using hRhoAux2 φ a
    · set c : F := ∑ φ, (N : F) * γ φ * (padicValRat (hMapPow w) (f φ) : F) with hc
      have hN1 : w (N : F) = 1 := by
        have h := hwr (N : ℚ)
        rw [Rat.cast_natCast] at h
        haveI := Fact.mk (hMapPow w).2
        have : padicNorm (hMapPow w : ℕ) (N : ℚ) = 1 :=
          (padicNorm.nat_eq_one_iff N).2 fun hd => hNotDvd25 (hE (hMapPow w) hd)
        rw [h, this]; simp
      refine ⟨c, ?_, fun hxl => ?_, fun a => ?_⟩
      · refine val_sum_le_log_card w _ _ zero_le_one fun φ _ => ?_
        rw [map_mul]
        exact mul_le_one₀ (hGammaEqW φ).1 (by positivity) (hint _)
      · refine finite_place_sum_lt_one w _ _ fun φ _ => ?_
        rcases (hGammaEqW φ).2 hN1 hxl with h1 | h1
        · have h2 : padicNorm (hMapPow w) (f φ) = 1 := by
            have h3 := hwr (f φ)
            rw [h1] at h3
            have h4 := (pow_eq_one_iff_of_nonneg (by exact_mod_cast padicNorm.nonneg (f φ)) hn.ne').1 h3.symm
            exact_mod_cast h4
          rw [padic_val_rat_eq_zero_of_norm_eq_one (hf φ) h2]
          simp
        · rw [map_mul, map_mul, hN1, one_mul]
          calc w (γ φ) * w (padicValRat (hMapPow w) (f φ) : F) ≤ w (γ φ) * 1 := by gcongr; exact hint _
            _ < 1 := by rwa [mul_one]
      · rw [scaled_kernel_sum_div_eq N (x l) (hx l) (ℓ l) m e γ (fun b => (hγ b)) a, hc, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine val_sum_le_log_card w _ _ zero_le_one fun φ _ => ?_
        have h5 : (N : F) * γ φ * (((e *ᵥ m φ) a : ℚ) : F) - (N : F) * γ φ * (padicValRat (hMapPow w) (f φ) : F) *
            (ρ a : F) = (N : F) * γ φ * (((e *ᵥ m φ) a - padicValRat (hMapPow w) (f φ) * ρ a : ℚ) : F) := by
          push_cast; ring
        rw [h5, map_mul]
        exact mul_le_one₀ (hGammaEqW φ).1 (by positivity) (hPadicLe _ (hRhoAux2 φ a))

end ArithmeticCore.TangentBounds
