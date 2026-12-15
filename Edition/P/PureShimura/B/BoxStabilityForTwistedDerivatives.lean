/- Reading edition
Shows twisted derivative operators lower vanishing order predictably and preserve the
grading, then picks a small integer parameter making finitely many combinations nonzero to
establish the box stability statement.
-/

import Mathlib
import P.PureShimura.D.DerivationAlgebraIntegralityStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Auxiliary56
open MvPolynomial

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
section AuxiliaryEstimates5
variable {σ R : Type} [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R}
  {δ : σ → Derivation ℂ R R} {𝔇 : MvPolynomial σ ℂ} {d : ℕ} [DecidableEq σ]
theorem iterOp_cons3 (i : σ) (l : List σ) (r : R) : iteratedDerivation3 x δ 𝔇 (i :: l) r =
    δ i (iteratedDerivation3 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) * iteratedDerivation3 x δ 𝔇 l r := by
  simp only [iteratedDerivation3, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

theorem iterOp_nil (r : R) : iteratedDerivation3 x δ 𝔇 [] r = r := rfl

theorem coord_pow_mem (h : GradedDerivationSystem V x δ 𝔇 d) (i : σ) (n : ℕ) : x i ^ n ∈ V n := by
  induction n with
  | zero => simpa using h.inducedMap.1
  | succ n ih => rw [pow_succ]; exact h.inducedMap.2.2 n 1 _ ih _ (h.inducedMap.2.1 i)

theorem prod_coord_pow_mem2 (h : GradedDerivationSystem V x δ 𝔇 d) (μ : σ →₀ ℕ) (s : Finset σ) : ∏ i ∈ s, x i ^ μ i ∈ V (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.inducedMap.1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact h.inducedMap.2.2 _ _ _ (coord_pow_mem h a _) _ ih

theorem aeval_monomial_mem2 (h : GradedDerivationSystem V x δ 𝔇 d) (μ : σ →₀ ℕ) (c : ℂ) : aeval x (monomial μ c) ∈ V μ.degree := by
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have := prod_coord_pow_mem2 h μ μ.support
  rw [Finsupp.degree_apply]
  simpa [Finsupp.prod] using this

theorem aeval_pderiv_mem2 (h : GradedDerivationSystem V x δ 𝔇 d) (i : σ) : aeval x (pderiv i 𝔇) ∈ V d := by
  classical
  rw [as_sum 𝔇, map_sum, map_sum]
  refine Submodule.sum_mem _ fun v hWitness => ?_
  rw [pderiv_monomial]
  by_cases hvi : v i = 0
  · simp [hvi]
  · have hDegEq11 : v.degree = d + 1 := by
      have := h.hInvol.1 (mem_support_iff.mp hWitness)
      rw [Finsupp.degree_eq_weight_one]; exact this
    have hle : Finsupp.single i 1 ≤ v := by
      rw [Finsupp.single_le_iff]; omega
    have : (v - Finsupp.single i 1).degree = d := by
      have h2 : (v - Finsupp.single i 1) + Finsupp.single i 1 = v := tsub_add_cancel_of_le hle
      have h3 := congrArg Finsupp.degree h2
      rw [map_add, Finsupp.degree_single, hDegEq11] at h3
      omega
    rw [← this]
    exact aeval_monomial_mem2 h _ _

theorem iterOp_mem_graded2 (h : GradedDerivationSystem V x δ 𝔇 d) (l : List σ) : ∀ k, ∀ r ∈ V k, iteratedDerivation3 x δ 𝔇 l r ∈ V (k + l.length * d) := by
  induction l with
  | nil => intro k r hr; simpa [iterOp_nil] using hr
  | cons i l ih =>
    intro k r hr
    rw [iterOp_cons3]
    have h1 := (h.shiftDerivation i).1 _ _ (ih k r hr)
    have h2 := h.inducedMap.2.2 _ _ _ (aeval_pderiv_mem2 h i) _ (ih k r hr)
    have e1 : k + (i :: l).length * d = k + l.length * d + d := by simp [List.length_cons]; ring
    have e2 : k + (i :: l).length * d = d + (k + l.length * d) := by simp [List.length_cons]; ring
    refine Submodule.sub_mem _ (e1 ▸ h1) ?_
    rw [mul_assoc, ← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (e2 ▸ h2)

theorem iterOp_mem_order_ideal (h : GradedDerivationSystem V x δ 𝔇 d) {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (hIndexJ : IsVanishingOrderSystem V x δ 𝔇 ev O) (y : A) (l : List σ) :
    ∀ i k, ∀ r ∈ V k, r ∈ O y (i + l.length) → iteratedDerivation3 x δ 𝔇 l r ∈ O y i := by
  induction l with
  | nil => intro i k r _ hr; simpa [iterOp_nil] using hr
  | cons a l ih =>
    intro i k r hrk hr
    have e1 : i + (a :: l).length = i + 1 + l.length := by simp; ring
    rw [e1] at hr
    have h1 : iteratedDerivation3 x δ 𝔇 l r ∈ O y (i + 1) := ih (i + 1) k r hrk hr
    rw [iterOp_cons3]
    exact (O y i).sub_mem ((hIndexJ.shiftDerivation y i _ _ (iterOp_mem_graded2 h l k r hrk)).1 h1 a)
      ((O y i).mul_mem_left _ ((hIndexJ.ord y).2 i _ h1).1)

theorem order_ideal_antitone {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (hIndexJ : IsVanishingOrderSystem V x δ 𝔇 ev O) (y : A) (t : ℕ) : ∀ i, ∀ r ∈ O y (i + t), r ∈ O y i := by
  induction t with
  | zero => intro i r hr; simpa using hr
  | succ t ih =>
    intro i r hr
    exact ih i r ((hIndexJ.ord y).2 (i + t) r (by simpa [Nat.add_assoc] using hr)).1

theorem mem_order_of_iterOp_vanish (h : GradedDerivationSystem V x δ 𝔇 d) {A : Type} {ev : A → ℂ → R →ₐ[ℂ] ℂ} {O : A → ℕ → Ideal R}
    (hIndexJ : IsVanishingOrderSystem V x δ 𝔇 ev O) (y : A) (hy : ev y 1 (aeval x 𝔇) ≠ 0) (j k : ℕ) (r : R) (hr : r ∈ V k)
    (hz : ∀ l : List σ, l.length < j → ev y 1 (iteratedDerivation3 x δ 𝔇 l r) = 0) : r ∈ O y j := by
  have key : ∀ s, ∀ l : List σ, l.length + s ≤ j → iteratedDerivation3 x δ 𝔇 l r ∈ O y s := by
    intro s
    induction s with
    | zero => intro l _; rw [(hIndexJ.ord y).1]; exact Submodule.mem_top
    | succ s ih =>
      intro l hl
      have hg := iterOp_mem_graded2 h l k r hr
      refine (hIndexJ.shiftDerivation y s _ _ hg).2 hy (hz l (by omega)) (fun i => ?_)
      have h1 := ih (i :: l) (by simp; omega)
      have h2 := ih l (by omega)
      rw [iterOp_cons3] at h1
      have : δ i (iteratedDerivation3 x δ 𝔇 l r) = (δ i (iteratedDerivation3 x δ 𝔇 l r) - ((l.length : R) * aeval x (pderiv i 𝔇)) *
          iteratedDerivation3 x δ 𝔇 l r) + ((l.length : R) * aeval x (pderiv i 𝔇)) * iteratedDerivation3 x δ 𝔇 l r := by ring
      rw [this]
      exact (O y s).add_mem h1 ((O y s).mul_mem_left _ h2)
  simpa [iterOp_nil] using key j [] (by simp)

theorem exists_coord_ne_zero4 (h : GradedDerivationSystem V x δ 𝔇 d) (φ : R →ₐ[ℂ] ℂ) (hφ : φ (aeval x 𝔇) ≠ 0) : ∃ i, φ (x i) ≠ 0 := by
  by_contra hExists23
  push Not at hExists23
  apply hφ
  rw [show φ (aeval x 𝔇) = (φ.comp (aeval x)) 𝔇 from rfl, MvPolynomial.comp_aeval]
  simp only [hExists23]
  show MvPolynomial.eval (fun _ => (0 : ℂ)) 𝔇 = 0
  rw [MvPolynomial.eval_zero', MvPolynomial.constantCoeff_eq]
  exact h.hInvol.1.coeff_eq_zero (by simp)

theorem index_arith_identity (j L k d : ℕ) (hL : L < j) : (j - L) * d + (k + L * d) = k + j * d := by
  obtain ⟨u, rfl⟩ : ∃ u, j = L + u := ⟨j - L, by omega⟩
  rw [Nat.add_sub_cancel_left]
  ring
end AuxiliaryEstimates5

theorem exists_small_nonvanishing_param {A : Type} (T : Finset A) (N : ℕ) (hT : T.card ≤ N) (ι : A → ℕ) (hι : ∀ b ∈ T, ι b < N)
    (hinj : ∀ b ∈ T, ∀ b' ∈ T, ι b = ι b' → b = b') (v : A → A → ℂ) (hWitness : ∀ b ∈ T, v b b ≠ 0) :
    ∃ s ∈ Finset.range (N * N + 1), ∀ b' ∈ T, ∑ b ∈ T, v b' b * (s : ℂ) ^ ι b ≠ 0 := by
  classical
  let p : A → Polynomial ℂ := fun b' => ∑ b ∈ T, Polynomial.C (v b' b) * Polynomial.X ^ ι b
  have hp0 : ∀ b' ∈ T, p b' ≠ 0 := by
    intro b' hb' h0
    have := congrArg (fun q => Polynomial.coeff q (ι b')) h0
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single b'] at this
    · simp at this; exact hWitness b' hb' this
    · intro b hb hbNe; rw [if_neg]; intro heq; exact hbNe (hinj b hb b' hb' heq.symm)
    · intro hn; exact absurd hb' hn
  have hDegEq11 : ∀ b' ∈ T, (p b').natDegree ≤ N := fun b' _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _
      (fun b hb => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_of_lt (hι b hb)))
  have heval : ∀ (s : ℕ) b', (p b').eval (s : ℂ) = ∑ b ∈ T, v b' b * (s : ℂ) ^ ι b := by
    intro s b'; simp [p, Polynomial.eval_finset_sum]
  by_contra hExists23
  push Not at hExists23
  have hmaps : Set.MapsTo (fun s : ℕ => (s : ℂ)) (Finset.range (N * N + 1) : Set ℕ)
      (T.biUnion fun b' => (p b').roots.toFinset : Set ℂ) := by
    intro s hs
    obtain ⟨b', hb', h0⟩ := hExists23 s hs
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
    exact ⟨b', hb', (Polynomial.mem_roots (hp0 b' hb')).mpr (by simp only [Polynomial.IsRoot, heval, h0])⟩
  have hcard := Finset.card_le_card_of_injOn _ hmaps (fun a _ b _ h => Nat.cast_injective h)
  have h2 : (T.biUnion fun b' => (p b').roots.toFinset).card ≤ N * N := by
    calc _ ≤ ∑ b' ∈ T, ((p b').roots.toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ b' ∈ T, N := Finset.sum_le_sum fun b' hb' =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hDegEq11 b' hb'))
      _ = T.card * N := by simp
      _ ≤ N * N := Nat.mul_le_mul_right _ hT
  simp at hcard
  omega

theorem box_stability_holds : ZeroEstimateExtension := by
  intro e
  refine ⟨0, ?_⟩
  intro R _ _ V x δ 𝔇 d hR N
  classical
  let M : ℕ := (N * N + 1) ^ N
  refine ⟨(N : ℝ) * M, ?_⟩
  intro A ev O T n P B k F j hIndexJ hT hn hP hS hb
  have hExistsList : ∀ b ∈ T, ∃ l : List (Fin (e + 1)), l.length < j ∧ ev b 1 (iteratedDerivation3 x δ 𝔇 l F) ≠ 0 := by
    intro b hMem99
    by_contra hc
    push Not at hc
    exact (hb b hMem99).2 (mem_order_of_iterOp_vanish hR hIndexJ b (hb b hMem99).1 j k F hS.1 hc)
  have hExistsNe : ∀ b ∈ T, ∃ i, ev b 1 (x i) ≠ 0 := fun b hMem99 => exists_coord_ne_zero4 hR (ev b 1) (hb b hMem99).1
  choose! lb hlb using hExistsList
  choose! ib hib using hExistsNe
  let t : A → R := fun b => x (ib b) ^ ((j - (lb b).length) * d) * normalizedDerivative2 x δ 𝔇 n (lb b) F
  let ι : A → ℕ := fun b => if hb' : b ∈ T then (T.equivFin ⟨b, hb'⟩ : ℕ) else 0
  have hι : ∀ b ∈ T, ι b < N := fun b hb' => by
    simp only [ι, dif_pos hb']
    exact lt_of_lt_of_le (Fin.is_lt _) hT
  have hinj : ∀ b ∈ T, ∀ b' ∈ T, ι b = ι b' → b = b' := by
    intro b hb1 b' hb2 hEq
    simp only [ι, dif_pos hb1, dif_pos hb2] at hEq
    have := T.equivFin.injective (Fin.ext hEq)
    simpa using this
  have hEvalNe : ∀ b ∈ T, ev b 1 (normalizedDerivative2 x δ 𝔇 n (lb b) F) ≠ 0 := by
    intro b hMem99
    simp only [normalizedDerivative2, map_smul, smul_eq_mul]
    refine mul_ne_zero (div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')) ?_) (hlb b hMem99).2
    exact Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _)
  have hWitness : ∀ b ∈ T, ev b 1 (t b) ≠ 0 := by
    intro b hMem99
    simp only [t, map_mul, map_pow]
    exact mul_ne_zero (pow_ne_zero _ (hib b hMem99)) (hEvalNe b hMem99)
  obtain ⟨s, hs, hsSpec⟩ := exists_small_nonvanishing_param T N hT ι hι hinj (fun b' b => ev b' 1 (t b)) hWitness
  have hsle : s ≤ N * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hIterateMem : ∀ b ∈ T, normalizedDerivative2 x δ 𝔇 n (lb b) F ∈ V (k + (lb b).length * d) := fun b _ =>
    Submodule.smul_mem _ _ (iterOp_mem_graded2 hR (lb b) k F hS.1)
  have htV : ∀ b ∈ T, t b ∈ V (k + j * d) := by
    intro b hMem99
    have := hR.inducedMap.2.2 _ _ _ (coord_pow_mem hR (ib b) ((j - (lb b).length) * d)) _ (hIterateMem b hMem99)
    rwa [index_arith_identity j _ k d (hlb b hMem99).1] at this
  let G : R := ∑ b ∈ T, ((s ^ ι b : ℕ) : R) * t b
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun b hMem99 => ?_
    rw [← nsmul_eq_mul]
    exact Submodule.smul_of_tower_mem _ _ (htV b hMem99)
  · show (matrix_point_norm_two_sided x AlgebraicIntegers).IsIntegralElem G
    refine Finset.sum_induction _ (fun r => (matrix_point_norm_two_sided x AlgebraicIntegers).IsIntegralElem r)
      (fun a b ha hb => RingHom.IsIntegralElem.add _ ha hb) ?_ (fun b hMem99 => ?_)
    · simpa using (matrix_point_norm_two_sided x AlgebraicIntegers).isIntegralElem_map (x := 0)
    · have h1 : (matrix_point_norm_two_sided x AlgebraicIntegers).IsIntegralElem ((s ^ ι b : ℕ) : R) := by
        simpa using (matrix_point_norm_two_sided x AlgebraicIntegers).isIntegralElem_map (x := ((s ^ ι b : ℕ) : MvPolynomial (Fin (e + 1)) AlgebraicIntegers))
      have h2 : (matrix_point_norm_two_sided x AlgebraicIntegers).IsIntegralElem (x (ib b) ^ ((j - (lb b).length) * d)) := by
        have := (matrix_point_norm_two_sided x AlgebraicIntegers).isIntegralElem_map (x := (X (ib b) ^ ((j - (lb b).length) * d) :
          MvPolynomial (Fin (e + 1)) AlgebraicIntegers))
        simpa [matrix_point_norm_two_sided] using this
      have h3 : (matrix_point_norm_two_sided x AlgebraicIntegers).IsIntegralElem (normalizedDerivative2 x δ 𝔇 n (lb b) F) := (hS.2 (lb b)).1
      exact RingHom.IsIntegralElem.mul _ h1 (RingHom.IsIntegralElem.mul _ h2 h3)
  · intro τ χ hχ
    have hExpNonneg : 0 ≤ Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by positivity
    have hNormLe2 : ∀ b ∈ T, ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ ≤
        M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := by
      intro b hMem99
      have hl := (hlb b hMem99).1
      have hCharacterEstimate := (hS.2 (lb b)).2 τ χ hχ
      have hxi : ‖χ (x (ib b))‖ ≤ ‖χ ∘ x‖ := norm_le_pi_norm (χ ∘ x) (ib b)
      have hc : ((s ^ ι b : ℕ) : ℝ) ≤ M := by
        exact_mod_cast (Nat.pow_le_pow_left (by omega : s ≤ N * N + 1) _).trans
          (Nat.pow_le_pow_right (by omega) (le_of_lt (hι b hMem99)))
      have eq : ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ =
          ((s ^ ι b : ℕ) : ℝ) * (‖χ (x (ib b))‖ ^ ((j - (lb b).length) * d) * ‖χ (normalizedDerivative2 x δ 𝔇 n (lb b) F)‖) := by
        simp only [t, map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast]
      have h1 : ‖χ (x (ib b))‖ ^ ((j - (lb b).length) * d) * ‖χ (normalizedDerivative2 x δ 𝔇 n (lb b) F)‖ ≤
          Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
        calc _ ≤ ‖χ ∘ x‖ ^ ((j - (lb b).length) * d) *
              (Real.exp (B + (lb b).length * P) * ‖χ ∘ x‖ ^ (k + (lb b).length * d)) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hxi _) hCharacterEstimate (norm_nonneg _) (by positivity)
          _ = Real.exp (B + (lb b).length * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
              rw [← index_arith_identity j _ k d hl, pow_add]; ring
          _ ≤ Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              apply Real.exp_le_exp.mpr
              have : ((lb b).length : ℝ) ≤ j := by exact_mod_cast le_of_lt hl
              nlinarith
      rw [eq]
      exact mul_le_mul hc h1 (by positivity) (by positivity)
    calc ‖χ G‖ = ‖∑ b ∈ T, χ (((s ^ ι b : ℕ) : R) * t b)‖ := by simp only [G, map_sum]
      _ ≤ ∑ b ∈ T, ‖χ (((s ^ ι b : ℕ) : R) * t b)‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ T, (M : ℝ) * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := Finset.sum_le_sum hNormLe2
      _ = T.card * (M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d))) := by simp
      _ ≤ N * (M * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hT) (by positivity)
      _ ≤ Real.exp (N * M) * (Real.exp (B + j * P) * ‖χ ∘ x‖ ^ (k + j * d)) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by have := Real.add_one_le_exp ((N : ℝ) * M); linarith) hExpNonneg
      _ = Real.exp ((N : ℝ) * M + B + j * P) * ‖χ ∘ x‖ ^ (k + j * d) := by
          rw [show ((N : ℝ) * M + B + j * P) = N * M + (B + j * P) by ring, Real.exp_add ((N : ℝ) * M) (B + j * P), mul_assoc]
  · intro b' hb'
    convert hsSpec b' hb' using 1
    simp only [G, map_sum, map_mul, Nat.cast_pow, map_pow, map_natCast]
    exact Finset.sum_congr rfl fun b _ => by ring
  · intro y i hF
    refine Ideal.sum_mem _ fun b hMem99 => ?_
    have hl := (hlb b hMem99).1
    have h1 : iteratedDerivation3 x δ 𝔇 (lb b) F ∈ O y (i + (j - (lb b).length)) :=
      iterOp_mem_order_ideal hR hIndexJ y (lb b) _ k F hS.1 (by rwa [show i + (j - (lb b).length) + (lb b).length = i + j by omega])
    have h2 := order_ideal_antitone hIndexJ y _ i _ h1
    have h3 : normalizedDerivative2 x δ 𝔇 n (lb b) F ∈ O y i := by
      simp only [normalizedDerivative2]
      rw [Algebra.smul_def]
      exact (O y i).mul_mem_left _ h2
    exact (O y i).mul_mem_left _ ((O y i).mul_mem_left _ h3)

end PureShimura2.Auxiliary56
