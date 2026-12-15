/- Reading edition
Counts roots of a polynomial among injective values to find three nonroots among twenty,
bounds root heights, rewrites linear evaluations as bilinear expressions, and assembles a
Galois pair configuration bound.
-/

module
public import P.Consequences.R.RationalDistanceHeightReductions
public import P.Consequences.N.NumberFieldHeightAutomorphismInvariance

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField Polynomial StatementData ArithmeticCore.V.Vojta AuxiliaryLemmas

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem card_roots_among_injective_le [DecidableEq F] {n : ℕ} {P : F[X]} (hP : P ≠ 0)
    {v : Fin n → F} (hWitness : Function.Injective v) :
    (Finset.univ.filter fun i ↦ P.eval (v i) = 0).card ≤ P.natDegree := by
  rw [← Finset.card_image_of_injective _ hWitness]
  refine card_le_degree_of_subset_roots fun x hx ↦ ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_def.2 hx)
  exact (mem_roots hP).2 (Finset.mem_filter.1 hi).2

omit [NumberField F] in
private theorem exists_three_nonroots {P : F[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ 10) {v : Fin 20 → F} (hWitness : Function.Injective v) :
    ∃ e : Fin 3 ↪ Fin 20, ∀ k, P.eval (v (e k)) ≠ 0 := by
  classical
  have hZeroTerm := card_roots_among_injective_le hP hWitness
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 20))) fun i ↦ P.eval (v i) = 0
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  have hIter6 : 3 ≤ (Finset.univ.filter fun i ↦ ¬P.eval (v i) = 0).card := by omega
  obtain ⟨t, htSpec, hcard⟩ := Finset.exists_subset_card_eq hIter6
  refine ⟨(t.orderEmbOfFin hcard).toEmbedding, fun k ↦ ?_⟩
  exact (Finset.mem_filter.1 (htSpec (t.orderEmbOfFin_mem hcard k))).2

private theorem ht_root_le_of_bounded (hRoot5 : RootHeightBound3) {P : F[X]} (hP : P ≠ 0)
    (hdeg : P.natDegree ≤ 10) {b : ℕ} (hb : PolynomialHeightBound b P) {w : F} (hw : P.eval w = 0) :
    ht w ≤ (2 * (10 + 1) * b + 1 : ℕ) := by
  have h := hRoot5 F F P 10 b w hP hdeg hb.2 (by rw [coe_aeval_eq_eval]; exact hw)
  exact_mod_cast h

omit [NumberField F] in
private theorem linear_eval_eq_bilinearExpr {A B : F[X]} (hA : A.natDegree ≤ 1)
    (hB : B.natDegree ≤ 1) (z w : F) :
    linearFirstEval A B z w = bilinearFormValue (A.coeff 1) (A.coeff 0) (B.coeff 1) (B.coeff 0) z w := by
  conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hA, eq_X_add_C_of_natDegree_le_one hB]
  simp only [linearFirstEval, bilinearFormValue, eval_add, eval_mul, eval_C, eval_X]
  ring

private theorem growth_five_iterate_bounds {G : ℕ → ℕ} (h : Good G) (g : ℕ) :
    G^[2] g ≤ G^[5] g ∧ G^[4] g ≤ G^[5] g ∧ 2 * (10 + 1) * G^[3] g + 1 ≤ G^[5] g := by
  have h₃ : 1000 ≤ G^[3] g := h.up (h.thousand_le_iterate g) (by norm_num)
  have h₄ : 2 * (10 + 1) * G^[3] g ≤ G^[4] g := h.val_prod_le_add (by omega) le_rfl
  have h₁ : 1 ≤ G^[4] g := h.up (show 1 ≤ G^[3] g by omega) (by norm_num)
  exact ⟨h.iterate_growth_le_tower (by norm_num) le_rfl, h.iterate_growth_le_tower (by norm_num) le_rfl, h.val_add_le h₄ h₁⟩

theorem galois_pair_config_bound : BilinearExceptionalHeightReduction := by
  classical
  intro G G' hG hRoot5 hint hReduction hquot hDivEq2 hKappaBound g F _ _ τ T p hF hT hp hpT hpg
  have hgLe : g ≤ G g := (hG.1.lowerTail g).le
  have hGLePow : G g ≤ G (G g) := (hG.1.lowerTail _).le
  obtain ⟨hN₂, hNFour, hNLeReal⟩ := growth_five_iterate_bounds hG.1 g
  have hNormPos : ∀ i, ht (τ (p i)) ≤ g := fun i ↦ by rw [height_automorphism_invariant F τ]; exact hpg i
  have hTauInjective : Function.Injective fun i ↦ τ (p i) := τ.injective.comp hp
  obtain ⟨A, B, hAB, hAConditions, hBAux, hAStep, hBb, hL⟩ := hint g F p (fun i ↦ τ (p i)) hpg hNormPos
  have hA : A ≠ 0 := by
    rintro rfl
    have hB := hAB.resolve_left (not_not.2 rfl)
    have h := card_roots_among_injective_le hB hTauInjective
    rw [Finset.filter_true_of_mem fun i _ ↦ by simpa [linearFirstEval] using hL i,
      Finset.card_univ, Fintype.card_fin] at h
    omega
  obtain ⟨A', B', hAD, hBD, hunit⟩ := extract_gcd A B
  have hUpperBound2 : (gcd A B).Monic := by
    rw [← normalize_gcd]
    exact monic_normalize fun h ↦ hA ((gcd_eq_zero_iff A B).1 h).1
  have hcop : IsCoprime A' B' := (gcd_isUnit_iff_isRelPrime.1 hunit).isCoprime
  generalize gcd A B = D at hAD hBD hUpperBound2
  subst hAD hBD
  obtain ⟨hD0, hAPrime5⟩ := mul_ne_zero_iff.1 hA
  have hNatDegreeEq3 : D.natDegree + A'.natDegree ≤ 10 := by rw [← natDegree_mul hD0 hAPrime5]; exact hAConditions
  have hDBound6 : PolynomialHeightBound (G^[2] g) D := hDivEq2 (G g) F _ D hA hAStep hUpperBound2 (dvd_mul_right D A')
  have hAPrimeBound2 : PolynomialHeightBound (G^[3] g) A' := hKappaBound (G^[2] g) F D A' hD0 hDBound6 (hAStep.mono hGLePow)
  have hBPrimeBound : PolynomialHeightBound (G^[3] g) B' := hKappaBound (G^[2] g) F D B' hD0 hDBound6 (hBb.mono hGLePow)
  have hfac : ∀ z w, linearFirstEval (D * A') (D * B') z w = D.eval w * linearFirstEval A' B' z w := by
    intro z w
    simp only [linearFirstEval, eval_mul]
    ring
  have hcast : ((G^[5] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hG.le le_rfl (by norm_num)
  have hoff : ∀ z ∈ T, linearFirstEval (D * A') (D * B') z (τ z) ≠ 0 → ht z ≤ G^[5] g := by
    intro z hz hLinearAux2
    refine (hReduction (G g) F τ T p _ _ (hF.mono hgLe) hT hp hpT
      (fun i ↦ (hpg i).trans (by exact_mod_cast hgLe)) hAConditions hBAux hAStep hBb hL z hz hLinearAux2).trans ?_
    exact_mod_cast hN₂
  have hPolyEstimate : ∀ {P : F[X]} (z : F), P ≠ 0 → P.natDegree ≤ 10 → PolynomialHeightBound (G^[3] g) P →
      P.eval (τ z) = 0 → ht z ≤ G^[5] g := by
    intro P z hP hdeg hPb hz
    rw [← height_automorphism_invariant F τ z]
    exact (ht_root_le_of_bounded hRoot5 hP hdeg hPb hz).trans (by exact_mod_cast hNLeReal)
  have hDIterBound : PolynomialHeightBound (G^[3] g) D := hDBound6.mono (hG.1.lowerTail _).le
  by_cases hdeg : A'.natDegree ≤ 1 ∧ B'.natDegree ≤ 1
  · right
    refine ⟨A'.coeff 1, A'.coeff 0, B'.coeff 1, B'.coeff 0, ?_, ?_, fun z hz hc ↦ ?_⟩
    · by_contra h
      simp only [ne_eq, not_or, not_not] at h
      apply hAPrime5
      rw [eq_X_add_C_of_natDegree_le_one hdeg.1, h.1, h.2.1]
      simp
    · obtain ⟨e, he⟩ := exists_three_nonroots hD0 (by omega) hTauInjective
      refine ⟨e, fun k ↦ ?_⟩
      have h := hL (e k)
      rw [hfac, linear_eval_eq_bilinearExpr hdeg.1 hdeg.2] at h
      exact (mul_eq_zero.1 h).resolve_left (he k)
    · refine le_trans ?_ hcast
      by_cases hLinearAux2 : linearFirstEval (D * A') (D * B') z (τ z) = 0
      · rw [hfac, linear_eval_eq_bilinearExpr hdeg.1 hdeg.2] at hLinearAux2
        exact hPolyEstimate z hD0 (by omega) hDIterBound ((mul_eq_zero.1 hLinearAux2).resolve_right hc)
      · exact hoff z hz hLinearAux2
  · left
    intro z hz
    refine le_trans ?_ hcast
    by_cases hLinearAux2 : linearFirstEval (D * A') (D * B') z (τ z) = 0
    swap
    · exact hoff z hz hLinearAux2
    rw [hfac] at hLinearAux2
    by_cases hDz : D.eval (τ z) = 0
    · exact hPolyEstimate z hD0 (by omega) hDIterBound hDz
    by_cases hAProp : A'.eval (τ z) = 0
    · exact hPolyEstimate z hAPrime5 (by omega) hAPrimeBound2 hAProp
    have hL' := (mul_eq_zero.1 hLinearAux2).resolve_left hDz
    have hq := hquot (G^[3] g) F A' B' hAPrimeBound2 hBPrimeBound hcop (τ z) hAProp
    have hzEq2 : B'.eval (τ z) / A'.eval (τ z) = -z := by
      rw [div_eq_iff hAProp]
      simp only [linearFirstEval] at hL'
      linear_combination hL'
    rw [hzEq2, ht_neg, height_automorphism_invariant F τ] at hq
    have h2 : 2 ≤ max A'.natDegree B'.natDegree :=
      (not_and_or.1 hdeg).elim (fun h ↦ le_max_of_le_left (by omega))
        fun h ↦ le_max_of_le_right (by omega)
    have h2' : (2 : ℝ) * ht z ≤ (max A'.natDegree B'.natDegree : ℕ) * ht z :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (ht_nonneg z)
    have h4 : ((G (G^[3] g) : ℕ) : ℝ) ≤ G^[5] g := by exact_mod_cast hNFour
    linarith

end ArithmeticResults.HomogeneousMap
