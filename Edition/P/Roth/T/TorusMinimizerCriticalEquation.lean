/- Reading edition
Proves compactness of the complex unit torus and continuity and directional derivatives of
regularized Laurent polynomials along phase rotations to obtain a torus minimizer
satisfying the stationarity equation.
-/

module
public import P.Roth.T.TorusApproximationAndHeightConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open Complex

private lemma isCompact_unitTorus (n : ℕ) : IsCompact {x : Fin n → ℂ | IsOnUnitTorus x} := by
  have h : {x : Fin n → ℂ | IsOnUnitTorus x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [IsOnUnitTorus, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere _ _

private lemma continuousOn_coord_zpow_unitTorus {n : ℕ} (k : Fin n) (p : ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => x k ^ p) {x | IsOnUnitTorus x} :=
  (continuous_apply k).continuousOn.zpow₀ p fun x hx => Or.inl fun h => by
    have h1 : ‖x k‖ = 1 := hx k
    rw [h, norm_zero] at h1
    exact zero_ne_one h1

private lemma continuousOn_monomial_unitTorus {n : ℕ} (b : Fin n → ℤ) :
    ContinuousOn (fun x : Fin n → ℂ => monomialEval x b) {x | IsOnUnitTorus x} := by
  unfold monomialEval
  exact continuousOn_finsetProd _ fun k _ => continuousOn_coord_zpow_unitTorus k (b k)

private lemma continuousOn_perturbed_laurent {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (D : ℕ)
    (t : ℝ) :
    ContinuousOn (fun x => (laurentPolyEval c e x).re + t * cosineSumTest D x) {x | IsOnUnitTorus x} := by
  unfold laurentPolyEval cosineSumTest
  refine ContinuousOn.add (continuous_re.comp_continuousOn ?_) (continuousOn_const.mul ?_)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (continuousOn_monomial_unitTorus _)
  · exact continuousOn_finsetSum _ fun k _ => continuous_re.comp_continuousOn
      ((continuousOn_coord_zpow_unitTorus k _).add (continuousOn_coord_zpow_unitTorus k _))

private def torusRotate {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) : Fin n → ℂ :=
  fun k => x k * cexp (θ * ((δ k : ℂ) * I))

private lemma torusRotate_mem_unitTorus {n : ℕ} {x : Fin n → ℂ} (hx : IsOnUnitTorus x) (δ : Fin n → ℤ)
    (θ : ℝ) : IsOnUnitTorus (torusRotate x δ θ) := by
  intro k
  have h : (θ : ℂ) * ((δ k : ℂ) * I) = ((θ * δ k : ℝ) : ℂ) * I := by push_cast; ring
  change ‖x k * cexp (θ * ((δ k : ℂ) * I))‖ = 1
  rw [norm_mul, hx k, h, norm_exp_ofReal_mul_I, one_mul]

private lemma torusRotate_zero {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) : torusRotate x δ 0 = x := by
  funext k
  simp [torusRotate]

private lemma torusRotate_zpow {n : ℕ} (x : Fin n → ℂ) (δ : Fin n → ℤ) (θ : ℝ) (k : Fin n)
    (p : ℤ) : torusRotate x δ θ k ^ p = x k ^ p * cexp (θ * (((p * δ k : ℤ) : ℂ) * I)) := by
  change (x k * cexp (θ * ((δ k : ℂ) * I))) ^ p = _
  rw [mul_zpow, ← exp_int_mul]
  congr 2
  push_cast
  ring

private lemma monomial_torusRotate {n : ℕ} (x : Fin n → ℂ) (δ b : Fin n → ℤ) (θ : ℝ) :
    monomialEval (torusRotate x δ θ) b =
      monomialEval x b * cexp (θ * (((∑ k, b k * δ k : ℤ) : ℂ) * I)) := by
  simp only [monomialEval, torusRotate_zpow, Finset.prod_mul_distrib, ← exp_sum]
  congr 2
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]

private lemma hasDerivAt_sum_cexp_zero {ι : Type*} (S : Finset ι) (a r : ι → ℂ) :
    HasDerivAt (fun θ : ℝ => ∑ i ∈ S, a i * cexp (θ * (r i * I)))
      (∑ i ∈ S, a i * (r i * I)) 0 := by
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ) * (r i * I)) (1 * (r i * I)) 0 :=
    (hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const _
  simpa using h1.cexp.const_mul (a i)

private lemma laurent_torusRotate {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    laurentPolyEval c e (torusRotate x δ θ) = ∑ i, c i * monomialEval x (e i) *
      cexp (θ * (((∑ k, e i k * δ k : ℤ) : ℂ) * I)) := by
  simp only [laurentPolyEval, monomial_torusRotate, mul_assoc]

private lemma regularizer_torusRotate {s : ℕ} (D : ℕ) (x : Fin s → ℂ) (δ : Fin s → ℤ) (θ : ℝ) :
    cosineSumTest D (torusRotate x δ θ) =
      (∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
        ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I))).re := by
  simp only [cosineSumTest, torusRotate_zpow, ← Finset.sum_add_distrib, re_sum]

private lemma zpow_neg_eq_conj_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (D : ℕ) :
    z ^ (-(D : ℤ)) = (starRingEnd ℂ) (z ^ (D : ℤ)) := by
  have h : normSq (z ^ (D : ℤ)) = 1 := by
    rw [normSq_eq_norm_sq, norm_zpow, hz, one_zpow, one_pow]
  rw [zpow_neg, inv_def, h, inv_one, ofReal_one, mul_one]

private lemma sub_conj_eq_of_stationarity (S w : ℂ) (D : ℕ) {t : ℝ} (ht : 0 < t) (hD : D ≠ 0)
    (h1 : (I * S).im = 0) (h2 : (I * S + t * (I * D * (w - (starRingEnd ℂ) w))).re = 0) :
    w - (starRingEnd ℂ) w = -(1 / (t * D)) * S := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD
  simp at h1 h2
  apply Complex.ext
  · simp [h1]
  · simp [h1]
    field_simp
    linarith

theorem exists_torus_minimizer_critical_eq : PerturbedTorusMinimumConditions := by
  intro s m c e hLaurent D t ht
  have hTorusNonempty : ({x | IsOnUnitTorus x} : Set (Fin s → ℂ)).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  obtain ⟨x, hxTorus, hxMin⟩ :=
    (isCompact_unitTorus s).exists_isMinOn hTorusNonempty (continuousOn_perturbed_laurent c e D t)
  refine ⟨x, hxTorus, fun y hy => hxMin hy, fun j => ?_⟩
  set S := ∑ i, (e i j : ℂ) * c i * monomialEval x (e i) with hS
  rcases Nat.eq_zero_or_pos D with hD | hD
  · subst hD
    simp
  set δ : Fin s → ℤ := Pi.single j 1 with hδ
  have hsum : ∀ b : Fin s → ℤ, ∑ k, b k * δ k = b j := by
    intro b
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
  set F : ℝ → ℂ := fun θ => laurentPolyEval c e (torusRotate x δ θ) with hF
  have hDerivF : HasDerivAt F (I * S) 0 := by
    have h := hasDerivAt_sum_cexp_zero Finset.univ (fun i => c i * monomialEval x (e i))
      (fun i => ((∑ k, e i k * δ k : ℤ) : ℂ))
    simp only [hsum] at h
    convert h using 1
    · funext θ
      simp only [hF, laurent_torusRotate, hsum]
    · rw [hS, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  set P : ℝ → ℂ := fun θ =>
    ∑ k, x k ^ (D : ℤ) * cexp (θ * ((((D : ℤ) * δ k : ℤ) : ℂ) * I)) +
      ∑ k, x k ^ (-(D : ℤ)) * cexp (θ * (((-(D : ℤ) * δ k : ℤ) : ℂ) * I)) with hP
  have hDerivP : HasDerivAt P (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ)))) 0 := by
    have h := (hasDerivAt_sum_cexp_zero Finset.univ (fun k => x k ^ (D : ℤ))
      (fun k => (((D : ℤ) * δ k : ℤ) : ℂ))).add
      (hasDerivAt_sum_cexp_zero Finset.univ (fun k => x k ^ (-(D : ℤ)))
      (fun k => ((-(D : ℤ) * δ k : ℤ) : ℂ)))
    convert h using 1
    rw [Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk],
      Fintype.sum_eq_single j fun k hk => by simp [hδ, Pi.single_eq_of_ne hk]]
    simp [hδ]
    ring
  have hG : HasDerivAt (fun θ => (F θ + t * P θ).re)
      ((I * S + t * (I * D * (x j ^ (D : ℤ) - x j ^ (-(D : ℤ))))).re) 0 :=
    reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hDerivF.add (hDerivP.const_mul (t : ℂ)))
  have hloc : IsLocalMin (fun θ => (F θ + t * P θ).re) 0 := by
    refine Filter.Eventually.of_forall fun θ => ?_
    have key : ∀ θ' : ℝ, (F θ' + t * P θ').re =
        (laurentPolyEval c e (torusRotate x δ θ')).re + t * cosineSumTest D (torusRotate x δ θ') := by
      intro θ'
      simp only [hF, hP, regularizer_torusRotate, add_re, re_ofReal_mul]
    change (F 0 + t * P 0).re ≤ (F θ + t * P θ).re
    rw [key, key, torusRotate_zero]
    exact hxMin (torusRotate_mem_unitTorus hxTorus δ θ)
  have h2 := hloc.hasDerivAt_eq_zero hG
  have h1 : (I * S).im = 0 := by
    have hc : HasDerivAt (fun θ => (F θ).im) (I * S).im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hDerivF
    have hz : (fun θ => (F θ).im) = fun _ => (0 : ℝ) := by
      funext θ
      exact hLaurent _ (torusRotate_mem_unitTorus hxTorus δ θ)
    rw [hz] at hc
    exact hc.unique (hasDerivAt_const _ _)
  rw [zpow_neg_eq_conj_of_norm_eq_one (hxTorus j)] at h2 ⊢
  exact sub_conj_eq_of_stationarity S _ D ht hD.ne' h1 h2

end ArithmeticCore.Roth2.Subspace2
