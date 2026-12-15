/- Reading edition
Uses polynomial homogenization and dimension counting to prove that the complex
transcendence degree of the theta ratio algebra is at most the genus.
-/

module
public import P.AbelianHeights.T.ThetaRatioLocalAlgebra
public import P.AbelianHeights.T.ThetaPolynomialFourierDimensionBound

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial Module

section MainLemmas2

variable {κ S : Type}

private lemma aeval_function_apply (w : κ → S → ℂ) (G : MvPolynomial κ ℂ) (z : S) :
    aeval w G z = eval (fun c => w c z) G := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma eval_smul_of_homogeneous32 {G : MvPolynomial κ ℂ} {n : ℕ} (hG : G.IsHomogeneous n)
    (r : ℂ) (x : κ → ℂ) : eval (r • x) G = r ^ n * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hDegSum : ∑ i ∈ d.support, d i = n := by
    have := hG (mem_support_iff.1 hd)
    simpa only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hDegSum]
  ring

private def homogenizeToDegree10 (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P * X b ^ (e - j)

private lemma is_homogeneous_homogenize_to_degree3 (b : κ) (e : ℕ) (P : MvPolynomial κ ℂ) :
    (homogenizeToDegree10 b e P).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h := (homogeneousComponent_isHomogeneous j P).mul (isHomogeneous_X_pow b (e - j))
  rwa [Nat.add_sub_cancel' hj'] at h

private lemma sum_homogeneousComponent_of_degree_le (P : MvPolynomial κ ℂ) {e : ℕ}
    (hP : P.totalDegree ≤ e) :
    ∑ j ∈ Finset.range (e + 1), homogeneousComponent j P = P := by
  conv_rhs => rw [← sum_homogeneousComponent P]
  symm
  apply Finset.sum_subset
  · intro d hd
    exact Finset.mem_range.mpr
      (lt_of_lt_of_le (Finset.mem_range.mp hd) (Nat.succ_le_succ hP))
  · intro d _ hnd
    simp only [Finset.mem_range, not_lt] at hnd
    exact homogeneousComponent_eq_zero _ _ (by omega)

private lemma eval_homogenizeAt (b : κ) {e : ℕ} (P : MvPolynomial κ ℂ) (hP : P.totalDegree ≤ e)
    (x : κ → ℂ) (hx : x b ≠ 0) :
    eval x (homogenizeToDegree10 b e P) = x b ^ e * eval (fun c => x c / x b) P := by
  have hxy : x = x b • fun c => x c / x b := by
    funext c
    simp [mul_div_cancel₀ _ hx]
  conv_rhs => rw [← sum_homogeneousComponent_of_degree_le P hP]
  rw [homogenizeToDegree10, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : eval x (homogeneousComponent j P) =
      x b ^ j * eval (fun c => x c / x b) (homogeneousComponent j P) := by
    rw [← eval_smul_of_homogeneous32 (homogeneousComponent_isHomogeneous j P), ← hxy]
  rw [eval_mul, eval_pow, eval_X, h1, ← pow_mul_pow_sub (x b) hj']
  ring

private lemma finiteDimensional_homogeneousSubmodule [Finite κ] (d : ℕ) :
    FiniteDimensional ℂ (homogeneousSubmodule κ ℂ d) :=
  have := Fintype.ofFinite κ
  Submodule.finiteDimensional_of_le (S₂ := restrictTotalDegree κ ℂ d) fun _ hp =>
    (mem_restrictTotalDegree _ _ _).mpr ((mem_homogeneousSubmodule _ _).mp hp).totalDegree_le

private lemma linearIndependent_bounded_monomials (n m : ℕ) :
    LinearIndependent ℂ (fun α : Fin n → Fin (m + 1) =>
      (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1 :
        MvPolynomial (Fin n) ℂ)) := by
  refine (basisMonomials (Fin n) ℂ).linearIndependent.comp _ ?_
  intro α β h
  funext i
  exact Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)

end MainLemmas2

private lemma pow_count_lt_succ_pow_succ (n e N : ℕ) :
    ((n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2) ^ n <
      (((n + 1) * e * N ^ 2) ^ n + 1) ^ (n + 1) := by
  have h : (n + 1) * e * ((n + 1) * e * N ^ 2) ^ n * N ^ 2 =
      ((n + 1) * e * N ^ 2) * ((n + 1) * e * N ^ 2) ^ n := by ring
  rw [h, mul_pow, ← pow_succ']
  exact Nat.pow_lt_pow_left (Nat.lt_succ_self _) (Nat.succ_ne_zero n)

variable {g M : ℕ}

private lemma exists_aeval_eq_of_mem_theta_ratio_algebra (τ : Matrix (Fin g) (Fin g) ℂ) (b : ThetaCharacteristic g M)
    (a : thetaRatioAlgebra M τ b) :
    ∃ P : MvPolynomial (ThetaCharacteristic g M) ℂ,
      aeval (thetaRatio M τ b) P = (a : thetaNonvanishingSet M τ b → ℂ) := by
  have ha : (a : thetaNonvanishingSet M τ b → ℂ) ∈
      Algebra.adjoin ℂ (Set.range (thetaRatio M τ b)) := a.2
  rw [Algebra.adjoin_range_eq_range_aeval] at ha
  exact (AlgHom.mem_range _).mp ha

private lemma not_algIndependent_theta_ratios (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (b : ThetaCharacteristic g M) (v : Fin (g + 1) → thetaRatioAlgebra M τ b) :
    ¬ AlgebraicIndependent ℂ v := by
  classical
  choose P hP using fun i => exists_aeval_eq_of_mem_theta_ratio_algebra τ b (v i)
  set e := Finset.univ.sup (fun i => (P i).totalDegree) + 1 with he
  have hPe : ∀ i, (P i).totalDegree ≤ e := fun i =>
    (Finset.le_sup (f := fun i => (P i).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ _)
  set m := ((g + 1) * e * M ^ 2) ^ g with hm
  set k := (g + 1) * e * m with hk
  have he1 : 0 < e := by omega
  have hm1 : 0 < m := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) (pow_pos hM 2)) g
  have hkPos : 0 < k := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos g) he1) hm1
  let H : Fin (g + 1) → MvPolynomial (ThetaCharacteristic g M) ℂ := fun i => homogenizeToDegree10 b e (P i)
  let G : (Fin (g + 1) → Fin (m + 1)) → MvPolynomial (ThetaCharacteristic g M) ℂ := fun α =>
    ∏ i, H i ^ (α i : ℕ) * X b ^ (e * (m - α i))
  have hG : ∀ α, (G α).IsHomogeneous k := by
    intro α
    have h := IsHomogeneous.prod Finset.univ (fun i => H i ^ (α i : ℕ) * X b ^ (e * (m - α i)))
      (fun _ => e * m) fun i _ => by
        have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
        have h := ((is_homogeneous_homogenize_to_degree3 b e (P i)).pow (α i : ℕ)).mul
          (isHomogeneous_X_pow b (e * (m - α i)))
        rwa [← Nat.mul_add, Nat.add_sub_cancel' hα] at h
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, mul_assoc] using h
  have hEvalG : ∀ α, ∀ z : thetaNonvanishingSet M τ b,
      eval (thetaVector M τ z) (G α) =
        thetaSeries M τ z b ^ k * ∏ i, ((v i : thetaRatioAlgebra M τ b) :
          thetaNonvanishingSet M τ b → ℂ) z ^ (α i : ℕ) := by
    intro α z
    have hEvalH : ∀ i, eval (thetaVector M τ z) (H i) =
        thetaSeries M τ z b ^ e * ((v i : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ) z := by
      intro i
      change eval _ (homogenizeToDegree10 b e (P i)) = _
      rw [eval_homogenizeAt b (P i) (hPe i) (thetaVector M τ z) z.2, ← hP i,
        aeval_function_apply]
      rfl
    have hfac : ∀ i, (thetaSeries M τ z b ^ e *
        ((v i : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ) z) ^ (α i : ℕ) *
          thetaVector M τ z b ^ (e * (m - α i)) = thetaSeries M τ z b ^ (e * m) *
            ((v i : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ) z ^ (α i : ℕ) := by
      intro i
      have hα : (α i : ℕ) ≤ m := Nat.lt_succ_iff.mp (α i).isLt
      unfold thetaVector
      rw [mul_pow, ← pow_mul, mul_right_comm, ← pow_add, ← Nat.mul_add, Nat.add_sub_cancel' hα]
    simp only [G, map_prod, map_mul, map_pow, eval_X, hEvalH]
    rw [Finset.prod_congr rfl fun i _ => hfac i, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, hk]
    ring
  let f : (Fin (g + 1) → Fin (m + 1)) → (Fin g → ℂ) → ℂ := fun α z =>
    eval (thetaVector M τ z) (G α)
  let Φ := Fintype.linearCombination ℂ f
  set T := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
    ∃ G : MvPolynomial (ThetaCharacteristic g M) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (thetaVector M τ z) G} with hT
  have hTLeMap : T ≤ (homogeneousSubmodule _ ℂ k).map
      (aeval fun c (z : Fin g → ℂ) => thetaSeries M τ z c).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨G, hG, rfl⟩
    exact ⟨G, (mem_homogeneousSubmodule _ _).mpr hG,
      funext fun z => by
        change aeval (fun c (z : Fin g → ℂ) => thetaSeries M τ z c) G z = _
        rw [aeval_function_apply]
        rfl⟩
  have := finiteDimensional_homogeneousSubmodule (κ := ThetaCharacteristic g M) k
  have : FiniteDimensional ℂ T := Submodule.finiteDimensional_of_le hTLeMap
  have hrange : LinearMap.range Φ ≤ T := by
    rw [Fintype.range_linearCombination]
    exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun α =>
      Submodule.subset_span ⟨G α, hG α, rfl⟩)
  have hNotInj : ¬ Function.Injective Φ := by
    intro hinj
    have h1 := LinearMap.finrank_range_of_inj hinj
    have h2 := (Submodule.finrank_mono hrange).trans (theta_polynomial_finrank_bound g M k τ hM hkPos hτ)
    rw [h1, Module.finrank_fintype_fun_eq_card, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin] at h2
    exact absurd h2 (not_le.mpr (pow_count_lt_succ_pow_succ g e M))
  obtain ⟨c, hc0, hc⟩ : ∃ c, Φ c = 0 ∧ c ≠ 0 := by
    by_contra hNonzero
    simp only [not_exists, not_and, not_not] at hNonzero
    exact hNotInj ((injective_iff_map_eq_zero Φ).mpr hNonzero)
  set Q : MvPolynomial (Fin (g + 1)) ℂ := ∑ α, c α •
    (monomial (Finsupp.equivFunOnFinite.symm fun i => (α i : ℕ)) 1) with hQ
  have hQNeZero : Q ≠ 0 := by
    intro h
    exact hc (funext (Fintype.linearIndependent_iff.mp (linearIndependent_bounded_monomials _ m) c h))
  have hQz : ∀ y : Fin (g + 1) → ℂ, eval y Q = ∑ α, c α * ∏ i, y i ^ (α i : ℕ) := by
    intro y
    simp [hQ, map_sum, eval_monomial, Finsupp.prod_fintype]
  intro hInj
  apply hQNeZero
  refine (algebraicIndependent_iff.mp hInj) Q ?_
  apply Subtype.ext
  funext z
  have hAevalEq : ((aeval v Q : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ) =
      aeval (fun i => ((v i : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ)) Q := by
    change (thetaRatioAlgebra M τ b).val (aeval v Q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have hcApplied := congrFun hc0 (z : Fin g → ℂ)
  rw [Fintype.linearCombination_apply, Finset.sum_apply] at hcApplied
  simp only [Pi.smul_apply, smul_eq_mul, f, hEvalG _ z, Pi.zero_apply] at hcApplied
  have hsum : thetaSeries M τ z b ^ k * eval
      (fun i => ((v i : thetaRatioAlgebra M τ b) : thetaNonvanishingSet M τ b → ℂ) z) Q = 0 := by
    rw [hQz, Finset.mul_sum]
    rw [← hcApplied]
    refine Finset.sum_congr rfl fun α _ => ?_
    ring
  rw [hAevalEq, aeval_function_apply]
  simpa using (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero _ z.2)

theorem theta_ratio_transcendence_bound : thetaRatioTranscendenceBound := by
  intro g
  refine ⟨1, one_pos, fun M hM _ τ hτ b => ?_⟩
  rw [Algebra.trdeg]
  refine ciSup_le' fun s => ?_
  by_contra hlt
  rw [not_le, Fintype.card_fin] at hlt
  have hle : Cardinal.mk (Fin (g + 1)) ≤ Cardinal.mk s.1 := by
    have h := Order.succ_le_of_lt hlt
    rw [Cardinal.succ_natCast] at h
    rw [Cardinal.mk_fin]
    exact_mod_cast h
  obtain ⟨φ⟩ := Cardinal.le_def _ _ |>.mp hle
  exact not_algIndependent_theta_ratios hM hτ b _ (s.2.comp φ φ.injective)

end ArithmeticCore.AbelianHeights2
