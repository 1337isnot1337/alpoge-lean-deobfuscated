/- Reading edition
Shows integer polynomials with controlled degree and coefficients satisfy a size
predicate, closed under products of powers and monotone in the bound, then combines these
to bound a constructed relation.
-/

module
public import P.AbelianHeights.E.EffectiveNullstellensatzAndHeightPipeline
import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.FrobeniusProjectiveFiltration.Vojta

private theorem aeval_int_cast_rat_eq_cast_eval2 {σ : Type} (z : σ → ℤ) (p : MvPolynomial σ ℤ) :
    aeval (fun i => (z i : ℚ)) p = (eval z p : ℚ) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem total_degree_map_le13 {σ S : Type} [CommRing S] (f : ℤ →+* S)
    (p : MvPolynomial σ ℤ) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

private theorem card_support_le_pow_of_total_degree_le3 {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.totalDegree ≤ d) : P.support.card ≤ (d + 1) ^ Fintype.card σ := by
  classical
  have hmaps : ∀ m ∈ P.support,
      (fun i => m i) ∈ Fintype.piFinset fun _ : σ => Finset.range (d + 1) := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ ((le_totalDegree hm).trans hP)
    by_cases hi : m i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hi)
  calc P.support.card ≤ (Fintype.piFinset fun _ : σ => Finset.range (d + 1)).card :=
        Finset.card_le_card_of_injOn (fun m => fun i => m i) (fun m hm => hmaps m hm)
          (fun m _ m' _ h => Finsupp.ext fun i => congrFun h i)
    _ = (d + 1) ^ Fintype.card σ := by simp [Fintype.card_piFinset]

private theorem bounded_of_degree_coeff_bounds {σ : Type} [Fintype σ] {P : MvPolynomial σ ℤ} {d c n g : ℕ}
    (hcard : Fintype.card σ ≤ n) (hIndexWeightEq : P.totalDegree ≤ d) (hc : ∀ a, |P.coeff a| ≤ c)
    (third_joint_of_generation_and_bounds : d ≤ g) (hnorm : c * (d + 1) ^ n ≤ 2 ^ g) : Bounded2 g P := by
  refine ⟨hIndexWeightEq.trans third_joint_of_generation_and_bounds, ?_⟩
  calc ∑ a ∈ P.support, (P.coeff a).natAbs ≤ ∑ _a ∈ P.support, c :=
        Finset.sum_le_sum fun a _ => by
          have h := hc a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
    _ = P.support.card * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (d + 1) ^ n * c := Nat.mul_le_mul_right _
        ((card_support_le_pow_of_total_degree_le3 hIndexWeightEq).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcard))
    _ ≤ 2 ^ g := by rw [Nat.mul_comm]; exact hnorm

private theorem mul_pow_le_two_pow (m d n : ℕ) : m * (d + 1) ^ n ≤ 2 ^ (m + d * n) := by
  rw [pow_add, pow_mul]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left Nat.lt_two_pow_self _)

private theorem bounded_pow_mul {σ : Type} {g g' k : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (k * g + g') (P ^ k * Q) :=
  (polynomial_bound_properties2 σ σ (k * g) g' (P ^ k) Q).2.2.2.2.2.2.1
    ((polynomial_bound_properties2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k) hQ

private theorem bounded_mono182 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem integer_relation_bounded : localCotangentReductionAssembly := by
  intro G₁ G₂ T hSquareSite hDiscrAux hGridEval hMZero hHomProperty ι κ _ _ _ ρ D N hρ hDWeight hDAux z hz hDz
  obtain ⟨hCardIota, hIndexCardLe, hRhoAux⟩ := hρ
  obtain ⟨g₀, hg₀⟩ : ∃ g, g = quadSizeBound N := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s, s = twoPowAddTwice (G₁ g₀) := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = T s₁ * (N + 1) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g, g = (a + 1) * (s₁ + 1) * (g₀ + 1) + 2 := ⟨_, rfl⟩
  have hsize : localCotangentSizeBound G₁ G₂ T N = s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    subst hg₀ hs₁ ha hg₂; rfl
  rw [hsize]
  have hNLeGZero : N ≤ g₀ := by rw [hg₀, quadSizeBound]; nlinarith
  have hTwoNAddOneLeGZero : 2 * N + 1 ≤ g₀ := by rw [hg₀, quadSizeBound]; nlinarith
  have hGZeroLeGTwo : g₀ ≤ g₂ := by
    rw [hg₂]; nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have hPowLe : N * (N + 1) ^ N ≤ 2 ^ g₀ :=
    (mul_pow_le_two_pow N N N).trans
      (Nat.pow_le_pow_right two_pos (by rw [hg₀, quadSizeBound]; nlinarith))
  have hG1Le : G₁ g₀ ≤ s₁ := by
    rw [hs₁, twoPowAddTwice]; exact Nat.le_add_left_of_le (Nat.le_mul_of_pos_left _ two_pos)
  have hSOneMulLeGTwo : s₁ + s₁ * N ≤ g₂ := by
    have h1 : s₁ * (N + 1) ≤ (s₁ + 1) * (g₀ + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.succ_le_succ hNLeGZero)
    have h2 : (s₁ + 1) * (g₀ + 1) ≤ (a + 1) * (s₁ + 1) * (g₀ + 1) := by
      rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [hg₂]; nlinarith
  have hAG1Le : a * G₁ g₀ + g₀ ≤ g₂ := by
    have := Nat.mul_le_mul_left a hG1Le
    rw [hg₂]
    nlinarith [Nat.zero_le (a * s₁ * g₀), Nat.zero_le (a * g₀), Nat.zero_le (s₁ * g₀)]
  have hRhoBounded : ∀ j, Bounded2 g₀ (ρ j) := fun j =>
    bounded_of_degree_coeff_bounds hCardIota (hRhoAux j).1 (hRhoAux j).2 hNLeGZero hPowLe
  have hDBounded : Bounded2 g₀ D := bounded_of_degree_coeff_bounds hCardIota hDWeight hDAux hNLeGZero hPowLe
  obtain ⟨𝒟, hDiscrBound5, hDiscrSpec⟩ := hDiscrAux ι ℚ g₀ (Set.range ρ) D (fun i => (z i : ℚ))
    (hCardIota.trans hNLeGZero) (by rintro _ ⟨j, rfl⟩; exact hRhoBounded j) hDBounded
    (by rintro _ ⟨j, rfl⟩; rw [aeval_int_cast_rat_eq_cast_eval2, hz j, Int.cast_zero])
    (by rw [aeval_int_cast_rat_eq_cast_eval2]; exact_mod_cast hDz)
  obtain ⟨V₀, hVZeroSpec, hVZeroBound, hV0Spec⟩ := hGridEval ι 𝒟 (G₁ g₀) hDiscrBound5
  rw [← hs₁] at hVZeroSpec
  have hSolvesEqn : ∀ (S : Type) [Field S] (x : ι → S), (∀ i, aeval x (V₀.eqn i) = 0) →
      aeval x V₀.Δ ≠ 0 → ∀ j, aeval x (ρ j) = 0 := by
    intro S _ x hx hΔ j
    have hrel : IsCommonZero2 (Set.range 𝒟.rel) x := by
      rintro _ ⟨l, rfl⟩
      have hle : Ideal.span (Set.range V₀.eqn) ≤
          RingHom.ker (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] S) := by
        rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact RingHom.mem_ker.mpr (hx i)
      exact RingHom.mem_ker.mp (hle (by rw [hV0Spec]; exact Ideal.subset_span ⟨l, rfl⟩))
    exact hDiscrSpec.inside S x hrel (by rwa [← hVZeroBound]) _ ⟨j, rfl⟩
  have hDepExpr : ∀ j, ∃ y : V₀.dependent → MvPolynomial ι ℚ,
      map (Int.castRingHom ℚ) (V₀.Δ ^ a * ρ j) =
        ∑ i, map (Int.castRingHom ℚ) (V₀.eqn i) * y i := by
    intro j
    obtain ⟨c, -, hc⟩ := hMZero ι V₀ s₁ hVZeroSpec ℚ (map (Int.castRingHom ℚ) (ρ j)) (by
      intro S _ _ x hx hΔ
      rw [← algebraMap_int_eq, aeval_map_algebraMap]
      exact hSolvesEqn S x hx hΔ j)
    set e := T s₁ * ((map (Int.castRingHom ℚ) (ρ j)).totalDegree + 1) with heDef2
    have he : e ≤ a := by
      rw [heDef2, ha]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ ((total_degree_map_le13 _ _).trans (hRhoAux j).1))
    have hPowSplit : map (Int.castRingHom ℚ) V₀.Δ ^ a =
        map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * map (Int.castRingHom ℚ) V₀.Δ ^ e := by
      rw [← pow_add, Nat.sub_add_cancel he]
    refine ⟨fun i => map (Int.castRingHom ℚ) V₀.Δ ^ (a - e) * c i, ?_⟩
    rw [map_mul, map_pow, hPowSplit, mul_assoc, hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hCardLeGTwo : Fintype.card ι + Fintype.card Unit + Fintype.card V₀.dependent ≤ g₂ := by
    rw [Fintype.card_unit, Fintype.card_coe]
    have := V₀.dependent.card_le_univ
    omega
  have hEqnBounded : ∀ i, Bounded2 g₂ (V₀.eqn i) := fun i =>
    bounded_of_degree_coeff_bounds hCardIota (hVZeroSpec.2.1 i).1 (hVZeroSpec.2.1 i).2 (by omega)
      ((mul_pow_le_two_pow s₁ s₁ N).trans (Nat.pow_le_pow_right two_pos hSOneMulLeGTwo))
  have hPowRhoBounded : ∀ j, Bounded2 g₂ (V₀.Δ ^ a * ρ j) := fun j => by
    rw [hVZeroBound]; exact bounded_mono182 hAG1Le (bounded_pow_mul hDiscrBound5.normalization2 (hRhoBounded j))
  have hDenomExpr : ∀ j, ∃ (M : ℕ) (y : V₀.dependent → MvPolynomial ι ℤ), 0 < M ∧ M ≤ G₂ g₂ ∧
      ∑ i, V₀.eqn i * y i = M • (V₀.Δ ^ a * ρ j) := by
    intro j
    obtain ⟨y, hy⟩ := hDepExpr j
    obtain ⟨M, x, hMPos, hM, -, hx⟩ := hHomProperty g₂ ι Unit V₀.dependent
      (Matrix.of fun _ i => V₀.eqn i) (fun _ => V₀.Δ ^ a * ρ j)
      ⟨hCardLeGTwo, fun _ i => hEqnBounded i⟩ (fun _ => hPowRhoBounded j) ⟨y, funext fun _ => by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
          Function.comp_apply]
        exact hy.symm⟩
    refine ⟨M, x, hMPos, hM, ?_⟩
    have := congrFun hx ()
    simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply] using this
  choose M y hMPos hM hy using hDenomExpr
  have hProdLe : (∏ j, M j) * s₁ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := by
    by_cases hG : G₂ g₂ = 0
    · have h1 : ∏ j, M j = 1 := Finset.prod_eq_one fun j _ => by
        have := hMPos j; have := hM j; omega
      rw [h1]; omega
    · have h1 : ∏ j, M j ≤ G₂ g₂ ^ N :=
        calc ∏ j, M j ≤ ∏ _j : κ, G₂ g₂ :=
              Finset.prod_le_prod fun j _ => hM j
          _ = G₂ g₂ ^ Fintype.card κ := by rw [Finset.prod_const, Finset.card_univ]
          _ ≤ G₂ g₂ ^ N := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hG) hIndexCardLe
      calc (∏ j, M j) * s₁ ≤ G₂ g₂ ^ N * 2 ^ s₁ :=
            Nat.mul_le_mul h1 Nat.lt_two_pow_self.le
        _ ≤ s₁ + G₂ g₂ ^ N * 2 ^ s₁ := Nat.le_add_left _ _
  have hEqnEvalZero : ∀ i, eval z (V₀.eqn i) = 0 := by
    intro i
    have hle : Ideal.span (Set.range 𝒟.rel) ≤
        RingHom.ker (aeval (fun l => (z l : ℚ)) : MvPolynomial ι ℤ →ₐ[ℤ] ℚ) := by
      rw [Ideal.span_le]; rintro _ ⟨l, rfl⟩; exact RingHom.mem_ker.mpr (hDiscrSpec.zero _ ⟨l, rfl⟩)
    have h := RingHom.mem_ker.mp (hle (by rw [← hV0Spec]; exact Ideal.subset_span ⟨i, rfl⟩))
    rw [aeval_int_cast_rat_eq_cast_eval2] at h
    exact_mod_cast h
  have hDeltaEvalNe : eval z V₀.Δ ≠ 0 := by
    have h := hDiscrSpec.ne_zero
    rw [← hVZeroBound, aeval_int_cast_rat_eq_cast_eval2] at h
    exact_mod_cast h
  refine ⟨⟨V₀.dependent, V₀.eqn, C ((∏ j, M j : ℕ) : ℤ) * V₀.Δ,
    V₀.dvd2.trans (dvd_mul_left _ _)⟩, ?_, hEqnEvalZero, ?_, ?_⟩
  · refine ⟨hVZeroSpec.1.trans (Nat.le_add_right _ _), fun i => ⟨(hVZeroSpec.2.1 i).1.trans
      (Nat.le_add_right _ _), fun m => le_trans ((hVZeroSpec.2.1 i).2 m)
        (by exact_mod_cast Nat.le_add_right s₁ _)⟩, ?_, ?_⟩
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact hVZeroSpec.2.2.1.trans (Nat.le_add_right _ _)
    · intro m
      dsimp only
      rw [coeff_C_mul, abs_mul, Nat.abs_cast]
      calc ((∏ j, M j : ℕ) : ℤ) * |V₀.Δ.coeff m| ≤ ((∏ j, M j : ℕ) : ℤ) * (s₁ : ℤ) :=
            mul_le_mul_of_nonneg_left (hVZeroSpec.2.2.2 m) (Nat.cast_nonneg _)
        _ ≤ _ := by exact_mod_cast hProdLe
  · dsimp only
    rw [eval_mul, eval_C]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => (hMPos j).ne'))
      hDeltaEvalNe
  · intro R _ x hx hΔ
    dsimp only at hx hΔ
    rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, Int.cast_natCast] at hΔ
    obtain ⟨hProdMUnit, hOtherUnit⟩ := IsUnit.mul_iff.mp hΔ
    have hMUnit : ∀ j, IsUnit (M j : R) := fun j =>
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Finset.dvd_prod_of_mem M (Finset.mem_univ j))) hProdMUnit
    refine ⟨fun j => ?_, isUnit_of_dvd_unit (map_dvd (aeval x) (by rw [hVZeroBound]; exact hDiscrSpec.dvd)) hOtherUnit⟩
    have h := congrArg (aeval x) (hy j)
    simp only [map_sum, map_mul, map_pow, hx, zero_mul, Finset.sum_const_zero,
      nsmul_eq_mul, map_natCast] at h
    rw [← mul_assoc] at h
    exact ((hMUnit j).mul (hOtherUnit.pow a)).mul_right_eq_zero.mp h.symm

end ArithmeticCore.AbelianHeights2
