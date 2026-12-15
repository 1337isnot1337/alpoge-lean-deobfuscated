/- Reading edition
Uses a universal monic polynomial and Sylvester determinants to bound discriminant degree
and coefficient heights and obtain a squarefree divisor with controlled height.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
public import P.Consequences.P.PolynomialLinearSystemHeightBound
public import P.Consequences.N.NormalizedHeightsAndPrimeSupport
public import P.AdditionalResults.P.PublicModuleForwarder
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Consequences.P.PolynomialRadicalCoefficientHeightsPart2

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial ArithmeticCore.V.Vojta StatementData UniqueFactorizationMonoid
open ArithmeticResults.Curves2.RadicalCoefficientBounds

section Discriminant

private lemma discr_eq_signed_resultant_of_monic {R : Type} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) :
    f.discr = (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) *
      resultant f (derivative f) f.natDegree (f.natDegree - 1) := by
  have h2 : ((-1 : R) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow]; simp
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hf.leadingCoeff]
  linear_combination (-f.discr) * h2

private lemma model_discr_ne_zero {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {P : F[X][X]} {t y : K} (hP : importedIsModel P t y) (hm : P.Monic) : P.discr ≠ 0 := by
  let L := IntermediateField.adjoin F {t}
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let φ : F[X] →+* L := (Polynomial.aeval (IntermediateField.AdjoinSimple.gen F t)).toRingHom
  have hMapMonic : (P.map φ).Monic := hm.map φ
  have hMapNatDeg : (P.map φ).natDegree = P.natDegree := hm.natDegree_map φ
  have hcomp : (algebraMap L K).comp φ = (Polynomial.aeval t : F[X] →ₐ[F] K).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a; simp [φ]
    · simp [φ]
  have hAevalZero : Polynomial.aeval y (P.map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
    exact hP.root
  have hint : IsIntegral L y := ⟨P.map φ, hMapMonic, hAevalZero⟩
  have htop : IntermediateField.adjoin L {y} = ⊤ :=
    IntermediateField.restrictScalars_eq_top_iff.mp
      (by rw [IntermediateField.adjoin_simple_adjoin_simple]; exact hP.adjoin_eq)
  have hIndexWeightEq : (minpoly L y).natDegree = P.natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top',
      hP.natDegree_eq]
  have hMapMinpoly : P.map φ = minpoly L y :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hMapMonic
      (minpoly.dvd L y hAevalZero) (by rw [hMapNatDeg, hIndexWeightEq])
  have hsep : (P.map φ).Separable :=
    hMapMinpoly ▸ PerfectField.separable_of_irreducible (minpoly.irreducible hint)
  have hres : resultant (P.map φ) (derivative (P.map φ)) ≠ 0 := resultant_ne_zero _ _ hsep
  intro h0
  apply hres
  have hResultantZero : resultant P (derivative P) P.natDegree (P.natDegree - 1) = 0 := by
    rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hP.natDegree_pos), h0, mul_zero]
  rw [natDegree_derivative, hMapNatDeg, derivative_map, resultant_map_map, hResultantZero, map_zero]

private lemma natDegree_det_le {F ι : Type} [Field F] [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι F[X]) {d : ℕ} (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ Fintype.card ι * d := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : ι, d := Finset.sum_le_sum fun i _ => h _ _
    _ = _ := by simp

private lemma discr_natDegree_le_two_mul_sq {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (hIndexWeightEq : DegreeLe2 P g) : P.discr.natDegree ≤ 2 * g ^ 2 := by
  have hDerivCoeffDeg : ∀ i, ((derivative P).coeff i).natDegree ≤ g := fun i => by
    rw [coeff_derivative]
    have h1 : ((i : F[X]) + 1).natDegree = 0 := by
      rw [← Nat.cast_add_one, natDegree_natCast]
    calc _ ≤ (P.coeff (i + 1)).natDegree + ((i : F[X]) + 1).natDegree := natDegree_mul_le
      _ ≤ g := by rw [h1, add_zero]; exact hIndexWeightEq.2 _
  have hSylvesterDeg : ∀ i j,
      (sylvester P (derivative P) P.natDegree (P.natDegree - 1) i j).natDegree ≤ g := by
    intro i j
    induction j using Fin.addCases with
    | left j => simp only [sylvester, Matrix.of_apply, Fin.addCases_left]; split_ifs
                · exact hDerivCoeffDeg _
                · simp
    | right j => simp only [sylvester, Matrix.of_apply, Fin.addCases_right]; split_ifs
                 · exact hIndexWeightEq.2 _
                 · simp
  rw [discr_eq_signed_resultant_of_monic hm hpos]
  refine natDegree_mul_le.trans ?_
  rw [show ((-1 : F[X]) ^ (P.natDegree * (P.natDegree - 1) / 2)).natDegree = 0 by
    rcases neg_one_pow_eq_or F[X] (P.natDegree * (P.natDegree - 1) / 2) with h | h <;> simp [h],
    zero_add]
  refine (natDegree_det_le _ hSylvesterDeg).trans ?_
  rw [Fintype.card_fin]
  have hn := hIndexWeightEq.1
  calc (P.natDegree + (P.natDegree - 1)) * g ≤ (2 * g) * g := Nat.mul_le_mul_right _ (by omega)
    _ = 2 * g ^ 2 := by ring

end Discriminant

section ForGenericSequence

private def universalMonicCoeff2 (n g i : ℕ) : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ :=
  if h : i < n then
    ∑ j : Fin (g + 1), MvPolynomial.X (some (⟨i, h⟩, j)) * MvPolynomial.X none ^ (j : ℕ)
  else if i = n then 1 else 0

private def universalMonicPolynomial (n g : ℕ) : (MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ)[X] :=
  ∑ i ∈ Finset.range (n + 1), C (universalMonicCoeff2 n g i) * X ^ i

private lemma coeff_universalMonicPolynomial (n g i : ℕ) : (universalMonicPolynomial n g).coeff i = universalMonicCoeff2 n g i := by
  simp only [universalMonicPolynomial, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h
  · rfl
  · unfold universalMonicCoeff2
    simp only [show ¬ i < n by omega, show i ≠ n by omega, dite_false, ite_false]

private def specializeUniversalCoeffs {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ →+* F[X] :=
  (Polynomial.mapRingHom (MvPolynomial.aeval z).toRingHom).comp
    (MvPolynomial.optionEquivLeft ℤ (Fin n × Fin (g + 1))).toAlgHom.toRingHom

private lemma specializeUniversalCoeffs_X_some {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F)
    (c : Fin n × Fin (g + 1)) : specializeUniversalCoeffs n g z (MvPolynomial.X (some c)) = C (z c) := by
  simp [specializeUniversalCoeffs, MvPolynomial.optionEquivLeft_X_some]

private lemma specializeUniversalCoeffs_X_none {F : Type} [Field F] (n g : ℕ) (z : Fin n × Fin (g + 1) → F) :
    specializeUniversalCoeffs n g z (MvPolynomial.X none) = X := by
  simp [specializeUniversalCoeffs, MvPolynomial.optionEquivLeft_X_none]

private lemma map_universalMonicPolynomial {F : Type} [Field F] {P : F[X][X]} {g : ℕ} (hm : P.Monic)
    (hg : ∀ i, (P.coeff i).natDegree ≤ g) :
    (universalMonicPolynomial P.natDegree g).map (specializeUniversalCoeffs P.natDegree g fun c => (P.coeff c.1).coeff c.2) = P := by
  ext1 i
  rw [coeff_map, coeff_universalMonicPolynomial]
  unfold universalMonicCoeff2
  split_ifs with h1 h2
  · simp only [map_sum, map_mul, map_pow, specializeUniversalCoeffs_X_some, specializeUniversalCoeffs_X_none]
    conv_rhs => rw [(P.coeff i).as_sum_range' (g + 1) (Nat.lt_succ_of_le (hg i))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul_X_pow_eq_monomial]
  · subst h2
    rw [map_one, hm.coeff_natDegree]
  · rw [map_zero, coeff_eq_zero_of_natDegree_lt (by omega)]

end ForGenericSequence

section Specialization6
variable {σ : Type}

private lemma bounded_sylvester_entry {b : ℕ} (f h : (MvPolynomial σ ℤ)[X]) (m k : ℕ)
    (hf : ∀ i, Bounded2 b (f.coeff i)) (hh : ∀ i, Bounded2 b (h.coeff i)) :
    ∀ i j, Bounded2 b (sylvester f h m k i j) := by
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    exacts [hh _, bounded_zero _]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    exacts [hf _, bounded_zero _]

end Specialization6

section FunctionFields3

private lemma bounded_universalMonicCoeff (n g i : ℕ) : Bounded2 (2 * g + 2) (universalMonicCoeff2 n g i) := by
  unfold universalMonicCoeff2
  split_ifs with h1 h2
  · have := bounded_sum14 Finset.univ _ fun (j : Fin (g + 1)) _ =>
      polynomial_bound_mono (show 1 + (j : ℕ) * 1 ≤ g + 1 by omega)
        (bounded_mul44 (bounded_X (σ := Option (Fin n × Fin (g + 1))) (some ((⟨i, h1⟩ : Fin n), j)))
          (bounded_pow (bounded_X none) (j : ℕ)))
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact polynomial_bound_mono (by omega) this
  · have := bounded_c_of_nat_abs_le (σ := Option (Fin n × Fin (g + 1))) (g := 0) 1 (by simp)
    rw [map_one] at this
    exact polynomial_bound_mono (by omega) this
  · exact bounded_zero _

private lemma bounded_universal_derivative_coeff (n g i : ℕ) (hn : n ≤ g) :
    Bounded2 (3 * g + 2) ((derivative (universalMonicPolynomial n g)).coeff i) := by
  rw [coeff_derivative, coeff_universalMonicPolynomial]
  by_cases hi : i + 1 ≤ n
  · have hc : ((i : MvPolynomial (Option (Fin n × Fin (g + 1))) ℤ) + 1) =
        MvPolynomial.C ((i : ℤ) + 1) := by simp
    have habs : ((i : ℤ) + 1).natAbs ≤ 2 ^ g := by
      have : ((i : ℤ) + 1).natAbs = i + 1 := by omega
      rw [this]
      exact (show i + 1 ≤ g by omega).trans Nat.lt_two_pow_self.le
    rw [hc]
    exact polynomial_bound_mono (by omega) (bounded_mul44 (bounded_universalMonicCoeff n g (i + 1)) (bounded_c_of_nat_abs_le _ habs))
  · have : universalMonicCoeff2 n g (i + 1) = 0 := by
      unfold universalMonicCoeff2
      simp only [show ¬ i + 1 < n by omega, show i + 1 ≠ n by omega, dite_false, ite_false]
    rw [this, zero_mul]
    exact bounded_zero _

variable {F : Type} [Field F] [NumberField F]

private lemma height_nonneg9 (P : F[X][X]) : 0 ≤ height2 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _

private lemma ht_coeff_coeff_le_height (P : F[X][X]) (i j : ℕ) : ht ((P.coeff i).coeff j) ≤ height2 P := by
  unfold height2
  by_cases hi : i ∈ P.support
  · by_cases hj : j ∈ (P.coeff i).support
    · calc ht ((P.coeff i).coeff j) ≤ ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j) :=
            Finset.single_le_sum (fun _ _ => ht_nonneg _) hj
        _ ≤ _ := Finset.single_le_sum
            (f := fun i => ∑ j ∈ (P.coeff i).support, ht ((P.coeff i).coeff j))
            (fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _) hi
    · rw [notMem_support_iff.mp hj, ht_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _
  · rw [notMem_support_iff.mp hi, coeff_zero, ht_zero]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ht_nonneg _

private lemma ht_discr_coeff_le {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic)
    (hpos : 0 < P.natDegree) (hIndexWeightEq : DegreeLe2 P g) (hH : height2 P ≤ H) (j : ℕ) :
    ht (P.discr.coeff j) ≤ PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) * (g * (g + 1) * H + 1) := by
  set n := P.natDegree with hn
  set z : Fin n × Fin (g + 1) → F := fun c => (P.coeff c.1).coeff c.2
  have hP' : (universalMonicPolynomial n g).map (specializeUniversalCoeffs n g z) = P := map_universalMonicPolynomial hm hIndexWeightEq.2
  set Dg := resultant (universalMonicPolynomial n g) (derivative (universalMonicPolynomial n g)) n (n - 1)
  have hres : resultant P (derivative P) n (n - 1) = specializeUniversalCoeffs n g z Dg := by
    conv_lhs => rw [← hP']
    rw [derivative_map, resultant_map_map]
  have hDiscBound : Bounded2 (2 * g * (5 * g + 2)) Dg := by
    have := bounded_det _ (bounded_sylvester_entry (b := 3 * g + 2) (universalMonicPolynomial n g)
      (derivative (universalMonicPolynomial n g)) n (n - 1)
      (fun i => polynomial_bound_mono (g := 2 * g + 2) (by omega)
        (by rw [coeff_universalMonicPolynomial]; exact bounded_universalMonicCoeff n g i))
      (fun i => bounded_universal_derivative_coeff n g i hIndexWeightEq.1))
    rw [Fintype.card_fin] at this
    refine polynomial_bound_mono ?_ this
    have := hIndexWeightEq.1
    calc (n + (n - 1)) * (3 * g + 2 + (n + (n - 1))) ≤ (2 * g) * (3 * g + 2 + 2 * g) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * g * (5 * g + 2) := by ring
  have hcoeff : (specializeUniversalCoeffs n g z Dg).coeff j =
      MvPolynomial.aeval z ((MvPolynomial.optionEquivLeft ℤ _ Dg).coeff j) := by
    simp [specializeUniversalCoeffs]
  have hHNonneg : 0 ≤ H := (height_nonneg9 P).trans hH
  have hz : ∑ c, ht (z c) ≤ g * (g + 1) * H := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin n × Fin (g + 1), H :=
          Finset.sum_le_sum fun c _ => (ht_coeff_coeff_le_height P _ _).trans hH
      _ = (n : ℝ) * (g + 1) * H := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      _ ≤ g * (g + 1) * H := by gcongr; exact_mod_cast hIndexWeightEq.1
  have hHtSignInv : ∀ q : F[X], ht (((-1 : F[X]) ^ (n * (n - 1) / 2) * q).coeff j) = ht (q.coeff j) := by
    intro q
    rcases neg_one_pow_eq_or F[X] (n * (n - 1) / 2) with h | h <;> simp [h, ht_neg]
  rw [discr_eq_signed_resultant_of_monic hm hpos, hres, hHtSignInv, hcoeff]
  refine (ht_mv_aeval_le_of_bounded (bounded_option_equiv_left_coeff Dg hDiscBound j) z).trans ?_
  gcongr

end FunctionFields3

section Constants

private lemma discr_height_constants_le_lift {G G' : ℕ → ℕ} (hL : Lift G G') {g : ℕ} (hg : 1 ≤ g) :
    PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G' g ∧
    PolynomialLinearSystemHeight.linearSystemHeightFactor (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
      ((2 * g ^ 2 + 1) * (PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
        ≤ G' g := by
  have hG := hL.1
  have lv : ∀ {i j x : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun hx hij => hG.up hx hij
  have hCubeLe : (g + 2) ^ 3 ≤ G^[1] g := by
    rw [Function.iterate_one]
    exact (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hQuadLe : 10 * g ^ 2 + 4 * g + 2 ≤ G^[1] g := by
    refine le_trans ?_ hCubeLe
    have : ((10 * g ^ 2 + 4 * g + 2 : ℕ) : ℤ) ≤ (((g + 2) ^ 3 : ℕ) : ℤ) := by
      push_cast
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ g by positivity) (sq_nonneg ((g : ℤ) - 2))]
    exact_mod_cast this
  have p1 : ∀ x, x ≤ 10 * g ^ 2 + 4 * g + 2 → x ≤ G^[1] g := fun x hx => hx.trans hQuadLe
  have one : ∀ i, 1 ≤ G^[i] g := fun i => hg.trans (hG.le_growth_iterate i g)
  have cc : ∀ {i n b : ℕ}, n + 1 ≤ G^[i] g → n * b + n + 1 ≤ G^[i] g →
      PolynomialLinearSystemHeight.linearSystemHeightFactor n b ≤ G^[i + 2] g := by
    intro i n b h1 h2
    unfold PolynomialLinearSystemHeight.linearSystemHeightFactor
    exact hG.val_prod_le_add (hG.factorial_le_growth h1) (hG.two_pow_le_growth h2)
  have hc1 : PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) ≤ G^[3] g :=
    cc (p1 _ (by nlinarith)) (p1 _ (by nlinarith))
  have hK1 : PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) ≤ G^[4] g :=
    hG.val_prod_le_add hc1 (lv (p1 _ (by nlinarith)) (by norm_num))
  have hN1 : 2 * (2 * g ^ 2) + 1 + 1 ≤ G^[1] g := p1 _ (by nlinarith)
  have hNN : (2 * (2 * g ^ 2) + 1) * (2 * (2 * g ^ 2) + 1) + (2 * (2 * g ^ 2) + 1) + 1 ≤
      G^[2] g :=
    le_trans (by nlinarith) (hG.val_prod_le_add hN1 hN1)
  have hFactorLe9 : PolynomialLinearSystemHeight.linearSystemHeightFactor (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) ≤ G^[4] g :=
    cc (lv hN1 (by norm_num)) hNN
  have h5 : (2 * g ^ 2 + 1) * (PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) ≤
      G^[5] g :=
    hG.val_prod_le_add (lv (p1 _ (by nlinarith)) (by norm_num)) hK1
  have hStepFive := hG.val_add_le h5 (one 5)
  have h7 := hG.val_prod_le_add (lv hFactorLe9 (by norm_num)) hStepFive
  exact ⟨(lv hK1 (by norm_num)).trans (hL.2 g), (lv h7 (by norm_num)).trans (hL.2 g)⟩

end Constants

theorem lifted_discriminant_bounds : LiftedDiscriminantBounds := by
  intro G G' hL F K _ _ _ _ P t y g H hP hm hIndexWeightEq hH
  classical
  have hpos := hP.natDegree_pos
  have hg : 1 ≤ g := hpos.trans_le hIndexWeightEq.1
  have hHNonneg : 0 ≤ H := (height_nonneg9 P).trans hH
  have hΔ := model_discr_ne_zero hP hm
  have hD := discr_natDegree_le_two_mul_sq hm hpos hIndexWeightEq
  obtain ⟨hK1, hK2⟩ := discr_height_constants_le_lift hL hg
  have hc0 : (0 : ℝ) ≤ PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) := by positivity
  have hcoeff : ∀ j, ht (P.discr.coeff j) ≤
      ((PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1) : ℕ) : ℝ) * (1 + H) := by
    intro j
    refine (ht_discr_coeff_le hm hpos hIndexWeightEq hH j).trans ?_
    push_cast
    nlinarith [mul_nonneg hc0 hHNonneg, mul_nonneg hc0 (by positivity : (0 : ℝ) ≤ g * (g + 1))]
  refine ⟨hΔ, hD, fun j => (hcoeff j).trans ?_, radical P.discr, squarefree_radical,
    radical_dvd_self, dvd_radical_pow_natDegree _ _ hΔ rfl, fun j => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK1) (by linarith)
  · refine (ht_radical_coeff_le P.discr hΔ hD hcoeff j).trans ?_
    have h2 : ((PolynomialLinearSystemHeight.linearSystemHeightFactor (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) *
        ((2 * g ^ 2 + 1) * (PolynomialLinearSystemHeight.linearSystemHeightFactor 1 (2 * g * (5 * g + 2)) * (g * (g + 1) + 1)) + 1)
          : ℕ) : ℝ) ≤ G' g := by exact_mod_cast hK2
    have hFactorLe9 : (0 : ℝ) ≤ PolynomialLinearSystemHeight.linearSystemHeightFactor (2 * (2 * g ^ 2) + 1) (2 * (2 * g ^ 2) + 1) := by
      positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by linarith))
    push_cast
    nlinarith [mul_nonneg hFactorLe9 hHNonneg]

end ArithmeticResults.Curves2
