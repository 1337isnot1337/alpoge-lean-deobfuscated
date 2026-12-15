/- Reading edition
Bounds the coefficient sizes of a nonzero integer polynomial vanishing at common zeros of
two coprime bivariate rational polynomials, using a Sylvester resultant and the ℓ¹
coefficient norm.
-/

module
public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria

@[expose] public section

namespace ArithmeticResults

open Polynomial Finset

section Weight

variable {R : Type*} [Semiring R] (ν : R → ℝ)

private noncomputable def coeffWeightSum (p : R[X]) : ℝ :=
  ∑ i ∈ p.support, ν (p.coeff i)

variable {ν}

private theorem coeffWeightSum_eq_sum_of_subset (hν : ν 0 = 0) {p : R[X]} {s : Finset ℕ}
    (hs : p.support ⊆ s) : coeffWeightSum ν p = ∑ i ∈ s, ν (p.coeff i) :=
  Finset.sum_subset hs fun i _ hi => by rw [notMem_support_iff.mp hi, hν]

private theorem sum_coeff_le_coeffWeightSum (hν : ν 0 = 0) (hpos : ∀ a, 0 ≤ ν a) (p : R[X])
    (s : Finset ℕ) : ∑ i ∈ s, ν (p.coeff i) ≤ coeffWeightSum ν p := by
  rw [coeffWeightSum_eq_sum_of_subset hν (subset_union_right (s₁ := s))]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun _ _ _ => hpos _

private theorem coeffWeightSum_nonneg (hpos : ∀ a, 0 ≤ ν a) (p : R[X]) : 0 ≤ coeffWeightSum ν p :=
  sum_nonneg fun _ _ => hpos _

private theorem coeffWeightSum_zero : coeffWeightSum ν (0 : R[X]) = 0 := by
  simp [coeffWeightSum]

private theorem coeffWeightSum_monomial (hν : ν 0 = 0) (n : ℕ) (c : R) :
    coeffWeightSum ν (monomial n c) = ν c := by
  rw [coeffWeightSum_eq_sum_of_subset hν (support_monomial_subset n c), sum_singleton, coeff_monomial_same]

private theorem coeffWeightSum_add_le (hν : ν 0 = 0) (hAdd2 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (p q : R[X]) : coeffWeightSum ν (p + q) ≤ coeffWeightSum ν p + coeffWeightSum ν q := by
  rw [coeffWeightSum_eq_sum_of_subset hν support_add,
    coeffWeightSum_eq_sum_of_subset hν (subset_union_left (s₂ := q.support)),
    coeffWeightSum_eq_sum_of_subset hν (subset_union_right (s₁ := p.support)), ← sum_add_distrib]
  exact sum_le_sum fun i _ => by rw [coeff_add]; exact hAdd2 _ _

private theorem coeffWeightSum_sum_le (hν : ν 0 = 0) (hAdd2 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    {ι : Type*} (s : Finset ι) (f : ι → R[X]) :
    coeffWeightSum ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffWeightSum ν (f i) :=
  Finset.le_sum_of_subadditive (coeffWeightSum ν) coeffWeightSum_zero.le (coeffWeightSum_add_le hν hAdd2) s f

private theorem coeffWeightSum_mul_le (hν : ν 0 = 0) (hAdd2 : ∀ a b, ν (a + b) ≤ ν a + ν b)
    (hmul : ∀ a b, ν (a * b) ≤ ν a * ν b) (p q : R[X]) :
    coeffWeightSum ν (p * q) ≤ coeffWeightSum ν p * coeffWeightSum ν q := by
  have hpq : coeffWeightSum ν p * coeffWeightSum ν q =
      ∑ i ∈ p.support, ∑ j ∈ q.support, ν (p.coeff i) * ν (q.coeff j) := by
    simp only [coeffWeightSum]; exact sum_mul_sum _ _ _ _
  rw [mul_eq_sum_sum, hpq]
  refine (coeffWeightSum_sum_le hν hAdd2 _ _).trans (sum_le_sum fun i _ => ?_)
  rw [Polynomial.sum_def]
  refine (coeffWeightSum_sum_le hν hAdd2 _ _).trans (sum_le_sum fun j _ => ?_)
  rw [coeffWeightSum_monomial hν]
  exact hmul _ _

end Weight

section SpecialJ

private noncomputable def intAbs (z : ℤ) : ℝ := |(z : ℝ)|

private noncomputable def l1Norm2 (p : ℤ[X]) : ℝ := coeffWeightSum intAbs p

private theorem intAbs_zero : intAbs 0 = 0 := by simp [intAbs]

private theorem intAbs_add_le (a b : ℤ) : intAbs (a + b) ≤ intAbs a + intAbs b := by
  simp only [intAbs, Int.cast_add]; exact abs_add_le _ _

private theorem intAbs_mul_le (a b : ℤ) : intAbs (a * b) ≤ intAbs a * intAbs b := by
  simp [intAbs, abs_mul]

private theorem intAbs_nonneg (a : ℤ) : 0 ≤ intAbs a := abs_nonneg _

private theorem l1Norm_zero : l1Norm2 0 = 0 := coeffWeightSum_zero

private theorem l1Norm_nonneg (p : ℤ[X]) : 0 ≤ l1Norm2 p :=
  coeffWeightSum_nonneg intAbs_nonneg p

private theorem l1Norm_add_le2 (p q : ℤ[X]) : l1Norm2 (p + q) ≤ l1Norm2 p + l1Norm2 q :=
  coeffWeightSum_add_le intAbs_zero intAbs_add_le p q

private theorem l1Norm_mul_le2 (p q : ℤ[X]) : l1Norm2 (p * q) ≤ l1Norm2 p * l1Norm2 q :=
  coeffWeightSum_mul_le intAbs_zero intAbs_add_le intAbs_mul_le p q

private theorem l1Norm_monomial (n : ℕ) (c : ℤ) : l1Norm2 (monomial n c) = |(c : ℝ)| :=
  coeffWeightSum_monomial intAbs_zero n c

private theorem l1Norm_one : l1Norm2 1 = 1 := by
  rw [← monomial_zero_one, l1Norm_monomial]; simp

private theorem l1Norm_unit_smul (u : ℤˣ) (p : ℤ[X]) : l1Norm2 (u • p) = l1Norm2 p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp [l1Norm2, coeffWeightSum, intAbs]

private theorem l1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    l1Norm2 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1Norm2 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1Norm_one]
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (l1Norm_mul_le2 _ _).trans (mul_le_mul_of_nonneg_left ih (l1Norm_nonneg _))

private theorem l1Norm_det_le_prod_col_sum {k : ℕ} (M : Matrix (Fin k) (Fin k) ℤ[X]) :
    l1Norm2 M.det ≤ ∏ j, ∑ i, l1Norm2 (M i j) := by
  rw [Matrix.det_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
  calc l1Norm2 (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, M (σ i) i)
      ≤ ∑ σ : Equiv.Perm (Fin k), l1Norm2 (Equiv.Perm.sign σ • ∏ i, M (σ i) i) :=
        Finset.le_sum_of_subadditive _ l1Norm_zero.le l1Norm_add_le2 _ _
    _ ≤ ∑ σ : Equiv.Perm (Fin k), ∏ i, l1Norm2 (M (σ i) i) :=
        sum_le_sum fun σ _ => by rw [l1Norm_unit_smul]; exact l1Norm_prod_le _ _
    _ = ∑ g ∈ univ.image (fun σ : Equiv.Perm (Fin k) => (σ : Fin k → Fin k)),
          ∏ i, l1Norm2 (M (g i) i) := by
        rw [sum_image fun σ _ τ _ h => Equiv.coe_fn_injective h]
    _ ≤ ∑ g : Fin k → Fin k, ∏ i, l1Norm2 (M (g i) i) :=
        sum_le_univ_sum_of_nonneg fun g => prod_nonneg fun i _ => l1Norm_nonneg _

private theorem shifted_coeff_l1Norm_sum_le (g : ℤ[X][X]) (c e k : ℕ) :
    ∑ i : Fin k, l1Norm2 (if (i : ℕ) ∈ Set.Icc c (c + e) then g.coeff (i - c) else 0) ≤
      coeffWeightSum l1Norm2 g := by
  classical
  simp only [apply_ite l1Norm2, l1Norm_zero]
  rw [← sum_filter, ← sum_image (f := fun t => l1Norm2 (g.coeff t))
    (g := fun i : Fin k => (i : ℕ) - c)]
  · exact sum_coeff_le_coeffWeightSum l1Norm_zero l1Norm_nonneg g _
  · intro x hx y hy hxy
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, Set.mem_Icc] at hx hy
    exact Fin.ext (by simp only at hxy; omega)

private theorem sylvester_col_l1Norm_le (f g : ℤ[X][X]) (m n : ℕ) (j : Fin (m + n)) :
    ∑ i, l1Norm2 (sylvester f g m n i j) ≤ coeffWeightSum l1Norm2 f + coeffWeightSum l1Norm2 g := by
  have hf := coeffWeightSum_nonneg l1Norm_nonneg f
  have hg := coeffWeightSum_nonneg l1Norm_nonneg g
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    linarith [shifted_coeff_l1Norm_sum_le g j n (m + n)]
  | right j =>
    simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    linarith [shifted_coeff_l1Norm_sum_le f j m (m + n)]

private theorem resultant_l1Norm_le (f g : ℤ[X][X]) (m n : ℕ) :
    l1Norm2 (resultant f g m n) ≤
      (coeffWeightSum l1Norm2 f + coeffWeightSum l1Norm2 g) ^ (m + n) := by
  refine (l1Norm_det_le_prod_col_sum _).trans ?_
  calc ∏ j, ∑ i, l1Norm2 (sylvester f g m n i j)
      ≤ ∏ _j : Fin (m + n), (coeffWeightSum l1Norm2 f + coeffWeightSum l1Norm2 g) :=
        Finset.prod_le_prod₀ (fun j _ => sum_nonneg fun i _ => l1Norm_nonneg _)
          fun j _ => sylvester_col_l1Norm_le f g m n j
    _ = _ := by simp

end SpecialJ

section Resultant

private theorem eq_zero_of_bezout_degree_lt {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) (p q : R[X])
    (hp : p.degree < f.natDegree) (hq : q.degree < g.natDegree) (heq : f * q + g * p = 0) :
    p = 0 ∧ q = 0 := by
  have hqPos2 : q = 0 := by
    by_contra hNonzero
    obtain ⟨r, hr⟩ := hdvd q ⟨-p, by linear_combination heq⟩
    have hg0 : g ≠ 0 := by rintro rfl; simp [hr] at hNonzero
    have hr0 : r ≠ 0 := by rintro rfl; simp [hr] at hNonzero
    have h1 := (natDegree_lt_iff_degree_lt hNonzero).mpr hq
    rw [hr, natDegree_mul hg0 hr0] at h1
    omega
  refine ⟨?_, hqPos2⟩
  rw [hqPos2, mul_zero, zero_add] at heq
  rcases mul_eq_zero.mp heq with hg0 | hp0
  · by_contra hNonzero
    have h1 := (natDegree_lt_iff_degree_lt hNonzero).mpr hp
    rw [hg hg0] at h1
    omega
  · exact hp0

private theorem resultant_ne_zero_of_coprime2 {R : Type*} [CommRing R] [IsDomain R] (f g : R[X])
    (hdvd : ∀ q, g ∣ f * q → g ∣ q) (hg : g = 0 → f.natDegree = 0) :
    resultant f g f.natDegree g.natDegree ≠ 0 := by
  classical
  intro h0
  obtain ⟨v, hWitness, hVNeZero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  let F := sylvesterMap f g (le_refl f.natDegree) (le_refl g.natDegree)
  let b₁ := ((degreeLT.basis R f.natDegree).prod
    (degreeLT.basis R g.natDegree)).reindex finSumFinEquiv
  let b₂ := degreeLT.basis R (f.natDegree + g.natDegree)
  let x := b₁.equivFun.symm v
  have hxv : ⇑(b₁.repr x) = v := by
    rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hFixed : F x = 0 := by
    have h := LinearMap.toMatrix_mulVec_repr b₁ b₂ F x
    rw [toMatrix_sylvesterMap', hxv, hVNeZero] at h
    apply b₂.repr.injective
    ext i
    simpa using (congrFun h i).symm
  have hx0 : x ≠ 0 := by
    intro h
    apply hWitness
    rw [← hxv, h, map_zero]
    rfl
  have heq : f * (x.2 : R[X]) + g * (x.1 : R[X]) = 0 := by
    simpa [F] using congrArg Subtype.val hFixed
  obtain ⟨hp0, hqPos2⟩ := eq_zero_of_bezout_degree_lt f g hdvd hg _ _ (mem_degreeLT.mp x.1.2)
    (mem_degreeLT.mp x.2.2) heq
  exact hx0 (Prod.ext (Subtype.ext hp0) (Subtype.ext hqPos2))

end Resultant

section Bivariate

private noncomputable def toIterPoly (R : Type*) [CommRing R] :
    MvPolynomial (Fin 2) R →ₐ[R] R[X][X] :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def fromIterPoly : ℚ[X][X] →+* MvPolynomial (Fin 2) ℚ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private theorem fromIterPoly_toIterPoly (A : MvPolynomial (Fin 2) ℚ) : fromIterPoly (toIterPoly ℚ A) = A := by
  have h : fromIterPoly.comp (toIterPoly ℚ).toRingHom = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun r => by simp [fromIterPoly, toIterPoly])
      (fun i => by fin_cases i <;> simp [fromIterPoly, toIterPoly])
  exact congr($h A)

private theorem toIterPoly_fromIterPoly (p : ℚ[X][X]) : toIterPoly ℚ (fromIterPoly p) = p := by
  have h1 : ((toIterPoly ℚ).toRingHom.comp fromIterPoly).comp Polynomial.C = Polynomial.C :=
    Polynomial.ringHom_ext (fun r => by simp [fromIterPoly, toIterPoly]) (by simp [fromIterPoly, toIterPoly])
  have h2 : (toIterPoly ℚ).toRingHom.comp fromIterPoly = RingHom.id _ :=
    Polynomial.ringHom_ext' (by rw [h1]; rfl) (by simp [fromIterPoly, toIterPoly])
  exact congr($h2 p)

private theorem toIterPoly_monomial (R : Type*) [CommRing R] (s : Fin 2 →₀ ℕ) (a : R) :
    toIterPoly R (MvPolynomial.monomial s a) = monomial (s 1) (monomial (s 0) a) := by
  rw [toIterPoly, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
  ring

private theorem toIterPoly_eq_sum (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) :
    toIterPoly R A = ∑ s ∈ A.support, monomial (s 1) (monomial (s 0) (A.coeff s)) := by
  conv_lhs => rw [A.as_sum, map_sum]
  simp only [toIterPoly_monomial]

private theorem toIterPoly_natDegree_le (R : Type*) [CommRing R] (A : MvPolynomial (Fin 2) R) (D : ℕ)
    (hA : ∀ s ∈ A.support, s 1 ≤ D) : (toIterPoly R A).natDegree ≤ D := by
  rw [toIterPoly_eq_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun s hs => (natDegree_monomial_le _).trans (hA s hs)

private theorem toIterPoly_coeffWeight_le (A : MvPolynomial (Fin 2) ℤ) :
    coeffWeightSum l1Norm2 (toIterPoly ℤ A) ≤ ∑ s ∈ A.support, |((A.coeff s : ℤ) : ℝ)| := by
  rw [toIterPoly_eq_sum]
  refine (coeffWeightSum_sum_le l1Norm_zero l1Norm_add_le2 _ _).trans (le_of_eq ?_)
  refine sum_congr rfl fun s _ => ?_
  rw [coeffWeightSum_monomial l1Norm_zero, l1Norm_monomial]

private theorem toIterPoly_map_intCast (A : MvPolynomial (Fin 2) ℤ) :
    toIterPoly ℚ (MvPolynomial.map (Int.castRingHom ℚ) A) =
      (toIterPoly ℤ A).map (mapRingHom (Int.castRingHom ℚ)) := by
  have h : (toIterPoly ℚ).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (mapRingHom (mapRingHom (Int.castRingHom ℚ))).comp (toIterPoly ℤ).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [toIterPoly])
      (fun i => by fin_cases i <;> simp [toIterPoly])
  exact congr($h A)

private theorem toIterPoly_eval_eq_aeval {K : Type*} [Field K] [CharZero K] (x y : K)
    (A : MvPolynomial (Fin 2) ℚ) :
    (toIterPoly ℚ A).eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y =
      MvPolynomial.aeval ![x, y] A := by
  have h : (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y).comp
      (toIterPoly ℚ).toRingHom = (MvPolynomial.aeval ![x, y]).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [toIterPoly])
      (fun i => by fin_cases i <;> simp [toIterPoly])
  exact congr($h A)

private theorem isUnit_of_dvd_toIterPoly_relPrime {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    {d : ℚ[X][X]} (hA : d ∣ toIterPoly ℚ A) (hB : d ∣ toIterPoly ℚ B) : IsUnit d := by
  have hu : IsUnit (fromIterPoly d) :=
    h (by simpa [fromIterPoly_toIterPoly] using map_dvd fromIterPoly hA)
      (by simpa [fromIterPoly_toIterPoly] using map_dvd fromIterPoly hB)
  simpa [toIterPoly_fromIterPoly] using hu.map (toIterPoly ℚ)

private theorem toIterPoly_dvd_of_dvd_mul {A B : MvPolynomial (Fin 2) ℚ} (h : IsRelPrime A B)
    (q : ℚ[X][X]) (hq : toIterPoly ℚ B ∣ toIterPoly ℚ A * q) : toIterPoly ℚ B ∣ q := by
  have h1 : B ∣ A * fromIterPoly q := by
    simpa [fromIterPoly_toIterPoly] using map_dvd fromIterPoly hq
  simpa [toIterPoly_fromIterPoly] using map_dvd (toIterPoly ℚ) (h.symm.dvd_of_dvd_mul_left h1)

end Bivariate

section Main

private theorem exists_int_lift_of_height {A : MvPolynomial (Fin 2) ℚ} {H : ℝ}
    (h : HasBoundedIntegerCoeffs H A) :
    ∃ A' : MvPolynomial (Fin 2) ℤ, MvPolynomial.map (Int.castRingHom ℚ) A' = A ∧
      A'.support ⊆ A.support ∧ ∀ s, |((A'.coeff s : ℤ) : ℝ)| ≤ H := by
  classical
  choose z hz hHEval2 using h
  let A' : MvPolynomial (Fin 2) ℤ := ∑ s ∈ A.support, MvPolynomial.monomial s (z s)
  have hc : ∀ s, A'.coeff s = z s := by
    intro s
    simp only [A', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have h0 : A.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [hz s] at h0
      exact_mod_cast h0.symm
  refine ⟨A', ?_, ?_, fun s => by rw [hc]; exact hHEval2 s⟩
  · ext s
    rw [MvPolynomial.coeff_map, hc, hz]
    simp
  · intro s hs
    rw [MvPolynomial.mem_support_iff] at hs ⊢
    rw [hc] at hs
    rw [hz]
    exact_mod_cast hs

private theorem card_support_le3 {A : MvPolynomial (Fin 2) ℚ} {D : ℕ}
    (hA : ∀ i, A.degreeOf i ≤ D) : A.support.card ≤ (D + 1) ^ 2 := by
  have h := Finset.card_le_card_of_injOn (fun s : Fin 2 →₀ ℕ => (s 0, s 1))
    (t := range (D + 1) ×ˢ range (D + 1))
    (by
      intro s hs
      simp only [Finset.mem_coe, mem_product, mem_range] at hs ⊢
      exact ⟨Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 0 hs).trans (hA 0)),
        Nat.lt_succ_of_le ((MvPolynomial.monomial_le_degreeOf 1 hs).trans (hA 1))⟩)
    (by
      intro s _ t _ hst
      simp only [Prod.mk.injEq] at hst
      ext i
      fin_cases i
      · exact hst.1
      · exact hst.2)
  simpa [sq] using h

theorem resultant_elimination_bound : BoundedBivariateElimination := by
  intro A B D H hH hAB hAD hBD hLogNonneg3 hBAux8
  obtain ⟨A', hA', hAs, hCeilBound3⟩ := exists_int_lift_of_height hLogNonneg3
  obtain ⟨B', hB', hBs, hBc⟩ := exists_int_lift_of_height hBAux8
  have hφ : Function.Injective (mapRingHom (Int.castRingHom ℚ)) :=
    Polynomial.map_injective _ Int.cast_injective
  have ha : toIterPoly ℚ A = (toIterPoly ℤ A').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hA', toIterPoly_map_intCast]
  have hb : toIterPoly ℚ B = (toIterPoly ℤ B').map (mapRingHom (Int.castRingHom ℚ)) := by
    rw [← hB', toIterPoly_map_intCast]
  have ham : (toIterPoly ℚ A).natDegree = (toIterPoly ℤ A').natDegree := by
    rw [ha, natDegree_map_eq_of_injective hφ]
  have hSizeEq2 : (toIterPoly ℚ B).natDegree = (toIterPoly ℤ B').natDegree := by
    rw [hb, natDegree_map_eq_of_injective hφ]
  have hres : resultant (toIterPoly ℚ A) (toIterPoly ℚ B) (toIterPoly ℤ A').natDegree
      (toIterPoly ℤ B').natDegree = mapRingHom (Int.castRingHom ℚ)
        (resultant (toIterPoly ℤ A') (toIterPoly ℤ B') (toIterPoly ℤ A').natDegree
          (toIterPoly ℤ B').natDegree) := by
    rw [ha, hb, resultant_map_map]
  have haDegreeBound : (toIterPoly ℤ A').natDegree ≤ D := toIterPoly_natDegree_le ℤ A' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hAs hs)).trans (hAD 1)
  have hbDegreeBound : (toIterPoly ℤ B').natDegree ≤ D := toIterPoly_natDegree_le ℤ B' D
    fun s hs => (MvPolynomial.monomial_le_degreeOf 1 (hBs hs)).trans (hBD 1)
  have hHNonneg : 0 ≤ H := by linarith
  have hwAux5 : coeffWeightSum l1Norm2 (toIterPoly ℤ A') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (toIterPoly_coeffWeight_le A').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hCeilBound3 s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (A'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hAs).trans (card_support_le3 hAD)
    exact mul_le_mul_of_nonneg_right hcard hHNonneg
  have hwB : coeffWeightSum l1Norm2 (toIterPoly ℤ B') ≤ ((D : ℝ) + 1) ^ 2 * H := by
    refine (toIterPoly_coeffWeight_le B').trans ?_
    refine (Finset.sum_le_card_nsmul _ _ H fun s _ => hBc s).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (B'.support.card : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      exact_mod_cast (card_le_card hBs).trans (card_support_le3 hBD)
    exact mul_le_mul_of_nonneg_right hcard hHNonneg
  refine ⟨resultant (toIterPoly ℤ A') (toIterPoly ℤ B') (toIterPoly ℤ A').natDegree (toIterPoly ℤ B').natDegree,
    ?_, ?_, ?_⟩
  · intro h0
    refine resultant_ne_zero_of_coprime2 (toIterPoly ℚ A) (toIterPoly ℚ B) (toIterPoly_dvd_of_dvd_mul hAB) ?_ ?_
    · intro hB0
      have hu : IsUnit A := by
        rw [← fromIterPoly_toIterPoly B, hB0, map_zero] at hAB
        exact isRelPrime_zero_right.mp hAB
      exact natDegree_eq_zero_of_isUnit (hu.map (toIterPoly ℚ))
    · rw [ham, hSizeEq2, hres, h0, map_zero]
  · change l1Norm2 _ ≤ _
    refine (resultant_l1Norm_le _ _ _ _).trans ?_
    have hD1 : (1 : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [D.cast_nonneg (α := ℝ)])
    have h1 : 1 ≤ 2 * ((D : ℝ) + 1) ^ 2 * H := by nlinarith
    calc (coeffWeightSum l1Norm2 (toIterPoly ℤ A') + coeffWeightSum l1Norm2 (toIterPoly ℤ B')) ^
          ((toIterPoly ℤ A').natDegree + (toIterPoly ℤ B').natDegree)
        ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ ((toIterPoly ℤ A').natDegree + (toIterPoly ℤ B').natDegree) :=
          pow_le_pow_left₀ (add_nonneg (coeffWeightSum_nonneg l1Norm_nonneg _)
            (coeffWeightSum_nonneg l1Norm_nonneg _)) (by linarith) _
      _ ≤ (2 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_right₀ h1 (by omega)
      _ ≤ (4 * ((D : ℝ) + 1) ^ 2 * H) ^ (2 * D) := pow_le_pow_left₀ (by linarith) (by nlinarith) _
  · intro K _ _ x y hNonneg hB0
    rw [← Polynomial.aeval_map_algebraMap ℚ, algebraMap_int_eq, ← coe_mapRingHom, ← hres]
    by_cases hmn : (toIterPoly ℤ A').natDegree = 0 ∧ (toIterPoly ℤ B').natDegree = 0
    · exfalso
      have hEqAux5 := eq_C_of_natDegree_eq_zero (ham.trans hmn.1)
      have hRecovery := eq_C_of_natDegree_eq_zero (hSizeEq2.trans hmn.2)
      have hcop : IsRelPrime ((toIterPoly ℚ A).coeff 0) ((toIterPoly ℚ B).coeff 0) := by
        intro d hdBound hBBound2
        refine Polynomial.isUnit_C.mp (isUnit_of_dvd_toIterPoly_relPrime hAB ?_ ?_)
        · rw [hEqAux5]; exact map_dvd Polynomial.C hdBound
        · rw [hRecovery]; exact map_dvd Polynomial.C hBBound2
      obtain ⟨u, v, huv⟩ := hcop.isCoprime
      have hα : ((toIterPoly ℚ A).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hNonneg, ← toIterPoly_eval_eq_aeval, hEqAux5, eval₂_C, coeff_C_zero]
        rfl
      have hβ : ((toIterPoly ℚ B).coeff 0).eval₂ (algebraMap ℚ K) x = 0 := by
        rw [← hB0, ← toIterPoly_eval_eq_aeval, hRecovery, eval₂_C, coeff_C_zero]
        rfl
      have h1 := congrArg (Polynomial.eval₂ (algebraMap ℚ K) x) huv
      rw [eval₂_add, eval₂_mul, eval₂_mul, hα, hβ, eval₂_one] at h1
      simp at h1
    · obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant (toIterPoly ℚ A) (toIterPoly ℚ B)
        ham.le hSizeEq2.le (by omega)
      have h1 := congrArg (Polynomial.eval₂ (Polynomial.eval₂RingHom (algebraMap ℚ K) x) y) hpq
      rw [eval₂_add, eval₂_mul, eval₂_mul, toIterPoly_eval_eq_aeval, toIterPoly_eval_eq_aeval, hNonneg, hB0, eval₂_C] at h1
      simpa [Polynomial.aeval_def] using h1.symm

end Main

end ArithmeticResults
