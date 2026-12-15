/- Reading edition
Shows that a monic polynomial irreducible at every complex root specialization stays
irreducible over any field where a large factorial is nonzero, using an effective
Nullstellensatz and degree bounds on factors.
-/

module
public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Arithmetic.G.GenericFactorizationEquationsAndBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
namespace FactorizationEquations

open ArithmeticCore.V.Vojta ArithmeticCore.PolynomialSizeBounds2
open scoped Nat

section Main

theorem no_common_zero_of_factorial_ne_zero {G G' : ℕ → ℕ} (hL : Lift G G') (hN : FactorialIdealMembership G) {g : ℕ} {τ κ : Type} [Fintype
    τ]
    [Fintype κ] (f : κ → MvPolynomial τ ℤ) (hc : Fintype.card τ + Fintype.card κ ≤ G^[6] g)
    (hb : ∀ j, Bounded2 (G^[6] g) (f j)) (hz : ∀ x : τ → ℂ, ∃ j,
        MvPolynomial.aeval x (f j) ≠ 0) {k : Type}
    [Field k] (hk : ((G' g)! : k) ≠ 0) (y : τ → k) : ∃ j, MvPolynomial.aeval y (f j) ≠ 0 := by
  by_contra hy
  push Not at hy
  have hmem := hN (G^[6] g) τ κ f hc hb hz
  have hSpanLe : Ideal.span (Set.range f) ≤ RingHom.ker (MvPolynomial.aeval y).toRingHom :=
    Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hy j)
  have h0 : ((G (G^[6] g))! : k) = 0 := by
    have := hSpanLe hmem
    rw [RingHom.mem_ker] at this
    simpa using this
  have hle : G (G^[6] g) ≤ G' g := Lift.le hL (i := 7) (Function.iterate_succ_apply' G 6 g).symm.le
      (by norm_num)
  obtain ⟨c, hc'⟩ := Nat.factorial_dvd_factorial hle
  exact hk (by rw [hc', Nat.cast_mul, h0, zero_mul])

theorem factorization_bounds_le_iterate {G : ℕ → ℕ} (hG : Good G) {g c a b : ℕ} (hc : c ≤ g) (ha : a ≤ g) (hb : b ≤ g) :
    a * ((g + 1) * g + 1) ^ c + b * ((g + 1) * g + 1) ^ c + 1 + ((g + 1) * 2 ^ g +
      (1 + a * ((g + 1) * g + 1) ^ c) * (1 + b * ((g + 1) * g + 1) ^ c) + 1) ≤ G^[6] g ∧ g + 2 ≤
          G^[6] g := by
  generalize hM : ((g + 1) * g + 1) ^ c = M
  have h0 : (g + 1) * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ g + 2)).trans (hG.2 g))
    nlinarith
  have hM2 : M ≤ G^[2] g := hM ▸ Good.twice_pow_le hG h0 (hc.trans (Good.le_growth_iterate hG 1 g))
  have hg2 : g ≤ G^[2] g := Good.le_growth_iterate hG 2 g
  have hGM : g * M ≤ G^[3] g := Good.val_prod_le_add hG hg2 hM2
  have h1 : 1 ≤ G^[3] g := le_trans (by norm_num) (Good.up hG (Good.thousand_le_iterate hG g) (by norm_num
      : 2 ≤ 3))
  have hGrowth15 : 1 + g * M ≤ G^[4] g := Good.val_add_le hG h1 hGM
  have hsq : (1 + g * M) * (1 + g * M) ≤ G^[5] g := Good.val_prod_le_add hG hGrowth15 hGrowth15
  have h2g : 2 ^ g ≤ G^[1] g := Good.two_pow_le_growth hG (i := 0) le_rfl
  have hg1 : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; have := Good.add_two_le_growth hG g; omega
  have hP : (g + 1) * 2 ^ g ≤ G^[2] g := Good.val_prod_le_add hG hg1 h2g
  have hab : (1 + a * M) * (1 + b * M) ≤ (1 + g * M) * (1 + g * M) :=
    Nat.mul_le_mul (by nlinarith) (by nlinarith)
  have haM : a * M ≤ g * M := Nat.mul_le_mul_right _ ha
  have hBM : b * M ≤ g * M := Nat.mul_le_mul_right _ hb
  have hTenLe : 10 ≤ G^[5] g := le_trans (by norm_num) (Good.up hG (Good.thousand_le_iterate hG g) (by
      norm_num : 2 ≤ 5))
  have hGSixLe : 10 * G^[5] g ≤ G^[6] g := Good.val_prod_le_add hG hTenLe le_rfl
  have e1 : g * M ≤ G^[5] g := Good.up hG hGM (by norm_num)
  have e2 : (g + 1) * 2 ^ g ≤ G^[5] g := Good.up hG hP (by norm_num)
  have hGLe : g ≤ G^[5] g := Good.up hG hg2 (by norm_num)
  constructor <;> linarith

theorem totalDegree_spec_le {σ : Type*} {k : Type*} [Field k] (ω : k) (P : MvPolynomial (Option σ)
    ℤ) :
    (spec σ ω P).totalDegree ≤ P.totalDegree := by
  refine is_degree_bound_total_degree.map_aeval_le _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (MvPolynomial.totalDegree_C ω).le.trans (Nat.zero_le _)
    | some s => exact (MvPolynomial.totalDegree_X s).le
  · rw [eq_intCast, show ((c : MvPolynomial σ k)) = MvPolynomial.C (c : k) by simp,
      MvPolynomial.totalDegree_C]

theorem no_monic_factorization_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') (hN : FactorialIdealMembership G) {g : ℕ} {σ : Type}
    [Fintype σ]
    {Φ : Polynomial ℤ} {W : Polynomial (MvPolynomial (Option σ) ℤ)} (hσ : Fintype.card σ ≤ g)
    (hDegLe53 : Φ.natDegree ≤ g) (hCoeffBound46 : ∀ i,
        (Φ.coeff i).natAbs ≤ 2 ^ g) (hMonic59 : W.Monic) (hCoeffBounds5 : UnivariateCoefficientBound g W)
    (hC : ∀ ω : ℂ, Polynomial.aeval ω Φ = 0 → Irreducible (W.map (spec σ ω)))
    {k : Type} [Field k] {ω : k} (hk : ((G' g)! : k) ≠ 0) (hRoot10 : Polynomial.aeval ω Φ = 0)
    {A B : Polynomial (MvPolynomial σ k)} (hA : A.Monic) (hB : B.Monic) (hAB : A * B = W.map (spec
        σ ω))
    (hDegCases : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0)
    (hAD : ∀ j, (A.coeff j).totalDegree ≤ (g + 1) * g) (hBD : ∀ j,
        (B.coeff j).totalDegree ≤ (g + 1) * g) :
    False := by
  classical
  have hab : A.natDegree + B.natDegree = W.natDegree := by
    rw [← hMonic59.natDegree_map (spec σ ω), ← hAB, hA.natDegree_mul hB]
  have hDegBound32 := hCoeffBounds5.1
  have hADeg : A.natDegree ≤ g := by omega
  have hbg : B.natDegree ≤ g := by omega
  let y : FactorizationVariables σ ((g + 1) * g) A.natDegree B.natDegree → k := fun u => match u with
    | none => ω
    | some (Sum.inl (j, e)) => (A.coeff j).coeff (mono e)
    | some (Sum.inr (j, e)) => (B.coeff j).coeff (mono e)
  have hEqns : ∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0 := by
    refine (eqns_vanish_iff_factorization Φ W y).2 ⟨hRoot10, ?_⟩
    rw [← hAB]
    exact congrArg₂ (· * ·) (eq_generic_of_monic_of_coeff_bound hA hAD) (eq_generic_of_monic_of_coeff_bound hB hBD)
  have hz : ∀ x : FactorizationVariables σ ((g + 1) * g) A.natDegree B.natDegree → ℂ,
      ∃ j, MvPolynomial.aeval x (eqns Φ W j) ≠ 0 := by
    intro x
    by_contra hx
    push Not at hx
    obtain ⟨hxW, hWx⟩ := (eqns_vanish_iff_factorization Φ W x).1 hx
    obtain ⟨hgA, hADegEq⟩ := generic_monic_and_natDegree (D := (g + 1) * g) A.natDegree fun j e => x (some (Sum.inl
        (j, e)))
    obtain ⟨hgB, hBDegEq⟩ := generic_monic_and_natDegree (D := (g + 1) * g) B.natDegree fun j e => x (some (Sum.inr
        (j, e)))
    exact not_irreducible_of_monic_factorization hgA hgB hWx.symm (by rw [hADegEq, hBDegEq]; exact hDegCases) (hC _ hxW)
  obtain ⟨hs1, hsTwo⟩ := factorization_bounds_le_iterate hL.1 hσ hADeg hbg
  have hDegMulLe : (W.natDegree + 1) * 2 ^ g ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  have hb : ∀ j, Bounded2 (G^[6] g) (eqns Φ W j) := fun j => by
    obtain ⟨h1, h2⟩ := factorization_equations_bound (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) Φ W
        hCoeffBounds5 hDegLe53 hCoeffBound46 j
    refine ⟨h1.trans hsTwo, h2.trans (le_trans ?_ Nat.lt_two_pow_self.le)⟩
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  have hcard : Fintype.card (FactorizationVariables σ ((g + 1) * g) A.natDegree B.natDegree) +
      Fintype.card (Option (defectSupport (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree)
          W)) ≤ G^[6] g := by
    have h1 := defect_support_card_le (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W
    have h2 := coeff_norm_factorization_residual_le (D := (g + 1) * g) (a := A.natDegree) (b := B.natDegree) W hCoeffBounds5
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fun,
      Fintype.card_coe]
    linarith [Nat.zero_le (A.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ),
      Nat.zero_le (B.natDegree * ((g + 1) * g + 1) ^ Fintype.card σ)]
  obtain ⟨j, hj⟩ := no_common_zero_of_factorial_ne_zero hL hN (eqns Φ W) hcard hb hz hk y
  exact hj (hEqns j)

end Main

end FactorizationEquations

open FactorizationEquations in
theorem irreducibility_transfer_of_lift : IrreducibilityTransferOfLift := by
  intro G G' hL hN g σ _ Φ W hσ hDegLe53 hCoeffBound46 hMonic59 hCoeffBounds5 hC k _ ω hk hRoot10
  classical
  by_contra hirr
  have hMonicMap : (W.map (spec σ ω)).Monic := hMonic59.map _
  obtain ⟨A, B, hA, hB, hAB, hDegCases⟩ := exists_monic_factors_of_not_irreducible hMonicMap hirr
  have hn : (W.map (spec σ ω)).natDegree = W.natDegree := hMonic59.natDegree_map _
  have hCoeffDeg : ∀ i ≤ (W.map (spec σ ω)).natDegree,
      ((W.map (spec σ ω)).coeff i).totalDegree + (g + 1) * i ≤
      (g + 1) * (W.map (spec σ ω)).natDegree := by
    intro i hi
    rw [hn] at hi ⊢
    rw [Polynomial.coeff_map]
    rcases hi.lt_or_eq with hi | rfl
    · have h1 := (totalDegree_spec_le ω (W.coeff i)).trans (hCoeffBounds5.2 i).1
      have h2 := Nat.mul_le_mul_left (g + 1) (Nat.succ_le_of_lt hi)
      nlinarith
    · rw [hMonic59.coeff_natDegree, map_one, MvPolynomial.totalDegree_one]
      omega
  have hAD := total_degree_coeff_monic_factor_le (Nat.succ_pos g) hA hB hAB hCoeffDeg
  have hBD := total_degree_coeff_monic_factor_le (Nat.succ_pos g) hB hA (by rw [mul_comm, hAB]) hCoeffDeg
  have hab : A.natDegree + B.natDegree = W.natDegree := by rw [← hn, ← hAB, hA.natDegree_mul hB]
  have hDegBound32 := hCoeffBounds5.1
  exact no_monic_factorization_of_lift hL hN hσ hDegLe53 hCoeffBound46 hMonic59 hCoeffBounds5 hC hk hRoot10 hA hB hAB hDegCases
    (fun j => (hAD j).trans (Nat.mul_le_mul_left _ (by omega)))
    (fun j => (hBD j).trans (Nat.mul_le_mul_left _ (by omega)))

end ArithmeticCore.Specialization12
