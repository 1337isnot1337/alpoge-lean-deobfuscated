/- Reading edition
Proves the packaged parameter height assembly statement. The proof combines a
transfer-cost norm bound for `σ * f ^ m` with an implicit-derivative log-height bound
for the germ parameters. It assumes admissibility at level three, a nonzero first
coordinate, and algebraic independence of the coordinate ratios over the rationals.
The remaining product-formula, germ, polynomial-bound, transcendence, and
valuation-to-norm hypotheses sit inside the assembly statement itself.

Name warnings. `imported_bound_spec` is a negated assumption obtained by
contradiction. It is not an imported bound specification. `Admissible4` is a field
name with an unexplained suffix. `hMemO18` carries two shapes, a membership
implication and its indexed family version, so it stays unchanged.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Vojta.E.EndpointWeightAndGermBasics
import P.Arithmetic.H.HeightBoundsFromLocalScaling

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Height ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.Complete2
open ArithmeticCore.UniformSelection.PolyNorms (Small2 coeffNatAbsSum5)

private theorem one_le_valuation_of_inv_mem2 {K : Type} [Field K] (O : ValuationSubring K) {c : K}
    (hc : c ≠ 0) (h : c⁻¹ ∈ O) : 1 ≤ O.valuation c := by
  have h1 := (O.valuation_le_one_iff _).2 h
  have h2 : O.valuation c * O.valuation c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  calc 1 = O.valuation c * O.valuation c⁻¹ := h2.symm
    _ ≤ O.valuation c * 1 := by gcongr
    _ = O.valuation c := mul_one _

private theorem val_pow3 {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {x : K}
    (hx : x ∈ z.A) (m : ℕ) : z.val (x ^ m) = z.val x ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, val_one2]
  | succ k ih => rw [pow_succ, mem_and_val_mul z (pow_mem hx k) hx, ih, pow_succ]

private theorem val_inv_eq_and_val_ne_zero {K F : Type} [Field K] [Field F] (z : ArithmeticCore.V.RationalPoint2 K F) {x : K}
    (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) : z.val x⁻¹ = (z.val x)⁻¹ ∧ z.val x ≠ 0 := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← mem_and_val_mul z hx hx', mul_inv_cancel₀ h0, val_one2]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem bound_mono_of_dvd {F : Type} [Field F] [NumberField F] (hl : ProductFormulaProperties)
    (w : IndexSet F) {N N' : ℕ+} (h : N ∣ N') : w.bound N ≤ w.bound N' := by
  obtain ⟨k, rfl⟩ := h
  obtain ⟨-, h2, -⟩ := hl F
  rw [(h2 w N k).2.1]
  have h1 := (h2 w N k).1
  have hk := (h2 w k N).1
  nlinarith

private theorem transfer_cost_dvd_of_le (N : ℕ+) {S S' : ℕ} (h : S ≤ S') : transferCost N S ∣ transferCost N S' := by
  unfold transferCost
  have h1 : factorialPNat (2 ^ S) ∣ factorialPNat (2 ^ S') :=
    PNat.dvd_iff.2 (Nat.factorial_dvd_factorial (Nat.pow_le_pow_right (by norm_num) h))
  exact (pow_dvd_pow_of_dvd (mul_dvd_mul_left N h1) S).trans (pow_dvd_pow _ h)

private theorem locallyRealizable_of_le_of_cutWeight_le {F : Type} [Field F] (𝒢 : Germ F) {a X L L' k k' : ℕ}
    (h : 𝒢.Admissible4 a X L k) (hL : L ≤ L') (hle : L' + endpointCutWeight a k' ≤ L + endpointCutWeight a k) :
    𝒢.Admissible4 a X L' k' :=
  ⟨h.1, h.2.1.trans hL, h.2.2.1, fun H hH hs => h.2.2.2 H hH
    (small_mono10 (by have := h.2.2.1; omega) le_rfl (size_mono10 hle) hs)⟩

private theorem lt_size (L : ℕ) : L < size L :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le)

private theorem norm_specialized_mul_pow_le (hl : ProductFormulaProperties) (hGermBasicProps : GermBasicProperties) (hT : ValuationToNormLowerBound)
    {F : Type} [Field F] [NumberField F] (𝒢 : Germ F) {a L s m : ℕ} {t : Fin s → 𝒢.K}
    {f σ : 𝒢.K} (hP : 𝒢.Admissible4 a 2 L 3) (hs : s < a) (hmLeA : m ≤ a) (ht : ∀ j, 𝒢.weightedSimplex 2 L (t j))
    (hf : 𝒢.weightedSimplex 2 L f) (hσ : 𝒢.weightedSimplex 2 L σ)
    (hMemO18 : ∀ O : ValuationSubring 𝒢.K, ContainsCoords O t → σ * f ^ m ∈ O) (w : IndexSet F) (N : ℕ+)
    (hw : ∀ j, w.norm (𝒢.z.val (t j)) ≤ w.bound N) :
    w.norm (𝒢.z.val σ * 𝒢.z.val f ^ m) ≤ w.bound (transferCost N (size (L + endpointCutWeight a 5))) := by
  classical
  obtain ⟨hN, hB, -⟩ := hl F
  have ha : 0 < a := by omega
  have ha_le_L : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 m
  have hd : (d.sum fun _ e => e) = m + 1 := by
    simp only [d]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    omega
  have hMonomial : Small2 2 (size L) (monomial d (1 : ℤ)) := by
    refine ⟨?_, ?_⟩
    · rw [totalDegree_monomial d one_ne_zero, hd]
      have := lt_size L
      omega
    · simp only [coeffNatAbsSum5, support_monomial, one_ne_zero, ite_false, Finset.sum_singleton,
        coeff_monomial, ite_true, Int.natAbs_one]
      exact Nat.one_le_two_pow
  have hden : aeval ![σ, f] (monomial d (1 : ℤ)) = σ * f ^ m := by
    simp [d, aeval_monomial, Finsupp.prod_add_index', pow_add, Finsupp.prod_single_index]
  have hb : 𝒢.weightedSimplex 2 (L + endpointCutWeight a 1) (σ * f ^ m) := by
    have h := (hGermBasicProps F 𝒢 a 2 L).2.2.2.1 (Fin 2) ![σ, f] (monomial d 1) hsa ha_le_L le_rfl
      (by rw [Fintype.card_fin]; simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) ha)
      (fun l => by fin_cases l <;> simpa) hMonomial
    rwa [hden] at h
  have hValMulPow : 𝒢.z.val (σ * f ^ m) = 𝒢.z.val σ * 𝒢.z.val f ^ m := by
    rw [mem_and_val_mul 𝒢.z hσ.1 (pow_mem hf.1 m), val_pow3 𝒢.z hf.1]
  rw [← hValMulPow]
  by_cases hProdEqZero : σ * f ^ m = 0
  · rw [hProdEqZero, val_zero2, ((hN w 0 0).2.2.2.1).2 rfl]
    exact zero_le_one.trans (hB w _ 1).1
  have hc1 := endpointCutWeight_pos a 1
  have hcPair : 2 * endpointCutWeight a 1 ≤ endpointCutWeight a 2 := two_mul_endpointCutWeight_le_succ a 1
  have hcAux12 : 2 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := two_mul_endpointCutWeight_le_succ a 2
  have hWeightThreeFour : 2 * endpointCutWeight a 3 ≤ endpointCutWeight a 4 := two_mul_endpointCutWeight_le_succ a 3
  have hWeightFourFive : 2 * endpointCutWeight a 4 ≤ endpointCutWeight a 5 := two_mul_endpointCutWeight_le_succ a 4
  have hR1 : 𝒢.Admissible4 a 2 (L + endpointCutWeight a 1) 0 := locallyRealizable_of_le_of_cutWeight_le 𝒢 hP (by omega) (by rw [endpointCutWeight_zero]; omega)
  have hInvSimplex : 𝒢.weightedSimplex 2 (L + endpointCutWeight a 1 + 1) (σ * f ^ m)⁻¹ :=
    ((hGermBasicProps F 𝒢 a 2 (L + endpointCutWeight a 1)).2.2.2.2.1 _ hR1 hb).2
  have hRealizableZero : 𝒢.Admissible4 a 2 (L + endpointCutWeight a 1 + 1) 0 :=
    locallyRealizable_of_le_of_cutWeight_le 𝒢 hP (by omega) (by rw [endpointCutWeight_zero]; omega)
  obtain ⟨-, -, hT'⟩ := hT F (Fin s) (Fin 1) 𝒢 a (L + endpointCutWeight a 1 + 1) t (fun _ => (σ * f ^ m)⁻¹) hRealizableZero
    (by simp only [Fintype.card_fin]; omega)
    (fun j => 𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (ht j)) (fun _ => hInvSimplex)
    (fun O hO => ⟨0, one_le_valuation_of_inv_mem2 O (inv_ne_zero hProdEqZero)
      (by rw [inv_inv]; exact hMemO18 O hO)⟩) w N hw
  obtain ⟨hinv, hValSpec⟩ := val_inv_eq_and_val_ne_zero 𝒢.z hb.1 hInvSimplex.1 hProdEqZero
  rw [hinv, (hN w _ 0).2.1] at hT'
  have hpos : 0 < w.norm (𝒢.z.val (σ * f ^ m)) :=
    lt_of_le_of_ne (hN w _ 0).2.2.1 fun h => hValSpec (((hN w _ 0).2.2.2.1).1 h.symm)
  rw [← div_eq_mul_inv, one_le_div hpos] at hT'
  exact hT'.trans (bound_mono_of_dvd hl w (transfer_cost_dvd_of_le N
    (size_mono10 (show L + endpointCutWeight a 1 + 1 + endpointCutWeight a 4 ≤ L + endpointCutWeight a 5 by omega))))

private theorem optionEquivLeft_pderiv_none {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [Derivation.leibniz, hp, Polynomial.derivative_mul, optionEquivLeft_X_none,
      optionEquivLeft_X_some] <;> ring

private theorem eval_optionEquivLeft_eq_aeval {σ F : Type} [Field F] (w : σ → F) (y : F)
    (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem parameter_log_height_le (hGermBasicProps : GermBasicProperties) (hTranscendBound : HasTranscendenceBound) (hPolyBoundProps : PolynomialBoundProperties)
    {G : ℕ → ℕ} (hR : Lang2.ImplicitDerivativeHeightBound G) {F : Type} [Field F] [NumberField F] (𝒢 : Germ F)
    {a L : ℕ} (hP : 𝒢.Admissible4 a 2 L 3) (ha : 0 < a) {σ : Fin (𝒢.s + 1) → 𝒢.K}
    (hσ : ∀ l, 𝒢.weightedSimplex 2 L (σ l)) (h0 : σ 0 ≠ 0)
    (hind : AlgebraicIndependent ℚ fun l : Fin 𝒢.s => σ l.succ / σ 0) (i : Fin 𝒢.s) :
    logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      G (size (L + 1 + endpointCutWeight a 1 + endpointCutWeight a 2)) *
        (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) := by
  classical
  set r : Fin 𝒢.s → 𝒢.K := fun l => σ l.succ / σ 0 with hrDef2
  have ha_le_L : a ≤ L := hP.2.1
  have hsa : 𝒢.s ≤ a := hP.1
  have hc1 := endpointCutWeight_pos a 1
  have hcPair : 2 * endpointCutWeight a 1 ≤ endpointCutWeight a 2 := two_mul_endpointCutWeight_le_succ a 1
  have hcAux12 : 2 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := two_mul_endpointCutWeight_le_succ a 2
  have hAdmissibleAtZero : 𝒢.Admissible4 a 2 L 0 := 𝒢.locallyRealizable_mono_k (by norm_num) hP
  have hSigmaZeroSpec := (hGermBasicProps F 𝒢 a 2 L).2.2.2.2.1 (σ 0) hAdmissibleAtZero (hσ 0)
  have hr : ∀ l, 𝒢.weightedSimplex 2 (L + 1 + endpointCutWeight a 1) (r l) := fun l => by
    have h := weightedSimplex_mul 𝒢 (hGermBasicProps F 𝒢 a 2 (L + 1)).2.2.2.1 hsa ha (by omega) le_rfl
      (𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (hσ l.succ)) hSigmaZeroSpec.2
    simpa [hrDef2, div_eq_mul_inv] using h
  have hRealizableTwo : 𝒢.Admissible4 a 2 (L + 1 + endpointCutWeight a 1) 2 := locallyRealizable_of_le_of_cutWeight_le 𝒢 hP (by omega) (by omega)
  have hTSimplex : 𝒢.weightedSimplex 2 (L + 1 + endpointCutWeight a 1) (𝒢.T i) :=
    𝒢.weightedSimplex_mono2 (by norm_num) le_rfl (by omega) (((hGermBasicProps F 𝒢 a 2 L).2.1 le_rfl).2 i)
  have hDerivKillsT : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (r b) = 0) → d (𝒢.T i) = 0 := by
    intro d hd
    have hli : LinearIndependent 𝒢.K fun b j => 𝒢.D j (r b) := ((hTranscendBound F 𝒢 (Fin 𝒢.s) r).1).1 hind
    let M : Matrix (Fin 𝒢.s) (Fin 𝒢.s) 𝒢.K := Matrix.of fun b j => 𝒢.D j (r b)
    have hM : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
    have hinj := Matrix.mulVec_injective_iff_isUnit.2 hM
    have hsum := (hGermBasicProps F 𝒢 a 2 L).2.2.1 d
    have hMulVecEq : M.mulVec (fun j => d (𝒢.T j)) = M.mulVec 0 := by
      rw [Matrix.mulVec_zero]
      funext b
      have h : d (r b) = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
        have h1 : ⇑(∑ j, d (𝒢.T j) • 𝒢.D j) = ∑ j, ⇑(d (𝒢.T j) • 𝒢.D j) :=
          map_sum Derivation.coeFnAddMonoidHom _ _
        calc d (r b) = (∑ j, d (𝒢.T j) • 𝒢.D j) (r b) := by rw [← hsum]
          _ = ∑ j, d (𝒢.T j) * 𝒢.D j (r b) := by
            rw [h1, Finset.sum_apply]
            simp [Derivation.smul_apply]
      rw [hd b] at h
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.zero_apply]
      rw [h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    exact congrFun (hinj hMulVecEq) i
  obtain ⟨P, hPs, hPe, hPderivEvalNeZero⟩ := (hTranscendBound F 𝒢 (Fin 𝒢.s) r).2 a 2 (L + 1 + endpointCutWeight a 1) (𝒢.T i) hRealizableTwo hind hr
    hTSimplex hDerivKillsT
  set g₀ := size (L + 1 + endpointCutWeight a 1 + endpointCutWeight a 2) with hg₀
  have hbdd : Bounded2 g₀ P := ⟨hPs.1, hPs.2⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hSpec, -⟩ :=
    hPolyBoundProps (Fin 𝒢.s) (Fin 𝒢.s) g₀ g₀ 0 0
  set R := optionEquivLeft ℤ (Fin 𝒢.s) P
  set w : Fin 𝒢.s → F := 𝒢.z.val ∘ r with hwDef
  set x := 𝒢.z.val (𝒢.T i)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim (𝒢.T i) r ∈ 𝒢.z.A := by
    rintro (_ | l)
    · exact 𝒢.mem i
    · exact (hr l).1
  have hValFun : (fun o : Option (Fin 𝒢.s) => 𝒢.z.val (o.elim (𝒢.T i) r)) = fun o => o.elim x w := by
    funext o
    cases o <;> rfl
  have hEvalZero : R.eval₂ (aeval w).toRingHom x = 0 := by
    rw [eval_optionEquivLeft_eq_aeval, ← hValFun]
    have h := (aeval_mem_and_val_aeval12 𝒢.z _ hmem P).2
    rw [hPe, val_zero2] at h
    exact h.symm
  have hCoeffNonzero : ∃ k, aeval w (R.coeff k) ≠ 0 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    apply hPderivEvalNeZero
    rw [hValFun, ← eval_optionEquivLeft_eq_aeval, optionEquivLeft_pderiv_none, Polynomial.eval₂_eq_sum_range]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk := imported_bound_spec (k + 1)
    rw [Polynomial.coeff_derivative]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul]
    rw [hk, zero_mul, zero_mul]
  have h := hR g₀ F (Fin 𝒢.s) w x R (hSpec P hbdd) hCoeffNonzero hEvalZero
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have hG : (0 : ℝ) ≤ G g₀ := Nat.cast_nonneg _
  simp only [StatementData.ht, ← Finset.sum_div] at h
  have h' : logHeight₁ x ≤ G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ x ≤ G g₀ * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G g₀ * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (𝒢.z.val ∘ σ) := fun l => by
    have hq : w l = 𝒢.z.val (σ l.succ) / 𝒢.z.val (σ 0) := by
      simp only [hwDef, hrDef2, Function.comp_apply, div_eq_mul_inv]
      rw [mem_and_val_mul 𝒢.z (hσ l.succ).1 hSigmaZeroSpec.2.1, (val_inv_eq_and_val_ne_zero 𝒢.z (hσ 0).1 hSigmaZeroSpec.2.1 h0).1]
    rw [hq, logHeight₁_div_eq_logHeight]
    have he : ![𝒢.z.val (σ l.succ), 𝒢.z.val (σ 0)] = (𝒢.z.val ∘ σ) ∘ ![l.succ, 0] := by
      funext k
      fin_cases k <;> rfl
    rw [he]
    exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin 𝒢.s, logHeight (𝒢.z.val ∘ σ) :=
          Finset.sum_le_sum fun l _ => hw l
      _ = 𝒢.s * logHeight (𝒢.z.val ∘ σ) := by simp
  exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hG)

private theorem mul_bound_le_size {a L n m k : ℕ} (ha_le_L : a ≤ L) (hn : n ≤ a) (hm : m ≤ a)
    (hk : k ≤ (size (L + 1 + endpointCutWeight a 1 + endpointCutWeight a 2) + 2) ^ 11 ^ 18) :
    n * k * (n * m + 1) ≤ size (L + endpointCutWeight a 3) := by
  set M := L + 1 + endpointCutWeight a 1 + endpointCutWeight a 2 with hMDef
  have hOneLePow : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hE : size M + 2 ≤ 2 ^ (2 ^ M + 1) := by
    have h2 : 2 ≤ 2 ^ 2 ^ M := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hOneLePow
    unfold size
    rw [pow_succ]
    omega
  have hElevenPowLe : 11 ^ 18 ≤ 2 ^ 63 := by norm_num
  have hk' : k ≤ 2 ^ 2 ^ (M + 64) := by
    have hProdBound : (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 64) := by
      calc (2 ^ M + 1) * 11 ^ 18 ≤ 2 ^ (M + 1) * 2 ^ 63 :=
            Nat.mul_le_mul (by rw [pow_succ]; omega) hElevenPowLe
        _ = 2 ^ (M + 64) := by rw [← pow_add]
    calc k ≤ (2 ^ (2 ^ M + 1)) ^ 11 ^ 18 := hk.trans (Nat.pow_le_pow_left hE _)
      _ = 2 ^ ((2 ^ M + 1) * 11 ^ 18) := by rw [← pow_mul]
      _ ≤ 2 ^ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) hProdBound
  have hnm : n * (n * m + 1) ≤ 2 ^ (3 * a) := by
    have hSuccLePow : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    calc n * (n * m + 1) ≤ (a + 1) * ((a + 1) * (a + 1)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (a + 1) ^ 3 := by ring
      _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left hSuccLePow 3
      _ = 2 ^ (3 * a) := by rw [← pow_mul, mul_comm]
  have h3a : 3 * a ≤ 2 ^ (M + 64) := by
    have haM : a ≤ M := by omega
    have hM2 : M < 2 ^ M := Nat.lt_two_pow_self
    have h4 : 2 ^ M * 4 ≤ 2 ^ (M + 64) := by
      calc 2 ^ M * 4 = 2 ^ (M + 2) := by rw [pow_add 2 M 2]; norm_num
        _ ≤ 2 ^ (M + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : M + 65 ≤ L + endpointCutWeight a 3 := by
    have hcPair : 2 * endpointCutWeight a 1 ≤ endpointCutWeight a 2 := two_mul_endpointCutWeight_le_succ a 1
    have hcAux12 : 2 * endpointCutWeight a 2 ≤ endpointCutWeight a 3 := two_mul_endpointCutWeight_le_succ a 2
    have hc1 : 1000 ≤ endpointCutWeight a 1 := by
      simp only [endpointCutWeight, pow_one]
      omega
    omega
  calc n * k * (n * m + 1) = n * (n * m + 1) * k := by ring
    _ ≤ 2 ^ (3 * a) * 2 ^ 2 ^ (M + 64) := Nat.mul_le_mul hnm hk'
    _ = 2 ^ (3 * a + 2 ^ (M + 64)) := by rw [← pow_add]
    _ ≤ 2 ^ 2 ^ (M + 65) := by
        have hPowSucc : 2 ^ (M + 65) = 2 ^ (M + 64) * 2 := pow_succ 2 (M + 64)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = size (M + 65) := rfl
    _ ≤ size (L + endpointCutWeight a 3) := size_mono10 hM

private theorem combine_parameter_height_bounds {A H Λ d ℓ m s Q S : ℝ} (hsum : A ≤ s * (Q * (d + s * H)))
    (h₁ : H ≤ m * Λ + 2 * d * ℓ) (h₂ : -(2 * d * ℓ) ≤ m * Λ) (hm : 1 ≤ m) (hd : 0 ≤ d)
    (hℓ : 0 ≤ ℓ) (hs : 0 ≤ s) (hQ : 0 ≤ Q) (hS : s * Q * (s * m + 1) ≤ S) :
    A ≤ S * (Λ + d * (1 + 2 * ℓ)) := by
  have hDlNonneg : 0 ≤ d * ℓ := mul_nonneg hd hℓ
  have hu : 0 ≤ Λ + 2 * d * ℓ := by
    rcases le_or_gt 0 Λ with hΛ | hΛ
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hm) (neg_nonneg.2 hΛ.le)]
  have hH : H ≤ m * (Λ + 2 * d * ℓ) := by nlinarith [mul_nonneg hDlNonneg (sub_nonneg.2 hm)]
  have hsQNonneg : 0 ≤ s * Q := mul_nonneg hs hQ
  have hsmNonneg : 0 ≤ s * m := mul_nonneg hs (by linarith)
  have hsQLe : s * Q ≤ S := by nlinarith [mul_le_mul_of_nonneg_left (by linarith : 1 ≤ s * m + 1) hsQNonneg]
  have hProdLe : s * Q * (s * m) ≤ S := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : s * m ≤ s * m + 1) hsQNonneg]
  calc A ≤ s * (Q * (d + s * H)) := hsum
    _ = s * Q * d + s * Q * s * H := by ring
    _ ≤ s * Q * d + s * Q * s * (m * (Λ + 2 * d * ℓ)) := by
        nlinarith [mul_le_mul_of_nonneg_left hH (mul_nonneg hsQNonneg hs)]
    _ = s * Q * d + s * Q * (s * m) * (Λ + 2 * d * ℓ) := by ring
    _ ≤ S * d + S * (Λ + 2 * d * ℓ) := by
        nlinarith [mul_le_mul_of_nonneg_right hsQLe hd, mul_le_mul_of_nonneg_right hProdLe hu]
    _ = S * (Λ + d * (1 + 2 * ℓ)) := by ring

theorem assemble_parameter_height_bound : ParameterHeightAssembly := by
  intro hl hF hPolyBoundProps hR hGermBasicProps hTranscendBound hT F _ _ 𝒢 a L q s m t f σ hP hs hm₀ hmLeA ht hf hσ hSigmaAux hind hMemO18 c N
    hc
  classical
  have ha : 0 < a := by omega
  have hb : ∀ (w : IndexSet F) l, w.norm ((𝒢.z.val ∘ σ) l * (fun i => 𝒢.z.val (f i)) (c w) ^ m) ≤
      w.bound (transferCost N (size (L + endpointCutWeight a 5))) := fun w l =>
    norm_specialized_mul_pow_le hl hGermBasicProps hT 𝒢 hP hs hmLeA (ht (c w)) (hf (c w)).2 (hσ l)
      (fun O hO => hMemO18 (c w) O hO l) w N (hc w)
  have hAdmissibleAtZero : 𝒢.Admissible4 a 2 L 0 := 𝒢.locallyRealizable_mono_k (by norm_num) hP
  have hSigmaZeroNe : 𝒢.z.val (σ 0) ≠ 0 := ((hGermBasicProps F 𝒢 a 2 L).2.2.2.2.1 (σ 0) hAdmissibleAtZero (hσ 0)).1 hSigmaAux
  have hβ : ∀ i, 𝒢.z.val (f i) ≠ 0 := fun i =>
    ((hGermBasicProps F 𝒢 a 2 L).2.2.2.2.1 (f i) hAdmissibleAtZero (hf i).2).1 (hf i).1
  obtain ⟨h₁, h₂⟩ := ArithmeticCore.Complete2.ParameterHeightAssembly.height_bounds_of_scaled_coordinates hl (𝒢.z.val ∘ σ)
    (fun i => 𝒢.z.val (f i)) c _ hSigmaZeroNe hβ hb
  have hIterate : Lang2.ImplicitDerivativeHeightBound (baseGrowth 0)^[9] := hR 0 (baseGrowth 0) (baseGrowth 0)^[9] ⟨(hF 0).1, fun _ => le_rfl⟩
  have hTBound := fun i => parameter_log_height_le hGermBasicProps hTranscendBound hPolyBoundProps hIterate 𝒢 hP ha hσ hSigmaAux hind i
  have hk := (hF 0).2.1 9 (size (L + 1 + endpointCutWeight a 1 + endpointCutWeight a 2))
  rw [zero_add, zero_add, show 2 * 9 = 18 from rfl] at hk
  have hnum := mul_bound_le_size (n := 𝒢.s) hP.2.1 hP.1 hmLeA hk
  have hNumReal := (Nat.cast_le (α := ℝ)).2 hnum
  push_cast at hNumReal
  generalize (baseGrowth 0)^[9] (size (L + 1 + endpointCutWeight a 1 + endpointCutWeight a 2)) = Q at hTBound hNumReal
  clear hk hnum hIterate hb
  have hsum : ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
      𝒢.s * ((Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ))) := by
    calc ∑ i, logHeight₁ (𝒢.z.val (𝒢.T i)) ≤
          ∑ _i : Fin 𝒢.s, (Q : ℝ) * (finrank ℚ F + 𝒢.s * logHeight (𝒢.z.val ∘ σ)) :=
          Finset.sum_le_sum fun i _ => hTBound i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact combine_parameter_height_bounds hsum h₁ h₂ (by exact_mod_cast hm₀) (Nat.cast_nonneg _)
    (Real.log_natCast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hNumReal

end ArithmeticCore.V.AtlasAssembly
