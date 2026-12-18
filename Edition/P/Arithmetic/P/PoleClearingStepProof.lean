/- Reading edition
Collects bounded monomial facts and log Jacobian identities under scaling, chain rule and
algebra maps, then proves that multiplying by inverse coordinate powers keeps elements of
controlled size.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.A.AlgebraicLogDerivativeExtension
public import P.Arithmetic.V.ValuationAdaptedLogJacobianTuples
public import P.Arithmetic.U.UnitLogarithmicDerivativeIntegrality

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.ProofSteps
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds ArithmeticCore.Complete2.IdealSheafHeightBounds.DeriveValuationJacobianWitness

namespace PoleClearingStep

theorem bounded_of_monomial {σ : Type} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (hm : p = monomial m 1) {g : ℕ} (hg : p.totalDegree ≤ g) : Bounded2 g p := by
  classical
  refine ⟨hg, ?_⟩
  rw [hm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem bounded_X {σ : Type} (i : σ) {g : ℕ} (hg : 1 ≤ g) : Bounded2 g (X i : MvPolynomial σ ℤ) :=
  bounded_of_monomial (p := X i) rfl (by rw [totalDegree_X]; exact hg)

theorem bounded_one {σ : Type} {g : ℕ} : Bounded2 g (1 : MvPolynomial σ ℤ) :=
  bounded_of_monomial (p := 1) (m := 0) (by rw [← C_1, C_apply]) (by rw [totalDegree_one]; exact Nat.zero_le _)

theorem bounded_prod_X_pow {ι σ : Type} (s : Finset ι) (f : ι → σ) (e : ℕ) {g : ℕ}
    (hg : s.card * e ≤ g) : Bounded2 g (∏ c ∈ s, (X (f c) : MvPolynomial σ ℤ) ^ e) := by
  refine bounded_of_monomial (m := ∑ c ∈ s, Finsupp.single (f c) e) ?_ ?_
  · rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun c _ => X_pow_eq_monomial
  · refine (totalDegree_finset_prod _ _).trans ?_
    simp only [totalDegree_X_pow, Finset.sum_const, smul_eq_mul]
    exact hg

section
variable {M : Type} [Field M] [CharZero M] {n : ℕ}

theorem logJacobian_eq_jacobian_mul_prod_inv (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    LogJacobianBounds.logJacobian2 d w = jacobianDet4 d w * ∏ i, (w i)⁻¹ := by
  have h : (Matrix.of fun i j => d j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * Matrix.of fun i j => d j (w i) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, div_eq_inv_mul]
  simp only [LogJacobianBounds.logJacobian2, jacobianDet4]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem logJacobian_smul (c : Fin n → M) (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    LogJacobianBounds.logJacobian2 (fun j => c j • d j) w = (∏ j, c j) * LogJacobianBounds.logJacobian2 d w := by
  have h : (Matrix.of fun i j => (c j • d j) (w i) / w i) =
      (Matrix.of fun i j => d j (w i) / w i) * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Derivation.smul_apply, smul_eq_mul]
    ring
  simp only [LogJacobianBounds.logJacobian2]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem logJacobian_chain_rule (d D' : Fin n → Derivation ℚ M M) (ξ : Fin n → M) (hξ : ∀ j, ξ j ≠ 0)
    (chain : ∀ u', jacobianDet4 d u' = jacobianDet4 D' u' * jacobianDet4 d ξ) (w : Fin n → M) :
    LogJacobianBounds.logJacobian2 d w =
      LogJacobianBounds.logJacobian2 (fun j => ξ j • D' j) w * LogJacobianBounds.logJacobian2 d ξ := by
  rw [logJacobian_smul, logJacobian_eq_jacobian_mul_prod_inv, logJacobian_eq_jacobian_mul_prod_inv, logJacobian_eq_jacobian_mul_prod_inv,
    chain w]
  have h : (∏ j, ξ j) * ∏ j, (ξ j)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hξ j)
  linear_combination (-(jacobianDet4 D' w * jacobianDet4 d ξ * ∏ i, (w i)⁻¹)) * h

end

theorem logJacobian_algebraMap {P : Pair} {L : Type} [Field L] [CharZero L] [Algebra P.K L]
    (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ j a, D j (algebraMap P.K L a) = algebraMap P.K L (P.basisOfQDerivations j a)) (u : Fin P.n → P.K) :
    LogJacobianBounds.logJacobian2 D (fun i => algebraMap P.K L (u i)) = algebraMap P.K L (P.logJacobian2 u) := by
  simp only [LogJacobianBounds.logJacobian2, Pair.logJacobian2]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hD, map_div₀]

theorem aeval_comp_ring_hom12 {σ K L : Type} [Field K] [Field L] (φ : K →+* L) (x : σ → K)
    (q : MvPolynomial σ ℤ) : aeval (φ ∘ x) q = φ (aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem mul_pow_mul_inv_eq_pow {L : Type} [Field L] (x l j : L) (e : ℕ) (hx : x ≠ 0) (hj : j ≠ 0) :
    x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e := by
  calc x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e * (x * x⁻¹) * (j ^ e * (j ^ e)⁻¹) := by ring
    _ = l ^ e := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero e hj), mul_one, mul_one]

theorem inv_mul_pow_eq_rescaled_inv {L : Type} [Field L] (x x' l j : L) (e : ℕ) (hx' : x' ≠ 0) (hl : l ^ e ≠ 0) :
    (x * j ^ e)⁻¹ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by
  calc (x * j ^ e)⁻¹ = (x * j ^ e)⁻¹ * (x' * x'⁻¹) * (l ^ e * (l ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ hx', mul_inv_cancel₀ hl, mul_one, mul_one]
    _ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by ring

theorem inv_mul_pow_eq_inv_mul_div_pow {L : Type} [Field L] (x m j : L) (e : ℕ) (hj : j ≠ 0) :
    (x * m ^ e)⁻¹ = (x * j ^ e)⁻¹ * (j / m) ^ e := by
  calc (x * m ^ e)⁻¹ = (x * m ^ e)⁻¹ * (j ^ e * (j ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero e hj), mul_one]
    _ = (x * j ^ e)⁻¹ * (j / m) ^ e := by ring

theorem alg_of_size_mul_prod_inv_pow {a : ℕ} {G : ℕ → ℕ} (hG : ShiftChainCondition a G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hT : IsBoundedCoordinateBasis a P T) {g e : ℕ} (he : e ≤ g) {x : P.K}
    (hx : AlgOfSize2 g (P.x ∘ T) x) :
    AlgOfSize2 (G (G g)) (P.x ∘ T) (x * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  let E₀ : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hτ : ∀ c, AlgOfSize2 (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    ((hG.independence3 E₀) g x x hx hx).2.2.2.2.1 c
  let w : Option (Fin P.n) → P.K := fun o => o.elim x (P.x ∘ T)
  have hw : ∀ l, AlgOfSize2 (G g) (P.x ∘ T) (w l) := by
    rintro (_ | c)
    · exact alg_of_size_mono2 (hG.le_growth_iterate 1 g) hx
    · exact hτ c
  have hn := hT.2.1
  have hcard : Fintype.card (Option (Fin P.n)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  have hCardMulLe : (Finset.univ : Finset (Fin P.n)).card * e ≤ G g := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc P.n * e ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (a + g + 2) ^ 4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G g := hG.pow_four_le g
  have h1 : 1 ≤ G g := le_trans (by omega) (hG.val_add_le g)
  have hq : (∏ c, P.x (T c)) ^ e ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => P.x_ne _)
  refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (G g) (Option (Fin P.n)) w _ hcard hw
    ⟨X none, ∏ c, X (some c) ^ e, bounded_X none h1, bounded_prod_X_pow _ some e hCardMulLe, ?_, ?_⟩
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow]
    exact hq
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow, Finset.prod_inv_distrib, inv_pow, mul_left_comm, mul_inv_cancel₀ hq, mul_one]

end PoleClearingStep

open PoleClearingStep in
theorem pole_clearing_step : EffectiveTranscendence.PoleClearingStep := by
  classical
  intro lift auxStep pole taylor a G G' hS model g P T e s nb t b hT hL O hO
  obtain ⟨hBControl, hDT, he, ht, hb, ⟨i₀, hi₀⟩, hLogHeightDiv⟩ := hL
  have hG := hS.1
  let E₀ : IndependentParameterField := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have am := hG.independence3 E₀
  have hg1 : g ≤ G g := hG.le_growth_iterate 1 g
  have hg2 : G g ≤ G (G g) := hG.le_growth_iterate 1 (G g)
  have hτ : ∀ c, AlgOfSize2 (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    (am g _ _ (hb i₀) (hb i₀)).2.2.2.2.1 c
  have hτi : ∀ c, AlgOfSize2 (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := fun c =>
    (am _ _ _ (hτ c) (hτ c)).2.2.2.1
  have hquot : ∀ i i', AlgOfSize2 (G (G g)) (P.x ∘ T) (b i' / b i) := fun i i' => by
    rw [div_eq_mul_inv]
    exact (am (G g) _ _ (alg_of_size_mono2 hg1 (hb i')) (am g _ _ (hb i) (hb i)).2.2.2.1).2.1
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have hbNeZero : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  set projHeight := b i * P.logJacobian2 (P.x ∘ T) ^ e with hkPowLeTwoH
  have hAlgSize : AlgOfSize2 (G (G g)) (P.x ∘ T) projHeight := by
    rw [hkPowLeTwoH, log_jacobian_coords_eq_prod_inv hDT]
    exact alg_of_size_mul_prod_inv_pow hG hT he (hb i)
  have hLogJacNeZero : P.logJacobian2 (P.x ∘ T) ≠ 0 := by
    rw [log_jacobian_coords_eq_prod_inv hDT]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  have hProdNeZero : projHeight ≠ 0 := mul_ne_zero hbNeZero (pow_ne_zero _ hLogJacNeZero)
  obtain ⟨O', hOAux⟩ := EffectiveDerivationBounds.HasBoundedGaussianWitness.exists_extension_valuationSubring O
  have hTB := EffectiveDerivationBounds.HasBoundedGaussianWitness.transcendenceBasis_algClosure hBControl
  choose D hD using fun j => lift P.K (P.basisOfQDerivations j)
  set φ := algebraMap P.K (AlgebraicClosure P.K)
  set y := φ ∘ P.x ∘ T
  have hQ' : ∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O' := fun q => by
    rw [show (q : AlgebraicClosure P.K) = φ q from (map_ratCast φ q).symm, hOAux]
    exact hO.1 q
  have hDy : isDualDerivationBasis D y := fun k j => by
    show D k (φ (P.x (T j))) = _
    rw [hD, hDT j k]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  obtain ⟨α, R, hTriangle, hRData, hIndepAux, hMemR3, hEigenMemR⟩ :=
    model (AlgebraicClosure P.K) O' P.n (G (G g)) y hQ' hTB hT.2.1
  obtain ⟨hCoordNe, p, hp, hTaylorExpand⟩ := taylor (AlgebraicClosure P.K) O' P.n (G (G (G g))) y α D hQ' hTB.1 hDy hTriangle
  set ξ := y - α
  set u : Fin P.n → P.K := fun l => aeval (P.x ∘ T) (p l)
  replace hTaylorExpand : O'.valuation (LogJacobianBounds.logJacobian2 D ξ) ≤ O'.valuation (φ (P.logJacobian2 u)) :=
    hTaylorExpand.trans_eq (congrArg _ ((congrArg (LogJacobianBounds.logJacobian2 D)
      (funext fun l => aeval_comp_ring_hom12 φ (P.x ∘ T) (p l))).trans (logJacobian_algebraMap D hD u)))
  have hDXiNeZero : jacobianDet4 D ξ ≠ 0 := fun h => hCoordNe (by rw [logJacobian_eq_jacobian_mul_prod_inv, h, zero_mul])
  obtain ⟨hDecomp, D', hD', hchain⟩ := (auxStep _ P.n D ξ).2 hDXiNeZero
  set E : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) :=
    fun j => ξ j • D' j
  have hLogJacobianMul : ∀ w, LogJacobianBounds.logJacobian2 D w = LogJacobianBounds.logJacobian2 E w * LogJacobianBounds.logJacobian2 D ξ :=
    logJacobian_chain_rule D D' ξ hDecomp.ne_zero hchain
  have hEigen : ∀ j k, ∃ c : ℚ, E j (ξ k) = c • ξ k := fun j k => by
    refine ⟨if j = k then 1 else 0, ?_⟩
    show (ξ j • D' j) (ξ k) = _
    rw [Derivation.smul_apply, smul_eq_mul, hD' j k]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hRE := fun j => hEigenMemR (E j) (hEigen j)
  have hMemR : ∀ (x : P.K) (m : ℕ), m ≤ G (G g) → AlgOfSize2 m (P.x ∘ T) x → φ x ∈ O' → φ x ∈ R :=
    fun x m hm hx hmem => hMemR3 _ ((EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff
      (L := AlgebraicClosure P.K) _ _ _).2 (alg_of_size_mono2 hm hx)) hmem
  have hImageBound3 : ∀ j (x : P.K) (m : ℕ), m ≤ G (G g) → AlgOfSize2 m (P.x ∘ T) x →
      IsIntegral R (E j (φ x) / φ x) :=
    fun j x m hm hx => (hRE j).2 _ ((EffectiveDerivationBounds.HasBoundedGaussianWitness.algOfSize_algebraMap_iff
      (L := AlgebraicClosure P.K) _ _ _).2 (alg_of_size_mono2 hm hx))
  set Lt := LogJacobianBounds.logJacobian2 E y with hFamily
  have hLtIntegral : IsIntegral R Lt := by
    rw [hFamily]
    unfold LogJacobianBounds.logJacobian2
    exact isIntegral_det R _ fun k j => hImageBound3 j (P.x (T k)) (G g) hg2 (hτ k)
  have hLogJacEq : LogJacobianBounds.logJacobian2 D y = φ (P.logJacobian2 (P.x ∘ T)) :=
    logJacobian_algebraMap D hD (P.x ∘ T)
  set jacobianFactor := LogJacobianBounds.logJacobian2 D ξ
  have hPhiBNe : φ (b i) ≠ 0 := (map_ne_zero φ).2 hbNeZero
  have hPhiHeightNe : φ projHeight ≠ 0 := (map_ne_zero φ).2 hProdNeZero
  set ρ := (φ (b i) * jacobianFactor ^ e)⁻¹ with hρ
  have hPhiHeightMul : φ projHeight * ρ = Lt ^ e := by
    rw [hρ, hkPowLeTwoH, map_mul, map_pow, ← hLogJacEq, hLogJacobianMul y]
    exact mul_pow_mul_inv_eq_pow _ _ _ e hPhiBNe hCoordNe
  have hRhoMem : ρ ∈ O' := by
    by_cases hψ : projHeight⁻¹ ∈ O
    · have h : ρ = φ projHeight⁻¹ * Lt ^ e := by
        rw [map_inv₀, ← hPhiHeightMul, ← mul_assoc, inv_mul_cancel₀ hPhiHeightNe, one_mul]
      rw [h]
      exact O'.mul_mem _ _ ((hOAux _).2 hψ)
        (O'.pow_mem (EffectiveDerivationBounds.UnitLogDerivative.mem_of_isIntegral3 O' R hIndepAux hLtIntegral) e)
    have hHeightMemO : projHeight ∈ O := by simpa using (O.mem_or_inv_mem projHeight⁻¹).resolve_left hψ
    have hPhiHeightMemR : φ projHeight ∈ R := hMemR projHeight _ le_rfl hAlgSize ((hOAux _).2 hHeightMemO)
    by_cases hint : IsIntegral R ρ
    · exact EffectiveDerivationBounds.UnitLogDerivative.mem_of_isIntegral3 O' R hIndepAux hint
    exfalso
    have hAlgebraic : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      is_algebraic_of_basis_or_inv_mem hTB R fun c => by
        show φ (P.x (T c)) ∈ R ∨ (φ (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (φ (P.x (T c))) with h | h
        · exact Or.inl (hMemR _ (G g) hg2 (hτ c) h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (hMemR _ (G (G g)) le_rfl (hτi c) h)
    obtain ⟨O₁, hPoleRing, hPoleOver, hPoleData, hWithin⟩ := pole P.K (AlgebraicClosure P.K) (Fin P.n) P.n (P.x ∘ T) R E
      (φ projHeight) ρ hT.1 (fg_top_intermediateField P) inferInstance hAlgebraic hRData (fun j => (hRE j).1) hPhiHeightMemR hPhiHeightNe
      (fun j => hImageBound3 j projHeight _ le_rfl hAlgSize) (by rw [hPhiHeightMul]; exact hLtIntegral.pow e) hint
    have hcont : ContainsCoords (O₁.comap φ) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact hPoleOver _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact hPoleOver _ (hMemR _ g (hg1.trans hg2) (ht j) ((hOAux _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := hLogHeightDiv _ hPoleRing hcont
    set a' := b i' * P.logJacobian2 u' ^ e with ha'
    have haNeZero : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have hPhiInvMem : φ a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ haNeZero, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have hQuotMem : φ (b i' / b i) ∈ O₁ := by
      refine hPoleOver _ (hMemR _ _ le_rfl (hquot i i') ((hOAux _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have hLogJacMem : LogJacobianBounds.logJacobian2 E (fun l => φ (u' l)) ∈ O₁ := by
      unfold LogJacobianBounds.logJacobian2
      exact det_mem_valuationSubring O₁ _ fun k j => hWithin j (u' k)
    have h1 : φ (P.logJacobian2 u') = LogJacobianBounds.logJacobian2 E (fun l => φ (u' l)) * jacobianFactor := by
      rw [← hLogJacobianMul]
      exact (logJacobian_algebraMap D hD u').symm
    have hPhiBPrimeNe : φ (b i') ≠ 0 := (map_ne_zero φ).2 (left_ne_zero_of_mul haNeZero)
    have hLogJacPowNe : LogJacobianBounds.logJacobian2 E (fun l => φ (u' l)) ^ e ≠ 0 := by
      have h2 : φ (P.logJacobian2 u' ^ e) ≠ 0 := (map_ne_zero φ).2 (right_ne_zero_of_mul haNeZero)
      rw [map_pow, h1, mul_pow] at h2
      exact left_ne_zero_of_mul h2
    have key : ρ = φ (b i' / b i) * LogJacobianBounds.logJacobian2 E (fun l => φ (u' l)) ^ e * φ a'⁻¹ := by
      rw [hρ, map_inv₀ φ a', ha', map_mul, map_pow, h1, map_div₀]
      exact inv_mul_pow_eq_rescaled_inv _ _ _ _ e hPhiBPrimeNe hLogJacPowNe
    exact hPoleData (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ hQuotMem (O₁.pow_mem hLogJacMem e)) hPhiInvMem)
  have hLogJacUNe : P.logJacobian2 u ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at hTaylorExpand
    exact hCoordNe hTaylorExpand
  have hAlgSizeU : ∀ l, AlgOfSize2 (G' g) (P.x ∘ T) (u l) := by
    intro l
    set iterBound := G (G (G g))
    have h4 : iterBound * iterBound + iterBound ≤ G^[4] g := by
      have h := hG.arithmetic_bounds_le_next_iterate (x := iterBound) (y := iterBound) (i := 3) (b := g) (Nat.le_add_left _ _)
        (Nat.le_add_left _ _)
      exact le_trans (by nlinarith) h
    have hGLeIter : G g ≤ iterBound * iterBound + iterBound := le_trans (hG.le_growth_iterate 2 (G g)) (Nat.le_add_left _ _)
    have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by have := hT.2.1; omega) (Nat.le_self_pow two_ne_zero _)
    have hq := (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (iterBound * iterBound + iterBound) (Fin P.n) (P.x ∘ T)
      (u l) hcard (fun c => alg_of_size_mono2 hGLeIter (hτ c))
      ⟨p l, 1, hp l, bounded_one, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
    exact alg_of_size_mono2 ((hG.mono h4).trans (hS.le (i := 5) (b := g) (b' := g) (by norm_num) le_rfl)) hq
  refine ⟨u, i, ⟨hAlgSizeU, hLogJacUNe⟩, ?_⟩
  have hProductNeZero : b i * P.logJacobian2 u ^ e ≠ 0 := mul_ne_zero hbNeZero (pow_ne_zero _ hLogJacUNe)
  have hRatioMem : jacobianFactor / φ (P.logJacobian2 u) ∈ O' := by
    rw [← O'.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ hTaylorExpand zero_le
  rw [Valuation.one_le_val_iff _ hProductNeZero, O.valuation_le_one_iff, ← hOAux, map_inv₀, map_mul, map_pow,
    inv_mul_pow_eq_inv_mul_div_pow _ _ jacobianFactor e hCoordNe]
  exact O'.mul_mem _ _ hRhoMem (O'.pow_mem hRatioMem e)

end ArithmeticCore.EffectiveTranscendence
