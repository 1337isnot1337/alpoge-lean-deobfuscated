/- Reading edition
Transports Fourier expansions of theta polynomials along a cyclotomic Galois automorphism
by permuting characteristics and twisting monomials with root-of-unity phases, yielding
the twisted theta derivative expansion.
-/

module
public import P.AbelianHeights.T.ThetaDerivativeFourierGaloisCriteria
public import P.AbelianHeights.T.ThetaPolynomialFourierExpansion

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private def permuteDerivativeIndex (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) :
    ThetaDerivativeIndex g M ≃ ThetaDerivativeIndex g M :=
  Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.prodCongr σ (Equiv.refl _))

private lemma characteristic_permuteIndex (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (x : ThetaDerivativeIndex g M) :
    thetaIndexCharacteristic (permuteDerivativeIndex σ x) = σ (thetaIndexCharacteristic x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma usesVariable_permuteIndex (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (x : ThetaDerivativeIndex g M) : thetaIndexUsesVariable (permuteDerivativeIndex σ x) = thetaIndexUsesVariable x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma weight_permuteIndex (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (f : Fin g → ℚ)
    (x : ThetaDerivativeIndex g M) :
    Sum.elim (fun _ => (1 : ℚ)) (fun p : ThetaCharacteristic g M × Fin g => f p.2)
        (permuteDerivativeIndex σ x) =
      Sum.elim (fun _ => (1 : ℚ)) (fun p : ThetaCharacteristic g M × Fin g => f p.2) x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma twistedThetaValues_eq (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ) (z : Fin g → ℂ)
    (x : ThetaDerivativeIndex g M) :
    twistedThetaValuesAndDerivatives M τ σ ε z x =
      ε (thetaIndexCharacteristic x) * thetaValuesAndDerivatives M τ z (permuteDerivativeIndex σ x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private def monomialTwistFactor (ε : ThetaCharacteristic g M → ℂ) (m : ThetaDerivativeIndex g M →₀ ℕ) :
    ℂ :=
  ∏ x, ε (thetaIndexCharacteristic x) ^ m x

private lemma monomialTwistFactor_eq_slot_prod (ε : ThetaCharacteristic g M → ℂ)
    (m : ThetaDerivativeIndex g M →₀ ℕ) :
    monomialTwistFactor ε m = ∏ s : ThetaMonomialSlot m, ε (thetaIndexCharacteristic s.1) := by
  rw [monomialTwistFactor, Fintype.prod_sigma]
  simp

private def twistThetaPolynomial (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (P : MvPolynomial (ThetaDerivativeIndex g M) ℂ) :
    MvPolynomial (ThetaDerivativeIndex g M) ℂ :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m) (P.coeff m * monomialTwistFactor ε m)

private lemma eval_twistThetaPolynomial (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (ε : ThetaCharacteristic g M → ℂ)
    (P : MvPolynomial (ThetaDerivativeIndex g M) ℂ) :
    eval (thetaValuesAndDerivatives M τ z) (twistThetaPolynomial σ ε P) =
      eval (twistedThetaValuesAndDerivatives M τ σ ε z) P := by
  rw [eval_eq' (twistedThetaValuesAndDerivatives M τ σ ε z), twistThetaPolynomial, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
  congr 1
  simp only [twistedThetaValues_eq, mul_pow, Finset.prod_mul_distrib, monomialTwistFactor,
    Finsupp.equivMapDomain_apply]
  congr 1
  exact Fintype.prod_equiv (permuteDerivativeIndex σ).symm _ _ fun y => by simp

private lemma fourierCoeff_eq_sum_superset (P : MvPolynomial (ThetaDerivativeIndex g M) ℂ)
    (S : Finset (ThetaDerivativeIndex g M →₀ ℕ)) (hS : P.support ⊆ S)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    thetaPolynomialFourierCoeff P A v = ∑ m ∈ S, P.coeff m * thetaMonomialFourierCoeff m A v :=
  Finset.sum_subset hS fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private lemma fourierCoeff_twistThetaPolynomial (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ε : ThetaCharacteristic g M → ℂ) (P : MvPolynomial (ThetaDerivativeIndex g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    thetaPolynomialFourierCoeff (twistThetaPolynomial σ ε P) A v =
      ∑ m ∈ P.support, P.coeff m * monomialTwistFactor ε m *
        thetaMonomialFourierCoeff (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m) A v := by
  classical
  have hinj : Function.Injective
      (Finsupp.equivMapDomain (M := ℕ) (permuteDerivativeIndex σ)) := fun m m' h => by
    exact Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (permuteDerivativeIndex σ x)
  have hcoeff : ∀ m ∈ P.support,
      (twistThetaPolynomial σ ε P).coeff (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m) =
        P.coeff m * monomialTwistFactor ε m := by
    intro m hm
    rw [twistThetaPolynomial, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd hm h)]
    simp
  have hsupp : (twistThetaPolynomial σ ε P).support ⊆
      P.support.image (Finsupp.equivMapDomain (permuteDerivativeIndex σ)) := by
    intro m' hm'
    rw [mem_support_iff] at hm'
    by_contra h
    apply hm'
    rw [twistThetaPolynomial, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd (Finset.mem_image.mpr ⟨m, hm, h'⟩) h
  rw [fourierCoeff_eq_sum_superset _ _ hsupp, Finset.sum_image fun m _ m' _ h => hinj h]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoeff m hm]

private lemma finite_frequency_fiber (hM : 0 < M) (m : ThetaDerivativeIndex g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    {n : ThetaMonomialSlot m → Fin g → ℤ | monomialQuadraticFrequency n = A}.Finite := by
  refine (Set.Finite.pi fun _ => Set.Finite.pi fun j =>
    Set.finite_Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro s j
  have hsq : shiftedSlotFrequency n s j * shiftedSlotFrequency n s j ≤ A j j := by
    rw [← hn, monomialQuadraticFrequency, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun s => shiftedSlotFrequency n s j * shiftedSlotFrequency n s j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s)
  have hshift : shiftedSlotFrequency n s j =
      (n s j : ℚ) + (((thetaIndexCharacteristic s.1).1 j : ℕ) : ℚ) / M := rfl
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : (0 : ℚ) ≤ (((thetaIndexCharacteristic s.1).1 j : ℕ) : ℚ) / M := by positivity
  have hFracLeOne : (((thetaIndexCharacteristic s.1).1 j : ℕ) : ℚ) / M ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast ((thetaIndexCharacteristic s.1).1 j).isLt.le
  have hc := Int.le_ceil (A j j)
  have h1 : ((n s j : ℤ) : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (shiftedSlotFrequency n s j - 1)]
  have h2 : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ ((n s j : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (shiftedSlotFrequency n s j + 1)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

private def slotEquivOfPermute (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (m : ThetaDerivativeIndex g M →₀ ℕ) :
    ThetaMonomialSlot (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m) ≃ ThetaMonomialSlot m :=
  Equiv.sigmaCongrLeft (β := fun x => Fin (m x)) (permuteDerivativeIndex σ).symm

private lemma sum_slots_permute {X : Type*} [AddCommMonoid X]
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (m : ThetaDerivativeIndex g M →₀ ℕ)
    (n : ThetaMonomialSlot m → Fin g → ℤ) (f : ThetaDerivativeIndex g M → (Fin g → ℤ) → X) :
    ∑ s : ThetaMonomialSlot (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m), f s.1 (n (slotEquivOfPermute σ m s)) =
      ∑ s : ThetaMonomialSlot m, f (permuteDerivativeIndex σ s.1) (n s) :=
  Fintype.sum_equiv (slotEquivOfPermute σ m) _ _ fun s => by
    show f s.1 _ = f (permuteDerivativeIndex σ ((permuteDerivativeIndex σ).symm s.1)) _
    rw [Equiv.apply_symm_apply]

private lemma slot_fst_permute (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (m : ThetaDerivativeIndex g M →₀ ℕ) (s : ThetaMonomialSlot (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m)) :
    s.1 = permuteDerivativeIndex σ (slotEquivOfPermute σ m s).1 :=
  ((permuteDerivativeIndex σ).apply_symm_apply s.1).symm

private lemma shiftedFrequency_permute (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (hσ1 : ∀ c, (σ c).1 = c.1) (m : ThetaDerivativeIndex g M →₀ ℕ) (n : ThetaMonomialSlot m → Fin g → ℤ)
    (s : ThetaMonomialSlot (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m)) :
    shiftedSlotFrequency (fun s => n (slotEquivOfPermute σ m s)) s = shiftedSlotFrequency n (slotEquivOfPermute σ m s) := by
  funext j
  simp only [shiftedSlotFrequency]
  rw [slot_fst_permute σ m s, characteristic_permuteIndex, hσ1]

private lemma exp_rational_eq_root_pow (k : ℕ) (x : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k * x / (M ^ 2 : ℕ) : ℚ)) : ℂ)) =
      rootOfUnityLevelSq M k ^ x := by
  rw [rootOfUnityLevelSq, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma galois_phase_split (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k) (hM : 0 < M) (n : ℤ) (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * ((k * b / M : ℕ) : ℂ) / M)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℚ) + (a : ℚ) / M) * ((k * b % M : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      φ (Complex.exp (2 * Real.pi * Complex.I *
        ((((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) : ℂ))) := by
  have hMNeQ : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : (((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) =
      (((1 : ℕ) : ℚ) * ((n * M + a) * b : ℤ) / (M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hx, exp_rational_eq_root_pow, map_zpow₀, hφ, ← exp_rational_eq_root_pow,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hdm := Nat.mod_add_div (k * b) M
  generalize k * b % M = r at hdm ⊢
  generalize k * b / M = q at hdm ⊢
  have hr : (r : ℂ) = k * b - M * q := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hdm
  refine ⟨-(n * q), ?_⟩
  push_cast
  rw [hr]
  have hMNeC : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

private lemma twistFactor_mul_phase_eq_galois (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (hσ : ∀ c, σ c = scaleCharacteristic hM k c)
    (m : ThetaDerivativeIndex g M →₀ ℕ) (n : ThetaMonomialSlot m → Fin g → ℤ) :
    monomialTwistFactor (galoisTwistPhase M k) m * monomialCharacteristicPhase (fun s => n (slotEquivOfPermute σ m s)) =
      φ (monomialCharacteristicPhase n) := by
  have hChange := sum_slots_permute σ m n fun x t => ∑ j,
    ((t j : ℚ) + (((thetaIndexCharacteristic x).1 j : ℕ) : ℚ) / M) *
      (((thetaIndexCharacteristic x).2 j : ℕ) : ℚ) / M
  simp only [monomialCharacteristicPhase, shiftedSlotFrequency]
  rw [hChange, monomialTwistFactor_eq_slot_prod]
  simp only [characteristic_permuteIndex, hσ, scaleCharacteristic, galoisTwistPhase, Rat.cast_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  exact galois_phase_split φ k hφ hM (n s j) _ _

private lemma twistFactor_mul_coeff_eq_galois (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (rootOfUnityLevelSq M 1) = rootOfUnityLevelSq M k)
    (σ : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (hσ : ∀ c, σ c = scaleCharacteristic hM k c)
    (m : ThetaDerivativeIndex g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    monomialTwistFactor (galoisTwistPhase M k) m *
        thetaMonomialFourierCoeff (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m) A v =
      φ (thetaMonomialFourierCoeff m A v) := by
  have hσ1 : ∀ x : ThetaDerivativeIndex g M,
      (thetaIndexCharacteristic (permuteDerivativeIndex σ x)).1 = (thetaIndexCharacteristic x).1 := by
    intro x
    rw [characteristic_permuteIndex, hσ]
    rfl
  have hSigmaFst : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  have hSumInvariant : ∀ n : ThetaMonomialSlot m → Fin g → ℤ,
      monomialQuadraticFrequency (fun s => n (slotEquivOfPermute σ m s)) = monomialQuadraticFrequency n := by
    intro n
    simp only [monomialQuadraticFrequency, shiftedFrequency_permute σ hSigmaFst m n]
    exact Equiv.sum_comp (slotEquivOfPermute σ m)
      (fun s => Matrix.of fun j l => shiftedSlotFrequency n s j * shiftedSlotFrequency n s l)
  have hz : ∀ n : ThetaMonomialSlot m → Fin g → ℤ,
      monomialLinearFrequency (fun s => n (slotEquivOfPermute σ m s)) = monomialLinearFrequency n := by
    intro n
    have hMapDomain : ∀ s : ThetaMonomialSlot (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m),
        thetaIndexUsesVariable s.1 = thetaIndexUsesVariable (slotEquivOfPermute σ m s).1 := fun s => by
      rw [slot_fst_permute σ m s, usesVariable_permuteIndex]
    simp only [monomialLinearFrequency, shiftedFrequency_permute σ hSigmaFst m n, hMapDomain]
    exact Equiv.sum_comp (slotEquivOfPermute σ m)
      (fun s => if thetaIndexUsesVariable s.1 then shiftedSlotFrequency n s else 0)
  have hw : ∀ n : ThetaMonomialSlot m → Fin g → ℤ,
      monomialDerivativeWeight (fun s => n (slotEquivOfPermute σ m s)) = monomialDerivativeWeight n := by
    intro n
    unfold monomialDerivativeWeight
    refine Fintype.prod_equiv (slotEquivOfPermute σ m) _ _ fun s => ?_
    rw [shiftedFrequency_permute σ hSigmaFst m n s]
    conv_lhs => rw [slot_fst_permute σ m s]
    exact weight_permuteIndex σ (shiftedSlotFrequency n (slotEquivOfPermute σ m s)) _
  let E : {n : ThetaMonomialSlot m → Fin g → ℤ // monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v} ≃
      {n : ThetaMonomialSlot (Finsupp.equivMapDomain (permuteDerivativeIndex σ) m) → Fin g → ℤ //
        monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (slotEquivOfPermute σ m).symm (Equiv.refl _)) fun n => by
      show _ ↔ monomialQuadraticFrequency (fun s => n (slotEquivOfPermute σ m s)) = A ∧
        monomialLinearFrequency (fun s => n (slotEquivOfPermute σ m s)) = v
      rw [hSumInvariant, hz]
  have : Finite {n : ThetaMonomialSlot m → Fin g → ℤ //
      monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v} :=
    ((finite_frequency_fiber hM m A).subset fun n hn => hn.1).to_subtype
  let := Fintype.ofFinite {n : ThetaMonomialSlot m → Fin g → ℤ //
      monomialQuadraticFrequency n = A ∧ monomialLinearFrequency n = v}
  unfold thetaMonomialFourierCoeff
  rw [← Equiv.tsum_eq E (fun n => (monomialDerivativeWeight n.1 : ℂ) * monomialCharacteristicPhase n.1), tsum_fintype,
    tsum_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : (E n).1 = fun s => n.1 (slotEquivOfPermute σ m s) := rfl
  rw [map_mul, map_ratCast, hE, hw, ← twistFactor_mul_phase_eq_galois hM φ k hφ σ hσ m n.1]
  ring

private theorem twisted_expansion_of_expansion (hM : 0 < M)
    (h : thetaDerivativeFourierExpansion g M) : twistedThetaDerivativeExpansion g M hM := by
  intro φ k _ hφ σ hσ Q τ' z hτ
  have hs := (h hM (twistThetaPolynomial σ (galoisTwistPhase M k) (Q.map (φ : ℂ →+* ℂ))) τ' z hτ).2
  rw [eval_twistThetaPolynomial] at hs
  have hc : ∀ shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      thetaPolynomialFourierCoeff (twistThetaPolynomial σ (galoisTwistPhase M k) (Q.map (φ : ℂ →+* ℂ))) shiftPair3.1 shiftPair3.2 =
        φ (thetaPolynomialFourierCoeff Q shiftPair3.1 shiftPair3.2) := by
    intro shiftPair3
    rw [fourierCoeff_twistThetaPolynomial,
      support_map_of_injective _ (φ : ℂ →+* ℂ).injective, thetaPolynomialFourierCoeff, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, map_mul, mul_assoc, twistFactor_mul_coeff_eq_galois hM φ k hφ σ hσ]
    rfl
  simp only [hc] at hs
  exact hs

theorem twisted_theta_derivative_expansion (g M : ℕ) (hM : 0 < M) :
    twistedThetaDerivativeExpansion g M hM :=
  twisted_expansion_of_expansion hM hasSum_theta_polynomial_fourier

end ArithmeticCore.AbelianHeights2
