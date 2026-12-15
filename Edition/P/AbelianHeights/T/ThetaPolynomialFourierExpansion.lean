/- Reading edition
Expands polynomials in theta constants, values and normalized derivatives into absolutely
convergent Fourier series by multiplying lattice sums and grouping terms with equal
rational frequencies.
-/

module
public import P.AbelianHeights.T.ThetaDerivativeFourierGaloisCriteria
public import P.AbelianHeights.T.ThetaSeriesSummability

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

variable {g M : ℕ}

private def shiftedLatticeRat (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : Fin g → ℚ :=
  fun j => (n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M

private def characteristicPhase2 (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ((∑ j, shiftedLatticeRat c n j * ((c.2 j : ℕ) : ℚ) / M : ℚ) : ℂ))

private def thetaCoordinateTerm (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (x : ThetaDerivativeIndex g M)
    (n : Fin g → ℤ) : ℂ :=
  ((Sum.elim (fun _ => (1 : ℚ))
      (fun p : ThetaCharacteristic g M × Fin g => shiftedLatticeRat (thetaIndexCharacteristic x) n p.2) x : ℚ) :
      ℂ) *
    characteristicPhase2 (thetaIndexCharacteristic x) n *
    expCharacter (Matrix.of fun j k =>
        shiftedLatticeRat (thetaIndexCharacteristic x) n j * shiftedLatticeRat (thetaIndexCharacteristic x) n k)
      (if thetaIndexUsesVariable x then shiftedLatticeRat (thetaIndexCharacteristic x) n else 0) τ z

private theorem prod_fourier_exp {ι : Type} (t : Finset ι)
    (A : ι → Matrix (Fin g) (Fin g) ℚ) (v : ι → Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) :
    ∏ s ∈ t, expCharacter (A s) (v s) τ z =
      expCharacter (∑ s ∈ t, A s) (∑ s ∈ t, v s) τ z := by
  simp only [expCharacter, ← Complex.exp_sum]
  congr 1
  simp only [Matrix.sum_apply, Finset.sum_apply, Rat.cast_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]

private theorem prod_theta_coordinate_term (m : ThetaDerivativeIndex g M →₀ ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (n : ThetaMonomialSlot m → Fin g → ℤ) :
    ∏ s, thetaCoordinateTerm τ z s.1 (n s) =
      (monomialDerivativeWeight n : ℂ) * monomialCharacteristicPhase n *
        expCharacter (monomialQuadraticFrequency n) (monomialLinearFrequency n) τ z := by
  simp only [thetaCoordinateTerm, Finset.prod_mul_distrib]
  rw [prod_fourier_exp]
  congr 2
  · rw [monomialDerivativeWeight, Rat.cast_prod]
    rfl
  · simp only [monomialCharacteristicPhase, characteristicPhase2, ← Complex.exp_sum, ← Finset.mul_sum]
    congr 2
    push_cast
    rfl

private theorem eval_monomial_eq_prod_occurrences (x : ThetaDerivativeIndex g M → ℂ) (m : ThetaDerivativeIndex g M →₀ ℕ) :
    eval x (monomial m 1) = ∏ s : ThetaMonomialSlot m, x s.1 := by
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma]
  simp [Finset.prod_const]

private theorem summable_norm_and_has_sum_fin_prod {X : Type} (k : ℕ) :
    ∀ (f : Fin k → X → ℂ) (a : Fin k → ℂ), (∀ i, Summable fun x => ‖f i x‖) →
      (∀ i, HasSum (f i) (a i)) →
      Summable (fun n : Fin k → X => ‖∏ i, f i (n i)‖) ∧
        HasSum (fun n : Fin k → X => ∏ i, f i (n i)) (∏ i, a i) := by
  induction k with
  | zero =>
    intro f a _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    exact ⟨Summable.of_finite, by simp⟩
  | succ k ih =>
    intro f a hs ha
    obtain ⟨hs', ha'⟩ := ih (fun i => f i.succ) (fun i => a i.succ)
      (fun i => hs i.succ) (fun i => ha i.succ)
    set G : (Fin k → X) → ℂ := fun n => ∏ i, f i.succ (n i) with hG
    have he : ∀ p : X × (Fin k → X),
        ∏ i, f i (Fin.consEquiv (fun _ => X) p i) = f 0 p.1 * G p.2 := by
      intro p
      rw [Fin.prod_univ_succ]
      rfl
    have hsn : Summable fun p : X × (Fin k → X) => ‖f 0 p.1 * G p.2‖ := (hs 0).mul_norm hs'
    have hm : HasSum (fun p : X × (Fin k → X) => f 0 p.1 * G p.2)
        (a 0 * ∏ i : Fin k, a i.succ) := by
      rw [← (ha 0).tsum_eq, ← ha'.tsum_eq, tsum_mul_tsum_of_summable_norm (hs 0) hs']
      exact hsn.of_norm.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv fun _ => X).summable_iff]
      exact hsn.congr fun p => by simp only [Function.comp_apply, he]
    · rw [← (Fin.consEquiv fun _ => X).hasSum_iff, Fin.prod_univ_succ]
      exact hm.congr_fun fun p => by simp only [Function.comp_apply, he]

private theorem summable_norm_and_has_sum_fintype_prod {ι X : Type} [Fintype ι] (f : ι → X → ℂ) (a : ι → ℂ)
    (hs : ∀ i, Summable fun x => ‖f i x‖) (ha : ∀ i, HasSum (f i) (a i)) :
    Summable (fun n : ι → X => ‖∏ i, f i (n i)‖) ∧
      HasSum (fun n : ι → X => ∏ i, f i (n i)) (∏ i, a i) := by
  let e := Fintype.equivFin ι
  obtain ⟨hs', ha'⟩ := summable_norm_and_has_sum_fin_prod (Fintype.card ι) (fun j => f (e.symm j))
    (fun j => a (e.symm j)) (fun j => hs _) (fun j => ha _)
  let φ : (Fin (Fintype.card ι) → X) ≃ (ι → X) := (e.arrowCongr (Equiv.refl X)).symm
  have hφ : ∀ p, ∏ i, f i (φ p i) = ∏ j, f (e.symm j) (p j) := by
    intro p
    exact Fintype.prod_equiv e _ _ fun i => by simp [φ, Equiv.arrowCongr]
  refine ⟨?_, ?_⟩
  · rw [← φ.summable_iff]
    exact hs'.congr fun p => by simp only [Function.comp_apply, hφ]
  · rw [← φ.hasSum_iff, ← Fintype.prod_equiv e.symm (fun j => a (e.symm j)) a fun _ => rfl]
    exact ha'.congr_fun fun p => by simp only [Function.comp_apply, hφ]

private theorem hasSum_group_by_frequency {X Y : Type} (F c : X → ℂ) (E : Y → ℂ) (fr : X → Y)
    (hF : ∀ x, F x = c x * E (fr x)) (hs : Summable fun x => ‖F x‖) {a : ℂ} (ha : HasSum F a) :
    Summable (fun y => ‖(∑' x : {x // fr x = y}, c x) * E y‖) ∧
      HasSum (fun y => (∑' x : {x // fr x = y}, c x) * E y) a := by
  let e := Equiv.sigmaFiberEquiv fr
  have hFiberSumMul : ∀ y, (∑' x : {x // fr x = y}, c x) * E y = ∑' x : {x // fr x = y}, F x := by
    intro y
    rw [← tsum_mul_right]
    exact tsum_congr fun x => by rw [hF, x.2]
  have hsF : Summable fun p => F (e p) := e.summable_iff.mpr hs.of_norm
  have hsN : Summable fun p => ‖F (e p)‖ := e.summable_iff.mpr hs
  refine ⟨?_, ?_⟩
  · have hN := (e.hasSum_iff.mpr hs.hasSum).sigma fun y => (hsN.sigma_factor y).hasSum
    refine hN.summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun y => ?_
    rw [hFiberSumMul]
    exact norm_tsum_le_tsum_norm (hsN.sigma_factor y)
  · have hA := (e.hasSum_iff.mpr ha).sigma fun y => (hsF.sigma_factor y).hasSum
    refine hA.congr_fun fun y => ?_
    rw [hFiberSumMul]
    rfl

private def shiftedLatticeReal (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : Fin g → ℝ :=
  fun j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M

private def thetaCharacteristicTerm (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : ThetaCharacteristic g M)
    (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / M
  Complex.exp (Real.pi * Complex.I * dotProduct u (Matrix.mulVec τ u) +
    2 * Real.pi * Complex.I * dotProduct u fun j => w j + ((c.2 j : ℕ) : ℂ) / M)

private theorem fourier_exp_outer_eq_theta_term (q : Fin g → ℚ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (w : Fin g → ℂ) :
    expCharacter (Matrix.of fun j k => q j * q k) q τ w =
      thetaExpTerm τ w (fun j => (q j : ℝ)) := by
  simp only [expCharacter, thetaExpTerm, dotProduct, Matrix.mulVec, Matrix.of_apply,
    Complex.ofReal_ratCast, Rat.cast_mul]
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem fourier_exp_zero_frequency_vec (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    expCharacter A 0 τ z = expCharacter A v τ 0 := by
  simp [expCharacter]

private theorem phase_mul_fourier_exp (c : ThetaCharacteristic g M) (n : Fin g → ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) :
    characteristicPhase2 c n * expCharacter (Matrix.of fun j k => shiftedLatticeRat c n j * shiftedLatticeRat c n k)
      (shiftedLatticeRat c n) τ w = thetaCharacteristicTerm τ w c n := by
  simp only [characteristicPhase2, expCharacter, thetaCharacteristicTerm, ← Complex.exp_add, dotProduct,
    Matrix.mulVec, Matrix.of_apply]
  congr 1
  push_cast [shiftedLatticeRat]
  have h1 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) *
      ∑ y, τ x y * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) =
      ∑ x, ∑ y, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((n y : ℂ) + ((c.1 y : ℕ) : ℂ) / M) *
        τ x y :=
    Finset.sum_congr rfl fun x _ => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
  have h2 : ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * (w x + ((c.2 x : ℕ) : ℂ) / M) =
      ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * ((c.2 x : ℕ) : ℂ) / M +
        ∑ x, ((n x : ℂ) + ((c.1 x : ℕ) : ℂ) / M) * w x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  ring

private theorem norm_characteristic_phase (c : ThetaCharacteristic g M) (n : Fin g → ℤ) : ‖characteristicPhase2 c n‖ = 1 := by
  rw [characteristicPhase2, Complex.norm_exp]
  simp

private theorem norm_theta_characteristic_term (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ)
    (c : ThetaCharacteristic g M) (n : Fin g → ℤ) :
    ‖thetaCharacteristicTerm τ w c n‖ = ‖thetaExpTerm τ w (shiftedLatticeReal c n)‖ := by
  rw [← phase_mul_fourier_exp, norm_mul, norm_characteristic_phase, one_mul, fourier_exp_outer_eq_theta_term]
  congr 3
  funext j
  simp [shiftedLatticeRat, shiftedLatticeReal]

private theorem summable_norm_weighted_theta_term {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (s : Multiset (Fin g)) (w : Fin g → ℂ) (c : ThetaCharacteristic g M) :
    Summable fun n => ‖multisetMonomial s (shiftedLatticeReal c n) * thetaCharacteristicTerm τ w c n‖ := by
  refine (summable_norm_weighted_term s hτ (fun j => ((c.1 j : ℕ) : ℝ) / M) w).congr fun n => ?_
  rw [norm_mul, norm_mul, norm_theta_characteristic_term]
  rfl

section

open Matrix Real

private def dotCLM (u : Fin g → ℂ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  ∑ j, u j • ContinuousLinearMap.proj j

private lemma dotCLM_apply (u v : Fin g → ℂ) : dotCLM u v = u ⬝ᵥ v := by
  simp [dotCLM, dotProduct]

private lemma norm_dotCLM_le (u : Fin g → ℂ) : ‖dotCLM u‖ ≤ ∑ j, ‖u j‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  rw [dotCLM_apply, dotProduct, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)

private def thetaTerm5 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  Complex.exp (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j))

private lemma re_theta_exponent2 (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ) (z : Fin g → ℂ) :
    (π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
      2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ fun j => z j + b j)).re =
      -π * (u ⬝ᵥ τ.map Complex.im *ᵥ u) - 2 * π * ∑ j, u j * (z j).im := by
  simp [dotProduct, mulVec, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Finset.mul_sum]
  ring

private lemma norm_theta_term_le (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaTerm5 τ u b z‖ ≤
      Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) := by
  rw [thetaTerm5, Complex.norm_exp, re_theta_exponent2]
  refine Real.exp_le_exp.mpr ?_
  have hValLe7 : ∀ j, -(u j * (z j).im) ≤ R * |u j| := fun j => by
    calc -(u j * (z j).im) ≤ |u j * (z j).im| := neg_le_abs _
      _ = |u j| * |(z j).im| := abs_mul _ _
      _ ≤ |u j| * R := mul_le_mul_of_nonneg_left (hz j) (abs_nonneg _)
      _ = R * |u j| := mul_comm _ _
  have h1 : -∑ j, u j * (z j).im ≤ R * ∑ j, |u j| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => hValLe7 j
  have h3 := mul_le_mul_of_nonneg_left (hq u) pi_pos.le
  nlinarith [pi_pos]

private lemma has_fderiv_at_theta_term (τ : Matrix (Fin g) (Fin g) ℂ) (u b : Fin g → ℝ)
    (z : Fin g → ℂ) :
    HasFDerivAt (thetaTerm5 τ u b)
      (thetaTerm5 τ u b z • ((2 * π * Complex.I) • dotCLM fun j => (u j : ℂ))) z := by
  have he : thetaTerm5 τ u b = fun x => Complex.exp ((π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
      τ *ᵥ fun j => (u j : ℂ)) + 2 * π * Complex.I * ((fun j => (u j : ℂ)) ⬝ᵥ
        fun j => (b j : ℂ))) + ((2 * π * Complex.I) • dotCLM fun j => (u j : ℂ)) x) := by
    funext x
    simp only [thetaTerm5, _root_.smul_apply, dotCLM_apply, smul_eq_mul,
      dotProduct, mul_add, Finset.sum_add_distrib]
    ring_nf
  rw [he]
  exact (((2 * π * Complex.I) • dotCLM fun j => (u j : ℂ)).hasFDerivAt.const_add _).cexp

private lemma abs_coord_le_exp_sum_abs (u : Fin g → ℝ) (j : Fin g) : |u j| ≤ Real.exp (∑ k, |u k|) := by
  have := Finset.single_le_sum (f := fun k => |u k|) (fun k _ => abs_nonneg _) (Finset.mem_univ j)
  linarith [Real.add_one_le_exp (∑ k, |u k|)]

private lemma norm_theta_term_derivative_le (τ : Matrix (Fin g) (Fin g) ℂ) {lam R : ℝ}
    (hq : ∀ x : Fin g → ℝ, lam * ∑ j, x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x)
    (u b : Fin g → ℝ) (z : Fin g → ℂ) (hz : ∀ j, |(z j).im| ≤ R) :
    ‖thetaTerm5 τ u b z • ((2 * π * Complex.I) • dotCLM fun j => (u j : ℂ))‖ ≤
      2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
  have hT := norm_theta_term_le τ hq u b z hz
  have hL : ‖dotCLM fun j => (u j : ℂ)‖ ≤ Real.exp (∑ j, |u j|) := by
    refine (norm_dotCLM_le _).trans ?_
    simp only [Complex.norm_real, Real.norm_eq_abs]
    linarith [Real.add_one_le_exp (∑ j, |u j|)]
  have h2π : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    simp [abs_of_pos pi_pos]
  rw [norm_smul, norm_smul, h2π]
  calc ‖thetaTerm5 τ u b z‖ * (2 * π * ‖dotCLM fun j => (u j : ℂ)‖)
      ≤ Real.exp (-(π * lam) * ∑ j, u j ^ 2 + 2 * π * R * ∑ j, |u j|) *
          (2 * π * Real.exp (∑ j, |u j|)) := by
        gcongr
    _ = 2 * π * Real.exp (-(π * lam) * ∑ j, u j ^ 2 + (2 * π * R + 1) * ∑ j, |u j|) := by
        rw [mul_left_comm, ← Real.exp_add]
        ring_nf

private theorem hasSum_normalized_theta_deriv {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ)
    (z : Fin g → ℂ)
    (c : ThetaCharacteristic g M) (j : Fin g) :
    Summable (fun n : Fin g → ℤ => ‖((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M))‖) ∧
      HasSum (fun n : Fin g → ℤ => ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) *
        Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => z j + ((c.2 j : ℕ) : ℂ) / M)))
        (normalizedThetaDerivative2 M τ z c j) := by
  obtain ⟨lam, hLamPos, hq⟩ := sourceSiegel.exists_coercive_bound hτ
  let shift : Fin g → ℝ := fun j => ((c.2 j : ℕ) : ℝ) / M
  let idx : (Fin g → ℤ) → Fin g → ℝ := fun n j => (n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M
  have hValLe7 : ∀ n w, Complex.exp (π * Complex.I * ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
          τ *ᵥ fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) + 2 * π * Complex.I *
          ((fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) ⬝ᵥ
            fun j => w j + ((c.2 j : ℕ) : ℂ) / M)) = thetaTerm5 τ (idx n) shift w := by
    intro n w
    simp only [thetaTerm5, idx, shift]
    push_cast
    rfl
  have hIdxCast : ∀ n : Fin g → ℤ, ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) = (idx n j : ℂ) := by
    intro n
    simp only [idx]
    push_cast
    rfl
  simp only [hValLe7, hIdxCast]
  have hθ : (fun w => thetaSeries M τ w c) =
      fun w => ∑' n, thetaTerm5 τ (idx n) shift w := by
    funext w
    rw [thetaSeries]
    exact tsum_congr fun n => hValLe7 n w
  obtain ⟨R, hREq⟩ : ∃ R : ℝ, R = ‖z‖ + 1 := ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hREq]; positivity
  have hExpSummable : Summable fun n : Fin g → ℤ =>
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    refine (summable_poly_gaussian 0 (mul_pos pi_pos hLamPos) one_ne_zero (2 * π * R + 1)
      fun j => ((c.1 j : ℕ) : ℝ) / M).congr fun n => ?_
    simp only [Multiset.map_zero, Multiset.prod_zero, one_mul, idx]
    congr 3 <;> exact Finset.sum_congr rfl fun j _ => by ring_nf
  have hball : ∀ x ∈ Metric.ball z 1, ∀ j, |(x j).im| ≤ R := by
    intro x hx j
    rw [Metric.mem_ball, dist_eq_norm] at hx
    calc |(x j).im| ≤ ‖x j‖ := Complex.abs_im_le_norm _
      _ ≤ ‖x‖ := norm_le_pi_norm x j
      _ ≤ ‖z‖ + ‖x - z‖ := norm_le_norm_add_norm_sub' x z
      _ ≤ R := by rw [hREq]; linarith
  have hz : z ∈ Metric.ball z 1 := Metric.mem_ball_self one_pos
  have hnorm : ∀ n, ‖thetaTerm5 τ (idx n) shift z‖ ≤
      Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
    intro n
    refine (norm_theta_term_le τ hq (idx n) shift z (hball z hz)).trans ?_
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ ∑ j, |idx n j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    nlinarith
  have hTermSummable : Summable fun n => thetaTerm5 τ (idx n) shift z :=
    (hExpSummable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm).of_norm
  have hD := hasFDerivAt_tsum_of_isPreconnected (hExpSummable.mul_left (2 * π)) Metric.isOpen_ball
    (convex_ball z 1).isPreconnected
    (fun n x _ => has_fderiv_at_theta_term τ (idx n) shift x)
    (fun n x hx => norm_theta_term_derivative_le τ hq _ _ x (hball x hx)) hz hTermSummable hz
  have hSmulSummable : Summable fun n =>
      thetaTerm5 τ (idx n) shift z •
        ((2 * π * Complex.I) • dotCLM fun j => (idx n j : ℂ)) :=
    Summable.of_norm_bounded (hExpSummable.mul_left (2 * π))
      fun n => norm_theta_term_derivative_le τ hq _ _ z (hball z hz)
  have hA := (hSmulSummable.hasSum.mapL (ContinuousLinearMap.apply ℂ ℂ (Pi.single j 1))).div_const
    (2 * π * Complex.I)
  have hTwoPiINeZero : (2 * π * Complex.I : ℂ) ≠ 0 := by simp [pi_ne_zero]
  refine ⟨?_, ?_⟩
  · refine (hExpSummable.mul_left 1).of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, one_mul]
    calc |idx n j| * ‖thetaTerm5 τ (idx n) shift z‖
        ≤ Real.exp (∑ k, |idx n k|) *
          Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + 2 * π * R * ∑ j, |idx n j|) :=
          mul_le_mul (abs_coord_le_exp_sum_abs _ j) (norm_theta_term_le τ hq _ _ z (hball z hz))
            (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (-(π * lam) * ∑ j, idx n j ^ 2 + (2 * π * R + 1) * ∑ j, |idx n j|) := by
          rw [← Real.exp_add]
          ring_nf
  · rw [normalizedThetaDerivative2, hθ, hD.fderiv]
    refine hA.congr_fun fun n => ?_
    simp only [ContinuousLinearMap.apply_apply, _root_.smul_apply, smul_eq_mul,
      dotCLM_apply, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    field_simp

end

private theorem hasSum_theta_coordinate_term {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (z : Fin g → ℂ)
    (x : ThetaDerivativeIndex g M) :
    Summable (fun n => ‖thetaCoordinateTerm τ z x n‖) ∧ HasSum (thetaCoordinateTerm τ z x) (thetaValuesAndDerivatives M τ z x) := by
  rcases x with (c | c) | ⟨c, j⟩
  · have ht : ∀ n, thetaCoordinateTerm τ z (Sum.inl (Sum.inl c)) n = thetaCharacteristicTerm τ 0 c n := by
      intro n
      simp only [thetaCoordinateTerm, thetaIndexUsesVariable, thetaIndexCharacteristic, Sum.elim_inl, id_eq,
        Rat.cast_one, one_mul, Bool.false_eq_true, ite_false]
      rw [fourier_exp_zero_frequency_vec _ (shiftedLatticeRat c n), phase_mul_fourier_exp]
    have hs : Summable fun n => ‖thetaCharacteristicTerm τ 0 c n‖ := by
      simpa [multisetMonomial] using summable_norm_weighted_theta_term hτ 0 0 c
    have hWitness : thetaValuesAndDerivatives M τ z (Sum.inl (Sum.inl c)) = ∑' n, thetaCharacteristicTerm τ 0 c n := rfl
    rw [hWitness, show thetaCoordinateTerm τ z (Sum.inl (Sum.inl c)) = thetaCharacteristicTerm τ 0 c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, thetaCoordinateTerm τ z (Sum.inl (Sum.inr c)) n = thetaCharacteristicTerm τ z c n := by
      intro n
      simp only [thetaCoordinateTerm, thetaIndexUsesVariable, thetaIndexCharacteristic, Sum.elim_inl, Sum.elim_inr,
        id_eq, Rat.cast_one, one_mul, ite_true]
      rw [phase_mul_fourier_exp]
    have hs : Summable fun n => ‖thetaCharacteristicTerm τ z c n‖ := by
      simpa [multisetMonomial] using summable_norm_weighted_theta_term hτ 0 z c
    have hWitness : thetaValuesAndDerivatives M τ z (Sum.inl (Sum.inr c)) = ∑' n, thetaCharacteristicTerm τ z c n := rfl
    rw [hWitness, show thetaCoordinateTerm τ z (Sum.inl (Sum.inr c)) = thetaCharacteristicTerm τ z c from funext ht]
    exact ⟨hs, hs.of_norm.hasSum⟩
  · have ht : ∀ n, thetaCoordinateTerm τ z (Sum.inr (c, j)) n =
        ((n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M) * thetaCharacteristicTerm τ z c n := by
      intro n
      simp only [thetaCoordinateTerm, thetaIndexUsesVariable, thetaIndexCharacteristic, Sum.elim_inr, ite_true]
      rw [mul_assoc, phase_mul_fourier_exp]
      congr 1
      push_cast [shiftedLatticeRat]
      rfl
    obtain ⟨h1, h2⟩ := hasSum_normalized_theta_deriv hτ z c j
    show _ ∧ HasSum _ (normalizedThetaDerivative2 M τ z c j)
    refine ⟨h1.congr fun n => ?_, h2.congr_fun fun n => ?_⟩
    · rw [ht]
      rfl
    · rw [ht]
      rfl

private theorem hasSum_theta_monomial_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (z : Fin g → ℂ)
    (m : ThetaDerivativeIndex g M →₀ ℕ) :
    Summable (fun n : ThetaMonomialSlot m → Fin g → ℤ =>
        ‖(monomialDerivativeWeight n : ℂ) * monomialCharacteristicPhase n *
          expCharacter (monomialQuadraticFrequency n) (monomialLinearFrequency n) τ z‖) ∧
      HasSum (fun n : ThetaMonomialSlot m → Fin g → ℤ =>
          (monomialDerivativeWeight n : ℂ) * monomialCharacteristicPhase n *
            expCharacter (monomialQuadraticFrequency n) (monomialLinearFrequency n) τ z)
        (eval (thetaValuesAndDerivatives M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := summable_norm_and_has_sum_fintype_prod (fun s : ThetaMonomialSlot m => thetaCoordinateTerm τ z s.1)
    (fun s => thetaValuesAndDerivatives M τ z s.1) (fun s => (hasSum_theta_coordinate_term hτ z s.1).1)
    (fun s => (hasSum_theta_coordinate_term hτ z s.1).2)
  rw [eval_monomial_eq_prod_occurrences]
  simp only [prod_theta_coordinate_term] at hs ha
  exact ⟨hs, ha⟩

private theorem hasSum_theta_monomial_fourier {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : sourceSiegel τ) (z : Fin g → ℂ)
    (m : ThetaDerivativeIndex g M →₀ ℕ) :
    Summable (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
        ‖thetaMonomialFourierCoeff m shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z‖) ∧
      HasSum (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) =>
          thetaMonomialFourierCoeff m shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z)
        (eval (thetaValuesAndDerivatives M τ z) (monomial m 1)) := by
  obtain ⟨hs, ha⟩ := hasSum_theta_monomial_lattice hτ z m
  have hc : ∀ shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ), thetaMonomialFourierCoeff m shiftPair3.1 shiftPair3.2 =
      ∑' n : {n : ThetaMonomialSlot m → Fin g → ℤ // (monomialQuadraticFrequency n, monomialLinearFrequency n) = shiftPair3},
        (monomialDerivativeWeight n.1 : ℂ) * monomialCharacteristicPhase n.1 := by
    intro shiftPair3
    rw [thetaMonomialFourierCoeff]
    exact (Equiv.tsum_eq (Equiv.subtypeEquivRight fun n => by
      rw [Prod.ext_iff]) (fun n => (monomialDerivativeWeight n.1 : ℂ) * monomialCharacteristicPhase n.1)).symm
  have key := hasSum_group_by_frequency
    (fun n : ThetaMonomialSlot m → Fin g → ℤ => (monomialDerivativeWeight n : ℂ) * monomialCharacteristicPhase n *
      expCharacter (monomialQuadraticFrequency n) (monomialLinearFrequency n) τ z)
    (fun n => (monomialDerivativeWeight n : ℂ) * monomialCharacteristicPhase n)
    (fun shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) => expCharacter shiftPair3.1 shiftPair3.2 τ z)
    (fun n => (monomialQuadraticFrequency n, monomialLinearFrequency n)) (fun _ => rfl) hs ha
  simp only [hc]
  exact key

theorem hasSum_theta_polynomial_fourier : thetaDerivativeFourierExpansion g M := by
  intro _ Q τ z hτ
  have hQ : ∀ shiftPair3 : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      thetaPolynomialFourierCoeff Q shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z =
        ∑ m ∈ Q.support, Q.coeff m *
          (thetaMonomialFourierCoeff m shiftPair3.1 shiftPair3.2 * expCharacter shiftPair3.1 shiftPair3.2 τ z) := by
    intro shiftPair3
    simp only [thetaPolynomialFourierCoeff, Finset.sum_mul, mul_assoc]
  have hWitness : eval (thetaValuesAndDerivatives M τ z) Q =
      ∑ m ∈ Q.support, Q.coeff m * eval (thetaValuesAndDerivatives M τ z) (monomial m 1) := by
    conv_lhs => rw [Q.as_sum]
    simp only [map_sum, eval_monomial, one_mul]
  simp only [hQ, hWitness]
  refine ⟨?_, hasSum_sum fun m _ => (hasSum_theta_monomial_fourier hτ z m).2.mul_left _⟩
  refine (summable_sum (s := Q.support)
    fun m _ => ((hasSum_theta_monomial_fourier hτ z m).1.mul_left ‖Q.coeff m‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun shiftPair3 => ?_
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [norm_mul]

end ArithmeticCore.AbelianHeights2
