/- Reading edition
Studies Fourier expansions as one diagonal period entry tends to i∞, showing semidefinite
exponents with zero diagonal vanish along that row, and descends theta polynomial
evaluations to lower genus.
-/

module
public import P.AbelianHeights.T.ThetaConstantsAtDiagonalCusp

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.SiegelBoundaryLimits

open Matrix Complex MvPolynomial Filter Topology

def thetaFourierTerm2 {g : ℕ} (L : ℕ) (a : (SymmetricIndex g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : SymmetricIndex g → ℤ) : ℂ :=
  a T * exp (2 * Real.pi * I * (∑ p : SymmetricIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

theorem diag_nonneg_of_psd {g : ℕ} {T : SymmetricIndex g → ℤ}
    (hT : IsPositiveSemidefiniteIndex T) (i : Fin g) : 0 ≤ T ⟨(i, i), le_rfl⟩ := by
  have h := hT (Pi.single i 1)
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩] at h
  · simpa using h
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem quadForm_single_eq_diag {g : ℕ} (T : SymmetricIndex g → ℤ) (i : Fin g) :
    ∑ q : SymmetricIndex g, (T q : ℝ) * ((Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.2) = T ⟨(i, i), le_rfl⟩ := by
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
  · simp
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem quadForm_pair_eq_offdiag {g : ℕ} (T : SymmetricIndex g → ℤ) (p : SymmetricIndex g)
    (hp : p.1.1 ≠ p.1.2) :
    ∑ q : SymmetricIndex g, (T q : ℝ) * ((Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.2 + (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.2) = T p := by
  rw [Finset.sum_eq_single p]
  · simp [Ne.symm hp]
  · intro q _ hq
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hq (Subtype.ext (Prod.ext a b))
    have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨a, b⟩ =>
      hp (le_antisymm p.2 (by rw [← a, ← b]; exact q.2))
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  · simp

theorem eq_zero_of_affine_nonneg {b : ℤ} {d : ℝ} (h : ∀ s : ℝ, 0 ≤ s * b + d) :
    b = 0 := by
  by_contra hb
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    exact_mod_cast this
  nlinarith [h 0, h (-(d + 1) * b)]

theorem eq_zero_of_diag_zero_psd {g : ℕ} {T : SymmetricIndex g → ℤ} (hT : IsPositiveSemidefiniteIndex T)
    {j : Fin g} (hj : T ⟨(j, j), le_rfl⟩ = 0) (p : SymmetricIndex g) (hp : p.1.1 = j ∨ p.1.2 = j) :
    T p = 0 := by
  rcases eq_or_ne p.1.1 p.1.2 with hpp | hpp
  · have : p = ⟨(j, j), le_rfl⟩ := by
      apply Subtype.ext
      rcases hp with h | h
      · exact Prod.ext h (hpp ▸ h)
      · exact Prod.ext (hpp.trans h) h
    rw [this]; exact hj
  · set u : Fin g → ℝ := Pi.single p.1.1 1
    set v : Fin g → ℝ := Pi.single p.1.2 1
    have hExpand14 : ∀ α β : ℝ, ∑ q : SymmetricIndex g, (T q : ℝ) * (α • u + β • v) q.1.1 *
        (α • u + β • v) q.1.2 = α ^ 2 * T ⟨(p.1.1, p.1.1), le_rfl⟩ + α * β * T p +
          β ^ 2 * T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
      intro α β
      rw [← quadForm_single_eq_diag T p.1.1, ← quadForm_pair_eq_offdiag T p hpp, ← quadForm_single_eq_diag T p.1.2,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    rcases hp with h | h
    · have h0 : (⟨(p.1.1, p.1.1), le_rfl⟩ : SymmetricIndex g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine eq_zero_of_affine_nonneg (d := T ⟨(p.1.2, p.1.2), le_rfl⟩) fun s => ?_
      have := hT (s • u + (1 : ℝ) • v)
      rw [hExpand14, h0, hj] at this
      simpa using this
    · have h0 : (⟨(p.1.2, p.1.2), le_rfl⟩ : SymmetricIndex g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine eq_zero_of_affine_nonneg (d := T ⟨(p.1.1, p.1.1), le_rfl⟩) fun s => ?_
      have := hT ((1 : ℝ) • u + s • v)
      rw [hExpand14, h0, hj] at this
      simp at this
      linarith

theorem fourierTerm_addImagDiagonal {g : ℕ} (L : ℕ) (a : (SymmetricIndex g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : SymmetricIndex g → ℤ) (j : Fin g) (y : ℝ) :
    thetaFourierTerm2 L a (addImagDiagonal τ j y) T =
      (Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ) *
        thetaFourierTerm2 L a τ T := by
  have hsum : ∑ p : SymmetricIndex g, (T p : ℂ) * addImagDiagonal τ j y p.1.1 p.1.2 =
      ∑ p : SymmetricIndex g, (T p : ℂ) * τ p.1.1 p.1.2 +
        (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I) := by
    simp only [addImagDiagonal, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
    · simp
    · intro q _ hq
      have hq' : ¬ (j = q.1.1 ∧ j = q.1.2) := fun ⟨h1, h2⟩ =>
        hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hq']
    · simp
  unfold thetaFourierTerm2
  rw [hsum]
  have he : 2 * Real.pi * I * (∑ p : SymmetricIndex g, (T p : ℂ) * τ p.1.1 p.1.2 +
      (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I)) / L =
      2 * Real.pi * I * (∑ p : SymmetricIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L +
        ((-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem tendsto_fourier_diag_zero_terms {g L : ℕ} (hL : 0 < L) {a : (SymmetricIndex g → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → IsPositiveSemidefiniteIndex T) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ τ, sourceSiegel τ → HasSum (thetaFourierTerm2 L a τ) (F τ)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : sourceSiegel τ) (j : Fin g) :
    Tendsto (fun y : ℝ => F (addImagDiagonal τ j y)) atTop
      (𝓝 (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then thetaFourierTerm2 L a τ T else 0)) := by
  have hNormSummable : Summable fun T => ‖thetaFourierTerm2 L a τ T‖ :=
    summable_norm_iff.mpr (hF τ hτ).summable
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun y T => thetaFourierTerm2 L a (addImagDiagonal τ j y) T)
    (g := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then thetaFourierTerm2 L a τ T else 0) hNormSummable ?_ ?_
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hF _ (sourceSiegel_addImagDiagonal hτ j hy)).tsum_eq
  · intro T
    by_cases ha0 : a T = 0
    · simp [thetaFourierTerm2, ha0]
    · have hd := diag_nonneg_of_psd (ha T ha0) j
      simp only [fourierTerm_addImagDiagonal]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < T ⟨(j, j), le_rfl⟩ := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm h0)
        have hk : 0 < 2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) / L := by positivity
        have hExponentTendsto : Tendsto (fun y : ℝ => -(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L)
            atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop hk)).congr
            fun y => ?_
          simp only [Function.comp_apply, id]
          ring
        have hExpand14 := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hExponentTendsto)
        simpa using hExpand14.mul_const (thetaFourierTerm2 L a τ T)
  · filter_upwards [eventually_ge_atTop 0] with y hy T
    rw [fourierTerm_addImagDiagonal, norm_mul]
    by_cases ha0 : a T = 0
    · simp [thetaFourierTerm2, ha0]
    · have hd : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by
        exact_mod_cast diag_nonneg_of_psd (ha T ha0) j
      have h1 : ‖(Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hd) hy)) hL'.le
      exact mul_le_of_le_one_left (norm_nonneg _) h1



def embedMatrixAt {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun a b => (finSuccEquiv' j a).elim ((finSuccEquiv' j b).elim I fun _ => 0)
    fun i => (finSuccEquiv' j b).elim 0 fun k => τ' i k

theorem sourceSiegel_embedMatrixAt {g : ℕ} (j : Fin (g + 1)) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : sourceSiegel τ') : sourceSiegel (embedMatrixAt j τ') := by
  classical
  have hDiag4 : embedMatrixAt j τ' j j = I := by simp [embedMatrixAt, finSuccEquiv'_at]
  have hjk : ∀ k, embedMatrixAt j τ' j (j.succAbove k) = 0 := by
    intro k; simp [embedMatrixAt, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hkj : ∀ k, embedMatrixAt j τ' (j.succAbove k) j = 0 := by
    intro k; simp [embedMatrixAt, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hik : ∀ i k, embedMatrixAt j τ' (j.succAbove i) (j.succAbove k) = τ' i k := by
    intro i k; simp [embedMatrixAt, finSuccEquiv'_succAbove]
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    induction a using Fin.succAboveCases j with
    | x =>
      induction b using Fin.succAboveCases j with
      | x => rfl
      | p k => rw [hjk, hkj]
    | p i =>
      induction b using Fin.succAboveCases j with
      | x => rw [hjk, hkj]
      | p k => rw [hik, hik, hτ'.1.apply]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [Matrix.map_apply, star_trivial]
      induction a using Fin.succAboveCases j with
      | x =>
        induction b using Fin.succAboveCases j with
        | x => rfl
        | p k => rw [hjk, hkj]
      | p i =>
        induction b using Fin.succAboveCases j with
        | x => rw [hjk, hkj]
        | p k => rw [hik, hik, hτ'.1.apply]
    · have hq : star x ⬝ᵥ ((embedMatrixAt j τ').map Complex.im *ᵥ x) =
          x j * x j + star (x ∘ j.succAbove) ⬝ᵥ
            ((τ'.map Complex.im) *ᵥ (x ∘ j.succAbove)) := by
        simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Function.comp_apply,
          Fin.sum_univ_succAbove _ j, hDiag4, hjk, hkj, hik]
        simp
      rw [hq]
      by_cases hx' : x ∘ j.succAbove = 0
      · have hxj : x j ≠ 0 := by
          intro h0
          apply hx
          funext a
          induction a using Fin.succAboveCases j with
          | x => exact h0
          | p i => exact congrFun hx' i
        rw [hx']
        simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
        exact mul_self_pos.mpr hxj
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hτ'.2.dotProduct_mulVec_pos hx')

theorem deleteRowCol_embedMatrixAt {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    deleteIndexSubmatrix j (embedMatrixAt j τ') = τ' := by
  ext i k
  simp [deleteIndexSubmatrix, embedMatrixAt, finSuccEquiv'_succAbove]

def extendIndexByZero {g : ℕ} (j : Fin (g + 1)) (T : SymmetricIndex g → ℤ) :
    SymmetricIndex (g + 1) → ℤ :=
  fun p => (finSuccEquiv' j p.1.1).elim 0 fun i => (finSuccEquiv' j p.1.2).elim 0 fun k =>
    if h : i ≤ k then T ⟨(i, k), h⟩ else 0

def liftSymIndex {g : ℕ} (j : Fin (g + 1)) (q : SymmetricIndex g) : SymmetricIndex (g + 1) :=
  ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_le_succAbove_iff.2 q.2⟩

theorem liftSymIndex_injective {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (liftSymIndex (g := g) j) := by
  intro q q' h
  have h1 := congrArg (fun p : SymmetricIndex (g + 1) => p.1.1) h
  have h2 := congrArg (fun p : SymmetricIndex (g + 1) => p.1.2) h
  simp only [liftSymIndex] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
    (Fin.succAbove_right_injective h2))

theorem eq_of_not_mem_range_liftSymIndex {g : ℕ} (j : Fin (g + 1))
    {p : SymmetricIndex (g + 1)} (hp : p ∉ Set.range (liftSymIndex j)) : p.1.1 = j ∨ p.1.2 = j := by
  by_cases h1 : p.1.1 = j
  · exact Or.inl h1
  by_cases h2 : p.1.2 = j
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
  have hik : i ≤ k := Fin.succAbove_le_succAbove_iff.1 (by rw [hi, hk]; exact p.2)
  exact hp ⟨⟨(i, k), hik⟩, Subtype.ext (Prod.ext hi hk)⟩

theorem extendIndexByZero_lift {g : ℕ} (j : Fin (g + 1)) (T : SymmetricIndex g → ℤ)
    (q : SymmetricIndex g) : extendIndexByZero j T (liftSymIndex j q) = T q := by
  simp only [extendIndexByZero, liftSymIndex, finSuccEquiv'_succAbove, Option.elim_some]
  split_ifs with h
  · rfl
  · exact absurd q.2 h

theorem extendIndexByZero_of_not_mem_range {g : ℕ} (j : Fin (g + 1))
    (T : SymmetricIndex g → ℤ) {p : SymmetricIndex (g + 1)} (hp : p ∉ Set.range (liftSymIndex j)) :
    extendIndexByZero j T p = 0 := by
  rcases eq_of_not_mem_range_liftSymIndex j hp with h | h
  · simp only [extendIndexByZero, h, finSuccEquiv'_at, Option.elim_none]
  · simp only [extendIndexByZero, h, finSuccEquiv'_at, Option.elim_none]
    cases finSuccEquiv' j p.1.1 <;> rfl

theorem sum_extendIndexByZero {g : ℕ} {R : Type*} [CommRing R] (j : Fin (g + 1))
    (T : SymmetricIndex g → ℤ) (φ : Fin (g + 1) → Fin (g + 1) → R) :
    ∑ p : SymmetricIndex (g + 1), (extendIndexByZero j T p : R) * φ p.1.1 p.1.2 =
      ∑ q : SymmetricIndex g, (T q : R) * φ (j.succAbove q.1.1) (j.succAbove q.1.2) := by
  symm
  refine Fintype.sum_of_injective (liftSymIndex j) (liftSymIndex_injective j) _ _ ?_ ?_
  · intro p hp
    simp [extendIndexByZero_of_not_mem_range j T hp]
  · intro q
    rw [extendIndexByZero_lift]
    rfl

theorem extendIndexByZero_injective {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (extendIndexByZero (g := g) j) := by
  intro T T' h
  funext q
  rw [← extendIndexByZero_lift j T q, ← extendIndexByZero_lift j T' q, h]

theorem limit_expansion_descends {g L : ℕ} {t : ℝ} {a : (SymmetricIndex (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → IsPositiveSemidefiniteIndex T ∧ t ≤ indexTrace T)
    {F : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ}
    (hF : ∀ τ, sourceSiegel τ → HasSum (thetaFourierTerm2 L a τ) (F τ)) (j : Fin (g + 1))
    {F' : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF' : ∀ τ, sourceSiegel τ →
      (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then thetaFourierTerm2 L a τ T else 0) = F' (deleteIndexSubmatrix j τ)) :
    hasFourierOrderAtLeast g L t F' := by
  have hDiag4 : ∀ T' : SymmetricIndex g → ℤ, extendIndexByZero j T' ⟨(j, j), le_rfl⟩ = 0 := by
    intro T'
    simp only [extendIndexByZero, finSuccEquiv'_at, Option.elim_none]
  refine ⟨fun T' => a (extendIndexByZero j T'), fun T' hT' => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨hTermCondition, hTermBound⟩ := ha _ hT'
    refine ⟨fun x' => ?_, ?_⟩
    · have key := sum_extendIndexByZero (R := ℝ) j T'
        (fun a b => (finSuccEquiv' j a).elim 0 x' * (finSuccEquiv' j b).elim 0 x')
      have h0 := hTermCondition (fun b => (finSuccEquiv' j b).elim 0 x')
      simp only [finSuccEquiv'_succAbove, Option.elim_some] at key
      simp only [mul_assoc] at h0 ⊢
      rw [key] at h0
      exact h0
    · have htrace : indexTrace (extendIndexByZero j T') = indexTrace T' := by
        unfold indexTrace
        rw [Fin.sum_univ_succAbove _ j, hDiag4, zero_add]
        exact Finset.sum_congr rfl fun i _ => extendIndexByZero_lift j T' ⟨(i, i), le_rfl⟩
      rw [← htrace]
      exact hTermBound
  · set τ := embedMatrixAt j τ' with hTauDef2
    have hτ : sourceSiegel τ := sourceSiegel_embedMatrixAt j hτ'
    have hm : ∀ i k, τ (j.succAbove i) (j.succAbove k) = τ' i k := fun i k =>
      congrFun (congrFun (deleteRowCol_embedMatrixAt j τ') i) k
    have e := hF' τ hτ
    rw [hTauDef2, deleteRowCol_embedMatrixAt] at e
    have hs : Summable (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then thetaFourierTerm2 L a τ T else 0) := by
      have := (hF τ hτ).summable.indicator {T | T ⟨(j, j), le_rfl⟩ = 0}
      convert this using 1
      funext T
      simp [Set.indicator_apply]
    have hsum : HasSum (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then thetaFourierTerm2 L a τ T else 0)
        (F' τ') := by
      rw [← e]
      exact hs.hasSum
    have hoff : ∀ T ∉ Set.range (extendIndexByZero j),
        (if T ⟨(j, j), le_rfl⟩ = 0 then thetaFourierTerm2 L a τ T else 0) = 0 := by
      intro T hT
      split_ifs with h
      · by_cases ha0 : a T = 0
        · simp [thetaFourierTerm2, ha0]
        · exfalso
          apply hT
          refine ⟨T ∘ liftSymIndex j, ?_⟩
          funext p
          by_cases hp : p ∈ Set.range (liftSymIndex j)
          · obtain ⟨q, rfl⟩ := hp
            rw [extendIndexByZero_lift]
            rfl
          · rw [extendIndexByZero_of_not_mem_range j _ hp]
            exact (eq_zero_of_diag_zero_psd (ha T ha0).1 h p
              (eq_of_not_mem_range_liftSymIndex j hp)).symm
      · rfl
    have := ((extendIndexByZero_injective j).hasSum_iff hoff).2 hsum
    convert this using 1
    funext T'
    simp only [Function.comp_apply, hDiag4, ↓reduceIte, thetaFourierTerm2]
    congr 4
    rw [sum_extendIndexByZero (R := ℂ) j T' (fun a b => τ a b)]
    simp only [hm]

def restrictThetaPolynomial {g M : ℕ} (j : Fin (g + 1))
    (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M) (ζ : ThetaCharacteristic (g + 1) M → ℂ)
    (G : MvPolynomial (ThetaCharacteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    MvPolynomial (ThetaCharacteristic g M) ℂ :=
  aeval (Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (dropCharacteristic j (σ c))
    else 0) fun _ => 0) G

def splitCharacteristic {g M : ℕ} (j : Fin (g + 1)) :
    ThetaCharacteristic (g + 1) M ≃ (Fin M × Fin M) × ThetaCharacteristic g M where
  toFun d := ((d.1 j, d.2 j), dropCharacteristic j d)
  invFun q := (Fin.insertNth j q.1.1 q.2.1, Fin.insertNth j q.1.2 q.2.2)
  left_inv d := by
    obtain ⟨a, b⟩ := d
    ext i <;> induction i using Fin.succAboveCases j <;> simp [dropCharacteristic]
  right_inv q := by
    obtain ⟨⟨x, y⟩, a, b⟩ := q
    simp [dropCharacteristic, Function.comp_def]

def liftCharacteristicPerm {g M : ℕ} (j : Fin (g + 1)) (σ' : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) :
    ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M :=
  ((splitCharacteristic j).trans (Equiv.prodShear (Equiv.refl _)
    fun p => if (p.1 : ℕ) = 0 then σ' else Equiv.refl _)).trans (splitCharacteristic j).symm

theorem liftCharacteristicPerm_spec {g M : ℕ} (j : Fin (g + 1))
    (σ' : ThetaCharacteristic g M ≃ ThetaCharacteristic g M) (d : ThetaCharacteristic (g + 1) M) :
    (liftCharacteristicPerm j σ' d).1 j = d.1 j ∧
      ((d.1 j : ℕ) = 0 → dropCharacteristic j (liftCharacteristicPerm j σ' d) = σ' (dropCharacteristic j d)) := by
  have h : splitCharacteristic j (liftCharacteristicPerm j σ' d) =
      ((d.1 j, d.2 j), if (d.1 j : ℕ) = 0 then σ' (dropCharacteristic j d) else dropCharacteristic j d) := by
    simp only [liftCharacteristicPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [splitCharacteristic, Equiv.coe_fn_mk, Equiv.prodShear_apply, Equiv.coe_refl, id]
    split_ifs <;> rfl
  refine ⟨congrArg (fun q => q.1.1) h, fun hd => ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [hd, splitCharacteristic] using h2

theorem isHomogeneous_restrictThetaPolynomial {g M k : ℕ} (j : Fin (g + 1))
    (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M) (ζ : ThetaCharacteristic (g + 1) M → ℂ)
    {G : MvPolynomial (ThetaCharacteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (thetaFrameWeight (g + 1) M) k) :
    (restrictThetaPolynomial j σ ζ G).IsHomogeneous k := by
  classical
  set s : ThetaCharacteristic (g + 1) M ⊕ Frame (g + 1) M → MvPolynomial (ThetaCharacteristic g M) ℂ :=
    Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (dropCharacteristic j (σ c)) else 0)
      fun _ => 0 with hs
  have hSHomogeneous : ∀ v, (s v).IsHomogeneous (thetaFrameWeight (g + 1) M v) := by
    rintro (c | f)
    · simp only [hs, Sum.elim_inl, thetaFrameWeight]
      split_ifs
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  unfold restrictThetaPolynomial
  rw [← hs, G.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw := hG (mem_support_iff.mp hd)
  have hProdHomogeneous : (d.prod fun v e => s v ^ e).IsHomogeneous
      (d.sum fun v e => e * thetaFrameWeight (g + 1) M v) := by
    unfold Finsupp.prod Finsupp.sum
    refine IsHomogeneous.prod _ _ _ fun v _ => ?_
    simpa [mul_comm] using (hSHomogeneous v).pow (d v)
  have hk : (d.sum fun v e => e * thetaFrameWeight (g + 1) M v) = k := by
    rw [← hw, Finsupp.weight_apply]
    simp [smul_eq_mul]
  rw [hk] at hProdHomogeneous
  simpa [algebraMap_eq] using hProdHomogeneous.C_mul (G.coeff d)

theorem eval_restrictThetaPolynomial {g M : ℕ} (j : Fin (g + 1))
    (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M) (ζ : ThetaCharacteristic (g + 1) M → ℂ)
    (G : MvPolynomial (ThetaCharacteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ)
    (x : ThetaCharacteristic g M → ℂ) :
    eval x (restrictThetaPolynomial j σ ζ G) = aeval (Sum.elim (fun c => ζ c *
      if ((σ c).1 j : ℕ) = 0 then x (dropCharacteristic j (σ c)) else 0) fun _ => 0) G := by
  unfold restrictThetaPolynomial
  change aeval x (aeval _ G) = _
  rw [comp_aeval_apply]
  refine congrArg (fun s => aeval s G) (funext fun v => ?_)
  rcases v with c | f
  · simp only [Sum.elim_inl]
    split_ifs <;> simp
  · simp

theorem exists_lift_restrict_eval {g M : ℕ} (j : Fin (g + 1))
    (σ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M) (ζ : ThetaCharacteristic (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) (σ' : ThetaCharacteristic g M ≃ ThetaCharacteristic g M)
    (ζ' : ThetaCharacteristic g M → ℂ) (hζ' : ∀ c, ζ' c ^ (8 * M ^ 2) = 1)
    (G : MvPolynomial (ThetaCharacteristic (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    ∃ (σ₁ : ThetaCharacteristic (g + 1) M ≃ ThetaCharacteristic (g + 1) M)
      (ζ₁ : ThetaCharacteristic (g + 1) M → ℂ), (∀ c, ζ₁ c ^ (8 * M ^ 2) = 1) ∧
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, aeval (minorThetaSpecialization j σ₁ ζ₁ τ') G =
        eval (fun c => ζ' c * thetaConstant M τ' (σ' c)) (restrictThetaPolynomial j σ ζ G) := by
  refine ⟨σ.trans (liftCharacteristicPerm j σ'), fun c => ζ c *
    if ((σ c).1 j : ℕ) = 0 then ζ' (dropCharacteristic j (σ c)) else 1, fun c => ?_, fun τ' => ?_⟩
  · rw [mul_pow, hζ]
    split_ifs
    · rw [hζ', one_mul]
    · rw [one_pow, one_mul]
  · rw [eval_restrictThetaPolynomial]
    refine congrArg (fun s => aeval s G) (funext fun v => ?_)
    rcases v with c | f
    · obtain ⟨h1, h2⟩ := liftCharacteristicPerm_spec j σ' (σ c)
      simp only [minorThetaSpecialization, Sum.elim_inl, Equiv.trans_apply, h1]
      split_ifs with hc
      · rw [h2 hc]
        ring
      · ring
    · simp [minorThetaSpecialization]

end ArithmeticCore.AbelianHeights2.SiegelBoundaryLimits
