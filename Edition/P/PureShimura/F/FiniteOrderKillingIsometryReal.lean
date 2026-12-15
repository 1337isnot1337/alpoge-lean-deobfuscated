/- Reading edition
Shows a positive definite real matrix gives a positive Hermitian form on nonzero complex
vectors, and uses this to prove finite order Killing isometries commuting with the adjoint
action are real.
-/

import Mathlib
import P.PureShimura.S.StructuralHypothesesForZilberPink

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E7
open Matrix Complex ComplexConjugate

theorem exists_pos_hermitian_form_value {n : ℕ} (M : SquareMatrix n ℝ) (hM : M.PosDef) (v : Fin n → ℂ) (hWitness : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) = (t : ℂ) := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set b : Fin n → ℝ := fun i => (v i).im with hb
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) =
      ∑ i, ∑ j, star (v i) * ((M i j : ℂ) * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum, RingHom.mapMatrix_apply]
  have hEntryRe : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).re = M i j * (a i * a j + b i * b j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have hEntryIm : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).im = M i j * (a i * b j - b i * a j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have hQuadSumExpand : a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = ∑ i, ∑ j, M i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hAlternatingSumZero : ∑ i, ∑ j, M i j * (a i * b j - b i * a j) = 0 := by
    have hswap : ∑ i, ∑ j, M i j * (b i * a j) = ∑ i, ∑ j, M i j * (a i * b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have hM' := Matrix.posDef_iff_dotProduct_mulVec.1 hM
  have hnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have := hM'.2 hw
      simpa using this.le
  have hpos : 0 < a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hWitness
    by_cases hai : a = 0
    · have hBNeZero : b ≠ 0 := by
        intro hbz
        apply hi
        apply Complex.ext
        · simpa [ha] using congrFun hai i
        · simpa [hb] using congrFun hbz i
      have := hM'.2 hBNeZero
      have h2 := hnn a
      simp only [star_trivial] at this
      linarith
    · have := hM'.2 hai
      have h2 := hnn b
      simp only [star_trivial] at this
      linarith
  refine ⟨_, hpos, ?_⟩
  rw [e1]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, hQuadSumExpand]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => hEntryRe i j
  · rw [Complex.im_sum, Complex.ofReal_im, ← hAlternatingSumZero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => hEntryIm i j

theorem finite_order_isometry_is_real : NormalizerConjugation := by
  intro n L x hx s hK hA hc hfin
  obtain ⟨N, hN, hsN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  set A := ad L ℂ (permutationTags x) with hADef
  set realForm : SquareMatrix n ℝ := -(killingMatrix2 L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2)) with hDoubleEq
  have hRealFormPosDef : realForm.PosDef := hx.2
  set Q : SquareMatrix n ℂ := Complex.ofRealHom.mapMatrix realForm with hQDef
  have hKillingMatrixCast : Complex.ofRealHom.mapMatrix (killingMatrix2 L ℝ) = killingMatrix2 L ℂ := by
    ext i j; simp [killingMatrix2, RingHom.mapMatrix_apply]
  have hac : Complex.ofRealHom.mapMatrix (ad L ℝ x) = A := by
    ext i j; simp [hADef, ad, permutationTags, RingHom.mapMatrix_apply, Matrix.sum_apply]
  have hQ : Q = -(killingMatrix2 L ℂ * (1 + (A ^ 2 + A ^ 2))) := by
    rw [hQDef, hDoubleEq, two_smul]
    simp only [map_neg, map_mul, map_add, map_one, map_pow, hKillingMatrixCast, hac]
  have hX : Commute s (1 + (A ^ 2 + A ^ 2)) :=
    (Commute.one_right s).add_right ((hA.pow_right 2).add_right (hA.pow_right 2))
  have hinv : sᵀ * Q * s = Q := by
    rw [hQ]
    calc sᵀ * -(killingMatrix2 L ℂ * (1 + (A ^ 2 + A ^ 2))) * s
        = -(sᵀ * killingMatrix2 L ℂ * ((1 + (A ^ 2 + A ^ 2)) * s)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sᵀ * killingMatrix2 L ℂ * (s * (1 + (A ^ 2 + A ^ 2)))) := by rw [hX.eq]
      _ = -((sᵀ * killingMatrix2 L ℂ * s) * (1 + (A ^ 2 + A ^ 2))) := by simp only [Matrix.mul_assoc]
      _ = -(killingMatrix2 L ℂ * (1 + (A ^ 2 + A ^ 2))) := by rw [hK]
  have hSPowPreservesQ : ∀ k : ℕ, (s ^ k)ᵀ * Q * s ^ k = Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc sᵀ * (s ^ k)ᵀ * Q * (s ^ k * s) = sᵀ * ((s ^ k)ᵀ * Q * s ^ k) * s := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [ih, hinv]
  set C : SquareMatrix n ℂ →+* SquareMatrix n ℂ := (starRingEnd ℂ).mapMatrix with hCDef9
  set conjS : SquareMatrix n ℂ := s.map star with hConjDef3
  have hCs : C s = conjS := by ext i j; simp [hCDef9, hConjDef3, RingHom.mapMatrix_apply]
  have hConjQ : C Q = Q := by ext i j; simp [hCDef9, hQDef, RingHom.mapMatrix_apply]
  have hConjTranspose : ∀ M : SquareMatrix n ℂ, C Mᵀ = (C M)ᵀ := fun M => by
    ext i j; simp [hCDef9, RingHom.mapMatrix_apply]
  have hConjSPowPreservesQ : ∀ k : ℕ, (conjS ^ k)ᵀ * Q * conjS ^ k = Q := by
    intro k
    have := congrArg C (hSPowPreservesQ k)
    rwa [map_mul, map_mul, hConjTranspose, map_pow, hCs, hConjQ] at this
  have hPowEqOne : conjS ^ N = 1 := by rw [← hCs, ← map_pow, hsN, map_one]
  have hcomm : Commute conjS s := hc.symm
  have he : ∀ k : ℕ, (conjS ^ k)ᵀ * Q = Q * conjS ^ (k * (N - 1)) := by
    intro k
    have h1 : conjS ^ (k * N) = 1 := by rw [mul_comm, pow_mul, hPowEqOne, one_pow]
    have h2 : conjS ^ k * conjS ^ (k * (N - 1)) = 1 := by
      rw [← pow_add, ← h1]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    calc (conjS ^ k)ᵀ * Q = (conjS ^ k)ᵀ * Q * (conjS ^ k * conjS ^ (k * (N - 1))) := by rw [h2, Matrix.mul_one]
      _ = ((conjS ^ k)ᵀ * Q * conjS ^ k) * conjS ^ (k * (N - 1)) := by simp only [Matrix.mul_assoc]
      _ = Q * conjS ^ (k * (N - 1)) := by rw [hConjSPowPreservesQ]
  set P : SquareMatrix n ℂ := conjS ^ (N - 1) * s with hPEq
  have hPPowFactor : ∀ k : ℕ, P ^ k = conjS ^ (k * (N - 1)) * s ^ k := by
    intro k
    rw [hPEq, ((hcomm.pow_left (N - 1))).mul_pow, ← pow_mul, Nat.mul_comm (N - 1) k]
  have hH : ∀ k : ℕ, (s ^ k)ᴴ * Q * s ^ k = Q * P ^ k := by
    intro k
    have : (s ^ k)ᴴ = (conjS ^ k)ᵀ := by
      rw [← hCs, ← map_pow]
      ext i j; simp [hCDef9, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
    rw [this, he, hPPowFactor, Matrix.mul_assoc]
  have hHermitianPowIdentity : ∀ (k : ℕ) (v : Fin n → ℂ),
      star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ (P ^ k *ᵥ v)) := by
    intro k v
    have h1 : star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (((s ^ k)ᴴ * Q * s ^ k) *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hH, ← Matrix.mulVec_mulVec]
  have hinj : ∀ (k : ℕ) (v : Fin n → ℂ), v ≠ 0 → s ^ k *ᵥ v ≠ 0 := by
    intro k v hWitness h0
    apply hWitness
    have h1 : s ^ (N * k - k) * s ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN), pow_mul, hsN, one_pow]
    rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  set S : SquareMatrix n ℂ := ∑ k ∈ Finset.range N, P ^ k with hS4
  have hSKernelTrivial : ∀ v : Fin n → ℂ, S *ᵥ v = 0 → v = 0 := by
    intro v hWitness
    by_contra hvNe
    have hsum : star v ⬝ᵥ (Q *ᵥ (S *ᵥ v)) =
        ∑ k ∈ Finset.range N, star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) := by
      rw [hS4, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => (hHermitianPowIdentity k v).symm
    rw [hWitness, Matrix.mulVec_zero, dotProduct_zero] at hsum
    choose t ht hTermEq7 using fun k => exists_pos_hermitian_form_value realForm hRealFormPosDef (s ^ k *ᵥ v) (hinj k v hvNe)
    have : (0 : ℂ) = ((∑ k ∈ Finset.range N, t k : ℝ) : ℂ) := by
      rw [hsum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => hTermEq7 k
    have hpos : 0 < ∑ k ∈ Finset.range N, t k :=
      Finset.sum_pos (fun k _ => ht k) ⟨0, Finset.mem_range.2 hN⟩
    have := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  have hPN : P ^ N = 1 := by
    rw [hPPowFactor, hsN, Matrix.mul_one, pow_mul, hPowEqOne, one_pow]
  have hSMulPSubOneZero : S * (P - 1) = 0 := by
    rw [hS4, geom_sum_mul, hPN, sub_self]
  have hP1 : P = 1 := by
    have : Matrix.toLin' (P - 1) = 0 := by
      apply LinearMap.ext
      intro w
      rw [Matrix.toLin'_apply, LinearMap.zero_apply]
      apply hSKernelTrivial
      rw [Matrix.mulVec_mulVec, hSMulPSubOneZero, Matrix.zero_mulVec]
    have h2 : P - 1 = 0 := Matrix.toLin'.injective (by rw [this, map_zero])
    exact sub_eq_zero.1 h2
  have : conjS * P = conjS := by rw [hP1, Matrix.mul_one]
  rw [hPEq, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, hPowEqOne, Matrix.one_mul] at this
  exact this.symm

end PureShimura2.E7
