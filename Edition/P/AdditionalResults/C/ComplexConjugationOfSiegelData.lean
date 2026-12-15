/- Reading edition
Shows that negative complex conjugation preserves Siegel space and transports the
associated matrix and coordinate data by changing signs on the first block.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.SiegelConjugation
open Matrix Complex ComplexConjugate

variable {g : ℕ}

def signMatrix (R : Type) [Ring R] (g : ℕ) : Siegel2.MatrixFamily g R := diagonal (Sum.elim (fun _ => -1) (fun _ => 1))

theorem sign_matrix_mul_self (R : Type) [Ring R] : signMatrix R g * signMatrix R g = 1 := by
  unfold signMatrix; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; cases i <;> simp

theorem sign_matrix_transpose (R : Type) [Ring R] : (signMatrix R g)ᵀ = signMatrix R g := diagonal_transpose _

theorem int_cast_sign_matrix (R : Type) [Ring R] : intMatrixCast4 R (signMatrix ℤ g) = signMatrix R g := by
  unfold intMatrixCast4 signMatrix; rw [diagonal_map (by simp)]; congr 1; funext i; cases i <;> simp

theorem sign_matrix_conj_symplectic_form (R : Type) [CommRing R] : signMatrix R g * J (Fin g) R * signMatrix R g = -J (Fin g) R := by
  unfold signMatrix; ext (i | i) (j | j) <;> simp [Matrix.J, diagonal_mul, mul_diagonal]

def flipFirstBlock (w : Siegel2.SymplecticIndex g → ℚ) : Siegel2.SymplecticIndex g → ℚ := Sum.elim (fun j => -w (.inl j)) (fun j => w (.inr j))

theorem conj_ex (z : ℂ) : conj (Siegel2.ex z) = Siegel2.ex (-conj z) := by
  unfold Siegel2.ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem ex_neg (z : ℂ) : Siegel2.ex (-z) = (Siegel2.ex z)⁻¹ := by
  unfold Siegel2.ex; rw [← Complex.exp_neg]; congr 1; ring

theorem conj_ex_of_conj_eq_self {z : ℂ} (h : conj z = z) : conj (Siegel2.ex z) = (Siegel2.ex z)⁻¹ := by
  rw [conj_ex, h, ex_neg]

theorem neg_conj_flip_coordinates (τ : Siegel2.CoordinateFamily g) (w : Siegel2.SymplecticIndex g → ℚ) : Siegel2.exceptionRateNNReal (-(τ.map conj)) (flipFirstBlock w) = conj (Siegel2.exceptionRateNNReal τ w) := by
  unfold Siegel2.exceptionRateNNReal
  rw [Complex.conj_tsum]
  congr 1; funext n
  dsimp only
  rw [conj_ex]
  congr 1
  simp only [flipFirstBlock, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_add, map_div₀, map_sum, map_mul, map_neg, map_intCast, map_ratCast, map_ofNat,
    Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_sub]
  ring

theorem re_neg_conj (τ : Siegel2.CoordinateFamily g) : (-(τ.map conj)).map re = -(τ.map re) := by ext; simp
theorem im_neg_conj (τ : Siegel2.CoordinateFamily g) : (-(τ.map conj)).map im = τ.map im := by ext; simp

theorem neg_conj_mem_siegel {τ : Siegel2.CoordinateFamily g} (h : τ ∈ Siegel2.siegelProof g) : -(τ.map conj) ∈ Siegel2.siegelProof g := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold Matrix.IsSymm at h1 ⊢
    rw [transpose_neg, ← transpose_map, h1]
  · rw [im_neg_conj]; exact h.2

theorem complex_structure_neg_conj (τ : Siegel2.CoordinateFamily g) : Siegel2.hcLe2 (-(τ.map conj)) = -(signMatrix ℝ g * Siegel2.hcLe2 τ * signMatrix ℝ g) := by
  unfold Siegel2.hcLe2; rw [re_neg_conj, im_neg_conj]
  unfold signMatrix
  ext (i | i) (j | j) <;> simp [diagonal_mul, mul_diagonal]

theorem matrix_congr_mul_both {N : ℕ} {A B : Siegel2.MatrixFamily g ℤ} (h : Siegel2.CongruentMod N A B) (X Y : Siegel2.MatrixFamily g ℤ) :
    Siegel2.CongruentMod N (X * A * Y) (X * B * Y) := by
  intro i j
  have e : X * A * Y - X * B * Y = X * (A - B) * Y := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  simp only [mul_apply]
  apply Finset.dvd_sum; intro k _
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum; intro l _
  exact Dvd.dvd.mul_left (h l k) _

theorem matrix_congr_neg {N : ℕ} {A B : Siegel2.MatrixFamily g ℤ} (h : Siegel2.CongruentMod N A B) : Siegel2.CongruentMod N (-A) (-B) := by
  intro i j
  rw [show -A - -B = -(A - B) by abel, Matrix.neg_apply]
  exact (dvd_neg).mpr (h i j)

theorem sign_matrix_mul_vec_div (N : ℕ) (v : Siegel2.SymplecticIndex g → ℤ) :
    (fun i => (((signMatrix ℤ g *ᵥ v) i : ℤ) : ℚ) / (N : ℚ)) = flipFirstBlock (fun i => ((v i : ℤ) : ℚ) / (N : ℚ)) := by
  funext i; cases i <;> simp [flipFirstBlock, signMatrix, mulVec_diagonal, neg_div]

theorem transport_data_neg_conj {σ σ₀ : ℂ ≃+* ℂ} (hc : ∀ z, σ₀ z = conj (σ (conj z))) {τ : Siegel2.CoordinateFamily g}
    {u : ℕ → Siegel2.MatrixFamily g ℤ} (m : Siegel2.GaloisCompatibleData σ₀ τ τ u) :
    Siegel2.GaloisCompatibleData σ (-(τ.map conj)) (-(τ.map conj)) (fun N => signMatrix ℤ g * u N * signMatrix ℤ g) where
  src := neg_conj_mem_siegel m.src
  tgt := neg_conj_mem_siegel m.src
  action_entry_compatible N N' h0 hd := matrix_congr_mul_both (m.action_entry_compatible N N' h0 hd) _ _
  mul N hN := by
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    obtain ⟨k, hk, hk'⟩ := m.mul N hN
    refine ⟨k, ?_, ?_⟩
    · rw [hs, conj_ex_of_conj_eq_self (by simp), map_inv₀, hk, map_inv₀, conj_ex_of_conj_eq_self (by simp), inv_inv]
    · have e1 : (signMatrix ℤ g * u N * signMatrix ℤ g)ᵀ * J (Fin g) ℤ * (signMatrix ℤ g * u N * signMatrix ℤ g) =
          -(signMatrix ℤ g * ((u N)ᵀ * J (Fin g) ℤ * u N) * signMatrix ℤ g) := by
        rw [transpose_mul, transpose_mul, sign_matrix_transpose]
        have e2 : signMatrix ℤ g * ((u N)ᵀ * signMatrix ℤ g) * J (Fin g) ℤ * (signMatrix ℤ g * u N * signMatrix ℤ g) =
            signMatrix ℤ g * (u N)ᵀ * (signMatrix ℤ g * J (Fin g) ℤ * signMatrix ℤ g) * u N * signMatrix ℤ g := by
          simp only [Matrix.mul_assoc]
        rw [e2, sign_matrix_conj_symplectic_form]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have hSignConj : -(signMatrix ℤ g * (k • J (Fin g) ℤ) * signMatrix ℤ g) = k • J (Fin g) ℤ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, sign_matrix_conj_symplectic_form, smul_neg, neg_neg]
      rw [e1, ← hSignConj]
      exact matrix_congr_neg (matrix_congr_mul_both hk' _ _)
  val := by
    obtain ⟨κ, hκ, hKappaSpec⟩ := m.val
    refine ⟨conj κ, by simpa using hκ, fun N N' hN' hd y => ?_⟩
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    have hy : y = signMatrix ℤ g *ᵥ (signMatrix ℤ g *ᵥ y) := by rw [mulVec_mulVec, sign_matrix_mul_self, one_mulVec]
    have hu : (signMatrix ℤ g * u N' * signMatrix ℤ g) *ᵥ y = signMatrix ℤ g *ᵥ (u N' *ᵥ (signMatrix ℤ g *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have l1 : (fun i => ((y i : ℤ) : ℚ) / (N : ℚ)) = flipFirstBlock (fun i => (((signMatrix ℤ g *ᵥ y) i : ℤ) : ℚ) / (N : ℚ)) := by
      conv_lhs => rw [hy]
      exact sign_matrix_mul_vec_div N _
    rw [hu, sign_matrix_mul_vec_div, l1, neg_conj_flip_coordinates, hs, Complex.conj_conj, hKappaSpec N N' hN' hd, map_mul, neg_conj_flip_coordinates]

theorem reduceMod_mul4 {κ ι μ : Type} [Fintype ι] (n : ℕ+) (a : Matrix κ ι TorsionPoints2.ProfiniteIntegers) (b : Matrix ι μ TorsionPoints2.ProfiniteIntegers) :
    TorsionPoints2.reduceMod4 n (a * b) = TorsionPoints2.reduceMod4 n a * TorsionPoints2.reduceMod4 n b := by
  ext i j; simp [TorsionPoints2.reduceMod4, mul_apply]

theorem reduce_int_matrix_cast {κ ι : Type} (n : ℕ+) (a : Matrix κ ι ℤ) : TorsionPoints2.reduceMod4 n (intMatrixCast4 TorsionPoints2.ProfiniteIntegers a) = intMatrixCast4 (ZMod n) a := by
  ext i j; simp [TorsionPoints2.reduceMod4, intMatrixCast4]

end TorsionPoints2.P.SiegelConjugation

open Matrix ComplexConjugate TorsionPoints2.P.SiegelConjugation in
theorem TorsionPoints2.P.right_auxiliary_of_conjugation : TorsionPoints2.CompatibleConjugateClosed := by
  intro k ι _ _ L c hc hL
  obtain ⟨h, τ, E, φ, hh, hτ, hE, hPhi, hj, hm⟩ := hL
  refine ⟨h, -(τ.map conj), -E, fun i => φ i * signMatrix ℤ h, hh, neg_conj_mem_siegel hτ, by rw [transpose_neg, hE], ?_, ?_, ?_⟩
  · have e : ∀ i, (TorsionPoints2.intMatrixCast4 ℚ (φ i * signMatrix ℤ h))ᵀ * -E * TorsionPoints2.intMatrixCast4 ℚ (φ i * signMatrix ℤ h) =
        -(signMatrix ℚ h * ((TorsionPoints2.intMatrixCast4 ℚ (φ i))ᵀ * E * TorsionPoints2.intMatrixCast4 ℚ (φ i)) * signMatrix ℚ h) := by
      intro i; rw [TorsionPoints2.int_matrix_cast_mul, int_cast_sign_matrix, transpose_mul, sign_matrix_transpose]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hPhi,
      sign_matrix_conj_symplectic_form, neg_neg]
  · intro i
    dsimp only
    rw [show (L.negateAndPrecompose c).j = -L.j from rfl]
    rw [TorsionPoints2.int_matrix_cast_mul, int_cast_sign_matrix, complex_structure_neg_conj, neg_neg]
    have e := hj i
    calc TorsionPoints2.intMatrixCast4 ℝ (φ i) * signMatrix ℝ h * (signMatrix ℝ h * Siegel2.hcLe2 τ * signMatrix ℝ h)
        = -(TorsionPoints2.intMatrixCast4 ℝ (φ i) * -Siegel2.hcLe2 τ) * signMatrix ℝ h := by
          rw [Matrix.mul_neg, neg_neg]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (TorsionPoints2.intMatrixCast4 ℝ (φ i)) (signMatrix ℝ h) (signMatrix ℝ h), sign_matrix_mul_self, Matrix.mul_one]
      _ = -L.j * (TorsionPoints2.intMatrixCast4 ℝ (φ i) * signMatrix ℝ h) := by
          rw [e]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, ⟨u', hURed, hrd⟩, hu⟩ := hm (c σ)
    refine ⟨TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers (signMatrix ℤ h) * u * TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers (signMatrix ℤ h), ⟨fun N => signMatrix ℤ h * u' N * signMatrix ℤ h, transport_data_neg_conj (hc σ) hURed, ?_⟩, ?_⟩
    · intro N
      rw [reduceMod_mul4, reduceMod_mul4, reduce_int_matrix_cast, hrd N]
      dsimp only
      rw [TorsionPoints2.int_matrix_cast_mul, TorsionPoints2.int_matrix_cast_mul]
    · intro i
      dsimp only
      rw [show (L.negateAndPrecompose c).ρ σ = L.ρ (c σ) from rfl]
      rw [TorsionPoints2.int_matrix_cast_mul, int_cast_sign_matrix]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (TorsionPoints2.intMatrixCast4 TorsionPoints2.ProfiniteIntegers (φ i)) (signMatrix TorsionPoints2.ProfiniteIntegers h) (signMatrix TorsionPoints2.ProfiniteIntegers h), sign_matrix_mul_self, Matrix.mul_one, hu i]
