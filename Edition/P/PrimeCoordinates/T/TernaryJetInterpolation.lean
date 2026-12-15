/- Reading edition
Builds homogeneous ternary polynomials whose jets under invertible 3×3 matrices
interpolate prescribed values modulo powers of X. Coefficients agree below the order of
divisibility, yielding dual interpolation matrices.
-/

module
public import P.PrimeCoordinates.T.TernaryPolynomialJetMatrices

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
namespace ConePoints
open MetricCone CompleteCATZeroSpace LocalModels SubmoduleModel.Sub FiniteRankModel
variable {K : Type} [Field K]

theorem jets_inverse_rows {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    jets H (ratio_scalar_descends (H⁻¹ 0)) = X * C X ∧ jets H (ratio_scalar_descends (H⁻¹ 1)) = X ∧ jets H (ratio_scalar_descends (H⁻¹ 2)) = 1 := by
  have e : ∀ r, Matrix.vecMul (H⁻¹ r) H = (1 : Matrix (Fin 3) (Fin 3) K) r := fun r => by
    rw [← Matrix.mul_apply_eq_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hH)]
  refine ⟨?_, ?_, ?_⟩ <;> simp [jets_linear_form, e]

theorem dvd_mul_sub_one {A : Type} [CommRing A] {t a b : A} (ha : t ∣ a - 1) (hb : t ∣ b - 1) : t ∣ a * b - 1 := by
  convert dvd_add (hb.mul_left a) ha using 1
  ring

private theorem coeff_eq_of_X_pow_dvd_sub {A : Type} [CommRing A] {G G' : A[X]} {q e : ℕ}
    (h : X ^ q ∣ G - G') (he : e < q) : G.coeff e = G'.coeff e := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 h e he

theorem exists_homogeneous_jet_one_zero {H H' : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) {l : Fin 3 → K}
    (h₁ : Matrix.vecMul l H 2 = 1) (h₀ : Matrix.vecMul l H' 2 = 0) (q : ℕ) :
    ∃ u : TernaryPolynomial K, u.IsHomogeneous q ∧ X ^ q ∣ jets H u - 1 ∧ X ∣ jets H' u := by
  set m := ratio_scalar_descends (H⁻¹ 2)
  refine ⟨m ^ q - (m - ratio_scalar_descends l) ^ q, ?_, ?_, ?_⟩
  · convert ((linearForm_homogeneous _).pow q).sub (((linearForm_homogeneous _).sub (linearForm_homogeneous _)).pow q) using 1
    simp
  · rw [map_sub, _root_.map_pow, _root_.map_pow, map_sub, (jets_inverse_rows hH).2.2, jets_linear_form, h₁]
    refine ⟨-(-C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1))) ^ q, ?_⟩
    simp only [_root_.map_one]
    ring
  · refine dvd_trans ?_ (map_dvd (jets H') (sub_dvd_pow_sub_pow m (m - ratio_scalar_descends l) q))
    simp [jets_linear_form, h₀]

variable {P : Type} [Fintype P] [DecidableEq P] {H : P → Matrix (Fin 3) (Fin 3) K} (hH : ∀ x, (H x).det ≠ 0)
  (pairwise_first_rows_independent : ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH pairwise_first_rows_independent

theorem exists_homogeneous_jet_indicator (q : ℕ) (x : P) : ∃ u : TernaryPolynomial K, u.IsHomogeneous ((Fintype.card P - 1) * (q * q)) ∧
    ∀ y, X ^ q ∣ jets (H y) u - if y = x then 1 else 0 := by
  have pair : ∀ y, y ≠ x → ∃ w : TernaryPolynomial K, w.IsHomogeneous q ∧ X ^ q ∣ jets (H x) w - 1 ∧ X ∣ jets (H y) w :=
    fun y hy => (pairwise_first_rows_independent x y (Ne.symm hy)).elim fun _ h => exists_homogeneous_jet_one_zero (hH x) h.1 h.2 q
  choose! w hw using pair
  refine ⟨∏ y ∈ Finset.univ.erase x, w y ^ q, ?_, fun z => ?_⟩
  · simpa [Finset.card_erase_of_mem, Finset.card_univ] using
      MvPolynomial.IsHomogeneous.prod (Finset.univ.erase x) (fun y => w y ^ q)
        (fun _ => q * q) fun y hy => (hw y (Finset.ne_of_mem_erase hy)).1.pow q
  rw [map_prod]
  split_ifs with hz
  · subst hz
    refine Finset.prod_induction _ (fun a => X ^ q ∣ a - 1) (fun _ _ => dvd_mul_sub_one) (by simp) fun y hy => ?_
    rw [_root_.map_pow]
    exact dvd_trans (hw y (Finset.ne_of_mem_erase hy)).2.1 (by simpa using sub_dvd_pow_sub_pow _ (1 : K[X][X]) q)
  · rw [sub_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩), _root_.map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hw z hz).2.2 q) _

theorem exists_dual_jet_matrices (q : ℕ) {n : ℕ} (hn : (Fintype.card P - 1) * (q * q) + q ≤ n) :
    ∃ S : P → Matrix (WittMultiIndex n) (JetCoeffIndex q) K, ∀ x y, monomialJetMatrix (H x) q n * S y = if x = y then 1 else 0 := by
  choose u hu hJNotMem2 using exists_homogeneous_jet_indicator hH pairwise_first_rows_independent q
  generalize (Fintype.card P - 1) * (q * q) = D at hn hu
  let F : P → JetCoeffIndex q → TernaryPolynomial K := fun y a =>
    u y * ratio_scalar_descends ((H y)⁻¹ 0) ^ (a.2 : ℕ) * ratio_scalar_descends ((H y)⁻¹ 1) ^ ((a.1 : ℕ) - a.2) * ratio_scalar_descends ((H y)⁻¹ 2) ^ (n - D - a.1)
  have hF : ∀ y a, (F y a).IsHomogeneous n := fun y a => by
    convert (((hu y).mul ((linearForm_homogeneous _).pow _)).mul ((linearForm_homogeneous _).pow _)).mul
      ((linearForm_homogeneous _).pow _) using 1
    omega
  refine ⟨fun y => coefficientMatrix (F y) n, fun x y => ?_⟩
  rw [monomialJetMatrix_mul_coeffMatrix _ _ (hF y)]
  ext a b
  simp only [jetCoeffMatrix]
  rw [coeff_eq_of_X_pow_dvd_sub (G' := if x = y then C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) else 0) ?_ a.1.2]
  · split_ifs with hxy
    · rw [coeff_C_mul_X_pow, Matrix.one_apply]
      obtain ⟨d, i⟩ := a
      obtain ⟨d', i'⟩ := b
      rcases eq_or_ne d d' with rfl | hd
      · simp [coeff_X_pow, Fin.ext_iff]
      · simp [hd, Fin.val_inj]
    · simp
  split_ifs with hxy
  · subst hxy
    obtain ⟨h0, h1, h2⟩ := jets_inverse_rows (hH x)
    have hb : (b.2 : ℕ) ≤ b.1 := by omega
    have hp : (X * C X : K[X][X]) ^ (b.2 : ℕ) * X ^ ((b.1 : ℕ) - b.2) = C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) := by
      rw [mul_pow, C_pow, mul_comm (X ^ (b.2 : ℕ) : K[X][X]), mul_assoc, ← pow_add, Nat.add_sub_cancel' hb]
    simp only [F, map_mul, _root_.map_pow, h0, h1, h2, one_pow, mul_one, mul_assoc, hp, ← sub_one_mul]
    exact dvd_mul_of_dvd_left (by simpa using hJNotMem2 x x) _
  · simp only [sub_zero, F, map_mul, _root_.map_pow]
    apply_rules [dvd_mul_of_dvd_left]
    simpa [hxy] using hJNotMem2 y x

end ConePoints
end AuxiliaryTheory.PrimeCoordinates
