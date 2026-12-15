/- Reading edition
Records monotonicity and algebraic closure of bounded polynomials, nonnegativity of count
plus discriminant, height scaling of powers and the volume of transcendence coordinates.
-/

import P.Arithmetic.H.HeightTransferStatements
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.HeightTransfer2

open MvPolynomial NumberField V.Vojta

section
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem bounded_mono141 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P := (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_variable2 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ Unit 1 1 0 0).2.2.1 i

theorem bounded_one : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ Unit g 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])

theorem bounded_mul36 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ Unit g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (polynomial_bound_properties2 σ Unit g g P 0).2.2.2.2.2.2.2.1 hP k

theorem bounded_rename34 {τ : Type} (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem exceptional_mono {R : Type} [CommRing R] {t : σ → R} (h : g ≤ g') : Exceptional2 g t → Exceptional2 g' t :=
  Exists.imp fun _ p => ⟨p.1, bounded_mono141 h p.2.1, p.2.2⟩

theorem alg_of_size_mono2 {R : Type} [CommRing R] {t : σ → R} {a : R} (h : g ≤ g') : AlgOfSize2 g t a → AlgOfSize2 g' t a :=
  exceptional_mono h

end

variable {M r N g g' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ}
  {p : Fin N → MvPolynomial (Fin (M + 1)) ℤ}

theorem Data2.pow (h : Data2 g B e p) (j : ℕ) (hg : g ≤ g') (hj : j * g ≤ g') : Data2 g' B e fun i => p i ^ j :=
  ⟨h.1.trans hg, fun l => ⟨(h.2.1 l).1, bounded_mono141 hg (h.2.1 l).2⟩, fun i => bounded_mono141 hj (bounded_pow (h.2.2 i) j)⟩

theorem count_add_log_discr_nonneg {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) :
    0 ≤ count2 B e y + Real.log |(discr F : ℝ)| :=
  add_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    ((Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm)

theorem logHeight_eval_pow {F : Type} [Field F] [NumberField F] (y : Fin (M + 1) → F) (j : ℕ) :
    Height.logHeight (fun i => aeval y (p i ^ j)) = j * Height.logHeight fun i => aeval y (p i) := by
  rw [← Height.logHeight_pow]
  congr 1
  funext i
  simp

namespace ImportedHeightTransferSite

variable (X : ImportedHeightTransferSite M)

abbrev independentParameterField4 : IndependentParameterField := ⟨X.K, Fin X.n, X.x ∘ X.T, X.basis.1⟩

theorem basis_card_le_coord_count : X.n ≤ M + 1 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp

theorem transcendence_coord_ne_zero (i : Fin X.n) : X.x (X.T i) ≠ 0 := X.basis.1.ne_zero i

theorem volume_coords_eq_inv_prod : X.determinantValue (X.x ∘ X.T) = (∏ i, X.x (X.T i))⁻¹ := by
  rw [determinantValue, ← Finset.prod_inv_distrib, ← Matrix.det_diagonal]
  congr 1
  ext i j
  by_cases h : i = j
  · simp [X.dual, h]
  · simp [X.dual, h, Ne.symm h]

variable {X}

theorem Size2.mono (h : X.Size2 g) (hg : g ≤ g') : X.Size2 g' := fun b => alg_of_size_mono2 hg (h b)

theorem CoordinateDomination.pow {m k : ℕ} {f : X.K} (h : X.CoordinateDomination B m k f) (j : ℕ) :
    X.CoordinateDomination B (m * j) (k * j) (f ^ j) := fun O b a c d => (h O b a c d).imp fun u hu =>
  ⟨hu.1, by rw [pow_mul, pow_mul, ← mul_pow, ← div_pow]; exact pow_mem hu.2.1 j, hu.2.2⟩

end ImportedHeightTransferSite

end ArithmeticCore.HeightTransfer2
