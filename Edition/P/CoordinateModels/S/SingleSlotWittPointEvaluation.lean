/- Reading edition
Restricts polynomials to one Witt variable, defines Witt vectors supported in a single
slot, and uses evaluation at such points to recover coefficients of polynomials converting
addition into multiplication.
-/

module
public import P.CoordinateModels.I.IntegralStructureConstantsOfDOperators

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.residueLifting
open MvPolynomial WittAuxiliary.WittVanishing

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def restrictToVar (v : CoordIndex dep) : CoordPolynomial A dep →ₐ[A] Polynomial A :=
  aeval fun u => if u = v then Polynomial.X else 0

theorem restrictToVar_coeff (v : CoordIndex dep) (T : CoordPolynomial A dep) (s : ℕ) :
    (restrictToVar v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [show restrictToVar v (C a) = Polynomial.C a from aeval_C _ _, Polynomial.coeff_C, coeff_C]
    simp only [eq_comm (a := (0 : WittMultiIndex dep)), Finsupp.single_eq_zero]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    have hX : restrictToVar v (X u : CoordPolynomial A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
    rw [map_mul, hX, coeff_mul_X']
    by_cases hu : u = v
    · subst hu
      rcases s with _ | s
      · simp
      · simp [Polynomial.coeff_mul_X, hP, Finsupp.single_add]
    · simp [hu]

def singleWittPoint (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : CoordinateFamily p ι S :=
  Pi.single l (shiftedTeich p i τ)

theorem singleWittPoint_coeff {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (singleWittPoint p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  rw [singleWittPoint, Pi.single_apply]
  by_cases h : l' = l <;> simp [h, shiftedTeich_coeff]

theorem p_smul_singleWittPoint {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • singleWittPoint p l i τ = singleWittPoint p l (i + 1) (τ ^ p) := by
  ext l' j
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  rcases j with _ | j
  · simp [WittVector.mul_charP_coeff_zero, singleWittPoint_coeff]
  · rw [WittVector.mul_charP_coeff_succ, singleWittPoint_coeff, singleWittPoint_coeff]
    by_cases h : l' = l ∧ j = i <;> simp [h, (Fact.out : p.Prime).ne_zero]

theorem ev_singleWittPoint_X_pow (v : CoordIndex dep) (m : ℕ) (T : CoordPolynomial A dep) :
    ev A dep (singleWittPoint p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T =
      Polynomial.expand A m (restrictToVar v T) := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine algHom_ext fun u => ?_
  have hX : restrictToVar v (X u : CoordPolynomial A dep) = if u = v then Polynomial.X else 0 := aeval_X _ _
  rw [ev_X, singleWittPoint_coeff, AlgHom.comp_apply, hX]
  rcases eq_or_ne u v with rfl | h
  · simp
  · rw [if_neg h, if_neg fun ⟨a, b⟩ => h (Subtype.ext (Prod.ext a b)), map_zero]

omit [DecidableEq ι] in
theorem ev_nsmul_eq_pow {S : Type} [CommRing S] [Algebra A S] {T : CoordPolynomial A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : CoordinateFamily p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : CoordinateFamily p ι S)
    (k : ℕ) : ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, pow_zero, ev_zero, h0, map_one]
  | succ k ih => rw [succ_nsmul, h, ih, ← pow_succ]

theorem ev_singleWittPoint_coeff_mul_p [CharP A p] {T : CoordPolynomial A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : CoordinateFamily p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T)
    (v : CoordIndex dep) (s : ℕ) :
    (ev A dep (singleWittPoint p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  rw [← p_smul_singleWittPoint, ev_nsmul_eq_pow h0 h, ← pow_one (Polynomial.X : Polynomial A), ev_singleWittPoint_X_pow,
    Polynomial.expand_one, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, restrictToVar_coeff, frobenius_def]

theorem ev_singleWittPoint_top {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : CoordPolynomial A dep) :
    ev A dep (singleWittPoint p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  rw [← ev_zero (p := p) (ι := ι) (S := S) T]
  congr 1
  refine algHom_ext fun u => ?_
  rw [ev_X, ev_X, singleWittPoint_coeff, if_neg]
  · simp
  · rintro ⟨hl, hi⟩
    exact absurd (hi ▸ hl ▸ u.2) (lt_irrefl _)

end AuxiliaryTheory.CoordinateModels.WittPolynomials.residueLifting
