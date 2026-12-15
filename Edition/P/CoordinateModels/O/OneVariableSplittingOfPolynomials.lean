/- Reading edition
Defines mutually inverse algebra maps viewing a multivariable polynomial as a polynomial
in one chosen variable over the subalgebra avoiding it, compatible with partial
derivatives, plus exact-weight lemmas for monomials, products and determinants.
-/

module
public import P.CoordinateModels.W.WittExponentialsAndCoefficientSpans
public import P.CoordinateModels.S.SaturationAndSplitGadgetIndependence

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting
open MvPolynomial

section theta
variable {σ K : Type} [DecidableEq σ] [CommRing K]

variable (K) in
abbrev IsAdapted (y : σ) : Subalgebra K (MvPolynomial σ K) := supported K {u | u ≠ y}

omit [DecidableEq σ] in
theorem X_mem_avoiding {y u : σ} (h : u ≠ y) : (X u : MvPolynomial σ K) ∈ IsAdapted K y :=
  (supported_eq_range_rename _).ge ((AlgHom.mem_range _).2 ⟨X ⟨u, h⟩, rename_X _ _⟩)

variable (K) in
def θ (y : σ) : MvPolynomial σ K →ₐ[K] Polynomial (IsAdapted K y) :=
  aeval fun u => if h : u = y then Polynomial.X else Polynomial.C ⟨X u, X_mem_avoiding h⟩

variable (K) in
def ε (y : σ) : Polynomial (IsAdapted K y) →ₐ[IsAdapted K y] MvPolynomial σ K := Polynomial.aeval (X y)

variable {y : σ}

theorem toPoly_X_self : θ K y (X y) = Polynomial.X := by simp [θ]

theorem toPoly_X_ne {u : σ} (h : u ≠ y) :
    θ K y (X u) = Polynomial.C ⟨X u, X_mem_avoiding h⟩ := by simp [θ, h]

theorem toPoly_coe (a : IsAdapted K y) : θ K y a = Polynomial.C a := by
  let ι : MvPolynomial {u // u ≠ y} K →ₐ[K] IsAdapted K y := (rename Subtype.val).codRestrict _
    fun b => (supported_eq_range_rename _).ge (AlgHom.mem_range_self _ b)
  have key : (θ K y).comp (rename Subtype.val) = Polynomial.CAlgHom.comp ι := algHom_ext fun u => by
    rw [AlgHom.comp_apply, rename_X, toPoly_X_ne u.2]
    exact congrArg Polynomial.C (Subtype.ext (rename_X _ _).symm)
  obtain ⟨b, hb⟩ := (AlgHom.mem_range _).1 ((supported_eq_range_rename _).le a.2)
  obtain rfl : ι b = a := Subtype.ext hb
  exact DFunLike.congr_fun key b

omit [DecidableEq σ] in
theorem fromPoly_X : ε K y Polynomial.X = X y := by simp [ε]

omit [DecidableEq σ] in
theorem fromPoly_C (a : IsAdapted K y) : ε K y (Polynomial.C a) = a := by simp [ε]

theorem fromPoly_toPoly (Q : MvPolynomial σ K) : ε K y (θ K y Q) = Q := by
  refine DFunLike.congr_fun (f := ((ε K y).restrictScalars K).comp (θ K y)) (g := AlgHom.id K _)
    (algHom_ext fun u => ?_) Q
  by_cases h : u = y
  · subst h; exact (congrArg (ε K u) toPoly_X_self).trans fromPoly_X
  · exact (congrArg (ε K y) (toPoly_X_ne h)).trans (fromPoly_C _)

theorem toPoly_fromPoly (f : Polynomial (IsAdapted K y)) : θ K y (ε K y f) = f := by
  induction f using Polynomial.induction_on with
  | C a => rw [fromPoly_C, toPoly_coe]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul, map_mul, h, fromPoly_X, toPoly_X_self]

theorem toPoly_pderiv (Q : MvPolynomial σ K) : θ K y (pderiv y Q) = Polynomial.derivative (θ K y Q) := by
  induction Q using MvPolynomial.induction_on with
  | C c => rw [pderiv_C, map_zero, ← algebraMap_eq, AlgHom.commutes, Polynomial.algebraMap_apply,
      Polynomial.derivative_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P u hP =>
    by_cases h : u = y
    · subst h; simp [hP, Polynomial.derivative_mul, toPoly_X_self]; ring
    · simp [hP, Polynomial.derivative_mul, toPoly_X_ne h, pderiv_X_of_ne h, mul_comm]

theorem monomial_erase_mem (a : σ →₀ ℕ) (c : K) : monomial (a.erase y) c ∈ IsAdapted K y := by
  refine mem_supported.2 fun u hu => ?_
  obtain ⟨d, hd, hu⟩ := (mem_vars_iff_mem_support u).1 hu
  rw [Finset.mem_singleton.1 (support_monomial_subset hd), Finsupp.support_erase] at hu
  exact (Finset.mem_erase.1 hu).1

theorem toPoly_monomial (a : σ →₀ ℕ) (c : K) :
    θ K y (monomial a c) =
      Polynomial.monomial (a y) ⟨monomial (a.erase y) c, monomial_erase_mem a c⟩ := by
  refine (congrArg (θ K y) ?_).trans (toPoly_fromPoly _)
  rw [ε, Polynomial.aeval_monomial, X_pow_eq_monomial]
  show monomial a c = monomial (a.erase y) c * monomial (Finsupp.single y (a y)) 1
  rw [monomial_mul_monomial, mul_one, Finsupp.erase_add_single]
end theta

section degree
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [CommRing K]
  {ω : ι → ℝ}

omit [Fact p.Prime] [DecidableEq ι] in
theorem multiIndexWeight_single (v : CoordIndex dep) (k : ℕ) :
    indexWeight p ω (Finsupp.single v k) = k * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem monomial_mem_exactWeight {a : WittMultiIndex dep} {γ : ℝ} (h : indexWeight p ω a = γ) (c : K) :
    monomial a c ∈ exactWeight p dep K ω γ := by
  classical
  exact mem_exactWeight_iff.2 fun b hb => by
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb); exact h

omit [DecidableEq ι] in
theorem prod_mem_exactWeight {κ : Type} (s : Finset κ) {f : κ → CoordPolynomial K dep} {g : κ → ℝ}
    (h : ∀ i ∈ s, f i ∈ exactWeight p dep K ω (g i)) : ∏ i ∈ s, f i ∈ exactWeight p dep K ω (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact monomial_mem_exactWeight (a := 0) (map_zero _) 1
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact weightedHomog_mul_mem (h i (Finset.mem_cons_self i s)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

omit [DecidableEq ι] in
theorem det_mem_exactWeight {n : ℕ} {M : Matrix (Fin n) (Fin n) (CoordPolynomial K dep)} {r c : Fin n → ℝ}
    (h : ∀ i k, M i k ∈ exactWeight p dep K ω (r i - c k)) : M.det ∈ exactWeight p dep K ω (∑ i, (r i - c i)) := by
  rw [Matrix.det_apply]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hs := prod_mem_exactWeight Finset.univ fun i _ => h (s i) i
  rw [Finset.sum_sub_distrib, Equiv.sum_comp s r, ← Finset.sum_sub_distrib] at hs
  rw [Units.smul_def]; exact zsmul_mem hs _

theorem toPoly_coeff_mem_exactWeight {y : CoordIndex dep} {Q : CoordPolynomial K dep} {γ : ℝ} (h : Q ∈ exactWeight p dep K ω γ) (k : ℕ) :
    ((θ K y Q).coeff k : CoordPolynomial K dep) ∈ exactWeight p dep K ω (γ - k * (ω y.1.1 * coordWeight p y)) := by
  rw [Q.as_sum, map_sum, Polynomial.finsetSum_coeff, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [toPoly_monomial, Polynomial.coeff_monomial]
  split_ifs with hk
  · refine monomial_mem_exactWeight ?_ _
    rw [eq_sub_iff_add_eq, ← hk, ← multiIndexWeight_single, ← multiIndexWeight_add, Finsupp.erase_add_single]
    exact mem_exactWeight_iff.1 h a ha
  · exact zero_mem _
end degree

end AuxiliaryTheory.CoordinateModels.WittPolynomials.OneVariableSplitting
