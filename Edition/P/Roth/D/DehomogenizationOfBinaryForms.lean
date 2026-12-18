/- Reading edition
Studies dehomogenization, the algebra map sending the first variable to `X` and the
second variable to `1` over a commutative ring. Homogenization in degree `d` inverts
it on homogeneous degree-`d` forms, so it is injective on those forms. It gives
coefficient and degree formulas, a homogeneous preimage for polynomials of degree at
most `n`, evaluation at `(1, 0)`, and compatibility with coefficient ring maps. Over a
field, it preserves squarefreeness of homogeneous forms. The name
`dehomogenize_injective` omits the homogeneous restriction. Another module uses that
name, so it stays unchanged.
-/

module
public import P.Roth.B.BinaryWittAuxiliaryConstructionCriteria

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open MvPolynomial

def dehomogenize8 (R : Type) [CommRing R] : MvPolynomial (Fin 2) R →ₐ[R] Polynomial R :=
  aeval ![Polynomial.X, 1]

variable {R : Type} [CommRing R]

theorem homogenize_dehomogenize {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (dehomogenize8 R F).homogenize d = F :=
  Polynomial.homogenize_eq_of_isHomogeneous hF rfl

theorem degree_eq_of_mem_support {F : MvPolynomial (Fin 2) R} {d : ℕ}
    (hF : F.IsHomogeneous d) {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h

theorem coeff_dehomogenize (F : MvPolynomial (Fin 2) R) (k : ℕ) :
    (dehomogenize8 R F).coeff k = ∑ m ∈ F.support, if m 0 = k then F.coeff m else 0 := by
  rw [dehomogenize8, aeval_def, eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rcases eq_or_ne (m 0) k with h | h
  · subst h
    simp [Fin.prod_univ_two, Polynomial.algebraMap_eq]
  · simp [Fin.prod_univ_two, Polynomial.algebraMap_eq, h, h.symm]

theorem coeff_dehomogenize_of_le {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    {k : ℕ} (hk : k ≤ d) :
    (dehomogenize8 R F).coeff k = F.coeff (Finsupp.single 0 k + Finsupp.single 1 (d - k)) := by
  have h := Polynomial.coeff_homogenize (dehomogenize8 R F) d
    (Finsupp.single 0 k + Finsupp.single 1 (d - k))
  rw [homogenize_dehomogenize hF] at h
  rw [h]
  simp [Nat.add_sub_cancel' hk]

theorem natDegree_dehomogenize_le4 {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    (dehomogenize8 R F).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_dehomogenize]
  refine Finset.sum_eq_zero fun m hm => ?_
  have h := degree_eq_of_mem_support hF hm
  rw [ite_eq_right_iff]
  intro
  omega

theorem dehomogenize_injective {F G : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (hG : G.IsHomogeneous d) (h : dehomogenize8 R F = dehomogenize8 R G) : F = G := by
  rw [← homogenize_dehomogenize hF, ← homogenize_dehomogenize hG, h]

theorem exists_homogeneous_dehomogenize_eq (g : Polynomial R) {n : ℕ} (hn : g.natDegree ≤ n) :
    ∃ G : MvPolynomial (Fin 2) R, G.IsHomogeneous n ∧ dehomogenize8 R G = g :=
  ⟨g.homogenize n, Polynomial.isHomogeneous_homogenize g, Polynomial.aeval_homogenize_X_one g hn⟩

theorem eval_one_zero {F : MvPolynomial (Fin 2) R} {d : ℕ} (hF : F.IsHomogeneous d) :
    eval ![1, 0] F = F.coeff (Finsupp.single 0 d) := by
  rw [eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)]
  · simp [Fin.prod_univ_two]
  · intro m hm hMAux
    have h := degree_eq_of_mem_support hF hm
    have h1 : m 1 ≠ 0 := by
      intro h1
      apply hMAux
      ext i
      fin_cases i <;> simp <;> omega
    simp [Fin.prod_univ_two, zero_pow h1]
  · intro hm
    simp [notMem_support_iff.mp hm]

theorem dehomogenize_map2 {S : Type} [CommRing S] (φ : R →+* S) (F : MvPolynomial (Fin 2) R) :
    dehomogenize8 S (MvPolynomial.map φ F) = (dehomogenize8 R F).map φ := by
  have h : (dehomogenize8 S).toRingHom.comp (MvPolynomial.map φ) =
      (Polynomial.mapRingHom φ).comp (dehomogenize8 R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [dehomogenize8]
    · intro i
      fin_cases i <;> simp [dehomogenize8]
  exact RingHom.congr_fun h F

theorem squarefree_dehomogenize {K : Type} [Field K] {F : MvPolynomial (Fin 2) K} {d : ℕ}
    (hF : F.IsHomogeneous d) (hsq : Squarefree F) : Squarefree (dehomogenize8 K F) := by
  have hF' := homogenize_dehomogenize hF
  have hFImageNeZero : dehomogenize8 K F ≠ 0 := by
    intro h0
    apply hsq.ne_zero
    rw [← hF', h0, Polynomial.homogenize_zero]
  intro g ⟨h, hgh⟩
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hFImageNeZero (by simpa using hgh)
  have hHNeZero : h ≠ 0 := by
    rintro rfl
    exact hFImageNeZero (by simpa using hgh)
  have hDegreeSumLeD : g.natDegree + g.natDegree + h.natDegree ≤ d := by
    have := natDegree_dehomogenize_le4 hF
    rwa [hgh, Polynomial.natDegree_mul (mul_ne_zero hg0 hg0) hHNeZero,
      Polynomial.natDegree_mul hg0 hg0] at this
  obtain ⟨k, hdk, hk⟩ : ∃ k, d = g.natDegree + g.natDegree + k ∧ h.natDegree ≤ k :=
    ⟨d - (g.natDegree + g.natDegree), by omega, by omega⟩
  have hFHomogenizeFactorization : F = g.homogenize g.natDegree * g.homogenize g.natDegree * h.homogenize k := by
    rw [← hF', hgh, hdk, Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le hk,
      Polynomial.homogenize_mul _ _ le_rfl le_rfl]
  have hu := (hsq _ ⟨_, hFHomogenizeFactorization⟩).map (dehomogenize8 K)
  rwa [show dehomogenize8 K (g.homogenize g.natDegree) = g from
    Polynomial.aeval_homogenize_X_one g le_rfl] at hu

end ArithmeticCore.Roth2
