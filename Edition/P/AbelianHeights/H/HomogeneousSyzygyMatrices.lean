/- Reading edition
Shows that over a Noetherian base, every twisted homogeneous polynomial matrix has a
homogeneous syzygy matrix whose image is its kernel, by splitting kernel generators into
twisted homogeneous components.
-/

module
public import P.AbelianHeights.C.CechComplexStatementCatalog

public section

universe u

namespace ArithmeticCore.AbelianHeights2.AlgebraicTools

open MvPolynomial

variable {ι B : Type*} [CommRing B]

private noncomputable def degreeComponent (m : ℤ) : MvPolynomial ι B →ₗ[B] MvPolynomial ι B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem degreeComponent_coeff (m : ℤ) (p : MvPolynomial ι B) (e : ι →₀ ℕ) :
    (degreeComponent m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [degreeComponent, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [degreeComponent, hm]

private theorem degreeComponent_isHomogeneous {m : ℤ} {p : MvPolynomial ι B}
    (h : degreeComponent m p ≠ 0) :
    ∃ n : ℕ, (n : ℤ) = m ∧ (degreeComponent m p).IsHomogeneous n := by
  by_cases hm : 0 ≤ m
  · refine ⟨m.toNat, by omega, ?_⟩
    simpa only [degreeComponent, hm, ite_true] using homogeneousComponent_isHomogeneous m.toNat p
  · simp [degreeComponent, hm] at h

private theorem degreeComponent_mul_homogeneous {f : MvPolynomial ι B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial ι B) :
    degreeComponent (n + m) (f * q) = f * degreeComponent m q := by
  classical
  ext e
  rw [degreeComponent_coeff, coeff_mul, coeff_mul]
  simp only [degreeComponent_coeff]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

variable {a b : ℕ}

private noncomputable def twistedComponent (t : Fin b → ℤ) (d : ℤ) (v : Fin b → MvPolynomial ι B) :
    Fin b → MvPolynomial ι B :=
  fun l => degreeComponent (d - t l) (v l)

private def twistedDegreeSupport (t : Fin b → ℤ) (v : Fin b → MvPolynomial ι B) : Finset ℤ :=
  Finset.univ.biUnion fun l => (v l).support.image fun e => (e.degree : ℤ) + t l

private theorem sum_twistedComponent (t : Fin b → ℤ) (v : Fin b → MvPolynomial ι B) :
    ∑ d ∈ twistedDegreeSupport t v, twistedComponent t d v = v := by
  funext l
  ext e
  have hDegreeShiftIff : ∀ d : ℤ, (e.degree : ℤ) = d - t l ↔ e.degree + t l = d := fun d => by omega
  simp only [Finset.sum_apply, coeff_sum, twistedComponent, degreeComponent_coeff, hDegreeShiftIff,
    Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · by_contra hNonzero
    exact h (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ _,
      Finset.mem_image.2 ⟨e, mem_support_iff.2 (Ne.symm hNonzero), rfl⟩⟩)

private theorem mulVec_twistedComponent {D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)}
    {ta : Fin a → ℤ} {tb : Fin b → ℤ}
    (hD : ∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n)
    (d : ℤ) (v : Fin b → MvPolynomial ι B) :
    D.mulVec (twistedComponent tb d v) = twistedComponent ta d (D.mulVec v) := by
  funext k
  simp only [twistedComponent, Matrix.mulVec, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, degreeComponent_mul_homogeneous hh]

theorem exists_homogeneous_syzygy_matrix : HomogeneousSyzygyExists.{u} := by
  intro ι B _ _ _ a b D ta tb hD
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (LinearMap.ker D.mulVecLin)
  have hMulVecZero : ∀ v ∈ s, D.mulVec v = 0 := fun v hWitness => by
    simpa using (hs ▸ Submodule.subset_span hWitness : v ∈ LinearMap.ker D.mulVecLin)
  let P := s.sigma fun v => twistedDegreeSupport tb v
  let e := P.equivFin
  let col : Fin P.card → Fin b → MvPolynomial ι B :=
    fun j => twistedComponent tb (e.symm j).1.2 (e.symm j).1.1
  have hcol : ∀ j, D.mulVec (col j) = 0 := fun j => by
    have hWitness : (e.symm j).1.1 ∈ s := (Finset.mem_sigma.1 (e.symm j).2).1
    simp only [col, mulVec_twistedComponent hD, hMulVecZero _ hWitness]
    funext k
    simp [twistedComponent]
  refine ⟨P.card, fun j => (e.symm j).1.2, Matrix.of fun l j => col j l, ?_, ?_, ?_⟩
  · intro k j h
    obtain ⟨n, hn, hh⟩ := degreeComponent_isHomogeneous h
    exact ⟨n, hn, hh⟩
  · refine Matrix.ext fun k j => ?_
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (hcol j) k
  · intro v hWitness
    have hmem : v ∈ Submodule.span (MvPolynomial ι B) (s : Set (Fin b → MvPolynomial ι B)) := by
      rw [hs]
      simpa using hWitness
    obtain ⟨f, -, rfl⟩ := Submodule.mem_span_finset.1 hmem
    refine ⟨fun j => f (e.symm j).1.1, ?_⟩
    have hsum : ∑ x ∈ s, f x • x = ∑ j, f (e.symm j).1.1 • col j := by
      calc ∑ x ∈ s, f x • x = ∑ x ∈ P, f x.1 • twistedComponent tb x.2 x.1 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only
            rw [← Finset.smul_sum, sum_twistedComponent]
        _ = ∑ j, f (e.symm j).1.1 • col j := by
            rw [← Finset.sum_coe_sort P]
            exact (e.symm.sum_comp fun x => f x.1.1 • twistedComponent tb x.1.2 x.1.1).symm
    rw [hsum]
    funext l
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, col, mul_comm]

end ArithmeticCore.AbelianHeights2.AlgebraicTools
