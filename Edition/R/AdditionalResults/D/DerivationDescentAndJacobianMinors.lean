/- Reading edition
Descends derivations killing a generator to the quotient by that principal ideal, reduces
determinants with a unit row or column to minors, and shows a Jacobian determinant avoids
a proper ideal after unit rescaling.
-/

import Mathlib
import R.AdditionalResults.J.JacobianChartSectionAlgebra
import R.AdditionalResults.I.InducedChartsOnCoordinateSubschemes
import R.AdditionalResults.N.NormalCrossingsCentersInHypersurfaces
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

section SchemeCharts

private theorem flat_map_mem_non_zero_divisors {R A : Type u} [CommRing R]
    [CommRing A] [Algebra R A] [Module.Flat R A] {r : R} (hr : r ∈ nonZeroDivisors R) :
    algebraMap R A r ∈ nonZeroDivisors A := by
  have key : ∀ x : A, algebraMap R A r * x = 0 → x = 0 := by
    intro x hx
    have hSmulEq : r • x = r • (0 : A) := by
      rw [smul_zero, Algebra.smul_def]
      exact hx
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors hr hSmulEq
  rw [mem_nonZeroDivisors_iff]
  exact ⟨key, fun x hx => key x (by rw [mul_comm]; exact hx)⟩

private theorem coord_mem_non_zero_divisors {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (hU : IsAffineOpen U)
    (c : EtaleCoordinateChart p U m) (j : Fin m) :
    c.coord2 j ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) := by
  let _ : Algebra (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) := c.algebra
  have : Algebra.Etale (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    c.algebra_etale hU
  have : Module.Flat (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)) :=
    inferInstance
  have halg : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      = c.polynomialMap := c.algebra_map_eq_polynomial_map
  have hXNeZero : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  have hXSpec : (MvPolynomial.X (ULift.up.{u} j) : MvPolynomial (ULift.{u} (Fin m)) k)
      ∈ nonZeroDivisors (MvPolynomial (ULift.{u} (Fin m)) k) :=
    mem_nonZeroDivisors_of_ne_zero hXNeZero
  have key : (algebraMap (MvPolynomial (ULift.{u} (Fin m)) k) ↑(X.presheaf.obj (op U)))
      (MvPolynomial.X (ULift.up.{u} j)) ∈ nonZeroDivisors ↑(X.presheaf.obj (op U)) :=
    flat_map_mem_non_zero_divisors hXSpec
  rw [halg] at key
  rwa [c.polynomial_map_X j] at key

end SchemeCharts

section BoundaryData

variable {R : Type*} [CommRing R]

theorem exists_unit_of_span_eq {a b : R} (hb : b ∈ nonZeroDivisors R)
    (h : Ideal.span ({a} : Set R) = Ideal.span ({b} : Set R)) :
    ∃ u : Rˣ, a = (u : R) * b := by
  have ha : a ∈ Ideal.span ({b} : Set R) := by
    rw [← h]
    exact Ideal.mem_span_singleton_self a
  have hb' : b ∈ Ideal.span ({a} : Set R) := by
    rw [h]
    exact Ideal.mem_span_singleton_self b
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp hb'
  have hbRegular : ∀ z : R, z * b = 0 → z = 0 := (mem_nonZeroDivisors_iff.mp hb).2
  have hDcSubOne : (d * c - 1) * b = 0 := by
    have hx : d * c * b = b := by rw [mul_assoc, hc, hd]
    rw [sub_mul, one_mul, hx, sub_self]
  have hdc : d * c = 1 := sub_eq_zero.mp (hbRegular _ hDcSubOne)
  refine ⟨⟨c, d, by rw [mul_comm]; exact hdc, hdc⟩, hc.symm⟩

end BoundaryData

section TransformData

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

theorem derivation_preserves_span {B : Type*} [CommRing B] [Algebra k B]
    (D : Derivation k B B) (h : B) (hD : D h = 0) :
    ∀ x ∈ Ideal.span ({h} : Set B), D x ∈ Ideal.span ({h} : Set B) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [Derivation.leibniz, hD, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self h)

theorem derivation_preserves_ker (π : R →ₐ[k] S) (h : R)
    (hKerEq17 : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) :
    ∀ r : R, π r = 0 → π (D r) = 0 := by
  intro r hr
  have hrk : r ∈ Ideal.span ({h} : Set R) := by
    rw [← hKerEq17]
    exact hr
  have h2 : D r ∈ Ideal.span ({h} : Set R) := derivation_preserves_span D h hD r hrk
  rw [← hKerEq17] at h2
  have h3 : π.toRingHom (D r) = 0 := RingHom.mem_ker.mp h2
  exact h3

def descendDerivation (π : R →ₐ[k] S) (hπ : Function.Surjective π) (h : R)
    (hKerEq17 : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) : Derivation k S S :=
  D.liftOfSurjective hπ (derivation_preserves_ker π h hKerEq17 D hD)

theorem descendDerivation_apply (π : R →ₐ[k] S) (hπ : Function.Surjective π)
    (h : R) (hKerEq17 : RingHom.ker π.toRingHom = Ideal.span ({h} : Set R))
    (D : Derivation k R R) (hD : D h = 0) (r : R) :
    descendDerivation π hπ h hKerEq17 D hD (π r) = π (D r) :=
  D.liftOfSurjective_apply hπ (derivation_preserves_ker π h hKerEq17 D hD) r

end TransformData

section ResolutionTower

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

private theorem det_eq_submatrix_of_first_row (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (h : ∀ b : Fin (n + 1), M 0 b = if b = 0 then (1 : R) else 0) :
    M.det = (M.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [h, Fin.succAbove_zero]
  · intro b _ hb
    simp [h b, hb]
  · intro hb
    exact absurd (Finset.mem_univ (0 : Fin (n + 1))) hb

theorem det_eq_minor_of_unit_row (e : ι ≃ Fin (n + 1)) (M : Matrix ι ι R)
    (h : ∀ b : ι, M (e.symm 0) b = if b = e.symm 0 then (1 : R) else 0) :
    M.det =
      (M.submatrix (fun i : Fin n => e.symm i.succ) (fun i : Fin n => e.symm i.succ)).det := by
  have hN : ∀ b : Fin (n + 1),
      (M.submatrix e.symm e.symm) 0 b = if b = 0 then (1 : R) else 0 := by
    intro b
    simp only [Matrix.submatrix_apply]
    rw [h (e.symm b)]
    by_cases hb : b = 0
    · simp [hb]
    · have hSymmNe : ¬ (e.symm b = e.symm 0) := fun hc => hb (e.symm.injective hc)
      rw [if_neg hSymmNe, if_neg hb]
  have h2 := det_eq_submatrix_of_first_row (M.submatrix e.symm e.symm) hN
  rw [Matrix.det_submatrix_equiv_self] at h2
  rw [h2, Matrix.submatrix_submatrix]
  rfl

theorem det_eq_minor_of_unit_col (e : ι ≃ Fin (n + 1)) (M : Matrix ι ι R)
    (h : ∀ a : ι, M a (e.symm 0) = if a = e.symm 0 then (1 : R) else 0) :
    M.det =
      (M.submatrix (fun i : Fin n => e.symm i.succ) (fun i : Fin n => e.symm i.succ)).det := by
  have h' : ∀ b : ι, M.transpose (e.symm 0) b = if b = e.symm 0 then (1 : R) else 0 :=
    fun b => h b
  have h1 := det_eq_minor_of_unit_row e M.transpose h'
  rw [Matrix.det_transpose] at h1
  rw [h1, ← Matrix.transpose_submatrix, Matrix.det_transpose]

end ResolutionTower

section LocalGeometry

variable {k : Type*} [CommRing k] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_deriv_mul_sub_mem {B : Type*} [CommRing B] [Algebra k B]
    (δ : ι → Derivation k B B) (v x : ι → B) (m : Ideal B) (hx : ∀ b : ι, x b ∈ m) :
    (Matrix.of fun a b : ι => δ a (v b * x b)).det
        - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b ∈ m := by
  have h1 : (Matrix.of fun a b : ι => δ a (v b * x b)).map (Ideal.Quotient.mk m)
      = ((Matrix.of fun a b : ι => δ a (x b)).map (Ideal.Quotient.mk m))
          * Matrix.diagonal (fun b : ι => (Ideal.Quotient.mk m) (v b)) := by
    ext a b
    rw [Matrix.mul_diagonal]
    simp only [Matrix.map_apply, Matrix.of_apply]
    have hl : δ a (v b * x b) = v b * δ a (x b) + x b * δ a (v b) := by
      rw [Derivation.leibniz]
      simp [smul_eq_mul]
    rw [hl, map_add, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (hx b),
      zero_mul, add_zero]
    ring
  have key : (Ideal.Quotient.mk m) ((Matrix.of fun a b : ι => δ a (v b * x b)).det
      - (Matrix.of fun a b : ι => δ a (x b)).det * ∏ b : ι, v b) = 0 := by
    rw [map_sub, map_mul, map_prod, RingHom.map_det, RingHom.map_det,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, h1, Matrix.det_mul,
      Matrix.det_diagonal]
    ring
  exact Ideal.Quotient.eq_zero_iff_mem.mp key

theorem jacobian_det_not_mem_comap {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    (q : R →+* S) (δ : ι → Derivation k R R) (δ' : ι → Derivation k S S)
    (hCommute37 : ∀ (a : ι) (r : R), q (δ a r) = δ' a (q r))
    (f : ι → R) (v : ι → Sˣ) (x : ι → S) (hf : ∀ b : ι, q (f b) = (v b : S) * x b)
    (m : Ideal S) (hm : m ≠ ⊤) (hx : ∀ b : ι, x b ∈ m)
    (hDetEq22 : IsUnit (Matrix.of fun a b : ι => δ' a (x b)).det) :
    (Matrix.of fun a b : ι => δ a (f b)).det ∉ Ideal.comap q m := by
  intro hmem
  have hq : q (Matrix.of fun a b : ι => δ a (f b)).det ∈ m := Ideal.mem_comap.mp hmem
  have h1 : q (Matrix.of fun a b : ι => δ a (f b)).det
      = (Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    refine congrArg Matrix.det ?_
    ext a b
    simp only [Matrix.map_apply, Matrix.of_apply]
    rw [hCommute37 a (f b), hf b]
  rw [h1] at hq
  have h2 : ((Matrix.of fun a b : ι => δ' a ((v b : S) * x b)).det
      - (Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, (v b : S)) ∈ m :=
    det_deriv_mul_sub_mem δ' (fun b : ι => (v b : S)) x m hx
  have h3 : ((Matrix.of fun a b : ι => δ' a (x b)).det * ∏ b : ι, (v b : S)) ∈ m := by
    have h4 := m.sub_mem hq h2
    simpa using h4
  have hpu : IsUnit (∏ b : ι, (v b : S)) := by
    refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one ?_
    intro b _
    exact (v b).isUnit
  obtain ⟨w, hw⟩ := hDetEq22.mul hpu
  have hwMemM : (w : S) ∈ m := by rw [hw]; exact h3
  exact hm (Ideal.eq_top_of_isUnit_mem m hwMemM w.isUnit)

end LocalGeometry

section BaseChange4

variable {X : Scheme.{u}} {k : Type u} [Field k]

theorem exists_unit_mul_coord_of_span_eq (p : X ⟶ Spec (CommRingCat.of k)) {U : X.Opens}
    (hU : IsAffineOpen U) {n : ℕ} (c : EtaleCoordinateChart p U n) (j : Fin n) (g : Γ(X, U))
    (h : Ideal.span ({g} : Set Γ(X, U)) = Ideal.span ({c.coord2 j} : Set Γ(X, U))) :
    ∃ v : (Γ(X, U))ˣ, g = (v : Γ(X, U)) * c.coord2 j :=
  exists_unit_of_span_eq (coord_mem_non_zero_divisors hU c j) h

end BaseChange4

end SchemeGeometry
