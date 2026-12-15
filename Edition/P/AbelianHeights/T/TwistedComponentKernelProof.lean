/- Reading edition
Shows that twisted homogeneous components of a kernel vector of a degree-compatible matrix
remain in the kernel, using compatibility of degree components with homogeneous
multiplication.
-/

module
public import P.AbelianHeights.E.ExplicitPresentationStatements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.WittVectors2

open MvPolynomial Matrix

variable {c B : Type} [CommRing B]

private def intHomogeneousComponent (m : ℤ) : MvPolynomial c B →ₗ[B] MvPolynomial c B :=
  if 0 ≤ m then homogeneousComponent m.toNat else 0

private theorem coeff_int_homogeneous_component (m : ℤ) (p : MvPolynomial c B) (e : c →₀ ℕ) :
    (intHomogeneousComponent m p).coeff e = if (e.degree : ℤ) = m then p.coeff e else 0 := by
  by_cases hm : 0 ≤ m
  · simp only [intHomogeneousComponent, hm, ite_true, coeff_homogeneousComponent]
    congr 1
    exact propext (by omega)
  · rw [ite_eq_right (by omega)]
    simp [intHomogeneousComponent, hm]

private theorem int_homogeneous_component_mul {f : MvPolynomial c B} {n : ℕ} (hf : f.IsHomogeneous n)
    (m : ℤ) (q : MvPolynomial c B) :
    intHomogeneousComponent (n + m) (f * q) = f * intHomogeneousComponent m q := by
  classical
  ext e
  rw [coeff_int_homogeneous_component, coeff_mul, coeff_mul]
  simp only [coeff_int_homogeneous_component]
  split_ifs with he
  · refine Finset.sum_congr rfl fun x hx => ?_
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_left (by omega)]
    · simp [hf.coeff_eq_zero hd]
  · refine (Finset.sum_eq_zero fun x hx => ?_).symm
    by_cases hd : x.1.degree = n
    · have hx' : x.1.degree + x.2.degree = e.degree := by
        rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
      rw [ite_eq_right (by omega), mul_zero]
    · simp [hf.coeff_eq_zero hd]

private theorem twistedComponent_eq_degreeComponent {κ : Type} (t : κ → ℤ) (d : ℤ)
    (v : κ → MvPolynomial c B) (l : κ) :
    shiftedHomogeneousComponent t d v l = intHomogeneousComponent (d - t l) (v l) := by
  by_cases h : t l ≤ d <;> simp [shiftedHomogeneousComponent, intHomogeneousComponent, h]

private theorem mul_vec_shifted_homogeneous_component {μ κ : Type} [Fintype κ] {ta : μ → ℤ} {tb : κ → ℤ}
    {D : Matrix μ κ (MvPolynomial c B)} (hD : isDegreeCompatible ta tb D) (d : ℤ)
    (v : κ → MvPolynomial c B) :
    D *ᵥ shiftedHomogeneousComponent tb d v = fun k => intHomogeneousComponent (d - ta k) ((D *ᵥ v) k) := by
  funext k
  simp only [Matrix.mulVec, dotProduct, map_sum, twistedComponent_eq_degreeComponent]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : D k l = 0
  · simp [h]
  obtain ⟨n, hn, hh⟩ := hD k l h
  rw [show d - ta k = n + (d - tb l) by omega, int_homogeneous_component_mul hh]

theorem twisted_component_kernel_holds : twistedComponentKernelStatement := by
  intro c B μ κ _ _ ta tb D hD v hV d
  rw [mul_vec_shifted_homogeneous_component hD, hV]
  funext k
  simp

end ArithmeticCore.AbelianHeights2.WittVectors2
