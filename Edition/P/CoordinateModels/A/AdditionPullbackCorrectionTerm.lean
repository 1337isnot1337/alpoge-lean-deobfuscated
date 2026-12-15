/- Reading edition
Defines the correction term of the Witt addition pullback on one coordinate variable, and
shows its coefficients involve only lower coordinates of the same index and vanish on
other linear monomials.
-/

module
public import P.CoordinateModels.W.WittCoordinateVariableCoefficients

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
open MvPolynomial WittAuxiliary

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

def le_ack_five_factorial_add (u : CoordIndex dep) : Set (CoordIndex dep) := {t | t.1.1 = u.1.1 ∧ t.1.2 < u.1.2}

variable (p K) in
def floorMismatchSet (u : CoordIndex dep) : CoordPolynomial (CoordPolynomial K dep) dep := wittAdditionPullback p dep K (X u) - C (X u) - X u

theorem X_mem_supported2 {σ R : Type*} [CommRing R] {T : Set σ} {t : σ} (ht : t ∈ T) :
    (X t : MvPolynomial σ R) ∈ supported R T :=
  Algebra.subset_adjoin (Set.mem_image_of_mem X ht)

theorem carryTerm_mem_subring (u : CoordIndex dep) (A : Subring (CoordPolynomial (CoordPolynomial K dep) dep))
    (hw : ∀ t ∈ le_ack_five_factorial_add u, C (X t) ∈ A) (he : ∀ t ∈ le_ack_five_factorial_add u, X t ∈ A) : floorMismatchSet p K u ∈ A := by
  have key := add_coeff_sub_mem_of_low_mem A u.1.2 (b := wittVariables p dep (CoordPolynomial K dep) u.1.1)
    (a := WittVector.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep) (wittVariables p dep K u.1.1))
    (fun i hi => by rw [WittVector.map_coeff, wittVariables_coeff (hi.trans u.2)]; exact hw _ ⟨rfl, hi⟩)
    (fun i hi => by rw [wittVariables_coeff (hi.trans u.2)]; exact he _ ⟨rfl, hi⟩)
  simpa only [floorMismatchSet, additionPullback_X_eq_coeff_sum, WittVector.map_coeff, witt_variable_coeff_of_lt] using key

theorem carryTerm_linear_coeff_zero {u v : CoordIndex dep} (hWitness : v ∉ le_ack_five_factorial_add u) :
    (floorMismatchSet p K u).coeff (Finsupp.single v 1) = 0 := by
  have hs := carryTerm_mem_subring (p := p) u (supported (CoordPolynomial K dep) (le_ack_five_factorial_add u)).toSubring
    (fun t _ => Subalgebra.algebraMap_mem _ _) fun t ht => X_mem_supported2 ht
  rw [Subalgebra.mem_toSubring, mem_supported] at hs
  by_contra h0
  exact hWitness (hs ((mem_vars_iff_mem_support v).2 ⟨_, mem_support_iff.2 h0, by simp⟩))

theorem carryTerm_coeff_supported (u : CoordIndex dep) (I : WittMultiIndex dep) :
    (floorMismatchSet p K u).coeff I ∈ supported K (le_ack_five_factorial_add u) := by
  obtain ⟨Q, hQ⟩ : floorMismatchSet p K u ∈ (MvPolynomial.map (σ := CoordIndex dep)
      (supported K (le_ack_five_factorial_add u)).val.toRingHom).range :=
    carryTerm_mem_subring u _ (fun t ht => ⟨C ⟨X t, X_mem_supported2 ht⟩, by simp⟩) fun t _ =>
      ⟨X t, by simp⟩
  rw [← hQ, coeff_map]; exact (Q.coeff I).2

theorem additionPullback_linear_coeff [DecidableEq ι] (u v : CoordIndex dep) :
    (wittAdditionPullback p dep K (X u)).coeff (Finsupp.single v 1) =
      (if u = v then 1 else 0) + (floorMismatchSet p K u).coeff (Finsupp.single v 1) := by
  rw [floorMismatchSet, coeff_sub, coeff_sub, coeff_C,
    ite_eq_right (Finsupp.single_ne_zero.2 one_ne_zero).symm, coeff_X]
  by_cases h : u = v <;> simp [h, Finsupp.single_left_inj one_ne_zero]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
