/- Reading edition
Shows a complex number fixed by all field automorphisms of ℂ over an embedded number field
lies in its image, by building automorphisms moving algebraic or transcendental elements.
-/

module
public import P.AbelianHeights.G.GaloisDescentThetaIdeals
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial

private theorem exists_complex_auto_lift {F : Type*} [Field F] [Algebra F ℂ] {ι : Type*}
    {v : ι → ℂ} (hWitness : IsTranscendenceBasis F v)
    (τ : MvPolynomial ι F ≃+* MvPolynomial ι F) :
    ∃ φ : ℂ ≃+* ℂ, ∀ p, φ (aeval v p) = aeval v (τ p) := by
  let S := Algebra.adjoin F (Set.range v)
  have : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hWitness
  let e : S ≃+* S :=
    hWitness.1.aevalEquiv.symm.toRingEquiv.trans (τ.trans hWitness.1.aevalEquiv.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun p => ?_⟩
  rw [← hWitness.1.algebraMap_aevalEquiv, IsAlgClosure.equivOfEquiv_algebraMap,
    ← hWitness.1.algebraMap_aevalEquiv]
  simp [e]

private theorem exists_auto_moving_algebraic {K : Type*} [Field K] [CharZero K]
    [Algebra K ℂ] {x : ℂ} (hx : IsAlgebraic K x)
    (hxK : x ∉ Set.range (algebraMap K ℂ)) :
    ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap K ℂ a) = algebraMap K ℂ a) ∧ φ x ≠ x := by
  let A := algebraicClosure K ℂ
  let y : A := ⟨x, mem_algebraicClosure_iff.mpr hx⟩
  have hsep : IsSeparable K y := Algebra.IsSeparable.isSeparable K y
  have hSplits : ((minpoly K y).map (algebraMap K A)).Splits := Normal.splits inferInstance y
  have hNotBot : y ∉ (⊥ : Subalgebra K A) := by
    rintro ⟨a, ha⟩
    exact hxK ⟨a, congrArg Subtype.val ha⟩
  obtain ⟨z, hNonzero, hz⟩ := (notMem_iff_exists_ne_and_isConjRoot hsep hSplits).mp hNotBot
  obtain ⟨σ, hσ⟩ := hz.symm.exists_algEquiv
  obtain ⟨ι, v, hWitness⟩ := exists_isTranscendenceBasis' A ℂ
  obtain ⟨φ, hφ⟩ := exists_complex_auto_lift hWitness (MvPolynomial.mapEquiv ι σ.toRingEquiv)
  have hA : ∀ a : A, φ a = σ a := fun a => by simpa using hφ (C a)
  refine ⟨φ, fun a => ?_, ?_⟩
  · have := hA (algebraMap K A a)
    simpa using this
  · have := hA y
    rw [hσ] at this
    exact fun h => hNonzero (Subtype.ext (h.symm.trans this))

private theorem exists_auto_moving_transcendental {K : Type*} [Field K] [Algebra K ℂ]
    {x : ℂ} (hx : Transcendental K x) :
    ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap K ℂ a) = algebraMap K ℂ a) ∧ φ x ≠ x := by
  have hind : AlgebraicIndepOn K id {x} := algebraicIndependent_unique_type_iff.mpr hx
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hind
  let j₀ : t := ⟨x, hst rfl⟩
  let f : t → MvPolynomial t K := fun j => if j = j₀ then X j + 1 else X j
  let g : t → MvPolynomial t K := fun j => if j = j₀ then X j - 1 else X j
  let τ : MvPolynomial t K ≃ₐ[K] MvPolynomial t K := AlgEquiv.ofAlgHom (aeval f) (aeval g)
    (by ext j : 1; by_cases h : j = j₀ <;> simp [f, g, h])
    (by ext j : 1; by_cases h : j = j₀ <;> simp [f, g, h])
  obtain ⟨φ, hφ⟩ := exists_complex_auto_lift ht τ.toRingEquiv
  refine ⟨φ, fun a => ?_, ?_⟩
  · have h := hφ (algebraMap K (MvPolynomial t K) a)
    have hc : τ.toRingEquiv (algebraMap K (MvPolynomial t K) a) =
        algebraMap K (MvPolynomial t K) a := τ.commutes a
    rw [hc] at h
    simpa using h
  · have h := hφ (X j₀)
    simp [τ, f, j₀] at h
    rw [h]
    simp

theorem fixed_by_automorphisms_mem_range : galoisFixedInRange := by
  intro L _ _ i x hx
  let : Algebra L ℂ := i.toAlgebra
  by_contra hxL
  obtain ⟨φ, hφ, hNonzero⟩ :
      ∃ φ : ℂ ≃+* ℂ, (∀ a, φ (algebraMap L ℂ a) = algebraMap L ℂ a) ∧ φ x ≠ x := by
    by_cases halg : IsAlgebraic L x
    · exact exists_auto_moving_algebraic halg hxL
    · exact exists_auto_moving_transcendental halg
  exact hNonzero (hx φ hφ)

end ArithmeticCore.AbelianHeights2
