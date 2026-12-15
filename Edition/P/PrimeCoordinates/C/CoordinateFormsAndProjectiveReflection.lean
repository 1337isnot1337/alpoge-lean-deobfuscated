/- Reading edition
Studies coordinate vectors and forms over ZMod p, including admissibility of the sum of
the first two forms, scaling invariance, transitivity of finitary GL, and how the
quarter-turn matrix permutes projective points.
-/

module

public import P.PrimeCoordinates.F.FinitaryGLOnFiniteSequences

@[expose] public section

open Filter
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.PairCompatibility
variable {p : ℕ} [Fact p.Prime]

theorem e_zero_add_e_one_ne_zero : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordForm2 p 0) h
theorem vectorToForm_e_zero_add_e_one : vectorToForm (e p 0 + e p 1) = coordForm2 p 0 + coordForm2 p 1 := by
  rw [vectorToForm_add, vectorToForm_e, vectorToForm_e]
theorem admissible_coordForm_zero_add_one : IsAdmissibleForm p (coordForm2 p 0 + coordForm2 p 1) :=
  vectorToForm_e_zero_add_e_one (p := p) ▸ admissible_vectorToForm e_zero_add_e_one_ne_zero
theorem formToVector_coordForm_zero_add_one : formToVector (coordForm2 p 0 + coordForm2 p 1) = e p 0 + e p 1 :=
  vectorToForm_e_zero_add_e_one (p := p) ▸ formToVector_vectorToForm e_zero_add_e_one_ne_zero
theorem admissible_smul_iff2 {c : ZMod p} (hc : c ≠ 0) {φ : CoordDual p} : IsAdmissibleForm p (c • φ) ↔ IsAdmissibleForm p φ :=
  ⟨fun h => inv_smul_smul₀ hc φ ▸ h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem formToVector_smul {c : ZMod p} (hc : c ≠ 0) {φ : CoordDual p} (h : IsAdmissibleForm p φ) :
    formToVector (c • φ) = c • formToVector φ := by
  rw [← formToVector_vectorToForm (smul_ne_zero hc (formToVector_ne_zero h)), vectorToForm_smul, vectorToForm_formToVector h]
theorem embedForm_smul (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : CoordDual p) : embedForm ι (c • φ) = c • embedForm ι φ := rfl

theorem exists_coordForm_ne_zero {v : CoordSpace p} (hWitness : v ≠ 0) : ∃ i, coordForm2 p i v ≠ 0 :=
  not_forall.1 fun h => hWitness (Finsupp.ext h)

theorem exists_eval_ne_zero_of_admissible2 {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) : ∃ v, φ v ≠ 0 :=
  not_forall.1 fun h => hφ.1 (LinearMap.ext h)

theorem exists_grading_with_upperTails {v : CoordSpace p} {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) (h : φ v ≠ 0) :
    ∃ g : finitaryGL p, g.1 (e p 0) = v ∧ dualAction g (coordForm2 p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) (fun i j => by simp [Subsingleton.elim i j, h])
  exact ⟨g, hg 0⟩

theorem exists_renaming_transport (ι : ℕ ↪ ℕ) : ∃ g : finitaryGL p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = embedVector ι v) ∧
    ∀ φ ∈ [coordForm2 p 0, coordForm2 p 1, coordForm2 p 0 + coordForm2 p 1], dualAction g φ = embedForm ι φ := by
  obtain ⟨g, hg⟩ := finitaryGL.exists_uniform_realization (n := 2) (fun i => e p (ι i)) (fun i => coordForm2 p (ι i))
    (fun _ => admissible_coordForm _) (fun i j => by simp [Fin.val_inj])
  have h0 := hg 0
  have h1 := hg 1
  simp at h0 h1
  have a := h0.2.trans (embedForm_coordForm ι 0).symm
  have b := h1.2.trans (embedForm_coordForm ι 1).symm
  refine ⟨g, by simp [h0, h1], by simp [a, b]; exact congrArg₂ (· + ·) a b⟩

def reflect2 (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)
theorem reflect_smul_infty : reflect2 p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  simp [OnePoint.smul_infty_eq_ite, reflect2]
theorem reflect_smul_zero : reflect2 p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  simp [OnePoint.smul_some_eq_ite, reflect2]
theorem reflect_smul_coe_ne_zero {s : ZMod p} (hs : s ≠ 0) :
    reflect2 p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  simp [OnePoint.smul_some_eq_ite, reflect2, hs, neg_div]

theorem projectiveVector_reflect_form_duality (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ vectorToForm (projectiveVector s) = c • projectiveForm2 (reflect2 p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ projectiveForm2 s = vectorToForm (c • projectiveVector (reflect2 p • s)) := by
  induction s using OnePoint.rec with
  | infty => exact ⟨⟨-1, by simp, by simp [reflect_smul_infty, projectiveVector, projectiveForm2]⟩, 1, one_ne_zero, by
      simp [reflect_smul_infty, projectiveVector, projectiveForm2]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨⟨1, one_ne_zero, by simp [reflect_smul_zero, projectiveVector, projectiveForm2]⟩, -1, by simp,
        by simpa [reflect_smul_zero, projectiveVector, projectiveForm2] using (vectorToForm_smul (-1) (e p 1)).symm⟩
    · refine ⟨⟨-s, neg_ne_zero.2 hs, ?_⟩, s, hs, ?_⟩ <;>
        simp only [reflect_smul_coe_ne_zero hs, projectiveVector, projectiveForm2, vectorToForm_add, vectorToForm_smul, vectorToForm_e, smul_add,
          smul_sub, smul_smul] <;> field_simp <;> module

end AuxiliaryTheory.PrimeCoordinates.PairCompatibility
