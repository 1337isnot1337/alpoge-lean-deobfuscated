/- Reading edition
Extends residue rows with independent constant coefficients to an independent family,
shows a Witt matrix with those constant coefficients has unit determinant, borders it by
the inverse determinant to get determinant one on `Option A`, and embeds every matrix with
independent residue rows into such a determinant-one matrix. Warning: `hWitness` binds
linear independence of the constant-coefficient family.
-/

module

public import P.Zeta.W.WittOrbitLineSpecifications
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties

@[expose] public section

noncomputable section
namespace ZetaTheory.WittFrameConstruction
namespace DetOneFrameExtension

open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

theorem exists_independent_extension_of_frame_coeff {A σ : Type} [Fintype A] (w : Matrix σ A (WittRing2 p)) (hw : HasIndependentResidueRows w) :
    ∃ (i : σ ↪ A) (v : A → A → PrimeFieldClosure p), LinearIndependent (PrimeFieldClosure p) v ∧ ∀ α l, v (i α) l = (w α l).coeff 0 := by
  let r : σ → A → PrimeFieldClosure p := fun α l => (w α l).coeff 0
  have hr : LinearIndependent (PrimeFieldClosure p) r := hw
  have hs : LinearIndepOn (PrimeFieldClosure p) id (Set.range r) := (linearIndepOn_id_range_iff hr.injective).mpr hr
  let B := Module.Basis.extend hs
  let e := B.indexEquiv (Pi.basisFun (PrimeFieldClosure p) A)
  let j : σ ↪ hs.extend (Set.subset_univ _) :=
    ⟨fun α => ⟨r α, hs.subset_extend _ (Set.mem_range_self α)⟩, fun a b h => hr.injective (congrArg Subtype.val h)⟩
  refine ⟨j.trans e.toEmbedding, fun a => (e.symm a : A → PrimeFieldClosure p), ?_, fun α l => ?_⟩
  · have hB := B.linearIndependent.comp e.symm e.symm.injective
    rwa [Module.Basis.coe_extend] at hB
  · simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
    rfl

theorem is_unit_det_of_independent_constant_coeffs {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittRing2 p)) (v : A → A → PrimeFieldClosure p)
    (hWitness : LinearIndependent (PrimeFieldClosure p) v) (hh : ∀ a l, (h a l).coeff 0 = v a l) : IsUnit h.det := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hMapMatrix : (WittVector.constantCoeff : WittRing2 p →+* PrimeFieldClosure p).mapMatrix h = Matrix.of v := by
    ext a l
    simp [WittVector.constantCoeff_apply, hh]
  have hDetCoeff : h.det.coeff 0 = (Matrix.of v).det := by
    rw [← hMapMatrix, ← RingHom.map_det, WittVector.constantCoeff_apply]
  rw [hDetCoeff]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hWitness)).ne_zero

theorem det_border_inv_det_eq_one {A : Type} [Fintype A] [DecidableEq A] (h : Matrix A A (WittRing2 p)) (hu : IsUnit h.det) :
    Matrix.det (fun x y : Option A => Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittRing2 p) fun _ => 0)
      fun a => Option.elim y 0 (h a)) = 1 := by
  set g : Matrix (Option A) (Option A) (WittRing2 p) := fun x y =>
    Option.elim x (Option.elim y (↑hu.unit⁻¹ : WittRing2 p) fun _ => 0) fun a => Option.elim y 0 (h a)
  let e := Equiv.optionEquivSumPUnit.{0} A
  have hb : Matrix.reindex e e g = Matrix.fromBlocks h 0 0 (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittRing2 p)) := by
    refine Matrix.ext fun x y => ?_
    rcases x with a | _ <;> rcases y with l | _ <;> rfl
  rw [← Matrix.det_reindex_self e, hb, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_unique (Matrix.of fun _ _ => (↑hu.unit⁻¹ : WittRing2 p))]
  exact hu.mul_val_inv

end DetOneFrameExtension

open DetOneFrameExtension in
theorem exists_det_one_frame_extension : DetOneFrameExtension := by
  intro p _ A σ _ _ _ w hw
  classical
  obtain ⟨i, v, hWitness, hvw⟩ := exists_independent_extension_of_frame_coeff w hw
  let h : Matrix A A (WittRing2 p) := fun a l =>
    if hx : ∃ α, i α = a then w hx.choose l else WittVector.teichmuller p (v a l)
  have hEntryEq : ∀ α l, h (i α) l = w α l := by
    intro α l
    simp only [h]
    split_ifs with hx
    · rw [i.injective hx.choose_spec]
    · exact absurd ⟨α, rfl⟩ hx
  have hres : ∀ a l, (h a l).coeff 0 = v a l := by
    intro a l
    by_cases hx : ∃ α, i α = a
    · obtain ⟨α, rfl⟩ := hx
      rw [hEntryEq, hvw]
    · simp [h, hx]
  have hu := is_unit_det_of_independent_constant_coeffs h v hWitness hres
  exact ⟨i, _, det_border_inv_det_eq_one h hu, fun α => ⟨rfl, fun l => hEntryEq α l⟩⟩

end ZetaTheory.WittFrameConstruction
