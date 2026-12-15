/- Reading edition
Defines a binomial transform of joined residue digits and proves that joint nondegeneracy
passes to the transformed array when q3 = q2m.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.BinomialDigitTransfer

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def joinedBinomialCoordinates (w : Setup2 L) {κ : Type} {r : ℕ} (q₂ m q₃ : ℕ) (v : ℤ) (Z : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D q₂)
    (U : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D m) : κ × Fin (r + 1) × w.D → SampleDomain → ZMod q₃ :=
  fun ν o => ProjectiveLineShells.binomialMatrix (v : ZMod q₃)
    (fun l => ((((Z (ν.1, l) o ν.2.2).val + q₂ * (U (ν.1, l) o ν.2.2).val : ℕ)) : ZMod q₃)) ν.2.1

theorem joined_binomial_nondegenerate (w : Setup2 L) {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ} {q₂ m q₃ : ℕ} [NeZero q₂]
    [NeZero m] [NeZero q₃] (hQMul2 : q₃ = q₂ * m) (v : ℤ) (Z : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D q₂)
    (U : κ × Fin (r + 1) → SampleDomain → ResidueVector w.D m) (hZU : Uniform2 (pair2 (fun o ν => Z ν o) fun o ν => U ν o)) :
    Uniform2 fun o ν => joinedBinomialCoordinates w q₂ m q₃ v Z U ν o := by
  classical
  subst hQMul2
  have hQTwoPos : 0 < q₂ := Nat.pos_of_ne_zero (NeZero.ne q₂)
  have hResiduePairInj : Function.Injective fun residuePair : ZMod q₂ × ZMod m =>
      (((residuePair.1.val + q₂ * residuePair.2.val : ℕ)) : ZMod (q₂ * m)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have ha' := ZMod.val_lt a'
    have hb' := ZMod.val_lt b'
    have hlt : a.val + q₂ * b.val < q₂ * m := by nlinarith
    have hlt' : a'.val + q₂ * b'.val < q₂ * m := by nlinarith
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at h2
    have e1 : a.val = a'.val := by
      have h3 := congrArg (· % q₂) h2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h3
      exact h3
    have e2 : b.val = b'.val := by
      rw [e1] at h2
      exact Nat.eq_of_mul_eq_mul_left hQTwoPos (Nat.add_left_cancel h2)
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have hResidueMapInj : Function.Injective (ProjectiveLineShells.binomialMatrix (r := r) ((v : ℤ) : ZMod (q₂ * m))) := by
    have hDetEqOne : (ProjectiveLineShells.pascalShiftMatrix r ((v : ℤ) : ZMod (q₂ * m))).det = 1 := by
      rw [Matrix.det_of_upperTriangular]
      · simp [ProjectiveLineShells.pascalShiftMatrix]
      · intro i j hij
        simp [ProjectiveLineShells.pascalShiftMatrix, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]
    intro x y hxy
    unfold ProjectiveLineShells.binomialMatrix at hxy
    have hinv : (ProjectiveLineShells.pascalShiftMatrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * ProjectiveLineShells.pascalShiftMatrix r ((v : ℤ) : ZMod (q₂ * m)) = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [hDetEqOne]; exact isUnit_one)
    calc x = ((ProjectiveLineShells.pascalShiftMatrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * ProjectiveLineShells.pascalShiftMatrix r ((v : ℤ) : ZMod (q₂ * m))).mulVec x := by
          rw [hinv, Matrix.one_mulVec]
      _ = ((ProjectiveLineShells.pascalShiftMatrix r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * ProjectiveLineShells.pascalShiftMatrix r ((v : ℤ) : ZMod (q₂ * m))).mulVec y := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
      _ = y := by rw [hinv, Matrix.one_mulVec]
  let Φ : ((κ × Fin (r + 1) → ResidueVector w.D q₂) × (κ × Fin (r + 1) → ResidueVector w.D m)) →
      (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := fun coordIndex ν =>
    ProjectiveLineShells.binomialMatrix ((v : ℤ) : ZMod (q₂ * m))
      (fun l => (((coordIndex.1 (ν.1, l) ν.2.2).val + q₂ * (coordIndex.2 (ν.1, l) ν.2.2).val : ℕ) : ZMod (q₂ * m))) ν.2.1
  have hΦ : Function.Injective Φ := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    have key : ∀ β ι l, z (β, l) ι = z' (β, l) ι ∧ u (β, l) ι = u' (β, l) ι := by
      intro β ι l
      have h1 := hResidueMapInj (a₁ := fun l => (((z (β, l) ι).val + q₂ * (u (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (a₂ := fun l => (((z' (β, l) ι).val + q₂ * (u' (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (funext fun i => congrFun h (β, i, ι))
      have h2 := hResiduePairInj (a₁ := (z (β, l) ι, u (β, l) ι)) (a₂ := (z' (β, l) ι, u' (β, l) ι)) (congrFun h1 l)
      exact ⟨(Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩
    simp only [Prod.mk.injEq]
    exact ⟨funext fun ν => funext fun ι => (key ν.1 ι ν.2).1, funext fun ν => funext fun ι => (key ν.1 ι ν.2).2⟩
  have hcard : Fintype.card ((κ × Fin (r + 1) → ResidueVector w.D q₂) × (κ × Fin (r + 1) → ResidueVector w.D m)) =
      Fintype.card (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, ← mul_pow]
    ring
  have hbij := (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ, hcard⟩
  have h := Locality.nondegenerate_comp_equiv hZU (Equiv.ofBijective Φ hbij)
  exact ⟨h.1, fun c => (h.2 c).trans (by congr!)⟩

end ZetaTheory.GridApproximation.BinomialDigitTransfer
