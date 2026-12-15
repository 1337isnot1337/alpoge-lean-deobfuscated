/- Reading edition
Uses a uniform torsion degree bound to bound the determinant of a generator of all
affine-compatible integral matrices by B(60d²) for a non-CM curve.
-/

module
public import P.Consequences.S.StableCyclicPointFromPeriodGenerator
public import P.Consequences.D.DescentOfStableComplexTorsion

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem affine_generator_det_le_degree_bound {B : ℕ → ℕ} (hB : stableCyclicTorsionBound B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (hNoCM2 : NoComplexMultiplication W) {d : ℕ} (hd : finrank ℚ F ≤ d) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (hCompat88 : IsMobiusTransform X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, IsMobiusTransform X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    X₀.det ≤ B (60 * d ^ 2) := by
  obtain ⟨P, hPSpec, hstab⟩ := exists_stable_point_of_matrix_generator f hΔ a b hCompat88 hgen
  rcases le_or_gt X₀.det 0 with hle | hlt
  · exact hle.trans (Int.natCast_nonneg _)
  have hP : 0 < addOrderOf P := by exact_mod_cast hPSpec ▸ hlt
  set aRange : IntermediateField ℚ L := a.toRatAlgHom.fieldRange
  set bRange : IntermediateField ℚ L := b.toRatAlgHom.fieldRange
  set K : IntermediateField ℚ L := aRange ⊔ bRange
  have hAMemK : ∀ y, a y ∈ K := fun y => le_sup_left (a := aRange) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have hBMemK : ∀ y, b y ∈ K := fun y => le_sup_right (b := bRange) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have hFinrankA : finrank ℚ aRange = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have hFinrankB : finrank ℚ bRange = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have hFinrankLe : finrank ℚ K ≤ 60 * d ^ 2 := by
    refine (IntermediateField.finrank_sup_le aRange bRange).trans ?_
    rw [hFinrankA, hFinrankB]
    calc finrank ℚ F * finrank ℚ F ≤ d * d := Nat.mul_le_mul hd hd
      _ ≤ 60 * d ^ 2 := by nlinarith
  let f' : F →+* K := a.codRestrict K hAMemK
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hf : κ.comp f' = f.ι.comp a := RingHom.ext fun _ => rfl
  have hbound := stable_complex_torsion_order_le hB hΔ hNoCM2 (f.ι.comp a) f' κ hf hFinrankLe P hP
    fun τ h hτ => hstab τ h (fun y => hτ ⟨a y, hAMemK y⟩) (fun y => hτ ⟨b y, hBMemK y⟩)
  rw [← hPSpec]
  exact_mod_cast hbound

end ArithmeticResults.DegreeTheory
