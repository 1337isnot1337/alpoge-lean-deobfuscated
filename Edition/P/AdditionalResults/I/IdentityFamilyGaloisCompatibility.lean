/- Reading edition
Constructs uniformization data for the singleton identity family and derives its lifting
condition from fixed torsion of order dividing 8l and a fixed exponential value.
-/

import P.AdditionalResults.P.PeriodCompatibleBlockLinearMaps
import P.AdditionalResults.G.GaloisLiftingForUniformizationFamilies

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Module
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K M L : ComplexSubfield} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ}
  {ε : ℚ → AlgNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RatCharSpace n →ₗ[ℚ] RatCharSpace (Fin g)}
omit [NumberField K] [NumberField M]

theorem TorsionUniformization.toLevelStructure (h : TorsionUniformization A X π) (hNe42 : l ≠ 0) (k : ∀ a ∈ Torsion5.intLattice _, π (l • a) = 0) :
    IsLevelStructure X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.hFinMod.sg, ⟨fun _ => period_compatible_id, by simp, hNe42, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem TorsionUniformization.hasCompatibleGaloisLift (h : TorsionUniformization A X π) (hNe42 : l ≠ 0) (k : ∀ a ∈ Torsion5.intLattice _, π (l • a) = 0) {γ : absoluteGaloisGroup K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : Hypotheses.GeometricPoint2 A, (8 * l) • P = 0 → γ • P = P) :
    HasCompatibleGaloisLift ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end diagonalEqualizer.stepFiber

end
