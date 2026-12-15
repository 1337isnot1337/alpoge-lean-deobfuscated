import Notes.TorsionOrbit.Proof
import Statements.SerreUniformityQuestionProvedWC
import Lean.Util.CollectAxioms

namespace TorsionOrbit

open scoped Classical
open NumberField Module WeierstrassCurve SerreUniformityQuestion

theorem scalarMultiple_in_orbit
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hΔ : W.Δ ≠ 0) (hCM : GaloisImages.WithoutComplexMultiplication W) (hp : p.Prime)
    (hbound : 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) *
      (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p)
    (hdisc : ¬ (p : ℤ) ∣ discr F)
    (T : (W.baseChange (AlgebraicClosure F)).toAffine.Point) (hT : p • T = 0)
    (a : ZMod p) (ha : a ≠ 0) :
    ∃ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) T =
        a.val • T :=
  exists_galois_smul SerreUniformityProof.published_result W hΔ hCM hp hbound hdisc T hT a ha

theorem fixedPoint_eq_zero
    {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hΔ : W.Δ ≠ 0) (hCM : GaloisImages.WithoutComplexMultiplication W) (hp : p.Prime)
    (hp2 : 2 < p)
    (hbound : 2 ^ 2 ^ (252500 * 2 ^ finrank ℚ F + 8) *
      (2 + Nat.log 2 (discr F).natAbs) ^ 120 < p)
    (hdisc : ¬ (p : ℤ) ∣ discr F)
    (T : (W.baseChange (AlgebraicClosure F)).toAffine.Point) (hT : p • T = 0)
    (hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      Affine.Point.map (W' := W) (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) T = T) :
    T = 0 :=
  eq_zero_of_galois_fixed SerreUniformityProof.published_result W hΔ hCM hp hp2 hbound hdisc T hT hfix

end TorsionOrbit

open Lean in
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``TorsionOrbit.scalarGL, ``TorsionOrbit.scalarGL_mulVec,
      ``TorsionOrbit.exists_galois_smul, ``TorsionOrbit.eq_zero_of_galois_fixed,
      ``TorsionOrbit.scalarMultiple_in_orbit, ``TorsionOrbit.fixedPoint_eq_zero] do
    let axioms ← collectAxioms name
    unless axioms.all (allowed.contains ·) do
      throwError "Unexpected axioms in {name}: {axioms}"
    logInfo m!"Checked {name} with axioms {axioms}"
