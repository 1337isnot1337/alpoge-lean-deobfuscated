/- Reading edition
Relates symplectic averages, period matrices and complex structures, descends profinite
matrix intertwiners from congruences, and lifts compatible integer matrix families to a
profinite matrix.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.AdditionalResults.S.SymplecticCoordinatesForThetaLifts

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2.P.SymplecticLift
open Matrix
open Siegel2 (SymplecticIndex)
variable {g h : ℕ} {α : Type} [Fintype α]

theorem sum_symplectic_pullback_eq {I : Type} [Fintype I] {f : I → Matrix α (SymplecticIndex h) ℚ} {S : Matrix (SymplecticIndex g) α ℚ}
    (H : ∀ x y, ∑ i, -((S * f i) *ᵥ x ⬝ᵥ J (Fin g) ℚ *ᵥ (S * f i) *ᵥ y) = -(x ⬝ᵥ J (Fin h) ℚ *ᵥ y)) :
    ∑ i, (f i)ᵀ * (Sᵀ * J (Fin g) ℚ * S) * f i = J (Fin h) ℚ := by
  ext a b
  have := H (Pi.single a 1) (Pi.single b 1)
  rw [Finset.sum_neg_distrib, neg_inj, mulVec_single_one (J _ _), single_one_dotProduct] at this
  rw [Matrix.sum_apply]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) this
  rw [← vecMul_transpose (S * f i) (Pi.single a 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one,
    single_one_dotProduct, transpose_mul]
  simp only [Matrix.mul_assoc]
  rfl
theorem ratio_scalar_descends {W : Siegel2.CoordinateFamily h} (s : W ∈ Siegel2.siegelProof h) {P : Matrix (Fin g) α ℂ} {j : Matrix α α ℝ}
    (l : P * j.map Complex.ofReal = Complex.I • P) (inj : Function.Injective fun x : α → ℝ => P *ᵥ fun i => (x i : ℂ))
    {f : Matrix α (SymplecticIndex h) ℤ} {N : Matrix (Fin g) (Fin h) ℂ} {D : ℚ} (H : ∀ x : SymplecticIndex h → ℚ,
      (P *ᵥ fun i => ((intMatrixCast4 ℚ f *ᵥ x) i : ℂ)) = N *ᵥ Siegel2.periodGraphQuotient W *ᵥ fun i => ((D • x) i : ℂ)) :
    intMatrixCast4 ℝ f * -Siegel2.hcLe2 W = j * intMatrixCast4 ℝ f := by
  have a : P * intMatrixCast4 ℂ f = (D : ℂ) • (N * Siegel2.periodGraphQuotient W) := by
    ext a b
    have := congrFun (H (Pi.single b 1)) a
    have e : (fun i => ((D • (Pi.single b 1 : SymplecticIndex h → ℚ)) i : ℂ)) = (D : ℂ) • Pi.single b 1 := by
      ext i; simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
    rw [e, mulVec_mulVec, mulVec_smul, mulVec_single_one, mulVec_single_one] at this
    simpa [mulVec, dotProduct, Matrix.mul_apply] using this
  have m : ∀ {a b c : Type} [Fintype b] (x : Matrix a b ℝ) (y : Matrix b c ℝ),
      (x * y).map Complex.ofReal = x.map Complex.ofReal * y.map Complex.ofReal := fun x y =>
    Matrix.map_mul (f := Complex.ofRealHom)
  have r : (intMatrixCast4 ℝ f).map Complex.ofReal = intMatrixCast4 ℂ f := by ext; simp
  have b : P * (intMatrixCast4 ℝ f * -Siegel2.hcLe2 W).map Complex.ofReal = P * (j * intMatrixCast4 ℝ f).map Complex.ofReal := by
    rw [m, m, r, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.smul_mul, a, Matrix.smul_mul, Matrix.mul_assoc,
      period_mul_complex_structure s, Matrix.mul_smul, smul_comm]
  ext p q
  exact congrFun (inj (a₁ := fun p => (intMatrixCast4 ℝ f * -Siegel2.hcLe2 W) p q) (a₂ := fun p => (j * intMatrixCast4 ℝ f) p q)
    (funext fun s => congrFun (congrFun b s) q)) p
theorem intCast_mul_eq_of_torsion {f : Matrix α (SymplecticIndex h) ℤ} {ρ : Matrix α α ProfiniteIntegers} {U : Siegel2.MatrixFamily h ProfiniteIntegers} {u : ℕ → Siegel2.MatrixFamily h ℤ}
    (e : ∀ N : ℕ+, reduceMod4 N U = intMatrixCast4 (ZMod N) (u N)) (H : ∀ (N : ℕ+) (x : SymplecticIndex h → ℤ),
      reduceMod4 N ρ *ᵥ (fun i => ((f *ᵥ x) i : ZMod N)) = fun i => ((f *ᵥ u N *ᵥ x) i : ZMod N)) :
    intMatrixCast4 ProfiniteIntegers f * U = ρ * intMatrixCast4 ProfiniteIntegers f := by
  ext a b N
  have := congrFun (H N (Pi.single b 1)) a
  have e' : ∀ k, (U k b).1 N = u N k b := fun k => congrFun (congrFun (e N) k) b
  rw [mulVec_single_one, mulVec_single_one] at this
  simpa [reduceMod4, mulVec, dotProduct, Matrix.mul_apply, e'] using this.symm
theorem lift (base_input_of_profinite_integers : ApproximationStatement) {σ} {W : Siegel2.CoordinateFamily h} {u} (mk : Siegel2.GaloisCompatibleData σ W W u) :
    ∃ U : Siegel2.MatrixFamily h ProfiniteIntegers, ∀ N : ℕ+, reduceMod4 N U = intMatrixCast4 (ZMod N) (u N) := by
  refine ⟨of fun a b => ⟨fun N => (u N a b : ZMod N), (base_input_of_profinite_integers.1 _).2 fun N N' m d q => ?_⟩, fun N => rfl⟩
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at q ⊢
  simpa using ((Int.natCast_dvd_natCast.2 d).trans q).sub (mk.action_entry_compatible N N' N'.2 d a b)

end TorsionPoints2.P.SymplecticLift
