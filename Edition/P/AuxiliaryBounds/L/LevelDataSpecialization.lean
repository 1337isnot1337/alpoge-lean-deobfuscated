/- Reading edition
Specializes level data to a single encoded polynomial coordinate, shows the resulting
joint family stays nondegenerate and admissible, and extracts nondegeneracy of individual
coordinates.
-/

module
public import P.AuxiliaryBounds.L.LevelDataCopySumsAndScales
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality

namespace LevelData
variable (L : LevelData)

theorem nondegenerate_with_encoded (j : ℕ) (hj : j < L.N) :
    Uniform2 fun ω => ((fun k : Fin L.n => L.X k ω), L.Z ω, L.modulus5 j ω, fun i : Fin 0 => (L.modulus5 i ω, L.baseCondition3 i ω)) := by
  have h := L.exists_uniform_multiplier_of_lifts
  let f := AddMonoidHom.mk' (fun x : ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
      ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀)) =>
      ((x.1, x.2.1, (x.2.2.2 ⟨j, hj⟩).1, fun i : Fin 0 => i.elim0) :
        ((k : Fin L.n) → ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀))) ×
        ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
        (Fin 0 → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
    (fun x y => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => i.elim0))))
  have hf : Function.Surjective f := by
    intro y
    refine ⟨(y.1, y.2.1, 0, Function.update 0 ⟨j, hj⟩ (y.2.2.1, 0)), ?_⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Subsingleton.elim _ _)))
    simp [f]
  have h2 := h.comp (uniform_fibers_surjective_add_hom f hf)
  convert h2 using 1
  funext ω
  exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _)))

def specializeEncoded (j : ℕ) (hj : j < L.N) : LevelData where
  q₀ := L.q₀
  b := L.b
  b₀ := L.b₀
  b₁ := L.b₁
  n := L.n
  N := 0
  hOneLeB10 := L.hOneLeB10
  hb1Large := L.hb1Large
  hb0Large := L.hb0Large
  hb0Bound := L.hb0Bound
  X := L.X
  Z := L.Z
  R := L.modulus5 j
  modulus5 := L.modulus5
  baseCondition3 := L.baseCondition3
  exists_uniform_multiplier_of_lifts := L.nondegenerate_with_encoded j hj

theorem AdmissibleScale.specializeEncoded {L : LevelData} {c : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {Lp : ℕ} {t : TowerConstants2 g Lp} {G₀ e₀ ε₀ : ℝ}
    (h : L.AdmissibleScale c sc g t G₀ e₀ ε₀) (j : ℕ) (hj : j < L.N) : (L.specializeEncoded j hj).AdmissibleScale c sc g t G₀ e₀ ε₀ :=
  ⟨h.compat13, h.hLogQBound5, h.n_eq, h.dimLe2, h.card_le, h.parameter_bounds, h.hPowerLower5, h.hScaleLe23, h.hPrimeLift2, h.hScaleLeModulusPow, h.size_le, h.hEPos3,
    h.share, h.hErrLe8, h.hOneLeG6, h.hLogRatioLe5, h.hGLarge⟩

theorem nondegenerate_X2 {k : ℕ} (hk : k < L.n) : Uniform2 (L.X k) := by
  have h := L.exists_uniform_multiplier_of_lifts
  let f := (Pi.evalAddMonoidHom (fun k : Fin L.n => ZMod ((L.q₀ : ℕ) ^ (L.b + 2 * L.b * (L.n - k - 1) + L.b₀)))
    ⟨k, hk⟩).comp (AddMonoidHom.fst _ (ZMod ((L.q₀ : ℕ) ^ L.b₀) × ZMod ((L.q₀ : ℕ) ^ L.b₁) ×
      (Fin L.N → ZMod ((L.q₀ : ℕ) ^ L.b₁) × ZMod ((L.q₀ : ℕ) ^ L.b₀))))
  have hf : Function.Surjective f := fun y => ⟨(Pi.single ⟨k, hk⟩ y, 0), by simp [f]⟩
  exact h.comp (uniform_fibers_surjective_add_hom f hf)

end LevelData
end ZeroEstimates
