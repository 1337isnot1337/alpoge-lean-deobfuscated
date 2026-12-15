/- Reading edition
Shows surjectivity of modular scaled-shear homomorphisms to preserve nondegeneracy and
derives stabilizer invariance for modular target steps and their lattice expression
evaluations.
-/

import P.ExplicitBounds.P.PrimeFrameAndStageData
import P.ExplicitBounds.C.CouplingLawsBundle

open scoped NNReal
noncomputable section
namespace ArithBounds.InfiniteDepthScaling
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

private theorem isUnit_prime_zmod_pow2 {P q : Nat.Primes} (h : P ≠ q) (n : ℕ) :
    IsUnit ((q : ℕ) : ZMod ((P : ℕ) ^ n)) :=
  (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right n <|
    (Nat.coprime_primes q.2 P.2).2 fun e => h (Subtype.ext e.symm)

private theorem rename_conj_rename {Γ : Type} (g h : finiteRenamingGroup) (X : SampleDomain → Γ) :
    rename2 (g * h * g⁻¹) (rename2 g X) = rename2 g (rename2 h X) := by
  funext ω
  change X (g.1.symm ((g * h * g⁻¹).1.symm ω)) = X (h.1.symm (g.1.symm ω))
  congr 1
  rw [Equiv.symm_apply_eq, Equiv.symm_apply_eq]
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

section PointDifferenceCriterion
variable {ι : Type} {dep : ι → ℕ} {N q : ℕ}

private def scaledShearHom (u c : ι → ZMod N) : (IsPlaneNorm dep → ZMod N) →+ (IsPlaneNorm dep → ZMod N) where
  toFun v
    | (β, false) => v (β, false) + c (G.SignedDigitExpansion.slot β) * v (β, true)
    | (β, true) => u (G.SignedDigitExpansion.slot β) * v (β, true)
  map_zero' := by funext ⟨β, b⟩; cases b <;> simp
  map_add' v w := by funext ⟨β, b⟩; cases b <;> simp <;> ring

private theorem scaledShearHom_surjective (u c : ι → ZMod N) (hu : ∀ l, IsUnit (u l)) :
    Function.Surjective (scaledShearHom (dep := dep) u c) := by
  intro w
  let x : SignedDigitExpansion dep → ZMod N := fun β => ((hu (G.SignedDigitExpansion.slot β)).unit⁻¹ : (ZMod N)ˣ) * w (β, true)
  refine ⟨fun
    | (β, false) => w (β, false) - c (G.SignedDigitExpansion.slot β) * x β
    | (β, true) => x β, ?_⟩
  funext ⟨β, b⟩; cases b
  · change w (β, false) - c (G.SignedDigitExpansion.slot β) * x β + c (G.SignedDigitExpansion.slot β) * x β = w (β, false)
    ring
  · change u (G.SignedDigitExpansion.slot β) * (_ * w (β, true)) = w (β, true)
    rw [← mul_assoc, (hu _).mul_val_inv, one_mul]

private theorem scaledShiftMod_eq_scaledShearHom (exponents2 : ι → ℕ) (z : ι → ℤ)
    (E : IsPlaneNorm dep → SampleDomain → ZMod N) (ω : SampleDomain) :
    (fun α => shearAndScaleResidues q exponents2 z E α ω) =
      scaledShearHom (fun l => (q : ZMod N) ^ exponents2 l) (fun l => (z l : ZMod N)) (E · ω) := by
  funext ⟨β, b⟩; cases b <;> rfl

end PointDifferenceCriterion

theorem approx_inv_action_of_shift_close {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] (S : PrimeFrameData d n) {dep : ι → ℕ} {F : IsPlaneNorm dep → IntRandomVariable} {z : ι → ℤ}
    {g : finiteRenamingGroup} {y : A.M.F} {e p p' m : ℝ} (hF : ∀ α, Loc (F α))
    (hoff : FamilyDisagreementBound (renameFamily g F) (G.survives dep z F) p')
    (hy : Symmetrization.NearFixedOfApprox S F y e (p + p') m) : Symmetrization.NearFixedOfApprox S F (g⁻¹ • y) e p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hAuxCondition, hFib, hMain8, -⟩ :=
      coupling_laws_hold
  obtain ⟨B, hB, hP⟩ := hy
  refine ⟨B, hB, fun P hP2 hPBound E hE => ?_⟩
  let N := (P : ℕ) ^ n
  have hOffEstimate := hAuxCondition _ (renameFamily g F) (G.survives dep z F) _ p p' (hFib _ F E p hE hF g) hoff
  let Φ := scaledShearHom (dep := dep) (N := N) (fun _ => 1) fun l => ((-z l : ℤ) : ZMod N)
  have hcast : ∀ ω, Φ (fun α => ((G.survives dep z F α ω : ℤ) : ZMod N)) =
      fun α => ((F α ω : ℤ) : ZMod N) := by
    intro ω
    funext ⟨β, b⟩
    cases b
    · change (((F (β, false) + z (G.SignedDigitExpansion.slot β) • F (β, true)) ω : ℤ) : ZMod N) +
          ((-z (G.SignedDigitExpansion.slot β) : ℤ) : ZMod N) * ((F (β, true) ω : ℤ) : ZMod N) =
        ((F (β, false) ω : ℤ) : ZMod N)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    · exact one_mul _
  obtain ⟨w, hw, hd⟩ := hP P hP2 hPBound _ <|
    hMain8 _ (G.survives dep z F) (fun α => rename2 g (E α)) (p + p') F Φ hOffEstimate
      (scaledShearHom_surjective _ _ fun _ => isUnit_one) hcast
  refine ⟨g⁻¹ • w, fun h hh => ?_, ?_⟩
  · have hk : (g * h * g⁻¹) • w = w := hw _ fun β => funext fun ω =>
      congrArg (fun v => Φ v β) <| funext fun α =>
        congrFun ((rename_conj_rename g h (E α)).trans (congrArg (rename2 g) (hh α))) ω
    rw [← mul_smul, show h * g⁻¹ = g⁻¹ * (g * h * g⁻¹) by group, mul_smul, hk]
  · rwa [show A.restrictValue P (g⁻¹ • y) = g⁻¹ • A.restrictValue P y from ArithmeticModel.reduce_action P g⁻¹ y,
      _root_.dist_smul]

section Frame
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {N q : ℕ} [NeZero N]

theorem nondegenerate_scaledShiftMod (exponents2 : ι → ℕ) (z : ι → ℤ) (E : IsPlaneNorm dep → SampleDomain → ZMod N)
    (hq : IsUnit (q : ZMod N)) (hE : Uniform2 fun ω α => E α ω) :
    Uniform2 fun ω α => shearAndScaleResidues q exponents2 z E α ω := by
  have hs := scaledShearHom_surjective (dep := dep) (fun l => (q : ZMod N) ^ exponents2 l)
    (fun l => (z l : ZMod N)) fun l => hq.pow _
  convert hE.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom _ hs) using 1
  funext ω
  exact scaledShiftMod_eq_scaledShearHom exponents2 z E ω

omit [DecidableEq ι] [Fintype ι] in
theorem survives_scaledShiftMod_zero (exponents2 : ι → ℕ) (z : ι → ℤ) (E : IsPlaneNorm dep → SampleDomain → ZMod N)
    (hq : IsUnit (q : ZMod N)) (y : ι → ZMod N) (hy : ∀ l, (q : ZMod N) ^ exponents2 l * y l = z l) :
    G.survives dep y (shearAndScaleResidues q exponents2 0 E) = shearAndScaleResidues q exponents2 z E := by
  funext ⟨β, b⟩
  cases b
  · funext ω
    change E (β, false) ω + ((0 : ι → ℤ) (G.SignedDigitExpansion.slot β) : ZMod N) * E (β, true) ω +
        y (G.SignedDigitExpansion.slot β) * ((q : ZMod N) ^ exponents2 (G.SignedDigitExpansion.slot β) * E (β, true) ω) =
      E (β, false) ω + (z (G.SignedDigitExpansion.slot β) : ZMod N) * E (β, true) ω
    rw [← hy]
    simp only [Pi.zero_apply, Int.cast_zero, zero_mul, add_zero]
    ring
  · rfl

end Frame

namespace PrimeFrame
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : ScaleParameters d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : PrimeFrame K dep τ)

theorem stabilizer_invariant_targetStep (z : ι → ℤ) (s t : SignedDigitExpansion dep → ℝ≥0) (b : ℝ) :
    a.invariantUnderFrameStabilizer (a.residueStep z s t b) := by
  intro P hP hPowLe23 E hE h hh
  have hF := nondegenerate_scaledShiftMod a.exponent2 z E (isUnit_prime_zmod_pow2 hPowLe23 n) hE
  obtain ⟨_, _, hz⟩ := (K.level.isExact P hP).zeta
  have hfix : (fun α => rename2 h (shearAndScaleResidues a.q a.exponent2 z E α)) =
      shearAndScaleResidues a.q a.exponent2 z E := by
    funext ⟨β, b⟩ ω
    cases b
    · change rename2 h (E (β, false)) ω + _ * rename2 h (E (β, true)) ω =
        E (β, false) ω + _ * E (β, true) ω
      rw [hh, hh]
    · change _ * rename2 h (E (β, true)) ω = _ * E (β, true) ω
      rw [hh]
  change ((A.res P).act.hom h).app Unit
      ((K.level.frame2 P (shearAndScaleResidues a.q a.exponent2 z E) (G.wt dep s t)).step b) =
    (K.level.frame2 P (shearAndScaleResidues a.q a.exponent2 z E) (G.wt dep s t)).step b
  rw [← EquivariantModel.actOn_step, ← EquivariantModel.smul_eq_actOn, hz.hEquivariant _ _ h hF, hfix]

theorem stabilizer_invariant_eval {α : Type} (U : α → ResidueSubobjectFamily A n (IsPlaneNorm dep)) (x : LatticeExpression α)
    (hU : ∀ i, a.invariantUnderFrameStabilizer (U i)) :
    a.invariantUnderFrameStabilizer fun P E => x.eval fun i => U i P E := by
  intro P hP hPowLe23 E hE h hh
  induction x with
  | atom i => exact hU i P hP hPowLe23 E hE h hh
  | sup x y ihx ihy => exact (SubmoduleModel.Hom.app_sup _ _ _).trans (congrArg₂ (· ⊔ ·) ihx ihy)
  | inf x y ihx ihy => exact (SubmoduleModel.Hom.app_inf _ _ _).trans (congrArg₂ (· ⊓ ·) ihx ihy)

end PrimeFrame

end ArithBounds.InfiniteDepthScaling
