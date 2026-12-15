/- Reading edition
Forms eigenspaces for the scaling by 2^d, shows they give an independent graded monoid in
characteristic zero, and uses the resulting direct sum to lift homomorphisms twisted by
unit powers.
-/

module
public import P.AbelianHeights.D.DerivationAndTensorAuxiliaries

public section

namespace ArithmeticCore.AbelianHeights2.LogChartPatching

open DirectSum

variable {A K : Type} [CommRing A] [Field K]

private def scalingEigenspace (i : A →+* K) (σ : K →+* K) (d : ℤ) : Submodule ℤ A :=
  (AddMonoidHom.eqLocus (σ.toAddMonoidHom.comp i.toAddMonoidHom)
    ((AddMonoidHom.mulLeft ((2 : K) ^ d)).comp i.toAddMonoidHom)).toIntSubmodule

private theorem mem_scaleEigenspace_iff {i : A →+* K} {σ : K →+* K} {d : ℤ} {v : A} :
    v ∈ scalingEigenspace i σ d ↔ σ (i v) = 2 ^ d * i v := Iff.rfl

private theorem scaleEigenspace_gradedMonoid [CharZero K] (i : A →+* K) (σ : K →+* K) :
    SetLike.GradedMonoid (scalingEigenspace i σ) where
  one_mem := by simp [mem_scaleEigenspace_iff]
  mul_mem := by
    intro d e a b ha hb
    rw [mem_scaleEigenspace_iff] at ha hb ⊢
    rw [map_mul, map_mul, ha, hb, zpow_add₀ two_ne_zero]
    ring

private theorem scaleEigenspace_independent [CharZero K] {i : A →+* K} (hi : Function.Injective i)
    (σ : K →+* K) : iSupIndep (scalingEigenspace i σ) := by
  let E : ℤ → Submodule ℚ K := fun d ↦
    Module.End.eigenspace σ.toRatAlgHom.toLinearMap ((2 : ℚ) ^ d)
  have hE : iSupIndep E := (Module.End.eigenspaces_iSupIndep _).comp
    (zpow_right_injective₀ two_pos (by norm_num))
  have hmem : ∀ d, ∀ v ∈ scalingEigenspace i σ d, i v ∈ E d := fun d v hWitness ↦ by
    simp [E, mem_scaleEigenspace_iff.1 hWitness, Rat.smul_def]
  intro d
  rw [Submodule.disjoint_def]
  intro v hWitness hv'
  have hsup : ⨆ e, ⨆ (_ : e ≠ d), scalingEigenspace i σ e ≤
      ((⨆ e, ⨆ (_ : e ≠ d), E e).restrictScalars ℤ).comap i.toIntAlgHom.toLinearMap :=
    iSup₂_le fun e he w hw ↦ le_iSup₂ (f := fun e (_ : e ≠ d) ↦ E e) e he (hmem e w hw)
  exact hi ((Submodule.disjoint_def.1 (hE d) _ (hmem d v hWitness) (hsup hv')).trans (map_zero i).symm)

theorem localPointData_holds : HasEigenweightRescaling := by
  intro A K _ _ _ i σ hi hA V _ ξ τ
  have htop : iSup (scalingEigenspace i σ) = ⊤ := by
    rw [eq_top_iff, ← Submodule.toAddSubgroup_le, Submodule.top_toAddSubgroup, ← hA]
    exact (AddSubgroup.closure_le _).2 <|
      Set.iUnion_subset fun d w hw ↦ Submodule.mem_iSup_of_mem d hw
  let := scaleEigenspace_gradedMonoid i σ
  let := (isInternal_submodule_of_iSupIndep_of_iSup_eq_top (scaleEigenspace_independent hi σ)
    htop).chooseDecomposition
  let : GradedRing (scalingEigenspace i σ) := {}
  let f : ∀ d, scalingEigenspace i σ d →+ V := fun d ↦
    (AddMonoidHom.mulLeft ((τ ^ d : Vˣ) : V)).comp
      (ξ.toAddMonoidHom.comp (scalingEigenspace i σ d).subtype.toAddMonoidHom)
  have hOneMap : f 0 (GradedMonoid.GOne.one (A := fun n ↦ scalingEigenspace i σ n)) = 1 := by
    simp [f]
  have hmul : ∀ {d e : ℤ} (a : scalingEigenspace i σ d) (b : scalingEigenspace i σ e),
      f (d + e) (GradedMonoid.GMul.mul (A := fun n ↦ scalingEigenspace i σ n) a b) = f d a * f e b := by
    intro d e a b
    simp [f, zpow_add]
    ring
  refine ⟨(toSemiring f hOneMap hmul).comp (decomposeRingEquiv (scalingEigenspace i σ)).toRingHom,
    fun d v hWitness ↦ ?_⟩
  change toSemiring f hOneMap hmul (decompose (scalingEigenspace i σ) v) = _
  rw [decompose_of_mem _ (mem_scaleEigenspace_iff.2 hWitness), toSemiring_of]
  rfl

end ArithmeticCore.AbelianHeights2.LogChartPatching
