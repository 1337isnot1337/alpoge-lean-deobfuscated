/- Reading edition
Relates a support fiber limit at an evaluation point to a binomial cone point with tilted
profiles scaled by 3a, using the three nodes 1, 2, and 3.
-/

module

public import P.Zeta.C.ControlledConeApproximationSetup
public import P.Zeta.A.AlgebraicClosureGridInterpolation
import P.Zeta.D.DecreasingTablesAndConeTransport
import P.Zeta.P.PascalShiftMatrixAlgebra
import P.ZeroEstimates.I.IndexEquivalenceInvariance
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZetaTheory.GridApproximation.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZetaTheory.GridApproximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem three_node_limit_eq_tilted_cone (w : Setup2 L) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} (hn : 1 ≤ n)
    (hrp : r < (P : ℕ)) {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (hE : Uniform2 (fun o i => E i o))
    {a : ℝ≥0} (ha : 0 < a) (b c : κ → ℕ → ℝ → ℝ≥0) (hb : ∀ β, IsDecreasingProfile n (b β)) (hc : ∀ β, IsDecreasingProfile n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ AuxiliaryTheory.CoordinateModels.admissibleWindow (P : ℕ) ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F)
    (hz : ∀ v : Fin 3, z ((((v.val + 1 : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      binomialConePoint w P n (fun β i => (a • linearStageWeights r (b β) (c β)) i)
        (fun _ => (((v.val + 1 : ℕ) : ℤ) : ZMod ((P : ℕ) ^ n))) E)
    (u : ZMod ((P : ℕ) ^ n)) :
    supportFiberLimit (P : ℕ) (Finset.univ.image fun v : Fin 3 => ((((v.val + 1 : ℕ) : ℤ) : algClosureZMod P) : OnePoint (algClosureZMod P))) z
        (((u.val : ℕ) : algClosureZMod P) : OnePoint (algClosureZMod P)) =
      binomialConePoint w P n (fun β i => ((3 * a) • tiltedStageWeights r a (b β) (c β)) i) (fun _ => u) E := by
  classical
  haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hModVectorSpec2 : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      ZetaTheory.ProjectiveLineShells.binomialMatrix (-s) (ZetaTheory.ProjectiveLineShells.binomialMatrix s V) = V := by
    intro s V
    simp only [ZetaTheory.ProjectiveLineShells.binomialMatrix]
    rw [Matrix.mulVec_mulVec, ZetaTheory.ProjectiveLineShells.pascalShiftMatrix_mul, neg_add_cancel, ZetaTheory.ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]
  have hModVectorSpec : ∀ (s : ZMod ((P : ℕ) ^ n)) (V : Fin (r + 1) → ZMod ((P : ℕ) ^ n)),
      ZetaTheory.ProjectiveLineShells.binomialMatrix s (ZetaTheory.ProjectiveLineShells.binomialMatrix (-s) V) = V := by
    intro s V
    have := hModVectorSpec2 (-s) V
    rwa [neg_neg] at this
  let eT : ZMod ((P : ℕ) ^ n) → (((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      ((κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) → ZMod ((P : ℕ) ^ n))) := fun s =>
    { toFun := fun f x => ZetaTheory.ProjectiveLineShells.binomialMatrix s (fun i => f ((x.1.1, i), x.1.2)) x.2
      invFun := fun g ν => ZetaTheory.ProjectiveLineShells.binomialMatrix (-s) (fun i => g ((ν.1.1, ν.2), i)) ν.1.2
      left_inv := fun f => funext fun ν => congrFun (hModVectorSpec2 s (fun i => f ((ν.1.1, i), ν.2))) ν.1.2
      right_inv := fun g => funext fun x => congrFun (hModVectorSpec s (fun i => g ((x.1.1, x.1.2), i))) x.2 }
  let eZ : ((κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) ≃
      (κ × (L ≃ₐ[ℚ] L) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun f β i => f ((β.1, i), β.2)
      invFun := fun g ν => g (ν.1.1, ν.2) ν.1.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let reindexEquiv : (κ × Fin (r + 1)) × (L ≃ₐ[ℚ] L) ≃ (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) :=
    { toFun := fun ν => ((ν.1.1, ν.2), ν.1.2)
      invFun := fun x => ((x.1.1, x.2), x.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hReindexedNondegenerate : Uniform2 (fun ω (β : κ × (L ≃ₐ[ℚ] L)) (i : Fin (r + 1)) => E ((β.1, i), β.2) ω) :=
    AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hE eZ
  have hFamilySpec : ∀ (T : κ → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (_ : ∀ β i, IsDecreasingProfile n (T β i)) (s : ZMod ((P : ℕ) ^ n)),
      binomialConePoint w P n T (fun _ => s) E =
        w.toBase5.coneSum2 P n (fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
          (fun x ω => ZetaTheory.ProjectiveLineShells.binomialMatrix s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) := by
    intro T hT s
    have hU : Uniform2 fun ω (x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1)) =>
        ZetaTheory.ProjectiveLineShells.binomialMatrix s (fun i => E ((x.1.1, i), x.1.2) ω) x.2 := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hE (eT s)
    rw [← ZeroEstimates.Setup2.layered_digit_sum_family_reindex w.toBase5 P n reindexEquiv (a := fun x : (κ × (L ≃ₐ[ℚ] L)) × Fin (r + 1) => T x.1.1 x.2)
      (fun x => hT _ _) (E := fun x ω => ZetaTheory.ProjectiveLineShells.binomialMatrix s (fun i => E ((x.1.1, i), x.1.2) ω) x.2) hU]
    rfl
  have hK1 : ∀ β i, IsDecreasingProfile n ((a • linearStageWeights r (b β) (c β)) i) := fun β i =>
    ZetaTheory.GridApproximation.TableConeTransport.scaled_linear_table_decreasing a (hb β) (hc β) i
  have hK2 : ∀ β i, IsDecreasingProfile n (((3 * a) • tiltedStageWeights r a (b β) (c β)) i) := fun β i =>
    ZetaTheory.GridApproximation.TableConeTransport.scaled_transformed_table_decreasing ha (hb β) (hc β) (hb01 β) (fun j μ h => (hbs β j μ h).2) i
  have key := alg_closure_interp_eq_transformed_sum w.toBase5 P h7 hn hrp hReindexedNondegenerate ha (fun β => b β.1) (fun β => c β.1) (fun β => hb β.1)
    (fun β => hc β.1) (fun β => hb01 β.1) (fun β => hbs β.1) (fun β => hcb β.1) z
    (fun v => (hz v).trans (hFamilySpec _ hK1 _)) ((u.val : ℕ) : ℤ)
  have e1 : ((((u.val : ℕ) : ℤ) : algClosureZMod P)) = ((u.val : ℕ) : algClosureZMod P) := Int.cast_natCast _
  have e2 : ((((u.val : ℕ) : ℤ)) : ZMod ((P : ℕ) ^ n)) = u := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [e1, e2] at key
  rw [hFamilySpec _ hK2 u]
  exact key

end ZetaTheory.GridApproximation.RenamingEquivariance
