/- Reading edition
Interleaves two coordinate vectors into a single index set with a Fin 2 factor, shows the
cone of the interleaving splits as a sum, and proves cone sums are invariant under a lower
shear.
-/

module
public import P.Zeta.B.BlockLinearActionOnCones
public import P.ZeroEstimates.F.FlatSubconeBoxSumOrderClosure

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance.ShearInvariance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def pairToFin2 {N : ℕ} (x : (σ → ZMod N) × (σ → ZMod N)) : σ × Fin 2 → ZMod N :=
  fun q => if q.2 = 0 then x.1 q.1 else x.2 q.1

def pairFin2Equiv (N : ℕ) : ((σ → ZMod N) × (σ → ZMod N)) ≃ (σ × Fin 2 → ZMod N) where
  toFun := pairToFin2
  invFun f := (fun a => f (a, 0), fun a => f (a, 1))
  left_inv x := by
    obtain ⟨x, y⟩ := x
    simp [pairToFin2]
  right_inv f := by
    funext q
    obtain ⟨a, i⟩ := q
    fin_cases i <;> simp [pairToFin2]

theorem nondegenerate_pairToFin2 {N : ℕ} [NeZero N] {F₁ F₂ : SampleDomain → σ → ZMod N} (h : Uniform2 fun o => (F₁ o, F₂ o)) :
    Uniform2 fun o => pairToFin2 (F₁ o, F₂ o) :=
  Locality.nondegenerate_comp_equiv h (pairFin2Equiv N)

theorem cone_pairToFin2_eq_add (S : Scheme2 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α))
    {F₁ F₂ : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 fun o => (F₁ o, F₂ o)) :
    Cone.coneSum2 S n (fun x : σ × Fin 2 => A x.1) (fun o => pairToFin2 (F₁ o, F₂ o)) =
      Cone.coneSum2 S n A F₁ ⊞₂ Cone.coneSum2 S n A F₂ := by
  have hG := nondegenerate_pairToFin2 h
  obtain ⟨ℒ, hLSpec, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun x o => pairToFin2 (F₁ o, F₂ o) x) hG
  have hu : ∀ x : σ × Fin 2, layeredDigitSum S n (A x.1) (fun o => pairToFin2 (F₁ o, F₂ o) x) ∈ ℒ :=
    fun x => hmem x _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone S (hA x.1))
  rw [Cone.coneSum2, hLSpec.finsetBoxSum_prod hu, ZeroEstimates.Cone.Order.box_sum_comm hLSpec _ _ fun a _ i _ => hu (a, i), DigitPartitions.finsetBoxSum_split_pair]
  simp [Cone.coneSum2, pairToFin2]

def lowerShearUnit (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem cone_add_eq_cone_add_sum (S : Scheme2 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, IsDecreasingProfile n (A α))
    {F₁ F₂ : SampleDomain → σ → ZMod (p ^ n)} (h : Uniform2 fun o => (F₁ o, F₂ o)) :
    Cone.coneSum2 S n A F₁ ⊞₂ Cone.coneSum2 S n A F₂ = Cone.coneSum2 S n A F₁ ⊞₂ Cone.coneSum2 S n A (fun o => F₁ o + F₂ o) := by
  have h' : Uniform2 fun o => (F₁ o, F₁ o + F₂ o) :=
    Locality.nondegenerate_comp_equiv h
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  rw [← cone_pairToFin2_eq_add S hA h, ← cone_pairToFin2_eq_add S hA h',
    ← GridApproximation.cone_mulVec_unit S hA (lowerShearUnit (ZMod (p ^ n))) (nondegenerate_pairToFin2 h)]
  congr 1
  funext o x
  obtain ⟨a, i⟩ := x
  fin_cases i <;> simp [lowerShearUnit, pairToFin2, Fin.sum_univ_two]

end ZetaTheory.SieveParams.ShearedNodeEstimates.NestedShiftDistance.ShearInvariance
