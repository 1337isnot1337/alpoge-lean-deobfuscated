/- Reading edition
Defines a shear equivalence on option-indexed residue tuples and variable families, proves
it preserves joint nondegeneracy, computes its modular reductions via a shear matrix, and
records measure monotonicity and union bounds.
-/

module

public import P.Zeta.G.GatherConcentrationEstimates

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ShearTransform
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def shearAdd {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, ResidueVector D (q i)) : ∀ i, ResidueVector D (q i)
  | none => v none
  | some k => v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def shearSub {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, ResidueVector D (q i)) : ∀ i, ResidueVector D (q i)
  | none => v none
  | some k => v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def optionShearEquiv (D : Type) {μ : Type} (q : Option μ → ℕ) : (∀ i, ResidueVector D (q i)) ≃ (∀ i, ResidueVector D (q i)) where
  toFun := shearAdd q
  invFun := shearSub q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [shearAdd, shearSub]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [shearAdd, shearSub]

def shearFamily2 (E : ZeroDensityData2 L) {μ : Type} {q : Option μ → ℕ} (V : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) :
    ∀ i, SampleDomain → ResidueVector E.w.D (q i)
  | none => V none
  | some k => E.addLiftedResidues (V (some k)) (V none)

theorem nondegenerate_shearFamily (E : ZeroDensityData2 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] {V : ∀ i, SampleDomain → ResidueVector E.w.D (q i)} (hV : E.jointlyNondegenerate V) : E.jointlyNondegenerate (shearFamily2 E V) := by
  have h := Locality.nondegenerate_comp_equiv hV (optionShearEquiv E.w.D q)
  have he : (fun o i => shearFamily2 E V i o) = fun o => optionShearEquiv E.w.D q (fun i => V i o) := by
    funext o i
    cases i with
    | none => rfl
    | some k => rfl
  unfold ZeroDensityData2.jointlyNondegenerate
  rw [he]
  exact h

theorem reduction_apply_eq_nat_cast (E : ZeroDensityData2 L) (r : ℕ) {q : ℕ} (X : SampleDomain → ResidueVector E.w.D q) (o : SampleDomain) (j : E.w.D) :
    E.upper_companion r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [ZeroDensityData2.upper_companion, coordReduce, Quantitative2.Setup2.galoisIntegerLift]
  rw [ZeroEstimates.Field.lift2, Module.Basis.repr_sum_self, Int.cast_natCast]

theorem reduce_mod_pow_shearFamily_some (E : ZeroDensityData2 L) {μ : Type} {q : Option μ → ℕ} [∀ i, NeZero (q i)]
    (V : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (r : ℕ) (k : μ) (hq : E.P ^ r ∣ q (some k)) (o : SampleDomain) :
    E.upper_companion r (shearFamily2 E V (some k)) o = E.upper_companion r (V (some k)) o + E.upper_companion r (V none) o := by
  funext j
  simp only [reduction_apply_eq_nat_cast, Pi.add_apply]
  have hc : ∀ a : ZMod (q (some k)), ((a.val : ℕ) : ZMod (E.P ^ r)) = ZMod.castHom hq (ZMod (E.P ^ r)) a := by
    intro a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hc, hc, show shearFamily2 E V (some k) o j = V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))
    from rfl, map_add, map_natCast]

theorem shear_matrix_reduce_none (E : ZeroDensityData2 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (r : ℕ) (o : SampleDomain) :
    E.matrixCombine (augmentedMatrix6 μ) r X none o = E.upper_companion r (X none) o := by
  simp only [ZeroDensityData2.matrixCombine, ZeroDensityData2.augmentedMatrix6]
  rw [Finset.sum_eq_single none]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem shear_matrix_reduce_some (E : ZeroDensityData2 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) (r : ℕ) (k : μ) (o : SampleDomain) :
    E.matrixCombine (augmentedMatrix6 μ) r X (some k) o = E.upper_companion r (X (some k)) o + E.upper_companion r (X none) o := by
  simp only [ZeroDensityData2.matrixCombine, ZeroDensityData2.augmentedMatrix6]
  rw [Fintype.sum_option]
  simp only [reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and, ite_true, one_smul, Option.some.injEq]
  rw [Finset.sum_eq_single k]
  · simp [add_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem prob_mono9 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono (fun o ho => h o ho)

theorem prob_or_le_add (A B : SampleDomain → Prop) : prob (fun o => A o ∨ B o) ≤ prob A + prob B :=
  measureReal_union_le _ _

end ZetaTheory.ZeroDensityData2.ShearTransform

end
