/- Reading edition
Constructs local nondegenerate residue pairs, transfers approximation bounds from shear
coefficient six to smaller coefficients, and derives the shift chain condition from
primewise approximations.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.AuxiliaryBounds.S.SixShiftResidueCoupling
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
public import P.AuxiliaryBounds.D.DecreasingProfilesAndModularReduction
public import P.AuxiliaryBounds.S.SingleLayerConeIdentities
public import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescentPart2

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace ShearApproximation2

theorem loc_of_determined_by {Γ Δ : Type} {Z : SampleDomain → Γ} {Y : SampleDomain → Δ} (h : Loc Z) (hY : determinedBy Y Z) : Loc Y := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => hY x y (hI hxy)⟩

theorem exists_nondegenerate_loc_pair (q₁ modBound : ℕ) [NeZero q₁] [NeZero modBound] :
    ∃ (X : SampleDomain → ZMod q₁) (Y : SampleDomain → ZMod modBound), Uniform2 (pair2 X Y) ∧ Loc (pair2 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := exists_disjoint_uniform_copy (ZMod q₁ × ZMod modBound) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem nondegenerate_shear {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ZMod q₁} {Y : SampleDomain → ZMod modBound}
    (h : Uniform2 (pair2 X Y)) (k : ℤ) : Uniform2 (shift2 X fun ω => k * lift2 Y ω) := by
  obtain ⟨hX, -, hXY⟩ := nondegenerate_pair_iff.mp h
  refine AuxiliaryTheory.PrimeCoordinates.ImportedChain.nondegenerate_shift_of_indep hX (hXY.mono (Locality.factors_through_self X) ?_)
  intro ω ω' he
  simp only [lift2, he]

theorem loc_integer_lift_shear {q₁ modBound : ℕ} {X : SampleDomain → ZMod q₁} {Y : SampleDomain → ZMod modBound} (h : Loc (pair2 X Y)) (k : ℤ) :
    Loc (lift2 (shift2 X fun ω => k * lift2 Y ω)) := by
  refine loc_of_determined_by h ?_
  intro ω ω' he
  simp only [pair2, Prod.mk.injEq] at he
  simp only [lift2, shift2, he.1, he.2]

theorem nondegenerate_const_index {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (h : Uniform2 Z) : Uniform2 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact Locality.nondegenerate_comp_equiv h e

def subUnitMulEquiv {R : Type} [CommRing R] (u : Rˣ) (c : R) : R ≃ R :=
  (Units.mulLeft u).trans (Equiv.subLeft c)

theorem sub_unit_mul_equiv_apply {R : Type} [CommRing R] (u : Rˣ) (c b : R) :
    subUnitMulEquiv u c b = c - (u : R) * b := rfl

def fourUnit (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : (ZMod ((P : ℕ) ^ 1))ˣ :=
  ZMod.unitOfCoprime 4 (by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4)

theorem coe_four_unit (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) : ((fourUnit P hP : (ZMod ((P : ℕ) ^ 1))ˣ) : ZMod ((P : ℕ) ^ 1)) = 4 := by
  unfold fourUnit
  rw [ZMod.coe_unitOfCoprime]
  norm_num

theorem measure_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := by
  unfold prob
  exact measureReal_nonneg

theorem shear_bounds_of_six {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ZMod q₁} {Y : SampleDomain → ZMod modBound}
    (hXY : Uniform2 (pair2 X Y)) {m : ℕ} [NeZero m] {E₆ E' : SampleDomain → ZMod m} (hE : Uniform2 (pair2 E₆ E')) {τ : ℝ}
    (hτ : prob (fun ω => E₆ ω ≠ project2 m (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) ω) + prob (fun ω => E' ω ≠ project2 m (lift2 Y) ω) +
      12 * (modBound : ℝ) / q₁ ≤ τ) (v : ℕ) (hWitness : v ≤ 6) :
    Bounds5 τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ => lift2 (shift2 X fun ω => (v : ℤ) * lift2 Y ω)) := by
  obtain ⟨hUniform, -, hIndep⟩ := nondegenerate_pair_iff.mp hE
  have hu := (Indep.shearMatrix hUniform hIndep.symm.symm (fun b => Equiv.subRight (((6 - v : ℕ) : ZMod m) * b))).1
  refine ⟨nondegenerate_const_index hu, fun _ => ?_⟩
  exact (shift_residue_error_le_of_le_six hXY v hWitness).trans hτ

theorem shear_two_bounds_and_indep {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ZMod q₁} {Y : SampleDomain → ZMod modBound}
    (hXY : Uniform2 (pair2 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ)) {E₆ E' : SampleDomain → ZMod ((P : ℕ) ^ 1)}
    (hE : Uniform2 (pair2 E₆ E')) (hind : Indep E' (pair2 (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) E₆)) {τ : ℝ}
    (hτ : prob (fun ω => E₆ ω ≠ project2 ((P : ℕ) ^ 1) (lift2 (shift2 X fun ω => 6 * lift2 Y ω)) ω) +
      prob (fun ω => E' ω ≠ project2 ((P : ℕ) ^ 1) (lift2 Y) ω) + 12 * (modBound : ℝ) / q₁ ≤ τ) :
    Bounds5 τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) => lift2 (shift2 X fun ω => 6 * lift2 Y ω))
          (fun (_ : Unit) => lift2 (shift2 X fun ω => ((2 : ℕ) : ℤ) * lift2 Y ω))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pair2 (fun o (_ : Unit) => lift2 (shift2 X fun ω => 6 * lift2 Y ω) o) (fun o (_ : Unit) => E₆ o)) := by
  set u := fourUnit P hP with hu
  have hUEqFour : (u : ZMod ((P : ℕ) ^ 1)) = 4 := coe_four_unit P hP
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, b⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← hUEqFour, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← hUEqFour, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have hSumElimEq : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (pair2 E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [hSumElimEq]
    exact Locality.nondegenerate_comp_equiv hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := measure_nonneg (fun ω => E' ω ≠ project2 ((P : ℕ) ^ 1) (lift2 Y) ω)
      have h2 : (0 : ℝ) ≤ 12 * (modBound : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (shift_residue_error_le_of_le_six (m := (P : ℕ) ^ 1) (E₆ := E₆) (E' := E') hXY 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      convert h using 4
  ·
    obtain ⟨-, h', -⟩ := nondegenerate_pair_iff.mp hE
    have hShearIndep := (Indep.shearMatrix h' hind fun w => subUnitMulEquiv u w.2).2
    refine hShearIndep.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [sub_unit_mul_equiv_apply, hUEqFour] at h
      exact h
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem shift_chain_of_primewise_bounds {σ : Type} [Fintype σ] [DecidableEq σ] {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n a) {V : σ → SampleDomain → ℤ} (hV : ∀ α, Loc (V α))
    (hE : ∀ P ∈ ω.S, ∃ E : σ → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 (tau2 S) E V) : ShiftChainCondition ω S n a V :=
  ⟨hV, hst.2.1, fun P hP => ⟨(hst.1 P hP).1, (hst.1 P hP).2, hst.2.2 P hP, hE P hP⟩⟩

theorem isBoundedBy_singleLayer {ω : PrimeWeights2} {S r : ℝ} (hS : 1 ≤ S) (hrS : r ≤ S)
    (hLogBound28 : ∀ P ∈ ω.S, Real.log P ≤ S) {γ : Nat.Primes → ℝ → ℝ≥0}
    (hγ : ∀ P ∈ ω.S, Measurable (γ P) ∧ ∀ μ, (γ P μ : ℝ) ≤ r) :
    HasUniformProfileBounds ω S 1 fun P (_ : Unit) => singleLayerProfile (γ P) := by
  refine ⟨fun P hP => ⟨fun _ => ?_, fun _ m μ => ?_⟩, by simpa using hS, fun P hP => by simpa using hLogBound28 P hP⟩
  · have hr : 0 ≤ r := le_trans (γ P 0).2 ((hγ P hP).2 0)
    exact isDecreasingProfile_singleLayer (hγ P hP).1 ⟨r.toNNReal, fun μ => by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr]; exact (hγ P hP).2 μ⟩
  · by_cases hm : m = 0
    · simp only [singleLayerProfile, hm, if_true]
      exact ((hγ P hP).2 μ).trans hrS
    · simp only [singleLayerProfile, hm, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith [(hγ P hP).2 0, (γ P 0).2]

end ShearApproximation2

end ZeroEstimates
