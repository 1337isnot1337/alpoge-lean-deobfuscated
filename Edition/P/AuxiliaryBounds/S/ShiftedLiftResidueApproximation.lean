/- Reading edition
Establishes nondegeneracy and locality of shifted integer lifts, then builds independent
residue approximations for shifts by multiples up to six, deducing approximations at
intermediate shifts with controlled error.
-/

module
public import P.AuxiliaryBounds.R.ResidueDigitDecomposition
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.AuxiliaryBounds.D.DecreasingProfilesAndModularReduction
public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates Locality

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace ShiftSixApproximation

theorem nondegenerate_const_index {Γ : Type} [Fintype Γ] {Z : SampleDomain → Γ} (h : Uniform2 Z) : Uniform2 fun o (_ : Unit) => Z o := by
  let e : Γ ≃ (Unit → Γ) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  exact Locality.nondegenerate_comp_equiv h e

theorem measure_mono2 {A B : SampleDomain → Prop} (h : ∀ o, A o → B o) : prob A ≤ prob B :=
  measureReal_mono fun o ho => h o ho

theorem measure_nonneg3 (A : SampleDomain → Prop) : 0 ≤ prob A := by
  unfold prob
  exact measureReal_nonneg

theorem repr_integer_lift2 (b : Module.Basis D ℤ O) {q : ℕ} (x : ResidueVector D q) (j : D) :
    b.repr (lift2 b x) j = ((x j).val : ℤ) := by
  rw [lift2, map_sum, Finsupp.finsetSum_apply]
  simp only [map_zsmul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem maxCoordAbs_natCast_mul_le (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] (n : ℕ) (y : ResidueVector D q) :
    maxCoordAbs b (((n : ℤ) : O) * lift2 b y) ≤ n * q := by
  unfold maxCoordAbs
  refine Finset.sup_le fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul, Finsupp.smul_apply, repr_integer_lift2, smul_eq_mul, Int.natAbs_mul]
  simp only [Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (ZMod.val_lt _).le

end ShiftSixApproximation

theorem exists_nondegenerate_local_pair (q₁ modBound : ℕ) [NeZero q₁] [NeZero modBound] :
    ∃ (X : SampleDomain → ResidueVector D q₁) (Y : SampleDomain → ResidueVector D modBound), Uniform2 (pair2 X Y) ∧ Loc (pair2 X Y) := by
  obtain ⟨E, J, -, hE, -⟩ := exists_disjoint_uniform_copy (ResidueVector D q₁ × ResidueVector D modBound) ∅
  exact ⟨fun ω => (E ω).1, fun ω => (E ω).2, hE, hE.1⟩

theorem nondegenerate_shift_mul (b : Module.Basis D ℤ O) {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound] {X : SampleDomain → ResidueVector D q₁}
    {Y : SampleDomain → ResidueVector D modBound} (h : Uniform2 (pair2 X Y)) (k : O) :
    Uniform2 (fun o => shiftByElement b (X o) (k * lift2 b (Y o))) := by
  obtain ⟨hX, -, hXY⟩ := nondegenerate_pair_iff.mp h
  exact (Indep.shearMatrix hX hXY fun y => Equiv.addRight (coordReduce b q₁ (k * lift2 b y))).1

theorem loc_lift_shift_mul (b : Module.Basis D ℤ O) {q₁ modBound : ℕ} {X : SampleDomain → ResidueVector D q₁} {Y : SampleDomain → ResidueVector D modBound}
    (h : Loc (pair2 X Y)) (k : O) :
    Loc (fun o => lift2 b (shiftByElement b (X o) (k * lift2 b (Y o)))) := by
  obtain ⟨I, hI⟩ := h
  refine ⟨I, fun x y hxy => ?_⟩
  have he := hI hxy
  simp only [pair2, Prod.mk.injEq] at he
  simp only [he.1, he.2]

theorem exists_residue_approx_shift_six (b : Module.Basis D ℤ O) {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound]
    {X : SampleDomain → ResidueVector D q₁} {Y : SampleDomain → ResidueVector D modBound} (hXY : Uniform2 (pair2 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) (hρ : ∃ j, IsUnit (ρ (b j))) (hm₁ : m ≤ q₁) (hMLe12 : m ≤ modBound) :
    ∃ E₆ E' : SampleDomain → ZMod m, Uniform2 (pair2 E₆ E') ∧
      Indep E' (pair2 (fun o => lift2 b (shiftByElement b (X o) (6 * lift2 b (Y o)))) E₆) ∧
      prob (fun ω => E₆ ω ≠ ρ (lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω))))) ≤ (m : ℝ) / q₁ ∧
      prob (fun ω => E' ω ≠ ρ (lift2 b (Y ω))) ≤ (m : ℝ) / modBound := by
  classical
  obtain ⟨hX, hY, hIndep53⟩ := nondegenerate_pair_iff.mp hXY
  set Z : SampleDomain → ResidueVector D q₁ := fun o => shiftByElement b (X o) (6 * lift2 b (Y o)) with hZDef
  have hZNondegenerateIndep : Uniform2 Z ∧ Indep Z Y := Indep.shearMatrix hX hIndep53 fun y => Equiv.addRight (coordReduce b q₁ (6 * lift2 b y))
  obtain ⟨Θ, _, _, _, E, Q, dec, -, hDecomp, hENondegenerate, hind, hSumLe⟩ :=
    exists_residue_digit_decomposition (σ := Unit) b ρ hρ (q := fun _ => q₁) (X := fun _ => Z)
      (ShiftSixApproximation.nondegenerate_const_index hZNondegenerateIndep.1) hY.1 (hZNondegenerateIndep.2.mono (fun ω ω' e => funext fun _ => e) (Locality.factors_through_self Y))
      (fun _ => hm₁)
  have hEUnitNondegenerate : Uniform2 (E ()) := by
    have h1 := Locality.nondegenerate_comp_equiv hENondegenerate (Equiv.funUnique Unit (ZMod m × Θ ()))
    exact (nondegenerate_pair_iff.mp h1).1
  have hYW : Indep Y (pair2 Z (E ())) := by
    refine hind.symm.mono (Locality.factors_through_self Y) ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (congrFun e.1 ()) (congrFun e.2.1 ())
  obtain ⟨thetaAux, _, _, _, E', Q', decodeAux, -, hAuxDecomp, hAuxENondegenerate, hAuxIndep, hAuxSumLe⟩ :=
    exists_residue_digit_decomposition (σ := Unit) b ρ hρ (q := fun _ => modBound) (X := fun _ => Y)
      (ShiftSixApproximation.nondegenerate_const_index hY) (hZNondegenerateIndep.1.1.pair2 hEUnitNondegenerate.1)
      (hYW.mono (fun ω ω' e => funext fun _ => e) (Locality.factors_through_self _)) (fun _ => hMLe12)
  have hAuxEUnitNondegenerate : Uniform2 (E' ()) := by
    have h1 := Locality.nondegenerate_comp_equiv hAuxENondegenerate (Equiv.funUnique Unit (ZMod m × thetaAux ()))
    exact (nondegenerate_pair_iff.mp h1).1
  have hAuxEUnitRelation : determinedBy (E' ()) (fun o => ((fun _ : Unit => Y o), (fun α => E' α o), (fun α => Q' α o))) := by
    intro ω ω' e
    simp only [Prod.mk.injEq] at e
    exact congrFun e.2.1 ()
  have hAuxEIndep : Indep (E' ()) (pair2 (fun o => lift2 b (Z o)) (E ())) := by
    refine hAuxIndep.mono hAuxEUnitRelation ?_
    intro ω ω' e
    simp only [pair2, Prod.mk.injEq] at e ⊢
    exact ⟨by rw [e.1], e.2⟩
  have hIndepPair19 : Indep (E ()) (E' ()) :=
    (hAuxIndep.mono hAuxEUnitRelation (Locality.snd_factors_through_pair Z (E ()))).symm
  refine ⟨E (), E' (), nondegenerate_pair_iff.mpr ⟨hEUnitNondegenerate, hAuxEUnitNondegenerate, hIndepPair19⟩, hAuxEIndep, ?_, ?_⟩
  · refine le_trans (ShiftSixApproximation.measure_mono2 (B := fun o => Z o ≠ dec () (E () o, Q () o)) fun ω h he => h ?_) (hSumLe ())
    show E () ω = ρ (lift2 b (Z ω))
    rw [he, hDecomp]
  · refine le_trans (ShiftSixApproximation.measure_mono2 (B := fun o => Y o ≠ decodeAux () (E' () o, Q' () o)) fun ω h he => h ?_) (hAuxSumLe ())
    rw [he, hAuxDecomp]

theorem prob_shift_ne_le2 (b : Module.Basis D ℤ O) {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound]
    {X : SampleDomain → ResidueVector D q₁} {Y : SampleDomain → ResidueVector D modBound} (hXY : Uniform2 (pair2 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : SampleDomain → ZMod m} (v : ℕ) (hWitness : v ≤ 6) :
    prob (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠
             ρ (lift2 b (shiftByElement b (X ω) (((v : ℤ) : O) * lift2 b (Y ω))))) ≤
      prob (fun ω => E₆ ω ≠ ρ (lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω))))) +
        prob (fun ω => E' ω ≠ ρ (lift2 b (Y ω))) + 12 * Fintype.card D * (modBound : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, hIndep53⟩ := nondegenerate_pair_iff.mp hXY
  have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  have wrap : ∀ n : ℕ, n ≤ 6 → prob (fun ω => lift2 b (shiftByElement b (X ω) (((n : ℤ) : O) * lift2 b (Y ω))) ≠
      lift2 b (X ω) + ((n : ℤ) : O) * lift2 b (Y ω)) ≤ 6 * Fintype.card D * (modBound : ℝ) / q₁ := by
    intro n hn
    refine (prob_integerLift_shift_ne_le b hX (t := fun ω => ((n : ℤ) : O) * lift2 b (Y ω))
      (hIndep53.mono (Locality.factors_through_self X) fun ω ω' e => by simp only [e]) (B := n * modBound)
      fun ω => ShiftSixApproximation.maxCoordAbs_natCast_mul_le b n (Y ω)).trans ?_
    rw [div_le_div_iff_of_pos_right hq]
    push_cast
    have hn' : (n : ℝ) ≤ 6 := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ (Fintype.card D : ℝ) * modBound := by positivity
    nlinarith
  have h6 : (((6 : ℕ) : ℤ) : O) = 6 := by norm_num
  have hWrapSix := wrap 6 le_rfl
  simp only [h6] at hWrapSix
  have hWrapV := wrap v hWitness
  have key : ∀ ω, ¬(E₆ ω ≠ ρ (lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω)))) ∨ E' ω ≠ ρ (lift2 b (Y ω))) →
      ¬(lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω))) ≠ lift2 b (X ω) + 6 * lift2 b (Y ω) ∨
        lift2 b (shiftByElement b (X ω) (((v : ℤ) : O) * lift2 b (Y ω))) ≠ lift2 b (X ω) + ((v : ℤ) : O) * lift2 b (Y ω)) →
      ¬(E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ ρ (lift2 b (shiftByElement b (X ω) (((v : ℤ) : O) * lift2 b (Y ω))))) := by
    intro ω hBC hW
    push_neg at hBC hW ⊢
    rw [hW.2, hBC.1, hW.1, hBC.2]
    simp only [map_add, map_mul, map_intCast, map_ofNat]
    rw [Nat.cast_sub hWitness]
    push_cast
    ring
  have h1 := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or key
  have h2 := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or
    (A := fun ω => E₆ ω ≠ ρ (lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω)))) ∨ E' ω ≠ ρ (lift2 b (Y ω)))
    (B := fun ω => E₆ ω ≠ ρ (lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω)))))
    (C := fun ω => E' ω ≠ ρ (lift2 b (Y ω))) fun ω hb hc h => h.elim hb hc
  have h3 := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.event_measure_le_add_of_imp_or
    (A := fun ω => lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω))) ≠ lift2 b (X ω) + 6 * lift2 b (Y ω) ∨
        lift2 b (shiftByElement b (X ω) (((v : ℤ) : O) * lift2 b (Y ω))) ≠ lift2 b (X ω) + ((v : ℤ) : O) * lift2 b (Y ω))
    (B := fun ω => lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω))) ≠ lift2 b (X ω) + 6 * lift2 b (Y ω))
    (C := fun ω => lift2 b (shiftByElement b (X ω) (((v : ℤ) : O) * lift2 b (Y ω))) ≠ lift2 b (X ω) + ((v : ℤ) : O) * lift2 b (Y ω))
    fun ω hb hc h => h.elim hb hc
  have hDoubleErrorEq : 12 * (Fintype.card D : ℝ) * modBound / q₁ =
      6 * Fintype.card D * (modBound : ℝ) / q₁ + 6 * Fintype.card D * (modBound : ℝ) / q₁ := by ring
  linarith

theorem residueApprox_shift_of_le (b : Module.Basis D ℤ O) {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound]
    {X : SampleDomain → ResidueVector D q₁} {Y : SampleDomain → ResidueVector D modBound} (hXY : Uniform2 (pair2 X Y)) {m : ℕ} [NeZero m]
    (ρ : O →+* ZMod m) {E₆ E' : SampleDomain → ZMod m} (hE : Uniform2 (pair2 E₆ E')) {τ : ℝ}
    (hτ : prob (fun ω => E₆ ω ≠ ρ (lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω))))) +
      prob (fun ω => E' ω ≠ ρ (lift2 b (Y ω))) + 12 * Fintype.card D * (modBound : ℝ) / q₁ ≤ τ) (v : ℕ) (hWitness : v ≤ 6) :
    isResidueApprox ρ τ (fun (_ : Unit) ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω)
      (fun _ ω => lift2 b (shiftByElement b (X ω) (((v : ℤ) : O) * lift2 b (Y ω)))) := by
  obtain ⟨h6, -, hIndepPair19⟩ := nondegenerate_pair_iff.mp hE
  have hu := (Indep.shearMatrix h6 hIndepPair19 fun e => Equiv.subRight (((6 - v : ℕ) : ZMod m) * e)).1
  exact ⟨ShiftSixApproximation.nondegenerate_const_index hu, fun _ => (prob_shift_ne_le2 b hXY ρ v hWitness).trans hτ⟩

theorem residueApprox_two_with_indep (b : Module.Basis D ℤ O) {q₁ modBound : ℕ} [NeZero q₁] [NeZero modBound]
    {X : SampleDomain → ResidueVector D q₁} {Y : SampleDomain → ResidueVector D modBound} (hXY : Uniform2 (pair2 X Y)) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (ρ : O →+* ZMod ((P : ℕ) ^ 1)) {E₆ E' : SampleDomain → ZMod ((P : ℕ) ^ 1)} (hE : Uniform2 (pair2 E₆ E'))
    (hind : Indep E' (pair2 (fun o => lift2 b (shiftByElement b (X o) (6 * lift2 b (Y o)))) E₆)) {τ : ℝ}
    (hτ : prob (fun ω => E₆ ω ≠ ρ (lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω))))) +
      prob (fun ω => E' ω ≠ ρ (lift2 b (Y ω))) + 12 * Fintype.card D * (modBound : ℝ) / q₁ ≤ τ) :
    isResidueApprox ρ τ (Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω))
        (Sum.elim (fun (_ : Unit) ω => lift2 b (shiftByElement b (X ω) (6 * lift2 b (Y ω))))
          (fun (_ : Unit) ω => lift2 b (shiftByElement b (X ω) ((((2 : ℕ) : ℤ) : O) * lift2 b (Y ω))))) ∧
      Indep (fun o (_ : Unit) => E₆ o - 4 * E' o)
        (pair2 (fun o (_ : Unit) => lift2 b (shiftByElement b (X o) (6 * lift2 b (Y o)))) (fun o (_ : Unit) => E₆ o)) := by
  have hcop : Nat.Coprime 4 ((P : ℕ) ^ 1) := by
    have h2 : Nat.Coprime 2 (P : ℕ) := (Nat.coprime_primes Nat.prime_two P.2).mpr (by omega)
    have h4 : Nat.Coprime (2 ^ 2) ((P : ℕ) ^ 1) := Nat.Coprime.pow 2 1 h2
    simpa using h4
  set u : (ZMod ((P : ℕ) ^ 1))ˣ := ZMod.unitOfCoprime 4 hcop with hu
  have hCastUEqFour : (u : ZMod ((P : ℕ) ^ 1)) = 4 := by
    rw [hu, ZMod.coe_unitOfCoprime]
    norm_num
  let e : ZMod ((P : ℕ) ^ 1) × ZMod ((P : ℕ) ^ 1) ≃ (Unit ⊕ Unit → ZMod ((P : ℕ) ^ 1)) :=
    { toFun := fun x α => Sum.elim (fun _ => x.1) (fun _ => x.1 - 4 * x.2) α
      invFun := fun f => (f (Sum.inl ()), (u⁻¹ : (ZMod ((P : ℕ) ^ 1))ˣ) * (f (Sum.inl ()) - f (Sum.inr ())))
      left_inv := fun x => by
        obtain ⟨a, c⟩ := x
        simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq, true_and]
        rw [← hCastUEqFour, sub_sub_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun f => by
        funext α
        rcases α with ⟨⟩ | ⟨⟩
        · rfl
        · simp only [Sum.elim_inr]
          rw [← hCastUEqFour, ← mul_assoc, Units.mul_inv, one_mul, sub_sub_cancel] }
  have hSumElimEq : (fun o α => Sum.elim (fun (_ : Unit) => E₆) (fun (_ : Unit) ω => E₆ ω - 4 * E' ω) α o) =
      fun ω => e (pair2 E₆ E' ω) := by
    funext o α
    rcases α with ⟨⟩ | ⟨⟩ <;> rfl
  refine ⟨⟨?_, fun α => ?_⟩, ?_⟩
  · rw [hSumElimEq]
    exact Locality.nondegenerate_comp_equiv hE e
  · rcases α with ⟨⟩ | ⟨⟩
    · have h1 := ShiftSixApproximation.measure_nonneg3 (fun ω => E' ω ≠ ρ (lift2 b (Y ω)))
      have h2 : (0 : ℝ) ≤ 12 * Fintype.card D * (modBound : ℝ) / q₁ := by positivity
      simp only [Sum.elim_inl]
      linarith
    · have h := (prob_shift_ne_le2 b hXY ρ (E₆ := E₆) (E' := E') 2 (by norm_num)).trans hτ
      simp only [Sum.elim_inr]
      have h42 : (((6 - 2 : ℕ) : ZMod ((P : ℕ) ^ 1))) = 4 := by norm_num
      rw [h42] at h
      exact h
  ·
    obtain ⟨-, h', -⟩ := nondegenerate_pair_iff.mp hE
    have hTransformedIndep := (Indep.shearMatrix h' hind fun w => (Units.mulLeft u).trans (Equiv.subLeft w.2)).2
    refine hTransformedIndep.mono ?_ ?_
    · intro ω ω' h
      funext _
      simp only [Equiv.trans_apply, Units.mulLeft_apply, Equiv.subLeft_apply, hCastUEqFour] at h
      exact h
    · intro ω ω' h
      simp only [pair2, Prod.mk.injEq] at h ⊢
      exact ⟨funext fun _ => h.1, funext fun _ => h.2⟩

theorem residueApprox_sum_left {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {m : ℕ}
    [NeZero m] {f : O → ZMod m} {τ : ℝ} {E : σ → SampleDomain → ZMod m} {E' : σ' → SampleDomain → ZMod m}
    {V : σ → SampleDomain → O} {V' : σ' → SampleDomain → O} (h : isResidueApprox f τ (Sum.elim E E') (Sum.elim V V')) :
    isResidueApprox f τ E V :=
  ⟨nondegenerate_comp_injective (i := Sum.inl) Sum.inl_injective h.1, fun α => h.2 (Sum.inl α)⟩

theorem exists_renaming_shift (b : Module.Basis D ℤ O) {q₀ q' : ℕ} [NeZero q₀] [NeZero q']
    {X : SampleDomain → ResidueVector D q₀} {Y : SampleDomain → ResidueVector D q'} (h : Uniform2 (pair2 X Y)) (k : O) :
    ∃ g : RenamingGroup, rename2 g X = (fun o => shiftByElement b (X o) (-k * lift2 b (Y o))) ∧ rename2 g Y = Y := by
  obtain ⟨hX, -, hXY⟩ := nondegenerate_pair_iff.mp h
  obtain ⟨g, hg, hGSpec⟩ := exists_renaming_conditional_perm hX hXY fun y => Equiv.addRight (coordReduce b q₀ (-k * lift2 b y))
  exact ⟨g, hg, hGSpec⟩

end ZeroEstimates.Field
