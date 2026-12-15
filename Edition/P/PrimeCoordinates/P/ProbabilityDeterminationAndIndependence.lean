/- Reading edition
Develops basic calculus for event probabilities, functional determination between random
variables, and independence. It shows that shifts preserve nondegeneracy and proves bounds
for integer lifts of modular variables.
-/

module

public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
open MetricCone

variable {Γ Δ Θ : Type}

theorem prob_nonneg (A : SampleDomain → Prop) : 0 ≤ prob A := measureReal_nonneg
theorem prob_mono {A B : SampleDomain → Prop} (h : ∀ ω, A ω → B ω) : prob A ≤ prob B := measureReal_mono h
theorem prob_congr {A B : SampleDomain → Prop} (h : ∀ ω, A ω ↔ B ω) : prob A = prob B :=
  congrArg prob (funext fun ω => propext (h ω))
theorem prob_eq_zero_of_impossible {A : SampleDomain → Prop} (h : ∀ ω, ¬A ω) : prob A = 0 := by simp [prob, h]
theorem event_measure_le_add_of_imp_or {A B C : SampleDomain → Prop} {b c : ℝ} (hb : prob B ≤ b) (hc : prob C ≤ c)
    (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : prob A ≤ b + c :=
  calc prob A ≤ prob fun ω => B ω ∨ C ω :=
        prob_mono fun ω hA => or_iff_not_imp_left.2 fun hB => not_not.1 fun hC => h ω hB hC hA
    _ ≤ prob B + prob C := measureReal_union_le _ _
    _ ≤ b + c := add_le_add hb hc
theorem prob_or_le_add {B C : SampleDomain → Prop} {b c : ℝ} (hb : prob B ≤ b) (hc : prob C ≤ c) :
    prob (fun ω => B ω ∨ C ω) ≤ b + c :=
  event_measure_le_add_of_imp_or hb hc fun _ hB hC h => h.elim hB hC
theorem prob_ne_comm (Z Z' : SampleDomain → Γ) : prob (fun ω => Z ω ≠ Z' ω) = prob fun ω => Z' ω ≠ Z ω :=
  prob_congr fun _ => ne_comm

macro "prove_determined_by" : tactic =>
  `(tactic| (intro ω ω' h
             simp only [pair2, shift2, lift2, project2, Prod.mk.injEq, Nat.cast_inj] at h ⊢
             simp [h]))
theorem factors_through_self (Z : SampleDomain → Γ) : determinedBy Z Z := fun _ _ e => e
theorem fst_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z (pair2 Z Z') := fun _ _ e => (Prod.mk.inj e).1
theorem snd_factors_through_pair (Z : SampleDomain → Γ) (Z' : SampleDomain → Δ) : determinedBy Z' (pair2 Z Z') :=
  fun _ _ e => (Prod.mk.inj e).2
theorem determined_by_trans {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Z'' : SampleDomain → Θ} (h : determinedBy Z Z')
    (h' : determinedBy Z' Z'') : determinedBy Z Z'' := fun ω ω' e => h ω ω' (h' ω ω' e)
theorem pair_determinedBy_restrict_union {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Z'' : SampleDomain → Θ} (h : determinedBy Z Z'')
    (h' : determinedBy Z' Z'') : determinedBy (pair2 Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem exists_factor_of_determined_by [Nonempty Γ] {f : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : determinedBy f Z) :
    ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ,
    fun ω => (Function.FactorsThrough.extend_apply h _ ω).symm⟩
theorem determined_by_integer_lift {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) : determinedBy X (lift2 X) :=
  fun _ _ e => ZMod.val_injective q (Nat.cast_inj.1 e)

theorem indep_of_determined_left {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain → Θ} (h : Indep Z Z') (hY : determinedBy Y Z) :
    Indep Y Z' := h.mono hY (factors_through_self Z')
theorem indep_of_determined_right {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {Y : SampleDomain → Θ} (h : Indep Z Z') (hY : determinedBy Y Z') :
    Indep Z Y := (indep_of_determined_left h.symm hY).symm
theorem indep_pair_rotate {Z₁ : SampleDomain → Γ} {Z₂ : SampleDomain → Δ} {Z₃ : SampleDomain → Θ} (h : Indep Z₁ (pair2 Z₂ Z₃))
    (h' : Indep Z₂ Z₃) : Indep Z₃ (pair2 Z₁ Z₂) := (h.box_assoc2 h').1.symm
theorem nondegenerate_pair_linear_forms [Fintype Γ] [Fintype Δ] {E : SampleDomain → Γ} {E' : SampleDomain → Δ} (h : Uniform2 E) (h' : Uniform2 E')
    (hi : Indep E E') : Uniform2 (pair2 E E') := nondegenerate_pair_iff.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E)
    (h : Indep E Z) (hf : determinedBy f Z) :
    Uniform2 (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := exists_factor_of_determined_by hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.shearMatrix hE fun z => Equiv.addRight (κ z)
theorem nondegenerate_indep_sub [Fintype Γ] [AddCommGroup Γ] {E f : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E)
    (h : Indep E Z) (hf : determinedBy f Z) :
    Uniform2 (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using
    shift hE h (f := fun ω => -f ω) fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem nondegenerate_indep_integer_shift {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} {V : SampleDomain → ℤ} {Z : SampleDomain → Δ} (hX : Uniform2 X)
    (h : Indep X Z) (hV : determinedBy V Z) : Uniform2 (shift2 X V) ∧ Indep (shift2 X V) Z :=
  shift hX h (f := fun ω => (V ω : ZMod q)) fun ω ω' e => congrArg _ (hV ω ω' e)
theorem same_law_of_nondegenerate [Fintype Γ] {E E' : SampleDomain → Γ} (h : Uniform2 E) (h' : Uniform2 E') :
    ApproxEqualJointLaws E E' := fun c => (h.2 c).trans (h'.2 c).symm
theorem conditional_indep_of_determined_by {A : SampleDomain → Γ} {B : SampleDomain → Δ} {E : SampleDomain → Θ} (h : Indep B A)
    (hE : determinedBy E A) : condIndep A (pair2 B E) E := by
  have hLoc : Loc E := h.2.1.of_determined hE
  refine ⟨h.2.1, h.1.pair2 hLoc, hLoc, fun c ⟨b, e'⟩ e => ?_⟩
  by_cases he : e' = e
  · rw [he]
    have h₁ : prob (fun ω => B ω = b ∧ A ω = c ∧ E ω = e) =
        prob (fun ω => B ω = b) * prob fun ω => A ω = c ∧ E ω = e :=
      Locality.prob_and_eq_mul_of_indep (h.mono (factors_through_self B) (pair_determinedBy_restrict_union (factors_through_self A) hE))
        (· = b) fun x => x.1 = c ∧ x.2 = e
    have h₂ := (h.mono (factors_through_self B) hE).2.2 b e
    have l : prob (fun ω => A ω = c ∧ pair2 B E ω = (b, e) ∧ E ω = e) =
        prob fun ω => B ω = b ∧ A ω = c ∧ E ω = e :=
      prob_congr fun ω => by simp only [pair2, Prod.mk.injEq]; tauto
    have r : prob (fun ω => pair2 B E ω = (b, e) ∧ E ω = e) = prob fun ω => B ω = b ∧ E ω = e :=
      prob_congr fun ω => by simp only [pair2, Prod.mk.injEq]; tauto
    rw [l, r, h₁, h₂]
    ring
  · have z₁ : prob (fun ω => A ω = c ∧ pair2 B E ω = (b, e') ∧ E ω = e) = 0 :=
      prob_eq_zero_of_impossible fun ω hω => he ((congrArg Prod.snd hω.2.1).symm.trans hω.2.2)
    have z₂ : prob (fun ω => pair2 B E ω = (b, e') ∧ E ω = e) = 0 :=
      prob_eq_zero_of_impossible fun ω hω => he ((congrArg Prod.snd hω.1).symm.trans hω.2)
    rw [z₁, z₂, zero_mul, mul_zero]
theorem exists_indep_coupling_le_error [Fintype Γ] {A : SampleDomain → Δ} {B : SampleDomain → Θ} {V E₀ : SampleDomain → Γ} (h : Indep A B)
    (hV : determinedBy V A) (h₀ : Uniform2 E₀) : ∃ E : SampleDomain → Γ, Uniform2 E ∧ Indep (pair2 E A) B ∧
      prob (fun ω => E ω ≠ V ω) ≤ prob fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.pair2 h.2.1
  obtain ⟨I₀, hI₀⟩ := h₀.1
  have hc : Indep E₀ fun _ : SampleDomain => () :=
    indep_of_disjoint_supports hI₀ (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)
  obtain ⟨E, U, hU, hE, -, hle, hf⟩ := exists_independent_fresh_realization (h.1.of_determined hV) h₀ hc I
  have hAB : Indep (restrictTo U) (pair2 A B) :=
    indep_of_disjoint_supports (Locality.restrict_dependsOn U) hI hU.symm
  refine ⟨E, hE, (hAB.box_assoc2 h).1.mono (fun ω ω' e => ?_) (factors_through_self B), hle⟩
  have e₂ : A ω = A ω' := congrArg Prod.snd e
  exact Prod.ext (hf ω ω' (Prod.ext (Prod.ext rfl (hV ω ω' e₂)) (congrArg Prod.fst e))) e₂

theorem integer_lift_cast_eq {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) :
    ((lift2 X ω : ℤ) : ZMod q) = X ω := by simp [lift2]
theorem integer_lift_nonneg {q : ℕ} (X : SampleDomain → ZMod q) (ω : SampleDomain) : (0 : ℝ) ≤ (lift2 X ω : ℝ) := by
  unfold lift2; positivity
theorem integer_lift_le_modulus {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : (lift2 X ω : ℝ) ≤ q := by
  unfold lift2; exact_mod_cast (ZMod.val_lt (X ω)).le
theorem abs_integerLift_le_modulus {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) : |(lift2 X ω : ℝ)| ≤ q :=
  (abs_of_nonneg (integer_lift_nonneg X ω)).trans_le (integer_lift_le_modulus X ω)

end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
