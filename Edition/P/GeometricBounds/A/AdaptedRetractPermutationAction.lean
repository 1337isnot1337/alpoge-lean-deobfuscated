/- Reading edition
Constructs a permutation action of compatible automorphisms on adapted retracts and
extends a unit shift identity to arbitrary integer powers.
-/

import P.GeometricBounds.W.WordMonodromyStepAssembly

noncomputable section

open Filter Equiv

namespace ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
open ArithmeticCore.MilnorWood2.Order ArithmeticCore.MilnorWood2.Monodromy

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk
variable (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)
include hw

private theorem square_point_one2 (v : V) : walkEndpoint ε v 1 = v := (hw d V ε v).2.1

private theorem square_point_mul2 (v : V) (g h : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (g * h) = walkEndpoint ε (walkEndpoint ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

private theorem square_word_mul (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

private theorem square_point_square_word (v : V) (g : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (exists_conjugating ε v g) = walkEndpoint ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.1

private theorem retract_idempotent (v : V) (g : Order.InvolutionGroup (d + 2)) : exists_conjugating ε v (exists_conjugating ε v g) = exists_conjugating ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.2.1

private theorem act_inv_of_fixed {v : V} {A : Order.InvolutionGroup (d + 2)} (hA : walkEndpoint ε v A = v) : walkEndpoint ε v A⁻¹ = v := by
  have h := square_point_mul2 hw ε v A A⁻¹
  rwa [mul_inv_cancel, square_point_one2 hw, hA, eq_comm] at h

private theorem act_zpow_of_fixed {v : V} {B : Order.InvolutionGroup (d + 2)} (hB : walkEndpoint ε v B = v) (n : ℤ) :
    walkEndpoint ε v (B ^ n) = v := by
  induction n using Int.induction_on with
  | zero => simpa using square_point_one2 hw ε v
  | succ n ih => rw [zpow_add_one, square_point_mul2 hw, ih, hB]
  | pred n ih => rw [zpow_sub_one, square_point_mul2 hw, ih, act_inv_of_fixed hw ε hB]

private theorem retract_conj_retract_of_fixed {v : V} {A : Order.InvolutionGroup (d + 2)} (hA : walkEndpoint ε v A = v) (x : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (A⁻¹ * exists_conjugating ε v x * A) = exists_conjugating ε v (A⁻¹ * x * A) := by
  have hA' := act_inv_of_fixed hw ε hA
  rw [square_word_mul hw, square_word_mul hw, square_point_mul2 hw, hA', retract_idempotent hw, square_point_square_word hw,
    square_word_mul hw, square_word_mul hw, square_point_mul2 hw, hA']

end Walk

private theorem act_coxeter_pow_eq_iterate2 (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (w : V) (n : ℕ) :
    walkEndpoint ε w (subsetWord .univ ^ n) = (fun u => walkEndpoint ε u (subsetWord .univ))^[n] w := by
  induction n with
  | zero => simpa using square_point_one2 hw ε w
  | succ n ih => rw [pow_succ, square_point_mul2 hw, ih, Function.iterate_succ_apply']

private theorem act_coxeter_card_eq_self (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hε : IsFullPowerTransitive ε) (w : V) :
    walkEndpoint ε w (subsetWord .univ ^ Fintype.card V) = w := by
  set f : V → V := fun u => walkEndpoint ε u (subsetWord .univ)
  have hReach : ∀ a b, ∃ n : ℕ, f^[n] a = b := fun a b => by
    obtain ⟨n, hn⟩ := hε a b
    exact ⟨n, (act_coxeter_pow_eq_iterate2 hw ε a n).symm.trans hn⟩
  have hper : w ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := hReach (f w) w
    exact Function.mk_mem_periodicPts n.succ_pos (by
      show f^[n + 1] w = w
      rwa [Function.iterate_succ_apply])
  have hbij : Function.Bijective fun k : Fin (Function.minimalPeriod f w) => f^[k] w := by
    refine ⟨fun a b hab => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab), fun b => ?_⟩
    obtain ⟨n, hn⟩ := hReach w b
    exact ⟨⟨n % Function.minimalPeriod f w,
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)⟩,
      Function.iterate_mod_minimalPeriod_eq.trans hn⟩
  have hcard : Fintype.card V = Function.minimalPeriod f w := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [act_coxeter_pow_eq_iterate2 hw ε w, hcard]
  exact Function.iterate_minimalPeriod


private theorem act_coxeter_card_zpow_eq_self (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hε : IsFullPowerTransitive ε) (w : V) (n : ℤ) :
    walkEndpoint ε w ((subsetWord .univ ^ Fintype.card V) ^ n) = w :=
  act_zpow_of_fixed hw ε (act_coxeter_card_eq_self hw hε w) n

private theorem adapted_conj_coxeter_period_zpow (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hε : IsFullPowerTransitive ε) {v : V}
    {y : Order.InvolutionGroup (d + 2)} (hy : NotInPowerOrbit ε .univ v y) (n : ℤ) :
    NotInPowerOrbit ε .univ v (((subsetWord .univ ^ Fintype.card V) ^ n)⁻¹ * y * (subsetWord .univ ^ Fintype.card V) ^ n) := by
  set A := (subsetWord (d := d + 2) .univ ^ Fintype.card V) ^ n
  intro m hm
  apply hy m
  have hA' : walkEndpoint ε v A⁻¹ = v := by
    rw [← zpow_neg]; exact act_coxeter_card_zpow_eq_self hw hε v (-n)
  have hc : Commute A (subsetWord .univ ^ m) := by
    simp only [A, ← zpow_natCast, ← zpow_mul]; exact Commute.zpow_zpow_self _ _ _
  have e1 := retract_conj_retract_of_fixed hw ε hA' (A⁻¹ * y * A)
  have e2 := retract_conj_retract_of_fixed hw ε hA' (subsetWord .univ ^ m)
  rw [hm, e2, inv_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at e1
  rw [e1]; congr 1; group

section WeightedGroup
variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem weight_defect_swap2 (hinv : ∀ g, W g⁻¹ = -W g) (x y : Γ) : weightDefect W y x = -weightDefect W x y := by
  unfold weightDefect
  have : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  rw [this, hinv]; ring

private theorem weight_defect_self3 (hinv : ∀ g, W g⁻¹ = -W g) (x : Γ) : weightDefect W x x = 0 := by
  have h1 : W 1 = 0 := by have := hinv 1; rw [inv_one] at this; linarith
  unfold weightDefect; rw [inv_mul_cancel, h1]; ring

private theorem weight_defect_eq_add_sub (x y z : Γ) :
    weightDefect W x z = weightDefect W x y + weightDefect W y z - weightDefect W (x⁻¹ * y) (x⁻¹ * z) := by
  unfold weightDefect
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]; ring

private theorem weight_defect_eq_one_trans_of_ne_one {δ : Γ} (hW : CofinalWeight W δ) {x y z : Γ} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : weightDefect W x y = 1) (hyz : weightDefect W y z = 1) : weightDefect W x z = 1 := by
  rcases eq_or_ne x y with rfl | hxy'
  · rw [weight_defect_self3 hW.inv] at hxy; exact absurd hxy (by norm_num)
  rcases eq_or_ne y z with rfl | hYNeZ
  · rw [weight_defect_self3 hW.inv] at hyz; exact absurd hyz (by norm_num)
  rcases eq_or_ne x z with rfl | hxz
  · rw [weight_defect_swap2 hW.inv, hxy] at hyz; exact absurd hyz (by norm_num)
  · have h1 := hW.unit x z hx hz hxz
    have h2 := hW.unit (x⁻¹ * y) (x⁻¹ * z) (by rwa [Ne, inv_mul_eq_one]) (by rwa [Ne, inv_mul_eq_one])
      (fun e => hYNeZ (mul_left_cancel e))
    have := weight_defect_eq_add_sub (W := W) x y z
    omega

end WeightedGroup

omit [Fintype V] in
private theorem fixed_cell_of_pow_fixed (hProps9 : ReducedWordCofinalWeight) {ε : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.InvolutionGroup (d + 2))} (hφ : IsLabelingIsomorphism φ ε ε) {n : ℕ} (hn : 0 < n) (h : FixesLifts (φ ^ n) ε) :
    FixesLifts φ ε := by
  intro w g
  have hW := hProps9 d
  let x : ℕ → Order.InvolutionGroup (d + 2) := fun k => exists_conjugating ε w ((φ ^ k) g)
  have hsucc : ∀ k, (φ ^ (k + 1)) g = φ ((φ ^ k) g) := fun k => by rw [pow_succ', MulAut.mul_apply]
  have hOneIff : ∀ k, x k = 1 ↔ x 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show exists_conjugating ε w ((φ ^ (k + 1)) g) = 1 ↔ _; rw [hsucc, (hφ.2 w _).2.1]; exact ih
  have hDefectPeriodic : ∀ k, weightDefect reducedWordWeight (x (k + 1)) (x (k + 2)) = weightDefect reducedWordWeight (x k) (x (k + 1)) := by
    intro k
    show weightDefect reducedWordWeight (exists_conjugating ε w ((φ ^ (k + 1)) g)) (exists_conjugating ε w ((φ ^ (k + 1 + 1)) g)) =
      weightDefect reducedWordWeight (exists_conjugating ε w ((φ ^ k) g)) (exists_conjugating ε w ((φ ^ (k + 1)) g))
    rw [hsucc (k + 1), hsucc k]
    exact (hφ.2 w _).2.2 _
  have hper : x n = x 0 := by
    show exists_conjugating ε w ((φ ^ n) g) = exists_conjugating ε w ((φ ^ 0) g)
    rw [pow_zero]; exact h w g
  by_contra hNonzero
  have h1 : x 1 ≠ x 0 := by
    show exists_conjugating ε w ((φ ^ 1) g) ≠ exists_conjugating ε w ((φ ^ 0) g)
    rwa [pow_one, pow_zero]
  by_cases h0 : x 0 = 1
  · exact h1 (((hOneIff 1).2 h0).trans h0.symm)
  have hne1 : ∀ k, x k ≠ 1 := fun k hk => h0 ((hOneIff k).1 hk)
  have hconst : ∀ k, weightDefect reducedWordWeight (x k) (x (k + 1)) = weightDefect reducedWordWeight (x 0) (x 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hDefectPeriodic, ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hW.unit (x 0) (x 1) (hne1 0) (hne1 1) h1.symm with hs | hs
  · have key : ∀ k, weightDefect reducedWordWeight (x 0) (x (k + 1)) = 1 := by
      intro k
      induction k with
      | zero => exact hs
      | succ k ih => exact weight_defect_eq_one_trans_of_ne_one hW (hne1 0) (hne1 _) (hne1 _) ih ((hconst _).trans hs)
    have := key m
    rw [hper, weight_defect_self3 hW.inv] at this
    exact absurd this (by norm_num)
  · have key : ∀ k, weightDefect reducedWordWeight (x (k + 1)) (x 0) = 1 := by
      intro k
      induction k with
      | zero => rw [weight_defect_swap2 hW.inv, hs]; rfl
      | succ k ih =>
        exact weight_defect_eq_one_trans_of_ne_one hW (hne1 _) (hne1 _) (hne1 0) (by rw [weight_defect_swap2 hW.inv, hconst, hs]; rfl) ih
    have := key m
    rw [hper, weight_defect_self3 hW.inv] at this
    exact absurd this (by norm_num)


section Carry
variable (hc : ConjugacyGroupoidLaws) {ε ε' ε'' : Fin (d + 2) → Sym2 V} {φ ψ : MulAut (Order.InvolutionGroup (d + 2))}
include hc

private theorem affine_compatible_inv (h : IsLabelingIsomorphism φ ε ε') : IsLabelingIsomorphism φ⁻¹ ε' ε := ((hc d V ε).2.1 φ ε' h).1

private theorem affine_compatible_mul2 (h : IsLabelingIsomorphism φ ε ε') (h' : IsLabelingIsomorphism ψ ε' ε'') : IsLabelingIsomorphism (ψ * φ) ε ε'' :=
  ((hc d V ε).2.1 φ ε' h).2.1 ψ ε'' h'

private theorem retract_eq_iff_of_compatible (h : IsLabelingIsomorphism φ ε ε') (w : V) (a b : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε' w (φ a) = exists_conjugating ε' w (φ b) ↔ exists_conjugating ε w a = exists_conjugating ε w b :=
  (((hc d V ε).2.1 φ ε' h).2.2 w a).1 b

private theorem adapted_iff_of_compatible (h : IsLabelingIsomorphism φ ε ε') (w : V) (g : Order.InvolutionGroup (d + 2)) :
    NotInPowerOrbit ε' .univ w (φ g) ↔ NotInPowerOrbit ε .univ w g :=
  (((hc d V ε).2.1 φ ε' h).2.2 w g).2

private theorem fixed_cell_conj_iff (hβ : IsLabelingIsomorphism ψ ε' ε) : FixesLifts (ψ * (φ * ψ⁻¹)) ε ↔ FixesLifts φ ε' := by
  constructor
  · intro h w y
    have := h w (ψ y)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self] at this
    exact (retract_eq_iff_of_compatible hc hβ w _ _).1 this
  · intro h w x
    have := (retract_eq_iff_of_compatible hc hβ w (φ (ψ⁻¹ x)) (ψ⁻¹ x)).2 (h w _)
    simpa [MulAut.mul_apply] using this

end Carry

private def compatibleAutSubgroup (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) : Subgroup (MulAut (Order.InvolutionGroup (d + 2))) where
  carrier := {φ | IsLabelingIsomorphism φ ε ε}
  one_mem' := (hc d V ε).1
  mul_mem' ha hb := affine_compatible_mul2 hc hb ha
  inv_mem' ha := affine_compatible_inv hc ha

open Classical in
private def includeRight2 (ε₀ ε : Fin (d + 2) → Sym2 V) : MulAut (Order.InvolutionGroup (d + 2)) :=
  if h : ∃ β, IsLabelingIsomorphism β ε ε₀ then h.choose else 1

omit [Fintype V] in
private theorem transportToBase_compatible {ε₀ ε : Fin (d + 2) → Sym2 V} (h : ∃ β, IsLabelingIsomorphism β ε ε₀) :
    IsLabelingIsomorphism (includeRight2 ε₀ ε) ε ε₀ := by
  unfold includeRight2
  split_ifs
  exact h.choose_spec

private theorem transport_mem_compatibleAutSubgroup (hc : ConjugacyGroupoidLaws) {ε₀ ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.InvolutionGroup (d + 2))}
    (h : ∃ β, IsLabelingIsomorphism β ε ε₀) (hφ : IsLabelingIsomorphism φ ε ε') :
    includeRight2 ε₀ ε' * (φ * (includeRight2 ε₀ ε)⁻¹) ∈ compatibleAutSubgroup hc ε₀ :=
  affine_compatible_mul2 hc (affine_compatible_mul2 hc (affine_compatible_inv hc (transportToBase_compatible h)) hφ)
    (transportToBase_compatible ⟨_, affine_compatible_mul2 hc (affine_compatible_inv hc hφ) (transportToBase_compatible h)⟩)

private abbrev AdaptedRetract (ε : Fin (d + 2) → Sym2 V) (v : V) : Type :=
  {t : Order.InvolutionGroup (d + 2) // exists_conjugating ε v t = t ∧ NotInPowerOrbit ε .univ v t}

private def toAdaptedRetract2 (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.InvolutionGroup (d + 2))
    (hg : NotInPowerOrbit ε .univ v g) : AdaptedRetract ε v :=
  ⟨exists_conjugating ε v g, retract_idempotent hw ε v g, fun n => by rw [retract_idempotent hw]; exact hg n⟩

private def actOnAdaptedRetract (hw : wordActionLaws) (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ : compatibleAutSubgroup hc ε) (t : AdaptedRetract ε v) : AdaptedRetract ε v :=
  toAdaptedRetract2 hw ε v (φ.1 t.1) ((adapted_iff_of_compatible hc φ.2 v t.1).2 t.2.2)

private theorem actOnAdaptedRetract_mul (hw : wordActionLaws) (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ ψ : compatibleAutSubgroup hc ε) (t : AdaptedRetract ε v) :
    actOnAdaptedRetract hw hc ε v (φ * ψ) t = actOnAdaptedRetract hw hc ε v φ (actOnAdaptedRetract hw hc ε v ψ t) := by
  apply Subtype.ext
  show exists_conjugating ε v ((φ.1 * ψ.1) t.1) = exists_conjugating ε v (φ.1 (exists_conjugating ε v (ψ.1 t.1)))
  rw [MulAut.mul_apply]
  exact (retract_eq_iff_of_compatible hc φ.2 v _ _).2 (retract_idempotent hw ε v _).symm

private theorem actOnAdaptedRetract_one (hw : wordActionLaws) (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (t : AdaptedRetract ε v) : actOnAdaptedRetract hw hc ε v 1 t = t :=
  Subtype.ext t.2.1

private def permAction (hw : wordActionLaws) (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) (v : V) :
    compatibleAutSubgroup hc ε →* Perm (AdaptedRetract ε v) where
  toFun φ :=
    { toFun := actOnAdaptedRetract hw hc ε v φ
      invFun := actOnAdaptedRetract hw hc ε v φ⁻¹
      left_inv := fun t => by rw [← actOnAdaptedRetract_mul, inv_mul_cancel, actOnAdaptedRetract_one]
      right_inv := fun t => by rw [← actOnAdaptedRetract_mul, mul_inv_cancel, actOnAdaptedRetract_one] }
  map_one' := Equiv.ext fun t => actOnAdaptedRetract_one hw hc ε v t
  map_mul' φ ψ := Equiv.ext fun t => actOnAdaptedRetract_mul hw hc ε v φ ψ t

private theorem shift_conj_zpow (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hε : IsFullPowerTransitive ε) {v : V}
    {c : AdaptedRetract ε v → AdaptedRetract ε v → ℝ}
    (hshift : ∀ s t t' : AdaptedRetract ε v, t'.1 = exists_conjugating ε v ((subsetWord .univ ^ Fintype.card V)⁻¹ * t.1 *
      subsetWord .univ ^ Fintype.card V) → c s t' = c s t + 1)
    (s t₁ : AdaptedRetract ε v) (n : ℤ) (t : AdaptedRetract ε v)
    (ht : t.1 = exists_conjugating ε v (((subsetWord .univ ^ Fintype.card V) ^ n)⁻¹ * t₁.1 *
      (subsetWord .univ ^ Fintype.card V) ^ n)) :
    c s t = c s t₁ + n := by
  set B := subsetWord (d := d + 2) .univ ^ Fintype.card V
  have hB : walkEndpoint ε v B = v := act_coxeter_card_eq_self hw hε v
  let u : ℤ → AdaptedRetract ε v := fun k => toAdaptedRetract2 hw ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) (adapted_conj_coxeter_period_zpow hw hε t₁.2.2 k)
  have hu : ∀ k : ℤ, exists_conjugating ε v ((B ^ (k + 1))⁻¹ * t₁.1 * B ^ (k + 1)) = exists_conjugating ε v (B⁻¹ * (u k).1 * B) := by
    intro k
    show _ = exists_conjugating ε v (B⁻¹ * exists_conjugating ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) * B)
    rw [retract_conj_retract_of_fixed hw ε hB]
    congr 1; rw [zpow_add_one]; group
  induction n using Int.induction_on generalizing t with
  | zero =>
    have : t = t₁ := Subtype.ext (by simpa [t₁.2.1] using ht)
    simp [this]
  | succ k ih =>
    have h1 := ih (u k) rfl
    have h2 := hshift s (u k) t (ht.trans (hu k))
    rw [h2, h1]; push_cast; ring
  | pred k ih =>
    have h1 := ih (u (-k)) rfl
    have h2 := hshift s t (u (-k)) (by
      have := hu (-k - 1)
      rw [sub_add_cancel] at this
      show exists_conjugating ε v ((B ^ (-(k : ℤ)))⁻¹ * t₁.1 * B ^ (-(k : ℤ))) = _
      rw [this, ht]; rfl)
    have : c s t = c s (u (-k)) - 1 := by linarith
    rw [this, h1]; push_cast; ring

theorem monodromy_group_from_adapted_retracts : MonodromyDataStep := by
  intro cmProps hoff hAux d V _ _ ε v hEdges hopen
  have hProps9 := cmProps.branchData
  have hw := cmProps.hNormal2
  have hc := cmProps.hNormalConsequence
  have hres := cmProps.hNormalStep
  classical
  set H := compatibleAutSubgroup hc ε
  obtain ⟨N, hanti, hN, hfix⟩ := hres d V ε H fun _ h => h
  obtain ⟨c, hcSpec, hshift, hinv⟩ := hAux d V ε v hEdges
  obtain ⟨g₀, -, hg₀⟩ := hoff d V ε .univ v hopen
  set K : Subgroup H := ⨅ j, N j
  have hK : ∀ φ : H, φ ∈ K ↔ FixesLifts φ.1 ε := fun φ => by
    rw [Subgroup.mem_iInf, hfix]
  have : K.Normal := Subgroup.normal_iInf_normal fun j => (hN j).1
  have hKN : ∀ j, K ≤ N j := fun j => iInf_le _ j
  have hKerLe : K ≤ (permAction hw hc ε v).ker := fun φ hφ =>
    (MonoidHom.mem_ker).2 <| Equiv.ext fun t => Subtype.ext <| ((hK φ).1 hφ v t.1).trans t.2.1
  set ρ := QuotientGroup.lift K (permAction hw hc ε v) hKerLe
  let t₀ : AdaptedRetract ε v := toAdaptedRetract2 hw ε v g₀ hg₀
  have hmem : ∀ (φ : H) j, (φ : H ⧸ K) ∈ (N j).map (QuotientGroup.mk' K) ↔ φ ∈ N j := by
    intro φ j
    refine ⟨fun ⟨ψ, hψ, he⟩ => ?_, fun h => ⟨φ, h, rfl⟩⟩
    have h1 : ψ⁻¹ * φ ∈ N j := hKN j (QuotientGroup.eq.1 he)
    simpa using (N j).mul_mem hψ h1
  refine ⟨{
    G := H ⧸ K
    N := fun j => (N j).map (QuotientGroup.mk' K)
    residual := ⟨fun j => ⟨(hN j).1.map _ (QuotientGroup.mk'_surjective K), ?_⟩, ?_⟩
    anti := fun i j hij => Subgroup.map_mono (hanti hij)
    free := ?_
    T := AdaptedRetract ε v
    act := MulAction.compHom _ ρ
    c := c
    orderLaws := hcSpec
    compose2 := ?_
    κ := fun ε₁ φ ε₂ => if h : (∃ β, IsLabelingIsomorphism β ε₁ ε) ∧ IsLabelingIsomorphism φ ε₁ ε₂ then
      ((⟨_, transport_mem_compatibleAutSubgroup hc h.1 h.2⟩ : H) : H ⧸ K) else 1
    pt := fun ε₁ g => if h : (∃ β, IsLabelingIsomorphism β ε₁ ε) ∧ NotInPowerOrbit ε₁ .univ v g then
      toAdaptedRetract2 hw ε v (includeRight2 ε ε₁ g) ((adapted_iff_of_compatible hc (transportToBase_compatible h.1) v g).2 h.2) else t₀
    additionLawsExistIff := ?_ }⟩
  · have := (hN j).2
    exact Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective K)
  · intro g hg
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    have hφ : ¬FixesLifts φ.1 ε := fun hf => hg ((QuotientGroup.eq_one_iff φ).2 ((hK φ).2 hf))
    rw [hfix] at hφ
    push Not at hφ
    obtain ⟨j₀, hEventual⟩ := hφ
    exact eventually_atTop.2 ⟨j₀, fun j hj hm => hEventual (hanti hj ((hmem φ j).1 hm))⟩
  · intro g n hn hgn
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hK] at hgn
    rw [QuotientGroup.eq_one_iff, hK]
    exact fixed_cell_of_pow_fixed hProps9 φ.2 hn (by simpa using hgn)
  · intro g s t
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    exact hinv φ.1 φ.2 s t _ _ rfl rfl
  · intro ε₁ h₁
    refine ⟨fun φ ε₂ hφ => ⟨fun ψ ε₃ hψ => ?_, fun g hg => ?_⟩, fun φ hφ => ?_, fun g hg n s => ?_⟩
    · have h₂ : ∃ β, IsLabelingIsomorphism β ε₂ ε := ⟨_, affine_compatible_mul2 hc (affine_compatible_inv hc hφ) (transportToBase_compatible h₁)⟩
      have h₃ : IsLabelingIsomorphism (ψ * φ) ε₁ ε₃ := affine_compatible_mul2 hc hφ hψ
      simp only [h₁, hφ, h₂, hψ, h₃, and_self, ↓reduceDIte]
      rw [← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · have h₂ : ∃ β, IsLabelingIsomorphism β ε₂ ε := ⟨_, affine_compatible_mul2 hc (affine_compatible_inv hc hφ) (transportToBase_compatible h₁)⟩
      have hg₂ : NotInPowerOrbit ε₂ .univ v (φ g) := (adapted_iff_of_compatible hc hφ v g).2 hg
      simp only [h₁, hφ, h₂, hg, hg₂, and_self, ↓reduceDIte]
      apply Subtype.ext
      show exists_conjugating ε v ((includeRight2 ε ε₂ * (φ * (includeRight2 ε ε₁)⁻¹)) (exists_conjugating ε v (includeRight2 ε ε₁ g))) =
        exists_conjugating ε v (includeRight2 ε ε₂ (φ g))
      rw [(retract_eq_iff_of_compatible hc (transport_mem_compatibleAutSubgroup hc h₁ hφ) v _ _).2 (retract_idempotent hw ε v _)]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    · simp only [h₁, hφ, and_self, ↓reduceDIte]
      rw [QuotientGroup.eq_one_iff, hK]
      exact fixed_cell_conj_iff hc (transportToBase_compatible h₁)
    · have hβ := transportToBase_compatible h₁
      set β := includeRight2 ε ε₁
      set B := subsetWord (d := d + 2) .univ ^ Fintype.card V
      have hPowEq : subsetWord (d := d + 2) .univ ^ ((Fintype.card V : ℤ) * n) = B ^ n := by
        rw [zpow_mul, zpow_natCast]
      have hy : NotInPowerOrbit ε .univ v (β g) := (adapted_iff_of_compatible hc hβ v g).2 hg
      have hConj : β ((B ^ n)⁻¹ * g * B ^ n) = (B ^ n)⁻¹ * β g * B ^ n := by
        simp only [B, map_mul, map_inv, map_zpow, map_pow, hβ.1]
      have hAdaptedConj : NotInPowerOrbit ε₁ .univ v ((B ^ n)⁻¹ * g * B ^ n) :=
        (adapted_iff_of_compatible hc hβ v _).1 (by rw [hConj]; exact adapted_conj_coxeter_period_zpow hw hEdges hy n)
      rw [hPowEq]
      simp only [h₁, hg, hAdaptedConj, and_self, ↓reduceDIte]
      refine shift_conj_zpow hw hEdges hshift s _ n _ ?_
      show exists_conjugating ε v (β ((B ^ n)⁻¹ * g * B ^ n)) = _
      rw [hConj, ← retract_conj_retract_of_fixed hw ε (act_coxeter_card_zpow_eq_self hw hEdges v n)]
      rfl

end ArithmeticCore.MilnorWood2.StepBounds.WordMonodromy
