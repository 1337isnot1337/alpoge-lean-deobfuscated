/- Reading edition
Combines an invariant order kernel with residual separation of compatible automorphisms to
construct torsion-free monodromy group data at a nonclosed vertex.
-/

import P.GeometricBounds.M.MonodromyImplicationAssembly

noncomputable section

open Filter Equiv

namespace ArithmeticCore.MilnorWood2.Monodromy
open ArithmeticCore.MilnorWood2.Order

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk
variable (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V)
include hw

private theorem act_one3 (v : V) : walkEndpoint ε v 1 = v := (hw d V ε v).2.1

private theorem act_mul3 (v : V) (g h : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (g * h) = walkEndpoint ε (walkEndpoint ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

private theorem cocycle_mul (v : V) (g h : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (g * h) = exists_conjugating ε v g * exists_conjugating ε (walkEndpoint ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

private theorem walkEndpoint_lift (v : V) (g : Order.InvolutionGroup (d + 2)) : walkEndpoint ε v (exists_conjugating ε v g) = walkEndpoint ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.1

private theorem lift_idem (v : V) (g : Order.InvolutionGroup (d + 2)) : exists_conjugating ε v (exists_conjugating ε v g) = exists_conjugating ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.2.1

private theorem walkEndpoint_inv_of_fixed {v : V} {A : Order.InvolutionGroup (d + 2)} (hA : walkEndpoint ε v A = v) : walkEndpoint ε v A⁻¹ = v := by
  have h := act_mul3 hw ε v A A⁻¹
  rwa [mul_inv_cancel, act_one3 hw, hA, eq_comm] at h

private theorem walkEndpoint_zpow_of_fixed {v : V} {B : Order.InvolutionGroup (d + 2)} (hB : walkEndpoint ε v B = v) (n : ℤ) :
    walkEndpoint ε v (B ^ n) = v := by
  induction n using Int.induction_on with
  | zero => simpa using act_one3 hw ε v
  | succ n ih => rw [zpow_add_one, act_mul3 hw, ih, hB]
  | pred n ih => rw [zpow_sub_one, act_mul3 hw, ih, walkEndpoint_inv_of_fixed hw ε hB]

private theorem lift_conj_lift {v : V} {A : Order.InvolutionGroup (d + 2)} (hA : walkEndpoint ε v A = v) (x : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε v (A⁻¹ * exists_conjugating ε v x * A) = exists_conjugating ε v (A⁻¹ * x * A) := by
  have hA' := walkEndpoint_inv_of_fixed hw ε hA
  rw [cocycle_mul hw, cocycle_mul hw, act_mul3 hw, hA', lift_idem hw, walkEndpoint_lift hw,
    cocycle_mul hw, cocycle_mul hw, act_mul3 hw, hA']

end Walk

private theorem walkEndpoint_pow_eq_iterate (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (w : V) (n : ℕ) :
    walkEndpoint ε w (subsetWord .univ ^ n) = (fun u => walkEndpoint ε u (subsetWord .univ))^[n] w := by
  induction n with
  | zero => simpa using act_one3 hw ε w
  | succ n ih => rw [pow_succ, act_mul3 hw, ih, Function.iterate_succ_apply']

private theorem walkEndpoint_coxeter_pow_card (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hε : isTransitiveLoopless ε) (w : V) :
    walkEndpoint ε w (subsetWord .univ ^ Fintype.card V) = w := by
  set f : V → V := fun u => walkEndpoint ε u (subsetWord .univ)
  have hReach : ∀ a b, ∃ n : ℕ, f^[n] a = b := fun a b => by
    obtain ⟨n, hn⟩ := hε.2 a b
    exact ⟨n, (walkEndpoint_pow_eq_iterate hw ε a n).symm.trans hn⟩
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
  rw [walkEndpoint_pow_eq_iterate hw ε w, hcard]
  exact Function.iterate_minimalPeriod


private theorem walkEndpoint_coxeter_card_zpow (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hε : isTransitiveLoopless ε) (w : V) (n : ℤ) :
    walkEndpoint ε w ((subsetWord .univ ^ Fintype.card V) ^ n) = w :=
  walkEndpoint_zpow_of_fixed hw ε (walkEndpoint_coxeter_pow_card hw hε w) n

private theorem notInPowerOrbit_conj_pow (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hε : isTransitiveLoopless ε) {v : V}
    {y : Order.InvolutionGroup (d + 2)} (hy : NotInPowerOrbit ε .univ v y) (n : ℤ) :
    NotInPowerOrbit ε .univ v (((subsetWord .univ ^ Fintype.card V) ^ n)⁻¹ * y * (subsetWord .univ ^ Fintype.card V) ^ n) := by
  set A := (subsetWord (d := d + 2) .univ ^ Fintype.card V) ^ n
  intro m hm
  apply hy m
  have hA' : walkEndpoint ε v A⁻¹ = v := by
    rw [← zpow_neg]; exact walkEndpoint_coxeter_card_zpow hw hε v (-n)
  have hc : Commute A (subsetWord .univ ^ m) := by
    simp only [A, ← zpow_natCast, ← zpow_mul]; exact Commute.zpow_zpow_self _ _ _
  have e1 := lift_conj_lift hw ε hA' (A⁻¹ * y * A)
  have e2 := lift_conj_lift hw ε hA' (subsetWord .univ ^ m)
  rw [hm, e2, inv_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at e1
  rw [e1]; congr 1; group

section WeightedGroup
variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem weightDefect_swap (hinv : ∀ g, W g⁻¹ = -W g) (x y : Γ) : weightDefect W y x = -weightDefect W x y := by
  unfold weightDefect
  have : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  rw [this, hinv]; ring

private theorem weightDefect_self (hinv : ∀ g, W g⁻¹ = -W g) (x : Γ) : weightDefect W x x = 0 := by
  have h1 : W 1 = 0 := by have := hinv 1; rw [inv_one] at this; linarith
  unfold weightDefect; rw [inv_mul_cancel, h1]; ring

private theorem weightDefect_cocycle (x y z : Γ) :
    weightDefect W x z = weightDefect W x y + weightDefect W y z - weightDefect W (x⁻¹ * y) (x⁻¹ * z) := by
  unfold weightDefect
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]; ring

private theorem weightDefect_trans {δ : Γ} (hW : CofinalWeight W δ) {x y z : Γ} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : weightDefect W x y = 1) (hyz : weightDefect W y z = 1) : weightDefect W x z = 1 := by
  rcases eq_or_ne x y with rfl | hxy'
  · rw [weightDefect_self hW.inv] at hxy; exact absurd hxy (by norm_num)
  rcases eq_or_ne y z with rfl | hYNeZ
  · rw [weightDefect_self hW.inv] at hyz; exact absurd hyz (by norm_num)
  rcases eq_or_ne x z with rfl | hxz
  · rw [weightDefect_swap hW.inv, hxy] at hyz; exact absurd hyz (by norm_num)
  · have h1 := hW.unit x z hx hz hxz
    have h2 := hW.unit (x⁻¹ * y) (x⁻¹ * z) (by rwa [Ne, inv_mul_eq_one]) (by rwa [Ne, inv_mul_eq_one])
      (fun e => hYNeZ (mul_left_cancel e))
    have := weightDefect_cocycle (W := W) x y z
    omega

end WeightedGroup

omit [Fintype V] in
private theorem fixesLifts_of_pow (hFamily37 : ReducedWordCofinalWeight) {ε : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.InvolutionGroup (d + 2))} (hφ : IsLabelingIsomorphism φ ε ε) {n : ℕ} (hn : 0 < n) (h : FixesLifts (φ ^ n) ε) :
    FixesLifts φ ε := by
  intro w g
  have hW := hFamily37 d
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
      | succ k ih => exact weightDefect_trans hW (hne1 0) (hne1 _) (hne1 _) ih ((hconst _).trans hs)
    have := key m
    rw [hper, weightDefect_self hW.inv] at this
    exact absurd this (by norm_num)
  · have key : ∀ k, weightDefect reducedWordWeight (x (k + 1)) (x 0) = 1 := by
      intro k
      induction k with
      | zero => rw [weightDefect_swap hW.inv, hs]; rfl
      | succ k ih =>
        exact weightDefect_trans hW (hne1 _) (hne1 _) (hne1 0) (by rw [weightDefect_swap hW.inv, hconst, hs]; rfl) ih
    have := key m
    rw [hper, weightDefect_self hW.inv] at this
    exact absurd this (by norm_num)


section Carry
variable (hc : ConjugacyGroupoidLaws) {ε ε' ε'' : Fin (d + 2) → Sym2 V} {φ ψ : MulAut (Order.InvolutionGroup (d + 2))}
include hc

private theorem isLabelingIso_inv (h : IsLabelingIsomorphism φ ε ε') : IsLabelingIsomorphism φ⁻¹ ε' ε := ((hc d V ε).2.1 φ ε' h).1

private theorem isLabelingIso_comp (h : IsLabelingIsomorphism φ ε ε') (h' : IsLabelingIsomorphism ψ ε' ε'') : IsLabelingIsomorphism (ψ * φ) ε ε'' :=
  ((hc d V ε).2.1 φ ε' h).2.1 ψ ε'' h'

private theorem lift_map_eq_iff (h : IsLabelingIsomorphism φ ε ε') (w : V) (a b : Order.InvolutionGroup (d + 2)) :
    exists_conjugating ε' w (φ a) = exists_conjugating ε' w (φ b) ↔ exists_conjugating ε w a = exists_conjugating ε w b :=
  (((hc d V ε).2.1 φ ε' h).2.2 w a).1 b

private theorem notInPowerOrbit_map_iff (h : IsLabelingIsomorphism φ ε ε') (w : V) (g : Order.InvolutionGroup (d + 2)) :
    NotInPowerOrbit ε' .univ w (φ g) ↔ NotInPowerOrbit ε .univ w g :=
  (((hc d V ε).2.1 φ ε' h).2.2 w g).2

private theorem conj_fixesLifts_iff (hβ : IsLabelingIsomorphism ψ ε' ε) : FixesLifts (ψ * (φ * ψ⁻¹)) ε ↔ FixesLifts φ ε' := by
  constructor
  · intro h w y
    have := h w (ψ y)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self] at this
    exact (lift_map_eq_iff hc hβ w _ _).1 this
  · intro h w x
    have := (lift_map_eq_iff hc hβ w (φ (ψ⁻¹ x)) (ψ⁻¹ x)).2 (h w _)
    simpa [MulAut.mul_apply] using this

end Carry

private def automorphismStabilizer (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) : Subgroup (MulAut (Order.InvolutionGroup (d + 2))) where
  carrier := {φ | IsLabelingIsomorphism φ ε ε}
  one_mem' := (hc d V ε).1
  mul_mem' ha hb := isLabelingIso_comp hc hb ha
  inv_mem' ha := isLabelingIso_inv hc ha

open Classical in
private def chosenIsomorphism (ε₀ ε : Fin (d + 2) → Sym2 V) : MulAut (Order.InvolutionGroup (d + 2)) :=
  if h : ∃ β, IsLabelingIsomorphism β ε ε₀ then h.choose else 1

omit [Fintype V] in
private theorem chosenIsomorphism_spec {ε₀ ε : Fin (d + 2) → Sym2 V} (h : ∃ β, IsLabelingIsomorphism β ε ε₀) :
    IsLabelingIsomorphism (chosenIsomorphism ε₀ ε) ε ε₀ := by
  unfold chosenIsomorphism
  split_ifs
  exact h.choose_spec

private theorem conj_chosen_mem_stabilizer (hc : ConjugacyGroupoidLaws) {ε₀ ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.InvolutionGroup (d + 2))}
    (h : ∃ β, IsLabelingIsomorphism β ε ε₀) (hφ : IsLabelingIsomorphism φ ε ε') :
    chosenIsomorphism ε₀ ε' * (φ * (chosenIsomorphism ε₀ ε)⁻¹) ∈ automorphismStabilizer hc ε₀ :=
  isLabelingIso_comp hc (isLabelingIso_comp hc (isLabelingIso_inv hc (chosenIsomorphism_spec h)) hφ)
    (chosenIsomorphism_spec ⟨_, isLabelingIso_comp hc (isLabelingIso_inv hc hφ) (chosenIsomorphism_spec h)⟩)

private abbrev FixedLift (ε : Fin (d + 2) → Sym2 V) (v : V) : Type :=
  {t : Order.InvolutionGroup (d + 2) // exists_conjugating ε v t = t ∧ NotInPowerOrbit ε .univ v t}

private def mkFixedLift (hw : wordActionLaws) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.InvolutionGroup (d + 2))
    (hg : NotInPowerOrbit ε .univ v g) : FixedLift ε v :=
  ⟨exists_conjugating ε v g, lift_idem hw ε v g, fun n => by rw [lift_idem hw]; exact hg n⟩

private def stabilizerAction2 (hw : wordActionLaws) (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ : automorphismStabilizer hc ε) (t : FixedLift ε v) : FixedLift ε v :=
  mkFixedLift hw ε v (φ.1 t.1) ((notInPowerOrbit_map_iff hc φ.2 v t.1).2 t.2.2)

private theorem stabilizerAction_mul (hw : wordActionLaws) (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ ψ : automorphismStabilizer hc ε) (t : FixedLift ε v) :
    stabilizerAction2 hw hc ε v (φ * ψ) t = stabilizerAction2 hw hc ε v φ (stabilizerAction2 hw hc ε v ψ t) := by
  apply Subtype.ext
  show exists_conjugating ε v ((φ.1 * ψ.1) t.1) = exists_conjugating ε v (φ.1 (exists_conjugating ε v (ψ.1 t.1)))
  rw [MulAut.mul_apply]
  exact (lift_map_eq_iff hc φ.2 v _ _).2 (lift_idem hw ε v _).symm

private theorem stabilizerAction_one (hw : wordActionLaws) (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (t : FixedLift ε v) : stabilizerAction2 hw hc ε v 1 t = t :=
  Subtype.ext t.2.1

private def stabilizerPermRep (hw : wordActionLaws) (hc : ConjugacyGroupoidLaws) (ε : Fin (d + 2) → Sym2 V) (v : V) :
    automorphismStabilizer hc ε →* Perm (FixedLift ε v) where
  toFun φ :=
    { toFun := stabilizerAction2 hw hc ε v φ
      invFun := stabilizerAction2 hw hc ε v φ⁻¹
      left_inv := fun t => by rw [← stabilizerAction_mul, inv_mul_cancel, stabilizerAction_one]
      right_inv := fun t => by rw [← stabilizerAction_mul, mul_inv_cancel, stabilizerAction_one] }
  map_one' := Equiv.ext fun t => stabilizerAction_one hw hc ε v t
  map_mul' φ ψ := Equiv.ext fun t => stabilizerAction_mul hw hc ε v φ ψ t

private theorem shift_cocycle_zpow (hw : wordActionLaws) {ε : Fin (d + 2) → Sym2 V} (hε : isTransitiveLoopless ε) {v : V}
    {c : FixedLift ε v → FixedLift ε v → ℝ}
    (hshift : ∀ s t t' : FixedLift ε v, t'.1 = exists_conjugating ε v ((subsetWord .univ ^ Fintype.card V)⁻¹ * t.1 *
      subsetWord .univ ^ Fintype.card V) → c s t' = c s t + 1)
    (s t₁ : FixedLift ε v) (n : ℤ) (t : FixedLift ε v)
    (ht : t.1 = exists_conjugating ε v (((subsetWord .univ ^ Fintype.card V) ^ n)⁻¹ * t₁.1 *
      (subsetWord .univ ^ Fintype.card V) ^ n)) :
    c s t = c s t₁ + n := by
  set B := subsetWord (d := d + 2) .univ ^ Fintype.card V
  have hB : walkEndpoint ε v B = v := walkEndpoint_coxeter_pow_card hw hε v
  let u : ℤ → FixedLift ε v := fun k => mkFixedLift hw ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) (notInPowerOrbit_conj_pow hw hε t₁.2.2 k)
  have hu : ∀ k : ℤ, exists_conjugating ε v ((B ^ (k + 1))⁻¹ * t₁.1 * B ^ (k + 1)) = exists_conjugating ε v (B⁻¹ * (u k).1 * B) := by
    intro k
    show _ = exists_conjugating ε v (B⁻¹ * exists_conjugating ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) * B)
    rw [lift_conj_lift hw ε hB]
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

theorem group_data_of_kernel_and_residual : kernelAndResidualImpliesGroupData := by
  intro hFamily37 hw hc _ hoff hAux hres d V _ _ ε v hEdges hopen
  classical
  set H := automorphismStabilizer hc ε
  obtain ⟨N, hanti, hN, hfix⟩ := hres d V ε H fun _ h => h
  obtain ⟨c, hcSpec, hshift, hinv⟩ := hAux d V ε v hEdges
  obtain ⟨g₀, -, hg₀⟩ := hoff d V ε .univ v hEdges.1 hopen
  set K : Subgroup H := ⨅ j, N j
  have hK : ∀ φ : H, φ ∈ K ↔ FixesLifts φ.1 ε := fun φ => by
    rw [Subgroup.mem_iInf, hfix]
  have : K.Normal := Subgroup.normal_iInf_normal fun j => (hN j).1
  have hKN : ∀ j, K ≤ N j := fun j => iInf_le _ j
  have hKerLe : K ≤ (stabilizerPermRep hw hc ε v).ker := fun φ hφ =>
    (MonoidHom.mem_ker).2 <| Equiv.ext fun t => Subtype.ext <| ((hK φ).1 hφ v t.1).trans t.2.1
  set ρ := QuotientGroup.lift K (stabilizerPermRep hw hc ε v) hKerLe
  let t₀ : FixedLift ε v := mkFixedLift hw ε v g₀ hg₀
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
    T := FixedLift ε v
    act := MulAction.compHom _ ρ
    c := c
    orderLaws := hcSpec
    compose2 := ?_
    κ := fun ε₁ φ ε₂ => if h : (∃ β, IsLabelingIsomorphism β ε₁ ε) ∧ IsLabelingIsomorphism φ ε₁ ε₂ then
      ((⟨_, conj_chosen_mem_stabilizer hc h.1 h.2⟩ : H) : H ⧸ K) else 1
    pt := fun ε₁ g => if h : (∃ β, IsLabelingIsomorphism β ε₁ ε) ∧ NotInPowerOrbit ε₁ .univ v g then
      mkFixedLift hw ε v (chosenIsomorphism ε ε₁ g) ((notInPowerOrbit_map_iff hc (chosenIsomorphism_spec h.1) v g).2 h.2) else t₀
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
    exact fixesLifts_of_pow hFamily37 φ.2 hn (by simpa using hgn)
  · intro g s t
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    exact hinv φ.1 φ.2 s t _ _ rfl rfl
  · intro ε₁ h₁
    refine ⟨fun φ ε₂ hφ => ⟨fun ψ ε₃ hψ => ?_, fun g hg => ?_⟩, fun φ hφ => ?_, fun g hg n s => ?_⟩
    · have h₂ : ∃ β, IsLabelingIsomorphism β ε₂ ε := ⟨_, isLabelingIso_comp hc (isLabelingIso_inv hc hφ) (chosenIsomorphism_spec h₁)⟩
      have h₃ : IsLabelingIsomorphism (ψ * φ) ε₁ ε₃ := isLabelingIso_comp hc hφ hψ
      simp only [h₁, hφ, h₂, hψ, h₃, and_self, ↓reduceDIte]
      rw [← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · have h₂ : ∃ β, IsLabelingIsomorphism β ε₂ ε := ⟨_, isLabelingIso_comp hc (isLabelingIso_inv hc hφ) (chosenIsomorphism_spec h₁)⟩
      have hg₂ : NotInPowerOrbit ε₂ .univ v (φ g) := (notInPowerOrbit_map_iff hc hφ v g).2 hg
      simp only [h₁, hφ, h₂, hg, hg₂, and_self, ↓reduceDIte]
      apply Subtype.ext
      show exists_conjugating ε v ((chosenIsomorphism ε ε₂ * (φ * (chosenIsomorphism ε ε₁)⁻¹)) (exists_conjugating ε v (chosenIsomorphism ε ε₁ g))) =
        exists_conjugating ε v (chosenIsomorphism ε ε₂ (φ g))
      rw [(lift_map_eq_iff hc (conj_chosen_mem_stabilizer hc h₁ hφ) v _ _).2 (lift_idem hw ε v _)]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    · simp only [h₁, hφ, and_self, ↓reduceDIte]
      rw [QuotientGroup.eq_one_iff, hK]
      exact conj_fixesLifts_iff hc (chosenIsomorphism_spec h₁)
    · have hβ := chosenIsomorphism_spec h₁
      set β := chosenIsomorphism ε ε₁
      set B := subsetWord (d := d + 2) .univ ^ Fintype.card V
      have hPowEq : subsetWord (d := d + 2) .univ ^ ((Fintype.card V : ℤ) * n) = B ^ n := by
        rw [zpow_mul, zpow_natCast]
      have hy : NotInPowerOrbit ε .univ v (β g) := (notInPowerOrbit_map_iff hc hβ v g).2 hg
      have hConj : β ((B ^ n)⁻¹ * g * B ^ n) = (B ^ n)⁻¹ * β g * B ^ n := by
        simp only [B, map_mul, map_inv, map_zpow, map_pow, hβ.1]
      have hAdaptedConj : NotInPowerOrbit ε₁ .univ v ((B ^ n)⁻¹ * g * B ^ n) :=
        (notInPowerOrbit_map_iff hc hβ v _).1 (by rw [hConj]; exact notInPowerOrbit_conj_pow hw hEdges hy n)
      rw [hPowEq]
      simp only [h₁, hg, hAdaptedConj, and_self, ↓reduceDIte]
      refine shift_cocycle_zpow hw hEdges hshift s _ n _ ?_
      show exists_conjugating ε v (β ((B ^ n)⁻¹ * g * B ^ n)) = _
      rw [hConj, ← lift_conj_lift hw ε (walkEndpoint_coxeter_card_zpow hw hEdges v n)]
      rfl

end ArithmeticCore.MilnorWood2.Monodromy
