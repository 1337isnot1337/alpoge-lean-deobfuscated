/- Reading edition
Extends assignments by a unit coordinate, compares valuations under polynomial domination
and products, and bounds how graded valuations change when positions move or a node gains
an extra point.
-/

module

public import P.Auxiliary.G.GradedValuationStepTensorLemmas

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A] [Fintype M] (ψ : GradedValuation P B G)

def extendByUnit {E : V ⊕ Unit → Type} (y : ∀ v, E (.inl v)) (c : E (.inr ())) : ∀ p, E p
  | .inl v => y v
  | .inr () => c

theorem sum_prod_of_unit_delta {R : Type} [CommSemiring R] {E : V ⊕ Unit → Type} [∀ p, Fintype (E p)]
    (L : ∀ p, E p → R) (c : E (.inr ())) (h1 : L (.inr ()) c = 1)
    (h0 : ∀ b, b ≠ c → L (.inr ()) b = 0) (H : (∀ p, E p) → R) :
    ∑ y : ∀ p, E p, (∏ p, L p (y p)) * H y =
      ∑ y : ∀ v, E (.inl v), (∏ v, L (.inl v) (y v)) * H (extendByUnit y c) := by
  rw [← (Equiv.sumPiEquivProdPi E).symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun y => (Fintype.sum_eq_single (fun _ => c) fun z hz => ?_).trans ?_
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hz
    rw [Fintype.prod_sum_type, Finset.prod_eq_zero (Finset.mem_univ u) (h0 _ hu), mul_zero,
      zero_mul]
  · rw [Fintype.prod_sum_type,
      show (Equiv.sumPiEquivProdPi E).symm (y, fun _ => c) = extendByUnit y c from
        funext fun p => by rcases p with v | ⟨⟩ <;> rfl]
    simp [extendByUnit, h1]

def flat (T : StructuralData B Z W V X) (x : ∀ p, sumFamily X (fun _ : Unit => (B → Z) × (B → W)) p) : ℚ :=
  T (x (.inr ())).1 (x (.inr ())).2 fun v => x (.inl v)

open Classical in
def extendPolynomialKernel {Y : V → Type} (Λ : Type) (A : ∀ v, X v → Y v → Polynomial ℚ) :
    ∀ p, sumFamily X (fun _ : Unit => Λ) p → sumFamily Y (fun _ : Unit => Λ) p → Polynomial ℚ
  | .inl v => A v
  | .inr _ => fun a b => Polynomial.C (if b = a then 1 else 0)

theorem val_le_of_degenerates_with (hG : 0 < G) [Nonempty V] {Y : V → Type} [∀ v, Fintype (Y v)]
    {A : ∀ v, X v → Y v → Polynomial ℚ} {e : ℕ} {S : StructuralData B Z W V X} {T : StructuralData B Z W V Y}
    (h : ∀ z w, DegeneratesWith A e (S z w) (T z w)) (y : V → P) :
    ψ.val S y ≤ ψ.val T y := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hd : DegeneratesWith (extendPolynomialKernel ((B → Z) × (B → W)) A) e (flat S) (flat T) := by
    intro x i hi
    rw [sum_prod_of_unit_delta (fun p => extendPolynomialKernel _ A p (x p)) (x (.inr ())) (by simp [extendPolynomialKernel])
      (fun b hb => by simp [extendPolynomialKernel, hb]) fun y => Polynomial.C (flat T y)]
    exact h (x (.inr ())).1 (x (.inr ())).2 (fun v => x (.inl v)) i hi
  obtain ⟨D, hD⟩ := DegeneratesWith.tensorPow_eq_sum_localApply (extendPolynomialKernel ((B → Z) × (B → W)) A) e (.inl v₀)
  refine le_of_nat_mul_le_add_log D hG.le fun n => ?_
  obtain ⟨L, hLSpec, hL2⟩ := hD n
  have hL := fun j => hLSpec j (.inr ()) (by simp) (fun a b => if b = a then 1 else 0)
    fun _ _ => by simp only [extendPolynomialKernel]; congr
  let R : Fin (D * n + 1) → StructuralData B (Fin n → Z) (Fin n → W) V fun v => Fin n → X v :=
    fun j z w => localApply (fun v => L j (.inl v)) (T.scale2 n z w)
  have hR : S.scale2 n = ∑ j, R j := by
    funext z w x
    simp only [Finset.sum_apply]
    refine (congrFun (hL2 _ _ hd) (extendByUnit x fun i => (fun b => z b i, fun b => w b i))).trans ?_
    rw [Finset.sum_apply]
    refine Fintype.sum_congr _ _ fun j =>
      sum_prod_of_unit_delta (E := fun p => Fin n → sumFamily Y (fun _ : Unit => _) p) _
        (fun i => (fun b => z b i, fun b => w b i)) ?_ ?_ _
    · show L j (.inr ()) _ _ = 1
      rw [hL j]; simp [extendByUnit]
    · intro b hb
      show L j (.inr ()) _ _ = 0
      rw [hL j]
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [← GradedValuationTheory.pow ψ S y n, ← GradedValuationTheory.pow ψ T y n, hR]
  by_cases h0 : ∑ j, R j = 0
  · rw [h0, ψ.zero]
    exact add_nonneg (nonneg2 ψ _ _) (mul_nonneg hG.le (Real.log_natCast_nonneg _))
  · simpa using
      val_sum_le_log_card ψ hG R y (fun j hj => ψ.res y ⟨fun v => L j (.inl v), fun _ _ _ => rfl⟩ hj) h0

variable {F : TensorValuation P}

theorem val_tensor_const (hF : ψ.ExtendsTensorValuation F id id) {Y : V → Type} [∀ v, Fintype (Y v)] {T : StructuralData B Z W V X}
    (hT : T ≠ 0) {U : (∀ v, Y v) → ℚ} (hU : U ≠ 0) (y : V → P) :
    ψ.val (fun z w => tensor2 (T z w) U : StructuralData B Z W V _) y = ψ.val T y + F.val (mkLabeled U y) := by
  refine (val_eq_of_mutual_local_restrictions ψ (T := T.tensor2 (StructuralData.trivialGrading B U)) (y := y) ?_ ?_).trans ?_
  · exact LocallyRestricts.reindex_pullback (Equiv.prodPUnit Z).symm (fun w => (w, ())) (g := id) (fun v _ _ h => h v rfl)
      fun _ _ _ => rfl
  · exact LocallyRestricts.reindex_pullback (Equiv.prodPUnit Z) Prod.fst (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  · rw [ψ.mul y hT (trivialGrading_ne_zero_iff.2 hU)]
    exact congrArg _ (hF U y)

def singleNodeLabels (m : ℕ) [NeZero m] (b b' : B) : Finset (Fin m) := if b' = b then univ else {0}

theorem singleNodeLabels_nonempty (m : ℕ) [NeZero m] (b b' : B) : (singleNodeLabels m b b').Nonempty := by
  unfold singleNodeLabels
  split_ifs <;> simp

theorem val_shiftedStep_singleNode (m : ℕ) [NeZero m] (b : B) (pos : A → P) :
    ψ.val (component2 (fun _ : A => b) (singleNodeLabels m b)) pos = ψ.I b pos * Real.log m := by
  rw [val_labelCopy_eq_sum ψ _ pos (singleNodeLabels_nonempty m b),
    Fintype.sum_eq_single b fun b' hb => by simp [singleNodeLabels, hb],
    show singleNodeLabels m b b = univ from if_pos rfl, card_univ, Fintype.card_fin]
  congr 1
  exact nodeCost_comp_surjective ψ b pos (f := Subtype.val) fun a => ⟨⟨a, rfl⟩, rfl⟩

theorem nodeCost_option_log_bound (hG : 0 < G) (hF : ψ.ExtendsTensorValuation F id id) [Nonempty A] (b : B) (pos : A → P)
    (q : P) (m : ℕ)
    [NeZero m] : ψ.I b (fun o : Option A => o.elim q pos) * Real.log m + F.g pos * Real.log m ≤
      ψ.I b pos * Real.log m +
        F.g (fun o : Option A => o.elim q pos) * Real.log (2 * Fintype.card A * m + 1 : ℕ) := by
  set yo : Option A → P := fun o => o.elim q pos
  set S := (univ : Finset A).map Function.Embedding.some
  have hq : none ∉ S := by simp [S]
  let T' : StructuralData B (Fin m) Unit (Option A) fun _ => Fin m :=
    fun z w x => component2 (fun _ : A => b) (singleNodeLabels m b) z w fun a => x (some a)
  have hT' : T' ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 (labelCopy_ne_zero (fun _ : A => b) (singleNodeLabels_nonempty m b))
    exact graded_ne_zero_iff.2 ⟨z, w, fun o => o.elim 0 x, hx⟩
  obtain ⟨L, e, -, hrel⟩ := exists_diagonalColor_degeneration m S (by simp [S]) none hq fun _ => id
  have h1 := val_le_of_degenerates_with ψ hG (S := fun z w => diagonalColorTensor S none (fun _ => id) (T' z w))
    (fun z w => hrel (T' z w) fun x hx u hu v hv => by
      simp only [T', component2] at hx
      split_ifs at hx with hl
      · obtain _ | a := u; · exact absurd hu hq
        obtain _ | a' := v; · exact absurd hv hq
        exact (hl.2 a).trans (hl.2 a').symm
      · exact absurd rfl hx) yo
  have h2 := val_mono2 ψ (y' := yo) (y := yo) (S := fun z w =>
      tensor2 (component2 (fun _ : Option A => b) (singleNodeLabels m b) z w) (diagonalIndicator (A := Fin m) S))
    (LocallyRestricts.reindex_pullback (T := fun z w => diagonalColorTensor S none (fun _ => id) (T' z w)) (.refl _) id
    (IsLocalMap.of_coordinate_maps (h := id) (fun _ => rfl)
      fun o (a : Fin m × Fin m) => (a.1, if o = none then a.1 else a.2))
    fun z w hRel => by
      have hS : ∀ {p : Option A → Prop}, (∀ u ∈ S, p u) ↔ ∀ a, p (some a) := by simp [S]
      obtain ⟨a₀⟩ := ‹Nonempty A›
      simp only [tensor2, diagonalColorTensor, T', component2, diagonalIndicator, hS, Option.forall, id, Equiv.refl_apply, ← ite_and,
        reduceCtorEq, ↓reduceIte]
      refine (ite_one_zero_and_eq_mul ?_).symm
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h3, (h1 a₀).symm.trans (h4 a₀), h4⟩, h2⟩,
        fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨⟨fun a => (h3 a).trans h2.symm, h4⟩, h1, h3⟩⟩)
  have h3 := val_mono2 ψ (y' := yo) (y := pos)
    (LocallyRestricts.reindex_pullback (S := T') (T := component2 (fun _ : A => b) (singleNodeLabels m b)) (.refl _) id
    (IsLocalMap.of_coordinate_maps (h := some) (fun _ => rfl) fun _ => id)
    fun _ _ _ => rfl)
  rw [val_tensor_const ψ hF hT' (diagonal_ne_zero _), F.val_uniform, Fintype.card_fin,
    show S.card = Fintype.card A by simp [S],
    F.g_eq_of_range_eq (y' := yo) (by ext; simp [S, yo, Option.exists])] at h1
  rw [val_tensor_const ψ hF (labelCopy_ne_zero _ (singleNodeLabels_nonempty m b)) (diagonal_ne_zero _),
    val_shiftedStep_singleNode, F.val_uniform,
    Fintype.card_fin, F.g_eq_of_range_eq (y' := pos) (by ext; simp [S, yo])] at h2
  rw [val_shiftedStep_singleNode] at h3
  linarith

theorem nodeCost_option_le (hG : 0 < G) (hF : ψ.ExtendsTensorValuation F id id) [Nonempty A] (b : B) (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) := by
  refine le_of_mul_le_mul_right (le_of_nat_mul_le_add_const (C := F.g (fun o : Option A => o.elim q pos) *
    Real.log (2 * Fintype.card A + 1)) fun n => ?_) (Real.log_pos one_lt_two)
  have h := nodeCost_option_log_bound ψ hG hF b pos q (2 ^ n)
  have hl : Real.log ((2 * Fintype.card A * 2 ^ n + 1 : ℕ) : ℝ) ≤
      Real.log ((2 * Fintype.card A + 1) * 2 ^ n) :=
    Real.log_le_log (by positivity)
      (by push_cast; nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)])
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
  push_cast [Real.log_pow] at h hl
  nlinarith [mul_le_mul_of_nonneg_left hl (F.g_nonneg2 (fun o : Option A => o.elim q pos))]

theorem move (hF : ψ.ExtendsTensorValuation F id id) [Nonempty M] (T : StructuralData B Z W V fun _ => M) (y : V → P)
    (v : V) (q : P) :
    ψ.val T (Function.update y v q) ≤ ψ.val T y + F.d (y v) q * Real.log (Fintype.card M) := by
  classical
  rcases eq_or_ne T 0 with rfl | hT
  · simp only [ψ.zero, zero_add]
    exact mul_nonneg (F.d_nonneg _ _) (Real.log_natCast_nonneg _)
  obtain ⟨a₀⟩ := ‹Nonempty M›
  let yo : Option V → P := fun o => o.elim q y
  let H z w a (x : Option V → M) := T z w (Function.update (fun u => x (some u)) v a)
  obtain ⟨hBAux, -, hBt⟩ := controlledTensor_move_control (X := fun _ : Option V => M) (some v) none (by simp) a₀
  have hValMono := val_mono2 ψ (y' := Function.update y v q) (y := yo) (S := T)
    (T := fun z w => controlledTensor none (H z w)) (LocallyRestricts.reindex_pullback (.refl Z) id
    (g := fun x o => o.elim (x v, x v) fun u => (if u = v then a₀ else x u, a₀)) (fun o x x' h => by
      obtain _ | u := o
      · simp [h v (Function.update_self v q y)]
      by_cases hu : u = v
      · simp [hu]
      · simp [hu, h u (Function.update_of_ne hu q y)]) fun z w x =>
    congrArg (T z w) (funext fun u => by by_cases hu : u = v <;> simp [hu]))
  have hValMonoNone := val_mono2 ψ (LocallyRestricts.of_rat_restricts (y := yo) (S := fun z w => controlledTensor none (H z w))
    ⟨_, fun z w x => congrFun (hBt (H z w)) x⟩)
  have hValMonoSome := val_mono2 ψ (S := fun z w => controlledTensor (some v) (H z w)) (LocallyRestricts.reindex_pullback (.refl Z) id
    (g := fun x => Function.update (fun u => (x (some u)).1) v (x (some v)).2) (fun u x x' h => by
      by_cases hu : u = v
      · subst hu; simp [h (some u) rfl]
      · simp [hu, h (some u) rfl]) fun _ _ _ => rfl) (T := T) (y' := yo) (y := y)
  have hS : (fun z w => controlledTensor (some v) (H z w) : StructuralData B Z W (Option V) _) ≠ 0 := by
    obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 hT
    exact graded_ne_zero_iff.2
      ⟨z, w, fun o => o.elim (a₀, a₀) fun u => (x u, x u), by simpa [H, controlledTensor] using hx⟩
  rw [val_tensor_const ψ hF hS (diagonal_ne_zero _), F.val_uniform_pair] at hValMonoNone
  exact hValMono.trans (hValMonoNone.trans (add_le_add hValMonoSome le_rfl))

theorem val_le_move_all (hF : ψ.ExtendsTensorValuation F id id) [Nonempty M] (T : StructuralData B Z W V fun _ => M) (y y' : V → P) :
    ψ.val T y' ≤ ψ.val T y + (∑ v, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
  have key : ∀ s : Finset V, ψ.val T (s.piecewise y' y) ≤
      ψ.val T y + (∑ v ∈ s, F.d (y v) (y' v)) * Real.log (Fintype.card M) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.piecewise_insert, Finset.sum_insert ha]
      have := move ψ hF T (s.piecewise y' y) a (y' a)
      rw [Finset.piecewise_eq_of_notMem _ _ _ ha] at this
      linarith
  simpa using key univ

theorem nodeCost_le_add_sum_dist (hF : ψ.ExtendsTensorValuation F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) := by
  have h2 := Real.log_pos one_lt_two
  unfold GradedValuation.I
  rw [div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  simpa using val_le_move_all ψ hF (StructuralData.binaryCopy b A) pos pos'

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
