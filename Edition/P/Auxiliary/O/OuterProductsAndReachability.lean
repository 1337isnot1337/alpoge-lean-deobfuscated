/- Reading edition
Introduces outer products and weighted grade maps of graded families, defines reachability
through grade maps followed by local kernels, and proves it is transitive and compatible
with outer products.
-/

module

public import P.Auxiliary.G.GradedTensorFamiliesAndValuationsPart2
public import P.Auxiliary.L.LocalKernelsAndTheirClosure

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' Z'' W'' V'' : Type} {X : V → Type} {X' : V' → Type} {X'' : V'' → Type}

def exists_pow_eval_lower_bound (a : ∀ v, X v) (b : ∀ v, X' v) : ∀ p, sumFamily X X' p
  | .inl v => a v
  | .inr v => b v

@[simp] theorem appendCoordinates_inl (a : ∀ v, X v) (b : ∀ v, X' v) (v : V) : exists_pow_eval_lower_bound a b (.inl v) = a v := rfl
@[simp] theorem appendCoordinates_inr (a : ∀ v, X v) (b : ∀ v, X' v) (v : V') : exists_pow_eval_lower_bound a b (.inr v) = b v := rfl

def sumAssignmentEquiv (X : V → Type) (X' : V' → Type) : (∀ v, X v) × (∀ v, X' v) ≃ ∀ p, sumFamily X X' p where
  toFun a := exists_pow_eval_lower_bound a.1 a.2
  invFun x := (fun v => x (.inl v), fun v => x (.inr v))
  left_inv _ := rfl
  right_inv x := by funext p; cases p <;> rfl

theorem sum_appendCoordinates {R : Type} [AddCommMonoid R] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] (H : (∀ p, sumFamily X X' p) → R) :
    ∑ x, H x = ∑ a, ∑ b, H (exists_pow_eval_lower_bound a b) := by
  rw [← (sumAssignmentEquiv X X').sum_comp, Fintype.sum_prod_type]; rfl

def tensorProduct (S : (∀ v, X v) → ℚ) (T : (∀ v, X' v) → ℚ) (x : ∀ p, sumFamily X X' p) : ℚ :=
  S (fun v => x (.inl v)) * T fun v => x (.inr v)

def gradedOuterProduct (S : StructuralData B Z W V X) (T : StructuralData B Z' W' V' X') : StructuralData B (Z × Z') (W × W') (V ⊕ V')
    (sumFamily X X') :=
  fun z w => tensorProduct (S (fun b => (z b).1) fun b => (w b).1) (T (fun b => (z b).2) fun b => (w b).2)

theorem graded_ne_zero_iff {T : StructuralData B Z W V X} : T ≠ 0 ↔ ∃ z w x, T z w x ≠ 0 := by
  simp only [ne_eq, funext_iff, Pi.zero_apply, not_forall]

theorem outerProduct_ne_zero {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    tensorProduct S T ≠ 0 := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hS
  obtain ⟨b, hb⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨exists_pow_eval_lower_bound a b, mul_ne_zero ha hb⟩

theorem gradedOuterProduct_ne_zero {S : StructuralData B Z W V X} {T : StructuralData B Z' W' V' X'} (hS : S ≠ 0) (hT : T ≠ 0) :
    gradedOuterProduct S T ≠ 0 := by
  obtain ⟨z, w, x, h⟩ := graded_ne_zero_iff.1 hS
  obtain ⟨z', w', x', h'⟩ := graded_ne_zero_iff.1 hT
  exact graded_ne_zero_iff.2 ⟨fun b => (z b, z' b), fun b => (w b, w' b), exists_pow_eval_lower_bound x x', mul_ne_zero h h'⟩

theorem trivialGrading_ne_zero_iff {T : (∀ v, X v) → ℚ} : StructuralData.trivialGrading B T ≠ 0 ↔ T ≠ 0 := by
  exact ⟨fun h h0 => h (by subst h0; rfl),
    fun h h0 => h (congrFun (congrFun h0 fun _ => ()) fun _ => ())⟩

theorem trivialGrading_zero : StructuralData.trivialGrading B (0 : (∀ v, X v) → ℚ) = 0 := rfl

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype Z'] [Fintype Z'']

def weightedGradeMap (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : StructuralData B Z W V X) :
    StructuralData B Z'' W' V X := fun z' w' x => open Classical in
  ∑ z : B → Z, if ∀ b, f b (z b) = z' b then
    (∏ b, c b (z b) (w' b)) * T z (fun b => κ b (z b) (w' b)) x else 0

omit [Fintype Z''] in
theorem weightedGradeMap_forwardStep (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : StructuralData B Z W V X) :
    (weightedGradeMap f κ c T).ForwardStep T := by
  exact ⟨f, κ, c, fun _ _ _ => rfl⟩

omit [Fintype Z''] in
theorem grade_restricts_iff_exists_weighted_map {S : StructuralData B Z'' W' V X} {T : StructuralData B Z W V X} : S.ForwardStep T ↔ ∃ f κ c, S =
    weightedGradeMap f κ c T := by
  refine ⟨fun ⟨f, κ, c, h⟩ => ⟨f, κ, c, funext₃ h⟩, ?_⟩
  rintro ⟨f, κ, c, rfl⟩
  exact weightedGradeMap_forwardStep f κ c T

omit [Fintype Z''] in
theorem weightedGradeMap_comp (f' : B → Z' → Z'') (κ' : B → Z' → W'' → W') (c' : B → Z' → W'' → ℚ)
    (f : B → Z → Z')
    (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) (T : StructuralData B Z W V X) :
    weightedGradeMap f' κ' c' (weightedGradeMap f κ c T) = weightedGradeMap (fun b z => f' b (f b z))
      (fun b z w => κ b z (κ' b (f b z) w))
      (fun b z w => c' b (f b z) w * c b z (κ' b (f b z) w)) T := by
  funext extend3 w'' x
  have e (p : Prop) [Decidable p] (g : (B → Z) → ℚ) :
      (if p then ∑ z, g z else 0) = ∑ z, if p then g z else 0 := by
    split_ifs <;> simp
  simp only [weightedGradeMap, mul_sum, mul_ite, mul_zero, e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => f b (z b)]
  · simp [prod_mul_distrib, mul_assoc]
  · simp only [ite_eq_right_iff]
    exact fun z' hz _ h => absurd (funext h).symm hz

omit [Fintype Z''] in
theorem weightedGradeMap_equiv_apply (e : B → Z'' ≃ Z) (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (T : StructuralData B Z W V X) (z w x) :
    weightedGradeMap (fun b => (e b).symm) κ c T z w x =
      (∏ b, c b (e b (z b)) (w b)) * T (fun b => e b (z b)) (fun b => κ b (e b (z b)) (w b)) x := by
  simp only [weightedGradeMap]
  rw [Fintype.sum_eq_single fun b => e b (z b)]
  · simp
  · exact fun z₀ h => if_neg fun H => h (funext fun b => (e b).symm_apply_eq.1 (H b))

omit [Fintype Z''] in
theorem weightedGradeMap_add (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (S T : StructuralData B Z W V X) :
    weightedGradeMap f κ c (S + T) = weightedGradeMap f κ c S + weightedGradeMap f κ c T := by
  funext z' w' x
  simp only [weightedGradeMap, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by split_ifs <;> ring

omit [Fintype Z''] in
theorem weightedGradeMap_zero (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ) :
    weightedGradeMap f κ c (0 : StructuralData B Z W V X) = 0 := by
  funext z w x
  simp [weightedGradeMap]

theorem weightedGradeMap_unit (f : B → Z → Unit) (κ : B → Z → Unit → W) (c : B → Z → Unit → ℚ)
    (T : StructuralData B Z W V X) :
    weightedGradeMap f κ c T = StructuralData.trivialGrading B (T.weightedContraction (fun b z => κ b z ()) fun b z => c b z ()) := by
  funext z' w' x
  simp only [weightedGradeMap, StructuralData.trivialGrading, StructuralData.weightedContraction]
  exact sum_congr rfl fun z _ => if_pos fun _ => trivial

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [Fintype V'] [DecidableEq V']
    [∀ v, Fintype (X' v)]

def applyGradedKernel (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : StructuralData B Z W V X) : StructuralData B Z W V'' X'' := fun z w =>
    applyKernel K (T z w)

omit [Fintype Z''] in
theorem weightedGradeMap_applyGradedKernel (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : StructuralData B Z W V X) :
    weightedGradeMap f κ c (applyGradedKernel K T) = applyGradedKernel K (weightedGradeMap f κ c T) := by
  funext z' w' a
  simp only [weightedGradeMap, applyGradedKernel, applyKernel, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => by split_ifs <;> simp [mul_left_comm]

def LocallyRestricts (S : StructuralData B Z'' W' V'' X'') (y' : V'' → P) (T : StructuralData B Z W V X) (y : V → P) : Prop :=
  S = 0 ∨ ∃ (f : B → Z → Z'') (κ : B → Z → W' → W) (c : B → Z → W' → ℚ)
    (K : (∀ v, X'' v) → (∀ v, X v) → ℚ),
    Loc y' y K ∧ S = applyGradedKernel K (weightedGradeMap f κ c T)

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem applyGradedKernel_zero (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) : applyGradedKernel K (0 : StructuralData B Z W V X) = 0 := by
  funext z w
  exact applyKernel_zero K

omit [Fintype B] [DecidableEq B] [Fintype Z] in
theorem applyGradedKernel_add (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (S T : StructuralData B Z W V X) :
    applyGradedKernel K (S + T) = applyGradedKernel K S + applyGradedKernel K T := by
  funext z w
  exact applyKernel_add K _ _

omit [Fintype Z''] in
theorem gradedOuterProduct_weightedGradeMap {U : StructuralData B Z' W'' V'' X''} (f : B → Z → Z'') (κ : B → Z → W' → W)
    (c : B → Z → W' → ℚ)
    (T : StructuralData B Z W V X) : gradedOuterProduct U (weightedGradeMap f κ c T) = weightedGradeMap (fun b z => (z.1, f b z.2))
      (fun b z w => (w.1, κ b z.2 w.2)) (fun b z w => c b z.2 w.2) (gradedOuterProduct U T) := by
  funext vw ww x
  simp only [gradedOuterProduct, tensorProduct, weightedGradeMap, mul_sum, mul_ite, mul_zero]
  rw [← (Equiv.arrowProdEquivProdArrow B (fun _ => Z') fun _ => Z).symm.sum_comp,
    Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_eq_single fun b => (vw b).1]
  · congr 1
    · exact propext ⟨fun H b => Prod.ext rfl (H b), fun H b => congrArg Prod.snd (H b)⟩
    · exact mul_left_comm _ _ _
  · exact fun z₁ h => if_neg fun H => h (funext fun b => congrArg Prod.fst (H b))

open Classical in
theorem outerProduct_applyKernel (U : (∀ v, X' v) → ℚ) (K : (∀ v, X'' v) → (∀ v, X v) → ℚ) (T : (∀ v, X v) → ℚ) :
    tensorProduct U (applyKernel K T) = applyKernel (fun (a : ∀ p, sumFamily X' X'' p) (b : ∀ p, sumFamily X' X p) =>
      (if (fun v => b (.inl v)) = fun v => a (.inl v) then 1 else 0) * K
        (fun v => a (.inr v)) fun v => b (.inr v))
      (tensorProduct U T) := by
  funext a
  simp only [tensorProduct, applyKernel, mul_sum]
  rw [sum_appendCoordinates, sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single fun v => a (.inl v)]
  · simp only [appendCoordinates_inl, appendCoordinates_inr, eq_self_iff_true, if_true, one_mul]
    ring
  · exact fun a' h => mul_eq_zero_of_left (mul_eq_zero_of_left
      (if_neg fun H => h (funext fun v => congrFun H v)) _) _

namespace LocallyRestricts
variable {S : StructuralData B Z'' W'' V'' X''} {T : StructuralData B Z W V X} {U : StructuralData B Z' W' V' X'} {y'' : V'' → P}
    {y : V → P}
  {y' : V' → P}
omit [Fintype Z'']

theorem topPath : LocallyRestricts (0 : StructuralData B Z'' W'' V'' X'') y'' T y := by
  exact Or.inl rfl

theorem ne_zero_of_ne_zero (h : LocallyRestricts S y'' T y) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  rcases h with h | ⟨f, κ, c, K, -, rfl⟩
  exacts [h0 h, h0 (by rw [weightedGradeMap_zero, applyGradedKernel_zero])]

theorem trans (h : LocallyRestricts S y'' T y) (h' : LocallyRestricts T y U y') : LocallyRestricts S y'' U y' := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact topPath
  obtain rfl | hT := eq_or_ne T 0
  · exact Or.inl (by rw [weightedGradeMap_zero, applyGradedKernel_zero])
  obtain ⟨-, -, x₀, -⟩ := graded_ne_zero_iff.1 hT
  rcases h' with rfl | ⟨f', κ', c', K', hK', rfl⟩
  · exact absurd rfl hT
  exact Or.inr ⟨_, _, _, _, hK.comp hK' x₀, by
    rw [weightedGradeMap_applyGradedKernel, weightedGradeMap_comp]; exact funext₂ fun z w => applyKernel_comp K K' _⟩

theorem of_grade_equiv_and_local_kernel (e : B → Z'' ≃ Z) (κ : B → Z → W'' → W) (c : B → Z → W'' → ℚ) {K} (hK : Loc y'' y K)
    (h : ∀ z w x, S z w x = (∏ b, c b (e b (z b)) (w b)) *
      applyKernel K (T (fun b => e b (z b)) fun b => κ b (e b (z b)) (w b)) x) : LocallyRestricts S y'' T y := by
  refine Or.inr ⟨fun b => (e b).symm, κ, c, K, hK, funext₃ fun z w x => ?_⟩
  simp only [h, applyGradedKernel, applyKernel, weightedGradeMap_equiv_apply, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem reindex_pullback (e : Z'' ≃ Z) (κ : W'' → W) {g : (∀ v, X'' v) → ∀ v, X v} (hg : IsLocalMap y'' y g)
    (h : ∀ z w x, S z w x = T (fun b => e (z b)) (fun b => κ (w b)) (g x)) : LocallyRestricts S y'' T y := by
  exact of_grade_equiv_and_local_kernel (fun _ => e) (fun _ _ => κ) (fun _ _ _ => 1) (Loc.subst hg) fun z w x => by
    simp [h, applyKernel]

theorem of_local_kernel {K : (∀ v, X'' v) → (∀ v, X v) → ℚ} (hK : Loc y'' y K) : LocallyRestricts (applyGradedKernel K T) y'' T y :=
    by
  exact of_grade_equiv_and_local_kernel (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) hK fun z w x => by
    simp [applyGradedKernel]

theorem of_forwardStep {S : StructuralData B Z'' W'' V X} (h : S.ForwardStep T) : LocallyRestricts S y T y := by
  obtain ⟨f, κ, c, rfl⟩ := grade_restricts_iff_exists_weighted_map.1 h
  refine Or.inr ⟨f, κ, c, _, Loc.subst (g := id) fun v a a' H => H v rfl, funext₃ fun z w x => ?_⟩
  simp [applyGradedKernel, applyKernel]

theorem of_rat_restricts {Y : V → Type} {S : StructuralData B Z W V Y} (h : S.RatRestricts T) : LocallyRestricts S y T y := by
  obtain ⟨L, hL⟩ := h
  exact of_grade_equiv_and_local_kernel (fun _ => Equiv.refl Z) (fun _ _ => id) (fun _ _ _ => 1) (Loc.coordinate_product y L)
    fun z w x => by simp [hL, applyKernel, AuxiliaryTheory.localApply]

theorem trivialGrading_of_ratRestricts {Y : V → Type} {S : (∀ v, Y v) → ℚ} {T : (∀ v, X v) → ℚ} (h : AuxiliaryTheory.RatRestricts S T) :
    LocallyRestricts (StructuralData.trivialGrading B S) y (StructuralData.trivialGrading B T) y := by
  exact of_rat_restricts (h.imp fun A hA _ _ => hA)

theorem weightedContraction (u : B → Z → W) (θ : B → Z → ℚ) : LocallyRestricts (StructuralData.trivialGrading B (T.weightedContraction u θ)) y T y := by
  have := of_forwardStep (y := y) (weightedGradeMap_forwardStep (fun _ _ => ()) (fun b z (_ : Unit) => u b z)
    (fun b z (_ : Unit) => θ b z) T)
  rwa [weightedGradeMap_unit] at this

theorem decompose_add2 {T' : StructuralData B Z W V X} (h : LocallyRestricts S y'' (T + T') y) :
    ∃ R R', S = R + R' ∧ LocallyRestricts R y'' T y ∧ LocallyRestricts R' y'' T' y := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, 0, (add_zero 0).symm, topPath, topPath⟩
  exact ⟨_, _, by rw [weightedGradeMap_add, applyGradedKernel_add], Or.inr ⟨f, κ, c, K, hK, rfl⟩,
    Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩

theorem decompose_sum2 {ι : Type} (s : Finset ι) {T : ι → StructuralData B Z W V X}
    (h : LocallyRestricts S y'' (∑ i ∈ s, T i) y) :
    ∃ R : ι → StructuralData B Z'' W'' V'' X'', S = ∑ i ∈ s, R i ∧ ∀ i, LocallyRestricts (R i) y'' (T i) y := by
  classical
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact ⟨0, by simp, fun _ => topPath⟩
  refine ⟨fun i => applyGradedKernel K (weightedGradeMap f κ c (T i)), ?_, fun i => Or.inr ⟨f, κ, c, K, hK, rfl⟩⟩
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty, weightedGradeMap_zero, applyGradedKernel_zero]
  | @insert a s ha ih => rw [sum_insert ha, sum_insert ha, weightedGradeMap_add, applyGradedKernel_add, ih]

theorem outerProduct_left (h : LocallyRestricts S y'' T y) : LocallyRestricts (gradedOuterProduct U S) (Sum.elim y' y'') (gradedOuterProduct U T)
    (Sum.elim y' y) := by
  rcases h with rfl | ⟨f, κ, c, K, hK, rfl⟩
  · exact Or.inl (by funext z w x; simp [gradedOuterProduct, tensorProduct])
  rw [show gradedOuterProduct U (applyGradedKernel K (weightedGradeMap f κ c T)) = applyGradedKernel _ (gradedOuterProduct U (weightedGradeMap f κ c T)) from
    funext₂ fun z w => outerProduct_applyKernel _ K _, gradedOuterProduct_weightedGradeMap]
  exact Or.inr ⟨_, _, _, _, ((Loc.subst (g := id) fun v a a' H => H v rfl).pullback2
    (fun v a a' H => H (.inl v) rfl) (fun v a a' H => H (.inl v) rfl)).mul
    (hK.pullback2 (fun v a a' H => H (.inr v) rfl) fun v a a' H => H (.inr v) rfl), rfl⟩

theorem outerProduct_comm : LocallyRestricts (gradedOuterProduct T U) (Sum.elim y y') (gradedOuterProduct U T) (Sum.elim y' y) := by
  exact reindex_pullback (Equiv.prodComm _ _) Prod.swap
    (g := fun x => exists_pow_eval_lower_bound (fun v => x (.inr v)) fun v => x (.inl v))
    (by rintro (v | v) a a' H; exacts [H (.inr v) rfl, H (.inl v) rfl]) fun _ _ _ => mul_comm _ _

theorem outerProduct_right [Fintype W'] (h : LocallyRestricts S y'' T y) [Fintype Z''] [Fintype V''] [DecidableEq V'']
    [∀ v, Fintype (X'' v)] : LocallyRestricts (gradedOuterProduct S U) (Sum.elim y'' y') (gradedOuterProduct T U) (Sum.elim y y') := by
  exact LocallyRestricts.trans outerProduct_comm (LocallyRestricts.trans (outerProduct_left h) outerProduct_comm)

end LocallyRestricts

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
