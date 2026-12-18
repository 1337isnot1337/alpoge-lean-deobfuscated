/- Reading edition
Defines attach2, IsAttachRefinement, and IsBoundedAttach, closed under up and mul.
Bounds matrixPair ex for G > 0 (nonincreasing, or exp-scaled when R ≥ 0) and proves
monotonicity and factorization of adapted breakpointConfig for positive bounded E'.
-/

module

public import P.Auxiliary.U.UltrafilterBreakpointConfigurations
public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks
import P.Auxiliary.C.CompatibilityLabelExtensionBounds
import P.Auxiliary.F.FiniteCompatibilityExpansions

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def WeightedTensorFamily.attach2 (e : WeightedTensorFamily A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)] (labelMap : ∀ p, A → M p)
    (q : Q → EuclideanPlane) : WeightedTensorFamily A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  coordinateInstance := Sum.rec e.coordinateInstance inferInstance
  T ω z := if ∀ p, z (.inr p) = labelMap p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w0 := e.w0

def WeightedTensorFamily.IsAttachRefinement (e' e : WeightedTensorFamily A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (labelMap : ∀ p, A → M p) (q : Q → EuclideanPlane),
    e'.Reaches (e.attach2 M labelMap q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = labelMap p ω

def WeightedTensorFamily.IsBoundedAttach (R : ℝ) (e' e : WeightedTensorFamily A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → EuclideanPlane), (∀ p, ‖q p‖ ≤ R) ∧ e'.Reaches (e.attach2 (fun _ => Unit) (fun _ _ => ()) q)

namespace WeightedTensorFamily
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem attach_T (e : WeightedTensorFamily A) (labelMap : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω z) :
    (e.attach2 M labelMap q).T ω z = ratIndicator (∀ p, z (.inr p) = labelMap p ω) * e.T ω fun l => z (.inl l) := ite_eq_rat_indicator_mul _

private theorem attach_weight (e : WeightedTensorFamily A) (labelMap : ∀ p, A → M p) (q : Q → EuclideanPlane) (z) :
    (e.attach2 M labelMap q).totalWeight z = e.totalWeight fun l => z (.inl l) := by
  refine congrArg (· + e.w0) ((Fintype.sum_sum_type fun l => (e.attach2 M labelMap q).wt l (z l)).trans ?_)
  exact (congrArg _ sum_const_zero).trans (add_zero _)

private def extendAssignment (e : WeightedTensorFamily A) (labelMap : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.attach2 M labelMap q).X l := Sum.rec y fun p => labelMap p ω

private theorem upperStack_extendAssignment (e : WeightedTensorFamily A) (labelMap : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω y) :
    (e.attach2 M labelMap q).totalWeight (extendAssignment e labelMap q ω y) = e.totalWeight y := attach_weight ..

private theorem HasPointExpansion.point_expansion_of_attach {P : A → Type} [∀ ω, Fintype (P ω)] {e : WeightedTensorFamily A} {n c} (h : e.HasPointExpansion (P := P) n c)
    (labelMap : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    (e.attach2 M labelMap q).HasPointExpansion (fun ω y => extendAssignment e labelMap q ω (n ω y)) c := fun ω x => by
  refine (attach_T ..).trans ((congrArg _ (h ..)).trans ((mul_sum ..).trans ?_))
  refine sum_congr rfl fun y _ => (mul_assoc ..).symm.trans (congrArg (· * _) ?_)
  refine (rat_indicator_and _ _).symm.trans (congrArg ratIndicator (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | p)
    exacts [congrFun H.2 l, H.1 p]
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem reduces_attach (e : WeightedTensorFamily A) (labelMap : ∀ p, A → M p) (q : Q → EuclideanPlane) : e.Reaches (e.attach2 M labelMap q) :=
  ((HasPointExpansion.self e).compare_of_coordinate_dependence ((HasPointExpansion.self e).point_expansion_of_attach labelMap q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun _ _ => (upperStack_extendAssignment ..).ge).reaches fun l => .inr ⟨.inl l, rfl⟩

private theorem attach_mul {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)] (e : WeightedTensorFamily A) (f : WeightedTensorFamily B)
    (labelMap : ∀ p, A → M p) (q : Q → EuclideanPlane) (rightLabelMap : ∀ p, B → M' p) (q' : Q' → EuclideanPlane) {N : Q ⊕ Q' → Type} {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → labelMap p ω.1 = labelMap p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → rightLabelMap p ω.2 = rightLabelMap p ω'.2) :
    ((e.attach2 M labelMap q).mul (f.attach2 M' rightLabelMap q')).Reaches ((e.mul f).attach2 N lb (Sum.elim q q')) := by
  refine ((((HasPointExpansion.self e).point_expansion_of_attach labelMap q).mul ((HasPointExpansion.self f).point_expansion_of_attach rightLabelMap q')).compare_of_coordinate_dependence
    (((HasPointExpansion.self e).mul (HasPointExpansion.self f)).point_expansion_of_attach lb _) ?_ fun ω y => le_of_eq ?_).reaches ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' H
    exacts [H (.inl (.inl l)) rfl, h p ω ω' (H (.inr (.inl p)) rfl), H (.inl (.inr l)) rfl,
      h' p ω ω' (H (.inr (.inr p)) rfl)]
  · rw [totalWeight_join, upperStack_extendAssignment, upperStack_extendAssignment, upperStack_extendAssignment, totalWeight_join]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem attach_matrixBlock (a : ι → WeightedTensorFamily A) {Q : ι → Type} [∀ i, Fintype (Q i)] {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (labelMap : ∀ i p, A → M i p) (q : ∀ i, Q i → EuclideanPlane) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ labelMap i p ω.2 = labelMap i p ω'.2) :
    (matrixBlock fun i => (a i).attach2 (M i) (labelMap i) (q i)).Reaches ((matrixBlock a).attach2 N lb fun p => q p.1 p.2) := by
  let a' := fun i => (a i).attach2 (M i) (labelMap i) (q i)
  have hCopyIndex (i l j ω) (y : ∀ l, (a j).X l) :
      copyIndex a' j (extendAssignment (a j) (labelMap j) (q j) ω y) (some ⟨i, .inl l⟩) = copyIndex a j y (some ⟨i, l⟩) := by
    by_cases hj : i = j
    · subst hj
      exact (copy_index_same (a := a') _ _).trans (copy_index_same y l).symm
    · exact (copy_index_ne (a := a') _ hj _).trans (copy_index_ne y hj l).symm
  have new (i p ω) (y : ∀ l, (a i).X l) :
      copyIndex a' i (extendAssignment (a i) (labelMap i) (q i) ω y) (some ⟨i, .inr p⟩) = some (labelMap i p ω) := copy_index_same (a := a') _ _
  refine ((HasPointExpansion.matrixBlock fun i => (HasPointExpansion.self (a i)).point_expansion_of_attach (labelMap i) (q i)).compare_of_coordinate_dependence
    ((HasPointExpansion.matrixBlock fun i => HasPointExpansion.self (a i)).point_expansion_of_attach lb _) ?_ fun ω y => le_of_eq ?_).reaches ?_
  · rintro (_ | ⟨i, l | p⟩) ⟨j, ω⟩ y ⟨j', ω'⟩ y' H
    · exact H (.inl none) rfl
    · exact (hCopyIndex i l j ω y).trans ((H (.inl (some ⟨i, l⟩)) rfl).trans (hCopyIndex i l j' ω' y').symm)
    · have H' := H (.inr ⟨i, p⟩) rfl
      by_cases hj : j = i
      · obtain ⟨hj', e⟩ := h i p _ _ H' hj
        subst hj
        obtain rfl : j' = j := hj'
        exact (new _ p ω y).trans ((congrArg some e).trans (new _ p ω' y').symm)
      · have hj' : j' ≠ i := fun hj' => hj (h i p _ _ H'.symm hj').1
        exact (copy_index_ne (a := a') _ (Ne.symm hj) _).trans (copy_index_ne (a := a') _ hj'.symm _).symm
  · exact (totalWeight_copyIndex (a := a') _).trans ((upperStack_extendAssignment ..).trans ((upperStack_extendAssignment ..).trans (totalWeight_copyIndex y)).symm)
  · rintro (_ | ⟨i, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨i, l⟩), rfl⟩, .inr ⟨.inr ⟨i, p⟩, rfl⟩]

private theorem exists_joint_readout (e : WeightedTensorFamily A) {N : Type} [Nonempty N] (labelMap : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = labelMap ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = labelMap ω := by
  have h' (l) : ∃ r : e.X l → N, l ∈ S → ∀ ω x, e.T ω x ≠ 0 → r (x l) = labelMap ω := by
    by_cases hl : l ∈ S
    · exact (h l hl).imp fun _ hr _ => hr
    · exact ⟨fun _ => Classical.arbitrary N, fun hl' => absurd hl' hl⟩
  choose r hr using h'
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end WeightedTensorFamily

section
set_option linter.unusedSectionVars false
theorem WeightedTensorFamily.Reaches.toAttachRefinement {e e' : WeightedTensorFamily A} (h : e'.Reaches e) : e'.IsAttachRefinement e :=
  ⟨Empty, inferInstance, fun _ => Unit, inferInstance, fun _ _ => (), Empty.elim, h.trans (WeightedTensorFamily.reduces_attach ..),
    fun p => p.elim⟩
theorem WeightedTensorFamily.Reaches.toBoundedAttach {e e' : WeightedTensorFamily A} (h : e'.Reaches e) (R : ℝ) : e'.IsBoundedAttach R e :=
  ⟨Empty, inferInstance, Empty.elim, fun p => p.elim, h.trans (WeightedTensorFamily.reduces_attach ..)⟩
theorem WeightedTensorFamily.IsAttachRefinement.up {e e' : WeightedTensorFamily A} (h : e'.IsAttachRefinement e) (c : ℝ) : (e'.up c).IsAttachRefinement (e.up c) :=
  let ⟨Q, _, M, _, labelMap, q, h, hq⟩ := h
  ⟨Q, _, M, _, labelMap, q, h.up le_rfl, hq⟩
theorem WeightedTensorFamily.IsBoundedAttach.up {R : ℝ} {e e' : WeightedTensorFamily A} (h : e'.IsBoundedAttach R e) (c : ℝ) : (e'.up c).IsBoundedAttach R (e.up c) :=
  let ⟨Q, _, q, hq, h⟩ := h
  ⟨Q, _, q, hq, h.up le_rfl⟩
theorem WeightedTensorFamily.IsAttachRefinement.mul {e e' : WeightedTensorFamily A} {f f' : WeightedTensorFamily B} (h : e'.IsAttachRefinement e) (h' : f'.IsAttachRefinement f) :
    (e'.mul f').IsAttachRefinement (e.mul f) := by
  obtain ⟨Q, _, M, _, labelMap, q, h, hq⟩ := h
  obtain ⟨Q', _, M', _, rightLabelMap, q', h', hq'⟩ := h'
  let N : Q ⊕ Q' → Type := Sum.rec (fun p => Option (M p)) fun p => Option (M' p)
  let fin : ∀ p, Fintype (N p) := Sum.rec (fun _ => inferInstanceAs (Fintype (Option _)))
    fun _ => inferInstanceAs (Fintype (Option _))
  let lb : ∀ p, A × B → N p := Sum.rec (fun p ω => some (labelMap p ω.1)) fun p ω => some (rightLabelMap p ω.2)
  refine ⟨_, inferInstance, N, fin, lb, Sum.elim q q', (h.mul h').trans (WeightedTensorFamily.attach_mul e f labelMap q rightLabelMap q' lb
    (fun _ _ _ => Option.some.inj) fun _ _ _ => Option.some.inj), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hS, hr⟩ := hq p
    refine ⟨Sum.inl '' S, Sum.rec (fun l x => some (r l x)) fun _ _ => none,
      (Set.image_image (WeightedTensorFamily.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hS, hr⟩ := hq' p
    refine ⟨Sum.inr '' S, Sum.rec (fun _ _ => none) fun l x => some (r l x),
      (Set.image_image (WeightedTensorFamily.mul _ _).d _ S).symm ▸ hS, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr _ _ (right_ne_zero_of_mul hx) l hl)
theorem WeightedTensorFamily.IsBoundedAttach.mul {R : ℝ} {e e' : WeightedTensorFamily A} {f f' : WeightedTensorFamily B} (h : e'.IsBoundedAttach R e) (h' : f'.IsBoundedAttach R f) :
    (e'.mul f').IsBoundedAttach R (e.mul f) := by
  obtain ⟨Q, _, q, hq, h⟩ := h
  obtain ⟨Q', _, q', hq', h'⟩ := h'
  exact ⟨Q ⊕ Q', inferInstance, Sum.elim q q', Sum.rec hq hq', (h.mul h').trans
    (WeightedTensorFamily.attach_mul e f _ _ _ _ _ (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem WeightedTensorFamily.matrixBlock2 {a a' : ι → WeightedTensorFamily A} (h : ∀ i, (a' i).IsAttachRefinement (a i)) : (matrixBlock a').IsAttachRefinement (matrixBlock a) := by
  choose Q _ M _ labelMap q h S r hS hr using h
  let lb (p : Σ i, Q i) (ω : ι × A) : Option (M p.1 p.2) := if ω.1 = p.1 then some (labelMap p.1 p.2 ω.2) else none
  refine ⟨_, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2, (matrix_block_mono2 h).trans
    (attach_matrixBlock a labelMap q lb fun i p ω ω' e hω => ?_), fun ⟨i, p⟩ => ?_⟩
  · have e' : some (labelMap i p ω.2) = lb ⟨i, p⟩ ω' := (ite_eq_left hω).symm.trans e
    have hEq15 : ω'.1 = i := not_not.1 fun hEq15 => by cases e'.trans (ite_eq_right hEq15)
    exact ⟨hEq15, Option.some.inj (e'.trans (ite_eq_left hEq15))⟩
  · obtain ⟨r', hr'⟩ := exists_joint_readout (matrixBlock a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S i p) (by
      rintro _ ⟨l, hl, rfl⟩
      refine ⟨Option.map (r i p l), fun ⟨j, ω⟩ x hx => ?_⟩
      obtain ⟨y, rfl⟩ := exists_copy_index_of_tensor_ne_zero hx
      by_cases hj : j = i
      · subst hj
        rw [matrix_block_tensor_copy_index] at hx
        exact (congrArg _ (copy_index_same y l)).trans ((congrArg some (hr j p ω y hx l hl)).trans (ite_eq_left rfl).symm)
      · exact (congrArg _ (copy_index_ne y (Ne.symm hj) l)).trans (ite_eq_right hj).symm)
    exact ⟨_, r', (Set.image_image ..).symm ▸ hS i p, hr'⟩
end

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : WeightedTensorFamily B) (u : WeightedTensorFamily A) (k : B → A → ℚ)
include hG

private theorem ex_attach_le {M Q : Type} [Fintype M] [Fintype Q] (labelMap : A → M) (q : Q → EuclideanPlane) {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = labelMap ω) {δ : ℝ}
    (hδ : halfSupportIntegral2 (u.d '' S ∪ Set.range q) ≤ halfSupportIntegral2 (u.d '' S) + δ) :
    (contract2 s t (u.attach2 (fun _ => M) (fun _ => labelMap) q) k).ex F G ≤
      (contract2 s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨basePoint⟩⟩
  · rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (WeightedTensor.ex_nonneg ..) (Real.exp_pos _).le
  let a := contract2 s t u k
  let S' : Finset a.V := univ.filter fun v => v ∈ Sum.inr '' S
  let c : ∀ v, a.X v → M := Sum.rec (fun _ _ => labelMap basePoint) r
  have hc : a.LabelsAgreeOnSupport S' c := fun z hz => by
    obtain ⟨β, -, hβ⟩ := exists_ne_zero_of_sum_ne_zero hz
    obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero hβ
    have hWitness : ∀ v ∈ S', c v (z v) = labelMap α := fun v hWitness => by
      obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hWitness).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v h w h' => (hWitness v h).trans (hWitness w h').symm
  have hS' : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext p
    refine ⟨?_, fun ⟨l, hl, e⟩ => ⟨⟨.inr l, mem_filter.2 ⟨mem_univ _, l, hl, rfl⟩⟩, e⟩⟩
    rintro ⟨⟨v, hWitness⟩, rfl⟩
    obtain ⟨l, hl, rfl⟩ := (mem_filter.1 hWitness).2
    exact ⟨l, hl, rfl⟩
  have h₁ : (contract2 s t (u.attach2 (fun _ => M) (fun _ => labelMap) q) k).Reaches (a.attachCopies (.inr l₀) (c (.inr l₀)) q) := by
    refine WeightedTensor.Reaches.of_local_factorization (Sum.elim (Sum.map id .inl) fun p => .inr (.inr p)) ?_ (fun _ _ => 1)
      (fun | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_) fun z _ => ?_
    · rintro ((l | l) | p) <;> rfl
    · rw [prod_const_one, one_mul]
      refine Eq.symm ((ite_eq_rat_indicator_mul _).trans ((mul_sum ..).trans (sum_congr rfl fun β _ => (mul_sum ..).trans
        (sum_congr rfl fun α _ => (mul_left_comm ..).trans (congrArg _ (Eq.trans ?_ (WeightedTensorFamily.attach_T ..).symm))))))
      by_cases hα : u.T α (fun l => z (.inr (.inl l))) = 0
      · exact (mul_eq_zero_of_right _ hα).trans (mul_eq_zero_of_right _ hα).symm
      · exact congrArg (fun m => ratIndicator (∀ p, z (.inr (.inr p)) = m) * _) (hr α _ hα l₀ h₀)
    · refine ((kernel_pair_totalWeight ..).trans (Eq.symm ((WeightedTensor.totalWeight_attachCopies ..).trans ((kernel_pair_totalWeight ..).trans ?_)))).le
      exact congrArg₂ (· + ·) rfl (WeightedTensorFamily.attach_weight u (fun _ => labelMap) q fun l => z (.inr l)).symm
  refine (h₁.ex_le F hG).trans ((WeightedTensor.ex_copy_label_le F a S' c hc (mem_filter.2 ⟨mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, Set.Sum.elim_range, hS']
  have h₂ := WeightedTensor.ex_nonneg F G a
  have h₃ := Real.log_natCast_nonneg (Fintype.card M)
  gcongr
  linarith

private theorem ex_le_of_attachRefinement {u' : WeightedTensorFamily A} (h : u'.IsAttachRefinement u) : (contract2 s t u' k).ex F G ≤ (contract2 s t u k).ex F G := by
  classical
  obtain ⟨Q, _, M, _, labelMap, q, h, hq⟩ := h
  refine ((kernel_pair_mono (WeightedTensorFamily.Reaches.refl2 t) h k).ex_le F hG).trans ?_
  rcases isEmpty_or_nonempty A with hA | ⟨⟨basePoint⟩⟩
  · rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact WeightedTensor.ex_nonneg ..
  suffices H : ∀ D : Finset Q, (contract2 s t (u.attach2 M (D.piecewise labelMap fun p _ => labelMap p basePoint) q) k).ex F G ≤
      (contract2 s t u k).ex F G by simpa using H univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine (kernel_pair_forward_of_loc (WeightedTensorFamily.Loc.refl2 t) (((WeightedTensorFamily.HasPointExpansion.self u).point_expansion_of_attach _ q).compare_of_coordinate_dependence (WeightedTensorFamily.HasPointExpansion.self u) ?_
      fun _ _ => (WeightedTensorFamily.upperStack_extendAssignment ..).le) k).reaches.ex_le F hG
    rintro (l | p) ω y ω' y' H
    exacts [H l rfl, rfl]
  | insert p D hp ih =>
    obtain ⟨S, r, hS, hr⟩ := hq p
    obtain ⟨_, l₀, h₀, -⟩ : (u.d '' S).Nonempty := convexHull_nonempty_iff.1 ⟨_, hS⟩
    let lb := D.piecewise labelMap fun p _ => labelMap p basePoint
    have hBounded : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have h₁ := ex_attach_le (F := F) (s := s) hG t (u.attach2 M lb q) k (labelMap p) (fun _ : Unit => q p)
      (S := Sum.inl '' S) ⟨l₀, h₀, rfl⟩ (Sum.rec r fun _ _ => labelMap p basePoint) (δ := 0) (by
        rintro ω x hx _ ⟨l, hl, rfl⟩
        exact hr ω _ (right_ne_zero_of_mul ((WeightedTensorFamily.attach_T ..).symm.trans_ne hx)) l hl) (by
        rw [add_zero, show (u.attach2 M lb q).d '' (Sum.inl '' S) = u.d '' S from Set.image_image ..,
          ← halfPerimeter_convexHull hBounded]
        exact halfPerimeter_mono (Set.union_subset (subset_convexHull ..) (Set.range_subset_iff.2 fun _ => hS))
          (isBounded_convexHull.2 hBounded))
    rw [zero_mul, zero_div, Real.exp_zero, mul_one] at h₁
    refine le_trans ((kernel_pair_forward_of_loc (WeightedTensorFamily.Loc.refl2 t) (((WeightedTensorFamily.HasPointExpansion.self u).point_expansion_of_attach _ q).compare_of_coordinate_dependence
      (((WeightedTensorFamily.HasPointExpansion.self u).point_expansion_of_attach lb q).point_expansion_of_attach _ _) ?_ fun _ _ => le_of_eq ?_) k).reaches.ex_le F hG) (h₁.trans ih)
    · rintro (l | p') ω y ω' y' H
      · exact H (.inl (.inl l)) rfl
      · change (insert p D).piecewise labelMap (fun p _ => labelMap p basePoint) p' ω =
          (insert p D).piecewise labelMap (fun p _ => labelMap p basePoint) p' ω'
        by_cases hp' : p' = p
        · subst hp'
          rw [piecewise_insert_self]
          exact H (.inr ()) rfl
        · rw [piecewise_insert_of_ne _ _ _ hp']
          exact H (.inl (.inr p')) rfl
    · rw [WeightedTensorFamily.upperStack_extendAssignment, WeightedTensorFamily.upperStack_extendAssignment, WeightedTensorFamily.upperStack_extendAssignment]

private theorem ex_matrixBlock_bounded_le {R : ℝ} (hR : 0 ≤ R) {a a' : ι → WeightedTensorFamily A} (h : ∀ i, (a' i).IsBoundedAttach R (a i))
    (k : B → ι × A → ℚ) : (contract2 s t (WeightedTensorFamily.matrixBlock a') k).ex F G ≤
      (contract2 s t (WeightedTensorFamily.matrixBlock a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  choose Q _ q hq h using h
  refine ((kernel_pair_mono (WeightedTensorFamily.Reaches.refl2 t) ((WeightedTensorFamily.matrix_block_mono2 h).trans (WeightedTensorFamily.attach_matrixBlock a _ q (N := fun _ => ι)
    (fun _ => Prod.fst) fun i p ω ω' e hω => ⟨e.symm.trans hω, rfl⟩)) k).ex_le F hG).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun z => sum_eq_zero fun _ _ => sum_of_isEmpty _)]
    exact mul_nonneg (WeightedTensor.ex_nonneg ..) (Real.exp_pos _).le
  refine ex_attach_le hG t (WeightedTensorFamily.matrixBlock a) k Prod.fst _ (S := {none}) rfl
    (Option.rec id fun _ _ => Classical.arbitrary ι) ?_ ?_
  · rintro ω x hx _ rfl
    exact not_not.1 (mt WeightedTensorFamily.matrix_block_tensor_zero_of_tag_ne hx)
  · refine (halfPerimeter_le_of_near (Set.toFinite _).isBounded hR ?_).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (Real.pi_le_four.trans (by norm_num)) hR) _)
    rintro _ (hp | ⟨p, rfl⟩)
    · exact ⟨_, hp, (dist_self _).trans_le hR⟩
    · exact ⟨0, ⟨none, rfl, rfl⟩, (dist_zero_right _).trans_le (hq p.1 p.2)⟩
end link

theorem ex_le_of_refines {s G : ℝ} (hG : 0 < G) {b b' : κ → WeightedTensorFamily A} {a a' : ι → WeightedTensorFamily A} (hb : ∀ k, (b' k).IsAttachRefinement (b k))
    (ha : ∀ i, (a' i).IsAttachRefinement (a i)) (m : Matrix κ ι ℚ) : (matrixPair s b' a' m).ex F G ≤ (matrixPair s b a m).ex F G := by
  rw [matrixPair, matrixPair, WeightedTensor.ex_up, WeightedTensor.ex_up]
  refine mul_le_mul_of_nonneg_left ((ex_le_of_attachRefinement hG _ _ _ (WeightedTensorFamily.matrixBlock2 ha)).trans ?_) (Real.exp_pos _).le
  rw [kernel_pair_ex_swap, kernel_pair_ex_swap F G s (WeightedTensorFamily.matrixBlock b)]
  exact ex_le_of_attachRefinement hG _ _ _ (WeightedTensorFamily.matrixBlock2 hb)

theorem ex_le_of_bounded {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → WeightedTensorFamily A} {a a' : ι → WeightedTensorFamily A}
    (hb : ∀ k, (b' k).IsBoundedAttach R (b k)) (ha : ∀ i, (a' i).IsBoundedAttach R (a i)) (m : Matrix κ ι ℚ) :
    (matrixPair s b' a' m).ex F G ≤ (matrixPair s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  rw [matrixPair, matrixPair, WeightedTensor.ex_up, WeightedTensor.ex_up, mul_assoc, add_comm (Real.log _), mul_add, add_div, Real.exp_add,
    ← mul_assoc (WeightedTensor.ex ..)]
  refine mul_le_mul_of_nonneg_left ((ex_matrixBlock_bounded_le hG _ hR ha _).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)) (Real.exp_pos _).le
  rw [kernel_pair_ex_swap, kernel_pair_ex_swap F G s (WeightedTensorFamily.matrixBlock b)]
  exact ex_matrixBlock_bounded_le hG _ hR hb _

variable {I : Finset BinaryIndex} {j : ℕ} {x : PartitionPath BinaryIndex} {E E' : Finset ℝ}

private def breakpointPoint (x : PartitionPath BinaryIndex) (E : Finset ℝ) (ω : BalancedWord I j) : ∀ l, (breakpointConfig I j x E).X l :=
  Option.rec ω fun e => ω.classWord (x e)

private theorem breakpointConfig_delta (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    (breakpointConfig I j x E).HasPointExpansion (fun ω (_ : Unit) => breakpointPoint x E ω) fun _ _ => 1 := fun ω z => by
  rw [Fintype.sum_unique]
  refine (ite_eq_rat_indicator_mul 1).trans (congrArg (ratIndicator · * 1) (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (_ | e)
    exacts [H.1, H.2 e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem breakpointConfig_weight (z) : (breakpointConfig I j x E).totalWeight z = -scaledPathLogCount x I j :=
  (congrArg (· + _) sum_const_zero).trans (zero_add _)

theorem breakpointConfig_mono (h : E ⊆ E') : (breakpointConfig I j x E).Reaches (breakpointConfig I j x E') := by
  refine ((breakpointConfig_delta x E).compare_of_coordinate_dependence (breakpointConfig_delta x E') ?_ fun _ _ => ((breakpointConfig_weight _).trans (breakpointConfig_weight _).symm).le).reaches ?_
  · rintro (_ | e) ω _ ω' _ H
    exacts [H none rfl, H (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem eq_top_of_breakpoints_lt (hx : x.IsFinitelyAdapted) (hE : IsBreakpointSet x E) {t : ℝ} (ht : 0 < t) (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨u, hu⟩ := hx.high
  rcases le_total u t with hut | hut
  · exact top_le_iff.1 (hu.ge.trans (hx.mono hut))
  · exact (hE.2 t u ht hut fun e he => .inl (h e he)).trans hu

theorem exists_bounded_refinement (hx : x.IsFinitelyAdapted) (hE : IsBreakpointSet x E) (hEPrimePos : ∀ e ∈ E', 0 < e) {R : ℝ} (hR : ∀ e ∈ E', e * dyadicScale j ≤ R) :
    ∃ e, (breakpointConfig I j x E').IsBoundedAttach R e ∧ e.IsAttachRefinement (breakpointConfig I j x E) := by
  classical
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let labelMap (t : Q) (ω : BalancedWord I j) : ClassWord I j := ω.classWord (x t.1)
  let q (t : E') : EuclideanPlane := !₂[t * dyadicScale j, 0]
  refine ⟨(breakpointConfig I j x E).attach2 (fun _ => ClassWord I j) labelMap fun t => q t.1, ⟨E', inferInstance, q, fun t => ?_, ?_⟩,
    Q, inferInstance, _, inferInstance, labelMap, _, WeightedTensorFamily.Reaches.refl2 _, fun ⟨t, ht⟩ => ?_⟩
  · have h : 0 ≤ (t : ℝ) * dyadicScale j := mul_nonneg (hEPrimePos t t.2).le (Real.sqrt_nonneg _)
    simpa [q, EuclideanSpace.norm_eq, Real.sqrt_sq h] using hR t t.2
  · refine ((breakpointConfig_delta x E').compare_of_coordinate_dependence (((breakpointConfig_delta x E).point_expansion_of_attach _ _).point_expansion_of_attach _ q) ?_ fun _ _ => le_of_eq ?_).reaches ?_
    · rintro (_ | t) ω _ ω' _ H
      · exact H (.inl (.inl none)) rfl
      by_cases ht : ∃ e ∈ E, (t : ℝ) ≤ e
      · exact H (.inl (.inr ⟨t, ht⟩)) rfl
      · change ω.classWord (x t) = ω'.classWord (x t)
        rw [eq_top_of_breakpoints_lt hx hE (hEPrimePos t t.2) fun e he => lt_of_not_ge fun h => ht ⟨e, he, h⟩]
        exact funext fun i => filter_congr fun _ _ => iff_of_true trivial trivial
    · rw [WeightedTensorFamily.upperStack_extendAssignment, WeightedTensorFamily.upperStack_extendAssignment, breakpointConfig_weight, breakpointConfig_weight]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  ·
    obtain ⟨e, he, hMinimal⟩ := exists_min_image (E.filter ((t : ℝ) ≤ ·)) id (ht.imp fun _ => mem_filter.2)
    obtain ⟨heE, hte⟩ := mem_filter.1 he
    have ht₀ := hEPrimePos t t.2
    have he₀ := hE.1 e heE
    have hxe : x t = x e := hE.2 t e ht₀ hte fun u hu => (lt_or_ge u t).imp_right fun h => hMinimal u (mem_filter.2 ⟨hu, h⟩)
    refine ⟨{none, some ⟨e, heE⟩}, Option.rec (BalancedWord.classWord (x t)) fun _ => id, ?_, fun ω z hz => ?_⟩
    · have hq : q t = ((t : ℝ) / e) • (!₂[e * dyadicScale j, 0] : EuclideanPlane) := by
        ext i
        fin_cases i <;> simp [q]
        field_simp
      refine Set.mem_of_eq_of_mem hq ((convex_convexHull ℝ _).smul_mem_of_zero_mem (subset_convexHull ℝ _ ?_)
        (subset_convexHull ℝ _ ?_) ⟨by positivity, (div_le_one he₀).2 hte⟩)
      exacts [⟨none, .inl rfl, rfl⟩, ⟨some ⟨e, heE⟩, .inr rfl, rfl⟩]
    · obtain ⟨h₁, h₂⟩ := rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul ((ite_eq_rat_indicator_mul 1).symm.trans_ne hz))
      rintro _ (rfl | rfl)
      · exact congrArg (BalancedWord.classWord (x t)) h₁
      · exact (h₂ ⟨e, heE⟩).trans (congrArg ω.classWord hxe.symm)

end AuxiliaryTheory.PlanarValuation
