/- Reading edition
Defines attaching labelled coordinates to configurations and the induced refinement and
bounded attachment relations, proving expectation monotonicity, an exponential loss bound,
and monotonicity of breakpoint configurations in the breakpoint set.
-/

module

public import P.Auxiliary.B.BreakpointConfigsAndProductUltrafiltersPart2
public import P.Auxiliary.C.CompatibilityRadiusReachesRelationPart2
import P.Auxiliary.A.AttachedCopiesExpectationBoundsPart2
import P.Auxiliary.F.FiniteCompatibilityExpansionsPart2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

open Classical in
def Compatibility.attach2 (e : Compatibility A) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (component2 : ∀ p, A → M p)
    (q : Q → EuclideanPlane) : Compatibility A where
  L := e.L ⊕ Q
  X := Sum.rec e.X M
  coordinateInstance := Sum.rec e.coordinateInstance inferInstance
  T ω z := if ∀ p, z (.inr p) = component2 p ω then e.T ω fun l => z (.inl l) else 0
  d := Sum.elim e.d q
  wt := Sum.rec e.wt fun _ _ => 0
  w0 := e.w0

def Compatibility.IsAttachRefinement (e' e : Compatibility A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : Q → Type) (_ : ∀ p, Fintype (M p)) (component2 : ∀ p, A → M p)
      (q : Q → EuclideanPlane),
    e'.Reaches (e.attach2 M component2 q) ∧ ∀ p, ∃ (S : Set e.L) (r : ∀ l, e.X l → M p), q p ∈ convexHull ℝ
        (e.d '' S) ∧
      ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = component2 p ω

def Compatibility.IsBoundedAttach (R : ℝ) (e' e : Compatibility A) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (q : Q → EuclideanPlane), (∀ p, ‖q p‖ ≤ R) ∧ e'.Reaches (e.attach2 (fun _ => Unit)
      (fun _ _ => ()) q)

namespace Compatibility
section tell
variable {A B : Type} {Q : Type} [Fintype Q] {M : Q → Type} [∀ p, Fintype (M p)]

private theorem attach_T (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω z) :
    (e.attach2 M component2 q).T ω z = ratIndicator (∀ p, z (.inr p) = component2 p ω) * e.T ω fun l => z (.inl l) :=
  ite_eq_rat_indicator_mul _

private theorem attach_weight (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (z) :
    (e.attach2 M component2 q).UpperStack z = e.UpperStack fun l => z (.inl l) := by
  show ∑ l : e.L ⊕ Q, _ + _ = _
  rw [Fintype.sum_sum_type]
  simp [UpperStack, Compatibility.attach2]

private def extend_compatible_assignment (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω : A) (y : ∀ l, e.X l) :
    ∀ l, (e.attach2 M component2 q).X l := Sum.rec y fun p => component2 p ω

private theorem upperStack_extendAssignment (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (ω y) :
    (e.attach2 M component2 q).UpperStack (extend_compatible_assignment e component2 q ω y) = e.UpperStack y :=
  attach_weight e component2 q _

private theorem HasPointExpansion.attach2 {P : A → Type} [∀ ω, Fintype (P ω)] {e : Compatibility A} {n c} (h : e.HasPointExpansion
    (P := P) n c)
    (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) :
    (e.attach2 M component2 q).HasPointExpansion (fun ω y => extend_compatible_assignment e component2 q ω (n ω y)) c := by
  intro ω z
  refine (attach_T e component2 q ω z).trans ((congrArg _ (h ω _)).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, ← rat_indicator_and]
  congr 1
  refine congrArg ratIndicator (propext ⟨fun ⟨h₁, h₂⟩ => funext fun l => ?_, ?_⟩)
  · rcases l with l | p'
    exacts [congrFun h₂ l, h₁ p']
  · rintro rfl
    exact ⟨fun _ => rfl, rfl⟩

private theorem reduces_attach (e : Compatibility A) (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) : e.Reaches (e.attach2 M component2 q) :=
  ((HasPointExpansion.self e).compare_of_coordinate_dependence ((HasPointExpansion.self e).attach2 component2 q) (fun l _ _ _ _ h => h (.inl l) rfl)
    fun ω y => (upperStack_extendAssignment e component2 q ω y).ge).commutant_bound_of_pow_sub fun l => .inr ⟨.inl l, rfl⟩

private theorem attach_mul {Q' : Type} [Fintype Q'] {M' : Q' → Type} [∀ p, Fintype (M' p)]
    (e : Compatibility A) (f : Compatibility B)
    (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane) (rightLabels : ∀ p, B → M' p) (q' : Q' → EuclideanPlane) {N : Q ⊕ Q' → Type}
        {_ : ∀ p, Fintype (N p)}
    (lb : ∀ p, A × B → N p) (h : ∀ p ω ω', lb (.inl p) ω = lb (.inl p) ω' → component2 p ω.1 = component2 p ω'.1)
    (h' : ∀ p ω ω', lb (.inr p) ω = lb (.inr p) ω' → rightLabels p ω.2 = rightLabels p ω'.2) :
    ((e.attach2 M component2 q).mul (f.attach2 M' rightLabels q')).Reaches ((e.mul f).attach2 N lb (Sum.elim q q')) := by
  refine ((((HasPointExpansion.self e).attach2 component2 q).mul ((HasPointExpansion.self f).attach2 rightLabels q')).compare_of_coordinate_dependence
    (((HasPointExpansion.self e).mul (HasPointExpansion.self f)).attach2 lb _) ?_ fun ω y => le_of_eq ?_).commutant_bound_of_pow_sub ?_
  · rintro ((l | p) | (l | p)) ω y ω' y' hd
    exacts [hd (.inl (.inl l)) rfl, h p ω ω' (hd (.inr (.inl p)) rfl), hd (.inl (.inr l)) rfl,
      h' p ω ω' (hd (.inr (.inr p)) rfl)]
  · simp only [upper_stack_join, upperStack_extendAssignment]
  · rintro ((l | p) | (l | p))
    exacts [.inr ⟨.inl (.inl l), rfl⟩, .inr ⟨.inr (.inl p), rfl⟩, .inr ⟨.inl (.inr l), rfl⟩,
      .inr ⟨.inr (.inr p), rfl⟩]

private theorem attach_matrixBlock (a : ι → Compatibility A) {Q : ι → Type} [∀ i, Fintype (Q i)]
    {M : ∀ i, Q i → Type}
    [∀ i p, Fintype (M i p)] (component2 : ∀ i p, A → M i p) (q : ∀ i, Q i → EuclideanPlane) {N : (Σ i, Q i) → Type}
    [∀ p, Fintype (N p)] (lb : ∀ p, ι × A → N p)
    (h : ∀ i p ω ω', lb ⟨i, p⟩ ω = lb ⟨i, p⟩ ω' → ω.1 = i → ω'.1 = i ∧ component2 i p ω.2 = component2 i p ω'.2) :
    (matrixBlock fun i => (a i).attach2 (M i) (component2 i) (q i)).Reaches ((matrixBlock a).attach2 N lb fun p => q p.1 p.2) := by
  refine ((HasPointExpansion.matrixBlock fun i => (HasPointExpansion.self (a i)).attach2 (component2 i) (q i)).compare_of_coordinate_dependence
    ((HasPointExpansion.matrixBlock fun i => HasPointExpansion.self (a i)).attach2 lb _) ?_ fun ω y => le_of_eq ?_).commutant_bound_of_pow_sub ?_
  · let T i := (a i).attach2 (M i) (component2 i) (q i)
    rintro (_ | ⟨j, l | p⟩) ⟨i, ω⟩ y ⟨i', ω'⟩ y' hd
    · exact hd (.inl none) rfl
    · have key i y ω : copyIndex T i (extend_compatible_assignment (a i) (component2 i) (q i) ω y) (some ⟨j, .inl l⟩) = copyIndex a i y (some
        ⟨j, l⟩) := by
        by_cases hj : j = i
        · subst hj
          exact (copy_index_same (a := T) _ (.inl l : (T j).L)).trans (copy_index_same _ l).symm
        · exact (copy_index_ne (a := T) _ hj (.inl l : (T j).L)).trans (copy_index_ne _ hj l).symm
      exact (key i y ω).trans ((hd (.inl (some ⟨j, l⟩)) rfl).trans (key i' y' ω').symm)
    · have he := hd (.inr ⟨j, p⟩) rfl
      by_cases hj : j = i
      · subst hj
        obtain ⟨rfl, h₂⟩ := h j p (j, ω) (i', ω') he rfl
        exact (copy_index_same (a := T) _ (.inr p : (T _).L)).trans ((congrArg some h₂).trans
          (copy_index_same (a := T) (extend_compatible_assignment (a _) (component2 _) (q _) _ y') (.inr p : (T _).L)).symm)
      · by_cases hj' : j = i'
        · exact absurd (h j p (i', ω') (i, ω) he.symm hj'.symm).1 (Ne.symm hj)
        · exact (copy_index_ne (a := T) _ hj (.inr p : (T j).L)).trans (copy_index_ne (a := T) _ hj' (.inr p :
            (T j).L)).symm
  · simp only [upper_stack_copy_index, upperStack_extendAssignment]
  · rintro (_ | ⟨j, l | p⟩)
    exacts [.inl rfl, .inr ⟨.inl (some ⟨j, l⟩), rfl⟩, .inr ⟨.inr ⟨j, p⟩, rfl⟩]

private theorem exists_joint_readout (e : Compatibility A) {N : Type} [Nonempty N] (component2 : A → N) (S : Set e.L)
    (h : ∀ l ∈ S, ∃ r : e.X l → N, ∀ ω x, e.T ω x ≠ 0 → r (x l) = component2 ω) :
    ∃ r : ∀ l, e.X l → N, ∀ ω x, e.T ω x ≠ 0 → ∀ l ∈ S, r l (x l) = component2 ω := by
  choose! r hr using h
  exact ⟨r, fun ω x hx l hl => hr l hl ω x hx⟩
end tell
end Compatibility

section
theorem Compatibility.Reaches.toAttachRefinement {e e' : Compatibility A} (h : e'.Reaches e) : e'.IsAttachRefinement e :=
  ⟨Empty, _, fun _ => Unit, _, fun _ _ => (), Empty.elim, h.trans (Compatibility.reduces_attach e _ _), nofun⟩
theorem Compatibility.Reaches.toBoundedAttach {e e' : Compatibility A} (h : e'.Reaches e) (R : ℝ) : e'.IsBoundedAttach R e :=
  ⟨Empty, _, Empty.elim, nofun, h.trans (Compatibility.reduces_attach e _ _)⟩
theorem Compatibility.IsAttachRefinement.up {e e' : Compatibility A} (h : e'.IsAttachRefinement e) (c : ℝ) : (e'.up c).IsAttachRefinement (e.up c) :=
  let ⟨Q, _, M, _, component2, q, hi, hp⟩ := h
  ⟨Q, _, M, _, component2, q, hi.up le_rfl, hp⟩
theorem Compatibility.IsBoundedAttach.up {R : ℝ} {e e' : Compatibility A} (h : e'.IsBoundedAttach R e) (c : ℝ) : (e'.up c).IsBoundedAttach R
    (e.up c) :=
  let ⟨Q, _, q, hq, hi⟩ := h
  ⟨Q, _, q, hq, hi.up le_rfl⟩
theorem Compatibility.IsAttachRefinement.mul {e e' : Compatibility A} {f f' : Compatibility B} (h : e'.IsAttachRefinement e) (h' : f'.IsAttachRefinement f) :
    (e'.mul f').IsAttachRefinement (e.mul f) := by
  obtain ⟨Q, _, M, _, component2, q, hi, hp⟩ := h
  obtain ⟨Q', _, M', _, rightLabels, q', hi', hp'⟩ := h'
  let lb : ∀ p : Q ⊕ Q', A × B → Sum.elim (fun p => Option (M p)) (fun p => Option (M' p)) p :=
    fun p => match p with
    | .inl p => fun ω => some (component2 p ω.1)
    | .inr p => fun ω => some (rightLabels p ω.2)
  refine ⟨Q ⊕ Q', _, _, fun p => by cases p <;> exact inferInstanceAs (Fintype (Option _)), lb,
    Sum.elim q q',
    (hi.mul hi').trans (Compatibility.attach_mul e f component2 q rightLabels q' lb (fun _ _ _ h => Option.some.inj h)
      fun _ _ _ h => Option.some.inj h), ?_⟩
  rintro (p | p)
  · obtain ⟨S, r, hq, hr⟩ := hp p
    refine ⟨Sum.inl '' S, fun l => match l with
        | .inl l => fun x => some (r l x)
        | .inr _ => fun _ => none,
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.1 _ (left_ne_zero_of_mul hx) l hl)
  · obtain ⟨S, r, hq, hr⟩ := hp' p
    refine ⟨Sum.inr '' S, fun l => match l with
        | .inl _ => fun _ => none
        | .inr l => fun x => some (r l x),
      by convert hq using 2 <;> first | exact Set.image_image _ _ _ | rfl, ?_⟩
    rintro ω x hx _ ⟨l, hl, rfl⟩
    exact congrArg some (hr ω.2 _ (right_ne_zero_of_mul hx) l hl)
theorem Compatibility.IsBoundedAttach.mul {R : ℝ} {e e' : Compatibility A} {f f' : Compatibility B} (h : e'.IsBoundedAttach R e)
    (h' : f'.IsBoundedAttach R f) :
    (e'.mul f').IsBoundedAttach R (e.mul f) := by
  obtain ⟨Q, _, q, hq, hi⟩ := h
  obtain ⟨Q', _, q', hq', hi'⟩ := h'
  exact ⟨Q ⊕ Q', _, Sum.elim q q', Sum.rec hq hq', (hi.mul hi').trans
    (Compatibility.attach_mul e f _ q _ q' (N := fun _ => Unit) (fun _ _ => ())
        (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl)⟩

open Classical in
private theorem Compatibility.matrixBlock2 {a a' : ι → Compatibility A} (h : ∀ i, (a' i).IsAttachRefinement (a i)) : (matrixBlock a').IsAttachRefinement
    (matrixBlock a) := by
  choose Q hFixedSmul M hSmulFixed component2 q hi hp using h
  let lb : ∀ p : Σ i, Q i, ι × A → Option (M p.1 p.2) :=
    fun p ω => if ω.1 = p.1 then some (component2 p.1 p.2 ω.2) else none
  refine ⟨Σ i, Q i, inferInstance, _, inferInstance, lb, fun p => q p.1 p.2,
    (Compatibility.matrix_block_mono2 hi).trans (Compatibility.attach_matrixBlock a component2 q lb fun i p ω ω' he hω => ?_), ?_⟩
  · by_cases h' : ω'.1 = i <;> simp_all [lb]
  rintro ⟨i, p⟩
  obtain ⟨S, r, hq, hr⟩ := hp i p
  obtain ⟨r', hr'⟩ := Compatibility.exists_joint_readout (matrixBlock a) (lb ⟨i, p⟩) ((fun l => some ⟨i, l⟩) '' S) <| by
    rintro _ ⟨l, hl, rfl⟩
    refine ⟨fun o => o.map (r l), ?_⟩
    rintro ⟨j, ω⟩ x hx
    obtain ⟨y, rfl⟩ := Compatibility.exists_copy_index_of_tensor_ne_zero hx
    by_cases hj : j = i
    · subst hj
      simp only [lb, ite_true, Compatibility.copy_index_same]
      exact congrArg some (hr ω y (by rwa [Compatibility.matrix_block_tensor_copy_index] at hx) l hl)
    · simp [lb, hj, Compatibility.copy_index_ne _ (Ne.symm hj)]
  exact ⟨_, r', by convert hq using 2; exact Set.image_image _ _ _, hr'⟩
end

private theorem contract_ex_eq_zero_of_isEmpty [IsEmpty A] (s G : ℝ) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ) :
    (contract2 s t u k).ex F G = 0 :=
  WeightedTensor.ex_eq_zero_of_tensor_eq_zero F G (funext fun _ => by simp [contract2])

section link
variable {F} {s G : ℝ} (hG : 0 < G) (t : Compatibility B) (u : Compatibility A) (k : B → A → ℚ)
include hG

private theorem ex_attach_le {M Q : Type} [Fintype M] [Fintype Q] (component2 : A → M) (q : Q → EuclideanPlane)
    {S : Set u.L}
    {l₀ : u.L} (h₀ : l₀ ∈ S) (r : ∀ l, u.X l → M) (hr : ∀ ω x, u.T ω x ≠ 0 → ∀ l ∈ S, r l
        (x l) = component2 ω) {δ : ℝ}
    (hδ : halfSupportIntegral2 (u.d '' S ∪ Set.range q) ≤ halfSupportIntegral2 (u.d '' S) + δ) :
    (contract2 s t (u.attach2 (fun _ => M) (fun _ => component2) q) k).ex F G ≤
      (contract2 s t u k).ex F G * Real.exp (δ * Real.log (Fintype.card M) / G) := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨wordInput⟩⟩
  · rw [contract_ex_eq_zero_of_isEmpty]
    exact mul_nonneg (WeightedTensor.ex_nonneg F G _) (Real.exp_pos _).le
  set a := contract2 s t u k
  let S' : Finset a.V := Finset.univ.filter fun v => ∃ l ∈ S, v = .inr l
  let c : ∀ v, a.X v → M := fun v => match v with
    | .inl _ => fun _ => component2 wordInput
    | .inr l => r l
  have hc : a.LabelsAgreeOnSupport S' c := fun x hx => by
    obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
    have key v (hWitness : v ∈ S') : c v (x v) = component2 α := by
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 hWitness).2
      exact hr α _ (right_ne_zero_of_mul hα) l hl
    exact fun v hWitness w hw => (key v hWitness).trans (key w hw).symm
  have hReaches : (contract2 s t (u.attach2 (fun _ => M) (fun _ => component2) q) k).Reaches (a.diagonalColorTensor (.inr l₀) (c
      (.inr l₀)) q) := by
    refine WeightedTensor.Reaches.of_local_factorization (fun v => match v with
        | .inl (.inl l) => .inl l | .inl (.inr l) => .inr (.inl l) | .inr p => .inr (.inr p))
      (by rintro ((l | l) | p) <;> rfl) (fun _ _ => 1)
      (fun v => match v with
        | .inl (.inl _) => id | .inl (.inr _) => id | .inr _ => id) (fun z => ?_)
      fun z _ => le_of_eq ?_
    · simp only [WeightedTensor.diagonalColorTensor, a, contract2, Compatibility.attach2, id, Finset.prod_const_one, one_mul, ite_eq_rat_indicator_mul,
        Finset.mul_sum]
      have key (P P' : Prop) (b Y : ℚ) (h : Y ≠ 0 → (P ↔ P')) :
          b * (ratIndicator P * Y) = ratIndicator P' * (b * Y) := by
        by_cases hY : Y = 0
        · simp [hY]
        · rw [propext (h hY)]; ring
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => key _ _ _ _ fun hu =>
          ?_
      have := hr α _ hu l₀ h₀
      exact ⟨fun h p => (h p).trans this.symm, fun h p => (h p).trans this⟩
    · refine ((kernel_pair_upper_stack s t _ k z).trans (congrArg _ (Compatibility.attach_weight u _ q _))).trans ?_
      refine Eq.trans ?_ (WeightedTensor.upper_stack_attach_copies a (.inr l₀) (c (.inr l₀)) q _).symm
      exact Eq.symm (kernel_pair_upper_stack s t u k _)
  have hrange : Set.range (fun v : S' => a.y v) = u.d '' S := by
    ext
    constructor
    · rintro ⟨⟨v, hWitness⟩, rfl⟩
      obtain ⟨l, hl, rfl⟩ := (Finset.mem_filter.1 hWitness).2
      exact ⟨l, hl, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨⟨.inr l, Finset.mem_filter.2 ⟨Finset.mem_univ _, l, hl, rfl⟩⟩, rfl⟩
  refine (WeightedTensor.Reaches.ex_le F hReaches hG).trans ((WeightedTensor.ex_copy_label_le F a S' c hc
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, l₀, h₀, rfl⟩) q hG).trans ?_)
  gcongr
  · exact WeightedTensor.ex_nonneg F G a
  rw [halfSupport_eq_halfPerimeter, halfSupport_eq_halfPerimeter, Set.Sum.elim_range, hrange]
  linarith

private theorem ex_le_of_attachRefinement {u' : Compatibility A} (h : u'.IsAttachRefinement u) : (contract2 s t u' k).ex F G ≤
    (contract2 s t u k).ex F G := by
  classical
  rcases isEmpty_or_nonempty A with hA | ⟨⟨wordInput⟩⟩
  · rw [contract_ex_eq_zero_of_isEmpty]
    exact WeightedTensor.ex_nonneg F G _
  obtain ⟨Q, _, M, _, component2, q, hi, hp⟩ := h
  refine (WeightedTensor.Reaches.ex_le F (kernel_pair_mono (Compatibility.Reaches.refl2 t) hi k) hG).trans ?_
  let stepPiecewise : Finset Q → ∀ p, A → M p := fun D => D.piecewise component2 fun p _ => component2 p wordInput
  suffices ∀ D, (contract2 s t (u.attach2 M (stepPiecewise D) q) k).ex F G ≤ (contract2 s t u k).ex F G by
    simpa [stepPiecewise] using this Finset.univ
  intro D
  induction D using Finset.induction_on with
  | empty =>
    refine WeightedTensor.Reaches.ex_le F (WeightedTensor.ForwardStep.commutant_bound_of_pow_sub (kernel_pair_forward_of_loc (Compatibility.Loc.refl2 t) ?_ k)) hG
    refine ((Compatibility.HasPointExpansion.self u).attach2 _ q).compare_of_coordinate_dependence (Compatibility.HasPointExpansion.self u) (fun l ω y ω' y' hd => ?_)
      fun ω y => (Compatibility.upperStack_extendAssignment u _ q ω y).le
    rcases l with l | p
    · exact hd l rfl
    · show stepPiecewise ∅ p ω = stepPiecewise ∅ p ω'
      simp [stepPiecewise]
  | @insert p D hpAux ih =>
    obtain ⟨S, r, hq, hr⟩ := hp p
    obtain ⟨l₀, h₀⟩ := (convexHull_nonempty_iff.1 ⟨_, hq⟩).of_image
    have : Nonempty (M p) := ⟨component2 p wordInput⟩
    obtain ⟨r', hr'⟩ := Compatibility.exists_joint_readout (u.attach2 M (stepPiecewise D) q) (component2 p) (Sum.inl '' S) <| by
      rintro _ ⟨l, hl, rfl⟩
      exact ⟨r l, fun ω x hx => hr ω (fun l => x (.inl l))
        (fun h0 => hx ((Compatibility.attach_T u _ q ω x).trans (by rw [h0, mul_zero]))) l hl⟩
    have hK : Bornology.IsBounded (u.d '' S) := (S.toFinite.image _).isBounded
    have hδ : halfSupportIntegral2 (u.d '' S ∪ Set.range fun _ : Unit => q p) ≤ halfSupportIntegral2 (u.d '' S) + 0 := by
      rw [add_zero, ← halfPerimeter_convexHull hK]
      exact halfPerimeter_mono (Set.union_subset (subset_convexHull ℝ _) (Set.range_subset_iff.2 fun _ => hq))
        (isBounded_convexHull.2 hK)
    have step := ex_attach_le (F := F) (s := s) hG t (u.attach2 M (stepPiecewise D) q) k (component2 p)
        (fun _ : Unit => q p) (S := Sum.inl '' S)
      ⟨l₀, h₀, rfl⟩ r' hr' (δ := 0) (by convert hδ using 4 <;> exact Set.image_image _ _ _)
    simp only [zero_mul, zero_div, Real.exp_zero, mul_one] at step
    refine (WeightedTensor.Reaches.ex_le F (WeightedTensor.ForwardStep.commutant_bound_of_pow_sub (kernel_pair_forward_of_loc (Compatibility.Loc.refl2 t) ?_ k)) hG).trans (step.trans ih)
    refine ((Compatibility.HasPointExpansion.self u).attach2 _ q).compare_of_coordinate_dependence (((Compatibility.HasPointExpansion.self u).attach2 _ q).attach2 _ _)
      (fun l ω y ω' y' hd => ?_) fun ω y => le_of_eq (by simp only [Compatibility.upperStack_extendAssignment])
    rcases l with l | p'
    · exact hd (.inl (.inl l)) rfl
    · show stepPiecewise (insert p D) p' ω = stepPiecewise (insert p D) p' ω'
      by_cases hp' : p' = p
      · subst hp'
        have h₁ : component2 p' ω = component2 p' ω' := hd (.inr ()) rfl
        simpa [stepPiecewise] using h₁
      · have h₁ : stepPiecewise D p' ω = stepPiecewise D p' ω' := hd (.inl (.inr p')) rfl
        simpa [stepPiecewise, Finset.piecewise, hp'] using h₁

private theorem ex_matrixBlock_bounded_le {R : ℝ} (hR : 0 ≤ R) {a a' : ι → Compatibility A} (h : ∀ i, (a' i).IsBoundedAttach R
    (a i))
    (k : B → ι × A → ℚ) : (contract2 s t (Compatibility.matrixBlock a') k).ex F G ≤
      (contract2 s t (Compatibility.matrixBlock a) k).ex F G * Real.exp (7 * R * Real.log (Fintype.card ι) / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [contract_ex_eq_zero_of_isEmpty]
    exact mul_nonneg (WeightedTensor.ex_nonneg F G _) (Real.exp_pos _).le
  choose Q hFixedSmul q hq hi using h
  have hReaches : (Compatibility.matrixBlock a').Reaches
      ((Compatibility.matrixBlock a).attach2 (fun _ : (Σ i, Q i) => ι) (fun _ => Prod.fst) fun p => q p.1 p.2) :=
    (Compatibility.matrix_block_mono2 hi).trans (Compatibility.attach_matrixBlock a (M := fun _ _ => Unit) (fun _ _ _ => ()) q
        (fun _ => Prod.fst)
      fun _ _ _ _ he hω => ⟨he.symm.trans hω, rfl⟩)
  refine (WeightedTensor.Reaches.ex_le F (kernel_pair_mono (Compatibility.Reaches.refl2 t) hReaches k) hG).trans ?_
  let r : ∀ o, (Compatibility.matrixBlock a).X o → ι := fun o => match o with
    | none => id
    | some _ => fun _ => i₀
  refine ex_attach_le hG t (Compatibility.matrixBlock a) k Prod.fst _ (Set.mem_singleton none) r
    (fun ω x hx o ho => by
      rw [Set.mem_singleton_iff.1 ho]; exact not_not.1 fun hNonzero => hx (Compatibility.matrix_block_tensor_zero_of_tag_ne hNonzero)) ?_
  have key : halfSupportIntegral2 ({0} ∪ Set.range fun p : (Σ i, Q i) => q p.1 p.2) ≤ halfSupportIntegral2 ({0} : Set EuclideanPlane) + 7 * R := by
    rw [halfPerimeter_singleton, zero_add]
    refine (halfPerimeter_le_of_near (K' := {(0 : EuclideanPlane)}) Bornology.isBounded_singleton hR
      fun p hp => ⟨0, rfl, ?_⟩).trans ?_
    · rcases hp with rfl | ⟨⟨i, p⟩, rfl⟩ <;> simp [hR, hq]
    · rw [halfPerimeter_singleton, zero_add]
      nlinarith [Real.pi_le_four]
  convert key using 3 <;> exact Set.image_singleton
end link

theorem ex_le_of_refines {s G : ℝ} (hG : 0 < G) {b b' : κ → Compatibility A} {a a' : ι → Compatibility A} (hb : ∀ k,
    (b' k).IsAttachRefinement (b k))
    (ha : ∀ i, (a' i).IsAttachRefinement (a i)) (m : Matrix κ ι ℚ) : (matrixPair s b' a' m).ex F G ≤
        (matrixPair s b a m).ex F G := by
  unfold matrixPair
  rw [WeightedTensor.ex_up, WeightedTensor.ex_up]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (ex_le_of_attachRefinement hG _ _ _ (Compatibility.matrixBlock2 ha)).trans ?_
  rw [kernel_pair_ex_swap F G s, kernel_pair_ex_swap F G s (Compatibility.matrixBlock b)]
  exact ex_le_of_attachRefinement hG _ _ _ (Compatibility.matrixBlock2 hb)

theorem ex_le_of_bounded {s G R : ℝ} (hG : 0 < G) (hR : 0 ≤ R) {b b' : κ → Compatibility A} {a a' : ι → Compatibility A}
    (hb : ∀ k, (b' k).IsBoundedAttach R (b k)) (ha : ∀ i, (a' i).IsBoundedAttach R (a i)) (m : Matrix κ ι ℚ) :
    (matrixPair s b' a' m).ex F G ≤ (matrixPair s b a m).ex F G *
      Real.exp (7 * R * (Real.log (Fintype.card ι) + Real.log (Fintype.card κ)) / G) := by
  unfold matrixPair
  rw [WeightedTensor.ex_up, WeightedTensor.ex_up, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [mul_add, add_div, Real.exp_add]
  refine (ex_matrixBlock_bounded_le hG _ hR ha _).trans ?_
  rw [kernel_pair_ex_swap F G s, kernel_pair_ex_swap F G s (Compatibility.matrixBlock b), mul_comm (Real.exp _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ex_matrixBlock_bounded_le hG _ hR hb _) (Real.exp_pos _).le

variable {I : Finset BinaryIndex} {j : ℕ} {x : PartitionPath BinaryIndex} {E E' : Finset ℝ}

private def breakpointPoint (x : PartitionPath BinaryIndex) (E : Finset ℝ) (ω : CMFieldProperties2 I j) : ∀ l, (breakpointConfig I j x E).X l :=
  Option.rec ω fun e => ω.component2 (x e)

private theorem breakpointConfig_delta (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    (breakpointConfig I j x E).HasPointExpansion (fun ω (_ : Unit) => breakpointPoint x E ω) fun _ _ => 1 := by
  intro ω z
  rw [Fintype.sum_unique, mul_one]
  refine (ite_eq_rat_indicator_mul 1).trans ((mul_one _).trans (congrArg ratIndicator (propext ⟨fun
      ⟨h₁, h₂⟩ => funext fun o => ?_, ?_⟩)))
  · rcases o with _ | e
    exacts [h₁, h₂ e]
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

private theorem breakpointConfig_weight (z) : (breakpointConfig I j x E).UpperStack z = -scaledPathLogCount x I j := by
  simp [Compatibility.UpperStack, breakpointConfig]

theorem breakpointConfig_mono (h : E ⊆ E') : (breakpointConfig I j x E).Reaches (breakpointConfig I j x E') := by
  refine ((breakpointConfig_delta x E).compare_of_coordinate_dependence (breakpointConfig_delta x E') ?_ fun _ _ => (breakpointConfig_weight _).trans_le
      (breakpointConfig_weight _).ge).commutant_bound_of_pow_sub ?_
  · rintro (_ | e) ω _ ω' _ hd
    exacts [hd none rfl, hd (some ⟨e, h e.2⟩) rfl]
  · rintro (_ | e)
    exacts [.inl rfl, .inr ⟨some ⟨e, h e.2⟩, rfl⟩]

private theorem eq_top_of_breakpoints_lt (hx : x.IsFinitelyAdapted) (hE : IsBreakpointSet x E) {t : ℝ} (ht : 0 < t)
    (h : ∀ e ∈ E, e < t) :
    x t = ⊤ := by
  obtain ⟨_, hI⟩ := hx
  obtain ⟨T, hT⟩ := hI.high
  rcases le_total t T with h₁ | h₁
  · exact (hE.2 t T ht h₁ fun e he => .inl (h e he)).trans hT
  · exact top_le_iff.1 (hT ▸ hI.mono h₁)

theorem exists_bounded_refinement (hx : x.IsFinitelyAdapted) (hE : IsBreakpointSet x E) (hEPrimePos : ∀ e ∈ E', 0 < e) {R : ℝ}
    (hR : ∀ e ∈ E', e * dyadicScale j ≤ R) :
    ∃ e, (breakpointConfig I j x E').IsBoundedAttach R e ∧ e.IsAttachRefinement (breakpointConfig I j x E) := by
  let Q := {t : E' // ∃ e ∈ E, (t : ℝ) ≤ e}
  let _ : Fintype Q := Fintype.ofFinite Q
  let pl : ℝ → EuclideanPlane := fun t => !₂[t * dyadicScale j, 0]
  have hw : 0 ≤ dyadicScale j := Real.sqrt_nonneg _
  refine ⟨(breakpointConfig I j x E).attach2 (fun _ : Q => ClassWord I j) (fun t ω => ω.component2 (x t.1)) fun t => pl t.1,
    ⟨E', inferInstance, fun t => pl t, fun t => ?_, ?_⟩, Q, inferInstance, _, inferInstance, _, _,
        Compatibility.Reaches.refl2 _, ?_⟩
  · have ht := (hEPrimePos t t.2).le
    simpa [pl, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs, abs_of_nonneg ht,
      abs_of_nonneg hw] using hR t t.2
  · refine (((breakpointConfig_delta x E').compare_of_coordinate_dependence (((breakpointConfig_delta x E).attach2 _ _).attach2 _ _) ?_
      fun ω _ => le_of_eq (by simp only [Compatibility.upperStack_extendAssignment, breakpointConfig_weight])).commutant_bound_of_pow_sub ?_)
    · rintro (_ | ⟨t, ht⟩) ω _ ω' _ hd
      · exact hd (.inl (.inl none)) rfl
      · by_cases hb : ∃ e ∈ E, t ≤ e
        · exact hd (.inl (.inr ⟨⟨t, ht⟩, hb⟩)) rfl
        · push Not at hb
          show ω.component2 (x t) = ω'.component2 (x t)
          rw [eq_top_of_breakpoints_lt hx hE (hEPrimePos t ht) hb]
          funext i
          simp [CMFieldProperties2.component2, weightLevelSet]
    · rintro (_ | t)
      exacts [.inl rfl, .inr ⟨.inr t, rfl⟩]
  · rintro ⟨⟨t, ht⟩, hb⟩
    have hNonzero : (E.filter fun e => t ≤ e).Nonempty :=
      let ⟨e, he, hte⟩ := hb
      ⟨e, Finset.mem_filter.2 ⟨he, hte⟩⟩
    obtain ⟨he₀, heFilter⟩ := Finset.mem_filter.1 (Finset.min'_mem _ hNonzero)
    set e₀ := (E.filter fun e => t ≤ e).min' hNonzero
    have htPos : 0 < t := hEPrimePos t ht
    have hxe : x t = x e₀ := hE.2 t e₀ htPos heFilter fun e he =>
      (lt_or_ge e t).imp_right fun hte => Finset.min'_le _ e (Finset.mem_filter.2 ⟨he, hte⟩)
    refine ⟨{none, some ⟨e₀, he₀⟩}, fun o => match o with
      | none => fun ω => ω.component2 (x t)
      | some _ => id, ?_, ?_⟩
    · have hs := subset_convexHull ℝ ((breakpointConfig I j x E).d '' {none, some ⟨e₀, he₀⟩})
      convert (convex_convexHull ℝ _).smul_mem_of_zero_mem (hs ⟨none, Or.inl rfl, rfl⟩)
        (hs ⟨some ⟨e₀, he₀⟩, Or.inr rfl, rfl⟩)
        ⟨div_nonneg htPos.le (htPos.trans_le heFilter).le, div_le_one_of_le₀ heFilter
            (htPos.trans_le heFilter).le⟩ using 1
      ext i
      fin_cases i <;> simp [pl, breakpointConfig]
      rw [div_mul_eq_mul_div, eq_div_iff (htPos.trans_le heFilter).ne']
      ring
    · rintro ω z hz o (rfl | rfl) <;> simp_all [breakpointConfig]

end AuxiliaryTheory.PlanarValuation
