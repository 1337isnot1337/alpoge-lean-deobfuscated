/- Reading edition
A forward step is inclusion of nonzero directions together with a local kernel respecting the
weight order. Proves criteria for such kernels and closure under linear combinations,
reindexing, ordered shifts, reflection, nonnegative scaling and products. Lifts reachability.
-/

module

public import P.Auxiliary.L.LocalKernelFactorizationAndForwardSteps

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.WeightedTensorFamily
variable {A B : Type}

def Loc (e e' : WeightedTensorFamily A) : Prop :=
  ∃ K ∈ localKernelMonoid e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.totalWeight x ≤ e'.totalWeight x'

def DirectionsIncluded (e : WeightedTensorFamily A) (e' : WeightedTensorFamily B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem forward_step_iff_directions_and_loc {e e' : WeightedTensorFamily A} : e.ForwardStep e' ↔ e.DirectionsIncluded e' ∧ e.Loc e' :=
  and_congr_right fun _ => exists_factors_iff_exists_kernel e.T e'.T fun x x' => e.totalWeight x ≤ e'.totalWeight x'

theorem Loc.reaches {e e' : WeightedTensorFamily A} (h : e.Loc e') (h' : e.DirectionsIncluded e') : e.Reaches e' :=
  Relation.ReflTransGen.single (forward_step_iff_directions_and_loc.2 ⟨h', h⟩)

theorem Loc.of_weighted_pullback {e e' : WeightedTensorFamily A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l') (f : (∀ l, e.X l) → ℚ)
    (hf : (fun x _ => f x) ∈ localKernelMonoid e.X e'.X e.d e'.d) (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.totalWeight x ≤ e'.totalWeight (ψ x)) : e.Loc e' := by
  refine ⟨fun x x' => f x * ratIndicator (x' = ψ x), mul_mem_local_kernel_monoid hf (indicator_mem_of_local_forall e'.d (fun l x x' => x' l = ψ x l)
    (fun l _ _ _ _ h h' => by simp only [hψ l _ _ h, h' l rfl]) fun _ _ => funext_iff), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · simp only [hT, mul_assoc, ← mul_sum, sum_indicator_eq_mul2]
  · obtain ⟨hLeftNeZero, hx⟩ := mul_ne_zero_iff.1 h'
    obtain rfl : x' = ψ x := rat_indicator_ne_zero_iff.1 hx
    exact hw ω x (hT ω x ▸ mul_ne_zero hLeftNeZero h)

theorem Loc.of_finite_expansion {e e' : WeightedTensorFamily A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ) (hT' : ∀ ω x', e'.T ω x' = ∑ p, ratIndicator (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ localKernelMonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.totalWeight x ≤ e'.totalWeight (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h h' => ?_⟩
  · simp only [hT, hT', mul_sum]
    rw [sum_comm]
    simp only [mul_left_comm (K x _), sum_indicator_eq_mul2]
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h)
    obtain rfl := rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) h'

theorem Loc.refl2 (e : WeightedTensorFamily A) : e.Loc e :=
  Loc.of_weighted_pullback id (fun l _ _ h => h l rfl) (fun _ => 1) (const_mem_local_kernel_monoid 1) (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem DirectionsIncluded.refl2 (e : WeightedTensorFamily A) : e.DirectionsIncluded e := fun l => Or.inr ⟨l, rfl⟩

theorem ForwardStep.refl2 (e : WeightedTensorFamily A) : e.ForwardStep e := forward_step_iff_directions_and_loc.2 ⟨DirectionsIncluded.refl2 e, Loc.refl2 e⟩

def contract (e : WeightedTensorFamily A) [Fintype A] (q : B → A → ℚ) : WeightedTensorFamily B := { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.contract [Fintype A] {e e' : WeightedTensorFamily A} (h : e.Loc e') (q : B → A → ℚ) : (e.contract q).Loc (e'.contract q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β x => ?_, fun β x x' h h' => ?_⟩
  · change ∀ l, e.X l at x
    change ∑ α, q β α * e.T α x = ∑ x' : ∀ l, e'.X l, K x x' * ∑ α, q β α * e'.T α x'
    simp only [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h
    exact hw α x x' (right_ne_zero_of_mul hα) h'

theorem Loc.comap2 {e e' : WeightedTensorFamily A} (h : e.Loc e') (f : B → A) : (e.comap2 f).Loc (e'.comap2 f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun β => hT (f β), fun β => hw (f β)⟩

theorem totalWeight_up (e : WeightedTensorFamily A) (c : ℝ) (x) : (e.up c).totalWeight x = e.totalWeight x + c := (add_assoc _ _ _).symm

theorem Loc.up {e e' : WeightedTensorFamily A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h h' => (totalWeight_up e c x).trans_le
    ((add_le_add (hw ω x x' h h') hc).trans_eq (totalWeight_up e' c' x').symm)⟩

theorem Loc.reflect2 {e e' : WeightedTensorFamily A} (h : e.Loc e') : e.reflect2.Loc e'.reflect2 :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, local_kernel_pullback hK reflectY id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, hw⟩

theorem totalWeight_scale (e : WeightedTensorFamily A) (t : ℝ) (x : ∀ l, e.X l) : (e.scaleGeometryAndWeights t).totalWeight x = t * e.totalWeight x := by
  rw [show e.totalWeight x = ∑ l, e.wt l (x l) + e.w0 from rfl, mul_add, mul_sum]
  rfl

theorem Loc.scaleGeometryAndWeights {e e' : WeightedTensorFamily A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) : (e.scaleGeometryAndWeights t).Loc (e'.scaleGeometryAndWeights t) :=
  let ⟨_, hK, hT, hw⟩ := h
  ⟨_, local_kernel_pullback hK (t • ·) id id (fun l _ _ h => h l rfl) fun l _ _ h => h l rfl, hT, fun ω x x' h h' =>
    (totalWeight_scale e t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h h') ht).trans_eq (totalWeight_scale e' t x').symm)⟩

theorem totalWeight_mul (e : WeightedTensorFamily A) (f : WeightedTensorFamily B) (x) :
    (e.mul f).totalWeight x = e.totalWeight (fun l => x (.inl l)) + f.totalWeight fun l => x (.inr l) := by
  refine (congrArg (· + (e.w0 + f.w0)) (Fintype.sum_sum_type fun l => (e.mul f).wt l (x l))).trans ?_
  exact add_add_add_comm ..

theorem sum_mul_sum_index_functions {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)} {_ : Fintype (∀ l, X (.inl l))}
    {_ : Fintype (∀ l, X (.inr l))} (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : WeightedTensorFamily A} {f f' : WeightedTensorFamily B} (h : e.Loc e') (h' : f.Loc f') : (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l)) fun l => x' (.inr l),
    mul_mem_local_kernel_monoid (local_kernel_pullback hK id _ _ (fun l _ _ h => h (.inl l) rfl) fun l _ _ h => h (.inl l) rfl)
      (local_kernel_pullback hK' id _ _ (fun l _ _ h => h (.inr l) rfl) fun l _ _ h => h (.inr l) rfl), fun ω x => ?_,
    fun ω x x' h h' => ?_⟩
  · exact (congrArg₂ (· * ·) (hT _ _) (hT' _ _)).trans ((sum_mul_sum_index_functions (X := (e'.mul f').X) _ _).symm.trans
      (sum_congr rfl fun _ _ => mul_mul_mul_comm ..))
  · rw [totalWeight_mul, totalWeight_mul]
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h) (left_ne_zero_of_mul h'))
      (hw' _ _ _ (right_ne_zero_of_mul h) (right_ne_zero_of_mul h'))

theorem totalWeight_stack {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, WeightedTensorFamily (A p)) (x) :
    (stack e).totalWeight x = ∑ p, (e p).totalWeight fun l => x ⟨p, l⟩ := by
  refine (congrArg (· + ∑ p, (e p).w0) (Fintype.sum_sigma fun l => (stack e).wt l (x l))).trans ?_
  exact sum_add_distrib.symm

theorem DirectionsIncluded.mul {A' B' : Type} {e : WeightedTensorFamily A} {e' : WeightedTensorFamily A'} {f : WeightedTensorFamily B} {f' : WeightedTensorFamily B'} (h : e.DirectionsIncluded e') (h' : f.DirectionsIncluded f') :
    (e.mul f).DirectionsIncluded (e'.mul f') := by
  rintro (l | l)
  · exact (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  · exact (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem reflect_plane_zero : reflectY 0 = 0 := by
  ext i
  fin_cases i <;> simp [reflectY]

theorem reflect_plane_involutive (p : EuclideanPlane) : reflectY (reflectY p) = p := by
  ext i
  fin_cases i <;> simp [reflectY]

theorem reflect_reflect2 (e : WeightedTensorFamily A) : e.reflect2.reflect2 = e := by
  simp only [reflect2, reflect_plane_involutive]

theorem Reaches.lift {e e' : WeightedTensorFamily A} (h : e.Reaches e') (Φ : WeightedTensorFamily A → WeightedTensorFamily B)
    (hΦ : ∀ e e', e.DirectionsIncluded e' → e.Loc e' → (Φ e).DirectionsIncluded (Φ e') ∧ (Φ e).Loc (Φ e')) : (Φ e).Reaches (Φ e') :=
  Relation.ReflTransGen.lift Φ (fun _ _ h => forward_step_iff_directions_and_loc.2 (hΦ _ _ (forward_step_iff_directions_and_loc.1 h).1 (forward_step_iff_directions_and_loc.1 h).2)) _ _ h

end AuxiliaryTheory.PlanarValuation.WeightedTensorFamily
