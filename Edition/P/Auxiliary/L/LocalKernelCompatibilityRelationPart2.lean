/- Reading edition
Defines the local kernel relation between compatible tensor data and proves it is
reflexive and stable under rescaling, pullback, upward shifts, reflection, scaling and
products, linking it with forward steps and reachability.
-/

module

public import P.Auxiliary.I.IndicatorsAndLocalKernelMonoidPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Compatibility
variable {A B : Type}

def Loc (e e' : Compatibility A) : Prop :=
  ∃ K ∈ localKernelMonoid e.X e'.X e.d e'.d, (∀ ω x, e.T ω x = ∑ x', K x x' * e'.T ω x') ∧
    ∀ ω x x', e'.T ω x' ≠ 0 → K x x' ≠ 0 → e.UpperStack x ≤ e'.UpperStack x'

def CompatibilityConditions (e : Compatibility A) (e' : Compatibility B) : Prop := ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l

theorem forward_step_iff_directions_and_loc {e e' : Compatibility A} : e.ForwardStep e' ↔ e.CompatibilityConditions e' ∧ e.Loc e' :=
  and_congr Iff.rfl (exists_factors_iff_exists_kernel e.T e'.T fun x x' => e.UpperStack x ≤ e'.UpperStack x')

theorem Loc.commutant_bound_of_pow_sub {e e' : Compatibility A} (h : e.Loc e') (h' : e.CompatibilityConditions e') : e.Reaches e' :=
  .single (forward_step_iff_directions_and_loc.2 ⟨h', h⟩)

theorem Loc.of_weighted_pullback {e e' : Compatibility A} (ψ : (∀ l, e.X l) → ∀ l, e'.X l)
    (hψ : ∀ l' x₁ x₂, (∀ l, e.d l = e'.d l' → x₁ l = x₂ l) → ψ x₁ l' = ψ x₂ l')
    (f : (∀ l, e.X l) → ℚ) (hf : (fun x _ => f x) ∈ localKernelMonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = f x * e'.T ω (ψ x))
    (hw : ∀ ω x, e.T ω x ≠ 0 → e.UpperStack x ≤ e'.UpperStack (ψ x)) : e.Loc e' := by
  have hc : (fun x x' => ratIndicator (x' = ψ x)) ∈ localKernelMonoid e.X e'.X e.d e'.d :=
    indicator_mem_of_local_forall e'.d (fun l x x' => x' l = ψ x l)
      (fun l _ _ _ _ h h' => by dsimp only; rw [h' l rfl, hψ l _ _ h]) fun _ _ => funext_iff
  refine ⟨_, mul_mem_local_kernel_monoid hf hc, fun ω x => ?_, fun ω x x' _ hK => ?_⟩
  · rw [hT, ← sum_indicator_eq_mul2 (ψ x) fun x' => f x * e'.T ω x']
    exact sum_congr rfl fun _ _ => by ring
  · obtain rfl := rat_indicator_ne_zero_iff.1 (right_ne_zero_of_mul hK)
    exact hw ω x (hT ω x ▸ mul_ne_zero (left_ne_zero_of_mul hK) ‹_›)

theorem Loc.of_finite_expansion {e e' : Compatibility A} {P : A → Type} [∀ ω, Fintype (P ω)]
    (n : ∀ ω, P ω → ∀ l, e'.X l) (c : ∀ ω, P ω → ℚ)
    (hT' : ∀ ω x', e'.T ω x' = ∑ p, ratIndicator (x' = n ω p) * c ω p)
    {K : (∀ l, e.X l) → (∀ l, e'.X l) → ℚ} (hK : K ∈ localKernelMonoid e.X e'.X e.d e'.d)
    (hT : ∀ ω x, e.T ω x = ∑ p, K x (n ω p) * c ω p)
    (hw : ∀ ω x p, c ω p ≠ 0 → K x (n ω p) ≠ 0 → e.UpperStack x ≤ e'.UpperStack (n ω p)) : e.Loc e' := by
  refine ⟨K, hK, fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · simp_rw [hT, hT', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_indicator_eq_mul2 (n ω p) fun x' => K x x' * c ω p]
    exact sum_congr rfl fun _ _ => by ring
  · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (hT' ω x' ▸ h0)
    obtain rfl := rat_indicator_ne_zero_iff.1 (left_ne_zero_of_mul hp)
    exact hw ω x p (right_ne_zero_of_mul hp) hK0

theorem Loc.refl2 (e : Compatibility A) : e.Loc e :=
  Loc.of_weighted_pullback id (fun l' _ _ h => h l' rfl) (fun _ => 1) (const_mem_local_kernel_monoid 1)
    (fun _ _ => (one_mul _).symm) fun _ _ _ => le_rfl

theorem CompatibilityConditions.refl2 (e : Compatibility A) : e.CompatibilityConditions e := fun l => .inr ⟨l, rfl⟩

theorem ForwardStep.refl2 (e : Compatibility A) : e.ForwardStep e := forward_step_iff_directions_and_loc.2 ⟨CompatibilityConditions.refl2 e, Loc.refl2 e⟩

def ratio_scalar_descends (e : Compatibility A) [Fintype A] (q : B → A → ℚ) : Compatibility B :=
  { e with T := fun β x => ∑ α, q β α * e.T α x }

theorem Loc.ratio_scalar_descends [Fintype A] {e e' : Compatibility A} (h : e.Loc e') (q : B → A → ℚ) :
    (e.ratio_scalar_descends q).Loc (e'.ratio_scalar_descends q) := by
  obtain ⟨K, hK, hT, hw⟩ := h
  refine ⟨K, hK, fun β (x : ∀ l, e.X l) => ?_, fun β x x' h0 hK0 => ?_⟩
  · show ∑ α, q β α * e.T α x = ∑ x', K x x' * ∑ α, q β α * e'.T α x'
    simp_rw [hT, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · obtain ⟨α, -, hα⟩ := exists_ne_zero_of_sum_ne_zero h0
    exact hw α x x' (right_ne_zero_of_mul hα) hK0

theorem Loc.comap2 {e e' : Compatibility A} (h : e.Loc e') (f : B → A) : (e.comap2 f).Loc (e'.comap2 f) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, fun b => hT (f b), fun b => hw (f b)⟩

theorem upper_stack_up (e : Compatibility A) (c : ℝ) (x) : (e.up c).UpperStack x = e.UpperStack x + c :=
  (add_assoc _ _ _).symm

theorem Loc.up {e e' : Compatibility A} (h : e.Loc e') {c c' : ℝ} (hc : c ≤ c') :
    (e.up c).Loc (e'.up c') :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, hK, hT, fun ω x x' h0 hK0 => by
    rw [upper_stack_up, upper_stack_up]; exact add_le_add (hw ω x x' h0 hK0) hc⟩

theorem Loc.reflect2 {e e' : Compatibility A} (h : e.Loc e') : e.reflect2.Loc e'.reflect2 :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, local_kernel_pullback hK reflectY id id (fun v _ _ h => h v rfl) fun v _ _ h => h v rfl, hT, hw⟩

theorem upper_stack_scale (e : Compatibility A) (t : ℝ) (x : ∀ l, e.X l) : (e.scale_transfer_props t).UpperStack x = t * e.UpperStack x := by
  change ∑ l, t * e.wt l (x l) + t * e.w0 = _
  rw [UpperStack, mul_add, mul_sum]

theorem Loc.scale_transfer_props {e e' : Compatibility A} (h : e.Loc e') {t : ℝ} (ht : 0 ≤ t) :
    (e.scale_transfer_props t).Loc (e'.scale_transfer_props t) :=
  let ⟨K, hK, hT, hw⟩ := h
  ⟨K, local_kernel_pullback hK (t • ·) id id (fun v _ _ h => h v rfl) (fun v _ _ h => h v rfl), hT,
    fun ω x x' h0 hK0 => by
      exact (upper_stack_scale e t x).trans_le <|
        (mul_le_mul_of_nonneg_left (hw ω x x' h0 hK0) ht).trans_eq (upper_stack_scale e' t x').symm⟩

theorem upper_stack_mul (e : Compatibility A) (f : Compatibility B) (x) :
    (e.mul f).UpperStack x = e.UpperStack (fun l => x (.inl l)) + f.UpperStack fun l => x (.inr l) := by
  change ∑ l : e.L ⊕ f.L, _ + (e.w0 + f.w0) = _
  rw [Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem sum_mul_sum_index_functions {L L' : Type} {X : L ⊕ L' → Type} {_ : Fintype (∀ l, X l)}
    {_ : Fintype (∀ l, X (.inl l))} {_ : Fintype (∀ l, X (.inr l))}
    (f : (∀ l, X (.inl l)) → ℚ) (g : (∀ l, X (.inr l)) → ℚ) :
    ∑ x : ∀ l, X l, f (fun l => x (.inl l)) * g (fun l => x (.inr l)) = (∑ x, f x) * ∑ x, g x := by
  rw [sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumPiEquivProdPi X) _ _ fun _ => rfl

theorem Loc.mul {e e' : Compatibility A} {f f' : Compatibility B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h
  obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨_, mul_mem_local_kernel_monoid (local_kernel_pullback hK id (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inl l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inl l)) (fun v _ _ h => h (Sum.inl v) rfl)
      fun v _ _ h => h (Sum.inl v) rfl) (local_kernel_pullback hK' id
      (fun (x : ∀ v, (e.mul f).X v) l => x (Sum.inr l))
      (fun (x : ∀ v, (e'.mul f').X v) l => x (Sum.inr l))
      (fun v _ _ h => h (Sum.inr v) rfl) fun v _ _ h => h (Sum.inr v) rfl),
    fun ω x => ?_, fun ω x x' h0 hK0 => ?_⟩
  · refine (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ?_
    refine (sum_mul_sum_index_functions (X := (e'.mul f').X) _ _).symm.trans (sum_congr rfl fun _ _ => ?_)
    change _ = _ * (_ * _); ring
  · refine (upper_stack_mul e f x).trans_le (le_of_le_of_eq ?_ (upper_stack_mul e' f' x').symm)
    exact add_le_add (hw _ _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul hK0))
      (hw' _ _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul hK0))

theorem upper_stack_stack {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, Compatibility (A p)) (x) :
    (stack e).UpperStack x = ∑ p, (e p).UpperStack fun l => x ⟨p, l⟩ := by
  change ∑ l : (p : P) × (e p).L, _ + ∑ p, (e p).w0 = _
  rw [Fintype.sum_sigma, ← sum_add_distrib]
  rfl

theorem CompatibilityConditions.mul {A' B' : Type} {e : Compatibility A} {e' : Compatibility A'} {f : Compatibility B} {f' : Compatibility B'}
    (h : e.CompatibilityConditions e') (h' : f.CompatibilityConditions f') : (e.mul f).CompatibilityConditions (e'.mul f') := fun
  | .inl l => (h l).imp_right fun ⟨l', hl⟩ => ⟨.inl l', hl⟩
  | .inr l => (h' l).imp_right fun ⟨l', hl⟩ => ⟨.inr l', hl⟩

theorem reflect_plane_zero : reflectY 0 = 0 := by
  ext i; fin_cases i <;> simp [reflectY]

theorem reflect_plane_involutive (p : EuclideanPlane) : reflectY (reflectY p) = p := by
  ext i; fin_cases i <;> simp [reflectY]

theorem reflect_reflect2 (e : Compatibility A) : e.reflect2.reflect2 = e := by
  simp [reflect2, reflect_plane_involutive]

theorem Reaches.lift {e e' : Compatibility A} (h : e.Reaches e') (Φ : Compatibility A → Compatibility B)
    (hΦ : ∀ e e', e.CompatibilityConditions e' → e.Loc e' → (Φ e).CompatibilityConditions (Φ e') ∧ (Φ e).Loc (Φ e')) :
    (Φ e).Reaches (Φ e') := by
  unfold Reaches at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (forward_step_iff_directions_and_loc.2 ((forward_step_iff_directions_and_loc.1 hs).elim (hΦ _ _)))

end AuxiliaryTheory.PlanarValuation.Compatibility
