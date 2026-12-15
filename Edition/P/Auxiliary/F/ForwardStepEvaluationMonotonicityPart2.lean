/- Reading edition
Bounds valuation rates under degeneration, builds patched option kernels for local
factorizations, and shows filtration scores, forward steps and reachability preserve
nonvanishing and never decrease the evaluation.
-/

module

public import P.Auxiliary.W.WeightedPlanarTensorDefinitionsPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor
variable {a b : WeightedTensor}

theorem rate_le_of_degenerates {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] (F : Flat) (o : V) {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} (y : V → EuclideanPlane) (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ)
    (h : DegeneratesWith A e S T) (h0 : S ≠ 0) (hT : T ≠ 0) {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ} {c : ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v) + c) :
    (ofFlat F.toTensorValuation y).weightedValue S ws ≤ (ofFlat F.toTensorValuation y).weightedValue T wt + c :=
  (weighted_val_le_of_degeneration F.toTensorValuation y A e h h0 (wt := fun v z => wt v z + if v = o then c else 0)
    fun x z hz hA => by simpa [sum_add_distrib] using hw x z hz hA).trans
    (WeightedValuationBounds.weighted_le_add_of_le _ hT fun _ _ => by simp [sum_add_distrib])

section PlaneFamilies
variable {K V V' : Type} {X : V → Type} {X' : V' → Type} {y : V → EuclideanPlane} {y' : V' → EuclideanPlane}
  (S : LocalKernel K X X' y y')

open Classical in
def selectorValue [Zero K] [One K] (x₀ : ∀ v, X' v) (o : Option S.Z) (α : ∀ v, X v) (β : ∀ v, X' v) : K :=
  if ∀ v, some (S.p' v) ≠ o → β v = x₀ v then o.elim 1 fun z => S.A z α β else 0

open Classical in
def patchState (x₀ x' : ∀ v, X' v) (o : Option S.Z) (v : V') : X' v :=
  if some (S.p' v) = o then x' v else x₀ v

theorem patchState_some (x₀ x' : ∀ v, X' v) (v : V') : patchState S x₀ x' (some (S.p' v)) v = x' v :=
  if_pos rfl

theorem eq_patchState_of_kernel_ne_zero [Zero K] [One K] {x₀ : ∀ v, X' v} {ζ : Option S.Z → ∀ v, X v}
    {η : Option S.Z → ∀ v, X' v} (h : ∀ o, selectorValue S x₀ o (ζ o) (η o) ≠ 0) :
    η = patchState S x₀ fun v => η (some (S.p' v)) v := by
  classical
  funext o v
  unfold patchState
  split_ifs with hWitness
  · subst hWitness; rfl
  · exact (ite_ne_right_iff.1 (h o)).1 v hWitness

theorem kernel_patchState [Zero K] [One K] (x₀ x' : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v)
    (o : Option S.Z) : selectorValue S x₀ o (ζ o) (patchState S x₀ x' o) =
      o.elim 1 fun z => S.A z (fun v => ζ (some (S.p v)) v) x' := by
  classical
  have hc : ∀ v, some (S.p' v) ≠ o → patchState S x₀ x' o v = x₀ v := fun v hWitness => if_neg hWitness
  rw [selectorValue, if_pos hc]
  cases o with
  | none => rfl
  | some z =>
    refine S.loc z _ _ _ _ (fun v hWitness => by rw [hWitness]) fun v hWitness => ?_
    exact if_pos (congrArg some hWitness)

theorem sum_kernel_eq [CommSemiring K] [Fintype V'] [DecidableEq V'] [DecidableEq S.Z]
    [∀ v, Fintype (X' v)] (x₀ : ∀ v, X' v) (ζ : Option S.Z → ∀ v, X v) (t : (∀ v, X' v) → K) :
    ∑ η : Option S.Z → ∀ v, X' v, (∏ o, selectorValue S x₀ o (ζ o) (η o)) *
        t (fun v => η (some (S.p' v)) v) =
      ∑ x', (∏ z, S.A z (fun v => ζ (some (S.p v)) v) x') * t x' := by
  refine (Fintype.sum_of_injective (patchState S x₀) (fun x₁ x₂ hx => funext fun v => ?_) _ _
    (fun η hη => ?_) fun x' => ?_).symm
  · rw [← patchState_some S x₀ x₁, hx, patchState_some]
  · by_contra hNonzero
    exact hη ⟨_, (eq_patchState_of_kernel_ne_zero S fun o h0 => hNonzero (by
      rw [prod_eq_zero (mem_univ o) h0, zero_mul])).symm⟩
  · simp only [kernel_patchState, patchState_some, Fintype.prod_option, Option.elim, one_mul]
end PlaneFamilies

theorem filtrationScore.ne_zero_of_ne_zero (h : a.filtrationScore b) (h0 : a.T ≠ 0) : b.T ≠ 0 := fun hb => by
  obtain ⟨S, e, hc, -⟩ := h
  exact h0 (funext fun x => by simpa [hb] using (hc x e le_rfl).symm)

theorem filtrationScore.value_le (F : Flat) (h : a.filtrationScore b) (h0 : a.T ≠ 0) : a.eval3 F ≤ b.eval3 F := by
  classical
  have hb := filtrationScore.ne_zero_of_ne_zero h h0
  obtain ⟨S, e, hc, hw⟩ := h
  have hPushAux : ∀ {W : Type} {Z : W → Type} {U : Type} (q : W → U) {R : (∀ v, Z v) → ℚ},
      R ≠ 0 → push q R ≠ 0 := by
    intro _ _ _ q R hR
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hR
    exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩
  have fib : ∀ {W : Type} [Fintype W] {Z : W → Type} (q : W → S.Z) (w : ∀ v, Z v → ℝ)
      (ζ : Option S.Z → ∀ v, Z v),
      ∑ o, ∑ v with some (q v) = o, w v (ζ o v) = ∑ v, w v (ζ (some (q v)) v) := fun q w ζ => by
    rw [← sum_fiberwise univ fun v => some (q v)]
    exact sum_congr rfl fun o _ => sum_congr rfl fun v hWitness => by rw [(mem_filter.1 hWitness).2]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 hb
  let y : Option S.Z → EuclideanPlane := fun o => o.elim 0 S.place
  have hWeightedPushA := weighted_val_push F.toTensorValuation (some ∘ S.p) h0 y a.wt
  have hWeightedPushB := weighted_val_push F.toTensorValuation (some ∘ S.p') hb y b.wt
  rw [show y ∘ (some ∘ S.p) = a.y from (funext S.hp).symm] at hWeightedPushA
  rw [show y ∘ (some ∘ S.p') = b.y from (funext S.hp').symm] at hWeightedPushB
  unfold WeightedTensor.eval3
  rw [← hWeightedPushA, ← hWeightedPushB]
  have key := rate_le_of_degenerates (c := b.w0 - a.w0) F none y
    (ws := fun o α => ∑ v with (some ∘ S.p) v = o, a.wt v (α v))
    (wt := fun o α => ∑ v with (some ∘ S.p') v = o, b.wt v (α v))
    (fun o α β => selectorValue S x₀ o α β) e ?_ (hPushAux (some ∘ S.p) h0)
    (hPushAux (some ∘ S.p') hb) ?_
  · linarith
  · intro ζ i hi
    simpa [push] using (congrArg (Polynomial.coeff · i)
      (sum_kernel_eq S _ ζ fun x' => Polynomial.C (b.T x'))).trans (hc _ i hi)
  · intro ζ η hη hA
    have hs := eq_patchState_of_kernel_ne_zero S hA
    have := hw (fun v => ζ (some (S.p v)) v) (fun v => η (some (S.p' v)) v) hη fun z => by
      have h1 := kernel_patchState S x₀ (fun v => η (some (S.p' v)) v) ζ (some z)
      rw [← hs] at h1
      have h2 := hA (some z)
      rwa [h1] at h2
    simp only [Function.comp_apply, fib]
    simp only [WeightedTensor.UpperStack] at this
    linarith

theorem ForwardStep.indexWeight (h : a.ForwardStep b) : a.filtrationScore b := by
  obtain ⟨S, hT, hw⟩ := h
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' => Polynomial.C (S.A z x x'),
    fun z x₁ x₂ x₁' x₂' h h' => by rw [S.loc z x₁ x₂ x₁' x₂' h h']⟩, 0,
    fun x i hi => ?_, fun x x' hb hA => hw x x' hb fun z => Polynomial.C_ne_zero.1 (hA z)⟩
  obtain rfl := Nat.le_zero.1 hi
  have : ∑ x', (∏ z, Polynomial.C (S.A z x x')) * Polynomial.C (b.T x') =
      Polynomial.C (a.T x) := by
    simp only [hT x, map_sum, map_mul, map_prod]
  simpa using congrArg (Polynomial.coeff · 0) this

theorem ForwardStep.ne_zero_of_ne_zero (h : a.ForwardStep b) (h0 : a.T ≠ 0) : b.T ≠ 0 := filtrationScore.ne_zero_of_ne_zero (ForwardStep.indexWeight h) h0

theorem ForwardStep.value_le (F : Flat) (h : a.ForwardStep b) (h0 : a.T ≠ 0) : a.eval3 F ≤ b.eval3 F :=
  filtrationScore.value_le F (ForwardStep.indexWeight h) h0

theorem Reaches.ne_zero_of_ne_zero (h : a.Reaches b) (h0 : a.T ≠ 0) : b.T ≠ 0 := by
  induction h with
  | refl => exact h0
  | tail _ hs ih => exact ForwardStep.ne_zero_of_ne_zero hs ih

theorem Reaches.value_le (F : Flat) (h : a.Reaches b) (h0 : a.T ≠ 0) : a.eval3 F ≤ b.eval3 F := by
  induction h with
  | refl => exact le_rfl
  | tail hab hs ih => exact ih.trans (ForwardStep.value_le F hs (Reaches.ne_zero_of_ne_zero hab h0))

theorem ForwardStep.of_unique_match (S : LocalKernel Prop a.X b.X a.y b.y)
    (hT : ∀ x x', b.T x' ≠ 0 → (∀ z, S.A z x x') → a.T x = b.T x' ∧ a.UpperStack x ≤ b.UpperStack x')
    (huniq : ∀ x x₁ x₂, b.T x₁ ≠ 0 → b.T x₂ ≠ 0 → (∀ z, S.A z x x₁) → (∀ z, S.A z x x₂) →
      x₁ = x₂)
    (hex : ∀ x, a.T x ≠ 0 → ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x') : a.ForwardStep b := by
  classical
  refine ⟨⟨S.Z, S.place, S.p, S.p', S.hp, S.hp', fun z x x' => if S.A z x x' then 1 else 0,
    fun z x₁ x₂ x₁' x₂' h h' => by simp only [S.loc z x₁ x₂ x₁' x₂' h h']⟩,
    fun x => ?_, fun x x' hb hA => (hT x x' hb fun z => by simpa using hA z).2⟩
  simp only [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  by_cases hx : ∃ x', b.T x' ≠ 0 ∧ ∀ z, S.A z x x'
  · obtain ⟨x', hb, hr⟩ := hx
    rw [sum_eq_single x', if_pos hr, (hT x x' hb hr).1]
    · intro x₂ _ hNonzero
      by_cases hb₂ : b.T x₂ = 0
      · simp [hb₂]
      · exact if_neg fun hr₂ => hNonzero (huniq x x₂ x' hb₂ hb hr₂ hr)
    · simp
  · simp only [not_exists, not_and, not_forall] at hx
    rw [sum_eq_zero fun x' _ => ?_]
    · refine not_not.1 fun hNonzero => ?_
      obtain ⟨x', hb, hr⟩ := hex x hNonzero
      obtain ⟨z, hz⟩ := hx x' hb
      exact hz (hr z)
    · by_cases hb : b.T x' = 0
      · simp [hb]
      · obtain ⟨z, hz⟩ := hx x' hb
        exact if_neg fun h => hz (h z)

theorem ForwardStep.of_local_factorization (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (f : ∀ v, a.X v → ℚ)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, a.T z = (∏ v, f v (z v)) * b.T fun v => r v (z (h v)))
    (hw : ∀ z, a.T z ≠ 0 → a.UpperStack z ≤ b.UpperStack fun v => r v (z (h v))) : a.ForwardStep b := by
  classical
  refine ⟨⟨a.V, a.y, id, h, fun _ => rfl, hy,
    fun u x x' => f u (x u) * if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0,
    fun u x₁ x₂ x₁' x₂' e e' => ?_⟩, fun x => ?_, fun x x' hb hA => ?_⟩
  · rw [e u rfl, if_congr (forall_congr' fun v => imp_congr_right fun hWitness => by
      rw [e' v hWitness, e (h v) hWitness]) rfl rfl]
  · have hi : ∀ x' : ∀ v, b.X v, (∏ u, if ∀ v, h v = u → x' v = r v (x (h v)) then 1 else 0) =
        if x' = fun v => r v (x (h v)) then (1 : ℚ) else 0 := fun x' => by
      rw [Fintype.prod_boole]
      exact if_congr ⟨fun H => funext fun v => H _ v rfl, fun H u v _ => H ▸ rfl⟩ rfl rfl
    simp only [prod_mul_distrib, hi]
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, hT x]
  · obtain rfl : x' = fun v => r v (x (h v)) := funext fun v =>
      (ite_ne_right_iff.1 (right_ne_zero_of_mul (hA (h v)))).1 v rfl
    exact hw x (by
      rw [hT x]
      exact mul_ne_zero (prod_ne_zero_iff.2 fun u _ => left_ne_zero_of_mul (hA u)) hb)

theorem ForwardStep.of_predicate_reindex (h : b.V → a.V) (hy : ∀ v, b.y v = a.y (h v)) (p : ∀ v, a.X v → Prop)
    (r : ∀ v, a.X (h v) → b.X v) (hT : ∀ z, (∀ v, p v (z v)) → a.T z = b.T fun v => r v (z (h v)))
    (h0 : ∀ z, a.T z ≠ 0 → ∀ v, p v (z v))
    (hw : ∀ z, a.T z ≠ 0 → a.UpperStack z ≤ b.UpperStack fun v => r v (z (h v))) : a.ForwardStep b := by
  classical
  refine ForwardStep.of_local_factorization h hy (fun v x => if p v x then 1 else 0) r (fun z => ?_) hw
  rw [Fintype.prod_boole]
  split_ifs with hp
  · rw [one_mul, hT z hp]
  · rw [zero_mul]
    exact not_not.1 fun hNonzero => hp (h0 z hNonzero)

theorem upper_stack_mul (a b : WeightedTensor) (z : ∀ v, (a.mul b).X v) :
    (a.mul b).UpperStack z = a.UpperStack (fun v => z (.inl v)) + b.UpperStack fun v => z (.inr v) := by
  rw [WeightedTensor.UpperStack, show ∑ v, (a.mul b).wt v (z v) = _ from Fintype.sum_sum_type _]
  simp only [WeightedTensor.UpperStack, WeightedTensor.mul]
  ring

end AuxiliaryTheory.PlanarValuation.StackedPowers
