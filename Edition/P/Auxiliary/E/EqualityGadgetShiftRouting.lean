/- Reading edition
Shows that zero constraints and stepwise shifts are realizable by local factor networks,
and combines shift witnesses with routing to build an equality gadget of controlled size.
-/

module

public import P.Auxiliary.P.PermutationExpansionContractionFrameworkPart2

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget.TranslationRoutingExistence
open Finset FiniteConstructions Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable {𝓦 : LocalFunctionFamily} {V P S J E H G Λ : Type} [Fintype V] [Fintype S] [Fintype J] [Fintype E]
  [Fintype H] [Fintype G]

lemma representable_indicator_imp_eq_zero (t : Prop) (l : Λ) : 𝓦.FieldInequalityAt Λ fun a => indicator2 (t → a l = 0) := by
  by_cases ht : t
  · simpa [ht] using 𝓦.reindex2 (𝓦.eq true false) fun b => cond b (some l) none
  · simpa [ht] using 𝓦.constantLift (Λ := Λ) 1 (.inr rfl)

lemma zero_constraint_realizable (en : P → Bool → V) (T : S → Prop) (v : S → V) (l : S → Λ) :
    HasLocalFactorNetwork (card S) en (fun _ => 0)
      fun x : V → Λ → 𝓦.W => indicator2 (∀ s, T s → x (v s) (l s) = 0) :=
  ((HasLocalFactorNetwork.abelianProd (N := fun _ => 1) (n := fun _ _ => 0) (en := en) fun s =>
    HasLocalFactorNetwork.compare_of_coordinate_dependence (v s) (representable_indicator_imp_eq_zero (𝓦 := 𝓦) (T s) (l s))).mono (by simp) fun _ => by simp).congr
    fun x => (prod_boolIndicator fun s => T s → x (v s) (l s) = 0).symm

lemma stepwise_shift_realizable [AddCommGroup H] (g : G → H) {pos : ℕ → E → H} {mv : ℕ → E → Option G}
    (step : ∀ i e, pos (i + 1) e = pos i e + (mv i e).elim 0 g) (i : ℕ) :
    CanRouteEqualities 𝓦 ((4 * i + 3) * card E) (permutationEdgeEndpoint fun o => Equiv.addRight (g o))
      (fun p => ∑ s : Fin i, countSatisfying fun e => pos s e = p.1 ∧ mv s e = some p.2)
      (pos 0) (pos i) := by
  induction i with
  | zero =>
    exact CanRouteEqualities.mono (CanRouteEqualities.incidentEdge (fun _ => none) fun _ => rfl) (le_of_eq (by ring)) fun _ => by simp
  | succ i ih =>
    refine CanRouteEqualities.mono (CanRouteEqualities.trans ih (CanRouteEqualities.incidentEdge (fun e => (mv i e).map (pos i e, ·)) fun e => ?_))
      (le_of_eq (by ring)) fun p => ?_
    · rcases h : mv i e with _ | o <;> simp [step, h, permutationEdgeEndpoint]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      refine Nat.add_le_add_left (count_mono2 fun e he => ?_) _
      obtain ⟨o, ho, rfl⟩ := Option.map_eq_some_iff.1 he
      exact ⟨rfl, ho⟩

variable [AddCommGroup H] {Q B : Type} [Fintype Q] [Fintype B]

lemma sum_shift_witness_eq {W : Type} [Fintype W] [Zero W] {p c : E → H} {s : E → (Q × H) × B}
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e) (w : E → W)
    (T : (E → W) → Prop) :
    ∑ y : H → (Q × H) × Bool × B → W,
      indicator2 (∀ e, w e = y (p e) ((s e).1, true, (s e).2)) *
        indicator2 (T fun e => y (c e) ((s e).1, false, (s e).2)) *
        indicator2 (∀ z : H × (Q × H) × B, (¬ ∃ e, (p e, s e) = z) →
          y z.1 (z.2.1, true, z.2.2) = 0) *
        ∏ q : Q × H, indicator2 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) =
      (indicator2 (T w) : LaurentPoly) := by
  simp only [prod_boolIndicator, indicator_mul, and_assoc]
  obtain ⟨st, hp, h0⟩ : ∃ st : H × (Q × H) × B → W, (∀ e, st (p e, s e) = w e) ∧
      ∀ z, (¬ ∃ e, (p e, s e) = z) → st z = 0 :=
    ⟨Function.extend _ w 0, inj.extend_apply w 0, fun z hz => Function.extend_apply' _ _ _ hz⟩
  refine sum_indicator_unique (fun y ⟨h1, h2, _, h4⟩ => ?_) fun hT =>
    ⟨fun v r => cond r.2.1 (st (v, r.1, r.2.2)) (st (v - r.1.2, r.1, r.2.2)),
      ⟨fun e => (hp e).symm, ?_, h0, fun q v t => by simp⟩, fun y ⟨h1, _, h3, h4⟩ => ?_⟩
  · convert h2 using 1
    funext e
    rw [h1 e, h4, hc]
  · convert hT using 1
    funext e
    simp [← hc, hp]
  · have hz : ∀ z : H × (Q × H) × B, y z.1 (z.2.1, true, z.2.2) = st z := fun z => by
      by_cases hz : ∃ e, (p e, s e) = z
      · obtain ⟨e, rfl⟩ := hz
        rw [hp]
        exact (h1 e).symm
      · rw [h0 z hz]
        exact h3 z hz
    funext v ⟨q, b, t⟩
    cases b
    · simpa using (h4 q (v - q.2) t).symm.trans (hz (v - q.2, q, t))
    · exact hz (v, q, t)

lemma exists_equality_gadget {en : P → Bool → H} {N : ℕ} {n : P → ℕ} {a b c : J → H} {p : J × Bool → H}
    {s : J × Bool → (Q × H) × B} (hw : CanRouteEqualities 𝓦 N en n (fun e => cond e.2 a b e.1) p)
    (inj : (fun e => (p e, s e)).Injective) (hc : ∀ e, p e + (s e).1.2 = c e.1)
    (cl hClosure2 : J → Λ) :
    ∃ g : (H → Λ ⊕ (Q × H) × Bool × B → 𝓦.W) → LaurentPoly,
      HasLocalFactorNetwork (N + 3 * card J + card H * (card H * (card Q * card B))) en n g ∧
      ∀ x : H → Λ → 𝓦.W, indicator2 (∀ j, x (a j) (cl j) = x (b j) (hClosure2 j)) =
        ∑ y : H → (Q × H) × Bool × B → 𝓦.W, g (fun v => Sum.elim (x v) (y v)) *
          ∏ q : Q × H, indicator2 (∀ v t, y v (q, true, t) = y (v + q.2) (q, false, t)) :=
  ⟨_, HasLocalFactorNetwork.mono (((hw _ (fun e => .inl (cond e.2 cl hClosure2 e.1))
        fun e => .inr ((s e).1, true, (s e).2)).mul
      ((CanRouteEqualities.incidentEdge (a := c) (b := c) (fun _ => (none : Option P)) fun _ => rfl) _
        (fun j => .inr ((s (j, true)).1, false, (s (j, true)).2))
        fun j => .inr ((s (j, false)).1, false, (s (j, false)).2))).mul
      (zero_constraint_realizable en (fun z => ¬ ∃ e, (p e, s e) = z) (fun z => z.1)
        fun z => .inr (z.2.1, true, z.2.2)))
      (le_of_eq (by simp only [Fintype.card_prod]; ring)) fun _ => by simp,
    fun x => by
      refine (sum_shift_witness_eq (W := 𝓦.W) (c := fun e : J × Bool => c e.1) inj hc
        (fun e => x (cond e.2 a b e.1) (cond e.2 cl hClosure2 e.1))
        fun w => ∀ j, w (j, true) = w (j, false)).symm.trans (Fintype.sum_congr _ _ fun y => ?_)
      simp only [Sum.elim_inl, Sum.elim_inr]⟩

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget.TranslationRoutingExistence
