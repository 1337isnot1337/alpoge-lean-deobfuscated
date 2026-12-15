/- Reading edition
Bounds the exponential quantity of an extended tensor above and below by the original
quantity times an exponential of the support-integral gain, the lower bound using a
transitive group action.
-/

module

public import P.Auxiliary.W.WeightedRepresentationToolkitPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : WeightedTensor}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem HasWeightedRepresentation.ex_extension_le [Nonempty M] (ha : HasWeightedRepresentation a μ φ) (component2 : S → M) {U : Type} [Fintype U]
    [DecidableEq U] [Nonempty U] (y₀ : U → EuclideanPlane) (hk : ∀ u, DeterminesAt a φ (y₀ u) component2) (q : Q → EuclideanPlane)
    (hG : 0 < G) :
    (ext a μ φ component2 q).ex F G ≤
      a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim y₀ q) - halfSupportIntegral y₀) * Real.log (Fintype.card M) / G) := by
  obtain ⟨u₀⟩ := ‹Nonempty U›
  have hp := extension_representation (μ := μ) (φ := φ) component2 y₀
  have h1 := (hp.commutant_bound_of_pow_sub ha (by rintro (w | u); exacts [determines_coordinate w, hk u])
    fun s => (upper_stack_extension_encoding component2 y₀ s).le).ex_le F hG
  let c : ∀ v, (ext a μ φ component2 y₀).X v → M :=
    fun | .inl _, _ => Classical.arbitrary M | .inr _, m => m
  have hc : (ext a μ φ component2 y₀).LabelsAgreeOnSupport (univ.map .inr) c := by
    intro x hx u hu v hWitness
    obtain ⟨s, rfl⟩ := hp.exists_preimage_of_ne_zero hx
    obtain ⟨u, -, rfl⟩ := mem_map.1 hu
    obtain ⟨v, -, rfl⟩ := mem_map.1 hWitness
    rfl
  have hr : Set.range (fun v : (univ.map .inr : Finset (ext a μ φ component2 y₀).V) =>
      (ext a μ φ component2 y₀).y v) = Set.range y₀ := by
    ext p; constructor
    · rintro ⟨⟨v, hWitness⟩, rfl⟩; obtain ⟨u, -, rfl⟩ := mem_map.1 hWitness; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨⟨.inr u, mem_map_of_mem _ (mem_univ u)⟩, rfl⟩
  have h2 := WeightedTensor.ex_copy_label_le F _ _ c hc (v₀ := .inr u₀) (mem_map_of_mem _ (mem_univ u₀)) q hG
  rw [halfSupport_congr_range _ _ hr, halfSupport_congr_range _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (extension_representation (μ := μ) (φ := φ) component2 q).commutant_bound_of_pow_sub (hp.diagonalColorTensor (.inr u₀) (c (.inr u₀)) q)
    (by rintro (w | p) s s' h; exacts [h (Sum.inl (Sum.inl w)) rfl, h (Sum.inr p) rfl])
    fun s => ((upper_stack_extension_encoding (μ := μ) (φ := φ) component2 q s).trans
      ((upper_stack_extension_encoding (μ := μ) (φ := φ) component2 y₀ s).symm.trans
        (upper_stack_attach_copies (φ := extensionEncoding a μ φ component2 y₀) _ _ _ s).symm)).le
  exact (h3.ex_le F hG).trans (h2.trans (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem exists_perm_action_of_stable_fibers {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X,
      (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act (g : Γ) (x : X) : X := if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have hact (g : Γ) (s) : act g (f s) = f (s.1, g • s.2) := by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    simp only [act, dite_eq_left_of_eq_true (eq_true h)]; exact hf g _ _ h.choose_spec.symm
  have hout (g : Γ) (x) (h : ¬ ∃ s, x = f s) : act g x = x := dite_eq_right_of_eq_false (eq_false h)
  let _ : MulAction Γ X :=
    { smul := act
      one_smul x := by
        by_cases h : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := h; exact (hact 1 s).trans (by rw [one_smul])
        · exact hout 1 x h
      mul_smul g h x := by
        change act _ _ = act _ (act _ _)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx; rw [hact, hact, hact, mul_smul]
        · rw [hout _ _ hx, hout _ _ hx, hout _ _ hx] }
  exact ⟨MulAction.toPermHom Γ X, hact, fun g x hx => hout g x fun ⟨s, hs⟩ => hx s hs⟩

theorem HasWeightedRepresentation.le_ex_extension_of_transitive_action [MulAction.IsPretransitive Γ M] [Fintype I] {μ : I → ℚ}
    {φ : I × M → ∀ v, a.X v}
    (ha : HasWeightedRepresentation a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : DeterminesAt a φ (a.y v₀) Prod.snd) (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  have hp := extension_representation (μ := fun s : I × M => μ s.1) (φ := φ) Prod.snd fun _ : Unit => a.y v₀
  have h1 :=
    (ha.commutant_bound_of_pow_sub hp (fun v => (determines_coordinate v).ext _ _) fun s => (upper_stack_extension_encoding _ _ s).ge).ex_le F hG
  choose ρ hρ hRhoLeLam using fun w => exists_perm_action_of_stable_fibers (Γ := Γ) (fun s : I × M => φ s w) (hφ w)
  let ρ₁ : ∀ v, Γ →* Equiv.Perm ((ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X v) :=
    fun | .inl w => ρ w | .inr _ => MulAction.toPermHom Γ M
  have key (g : Γ) (s) : (fun v => ρ₁ v g (extensionEncoding a _ φ Prod.snd (fun _ : Unit => a.y v₀) s v)) =
      extensionEncoding a (fun s => μ s.1) φ Prod.snd (fun _ : Unit => a.y v₀) (s.1, g • s.2) := by
    funext v; rcases v with w | _; exacts [hρ w g s, rfl]
  let c : (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).X (Sum.inr ()) → M := id
  have h2 := WeightedTensor.le_ex_copy_label_of_transitive (Γ := Γ) (M := M) F
    (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀) ρ₁ (fun g x => by
      have hq := hp; unfold HasWeightedRepresentation at hq; rw [hq, hq]; symm
      refine Fintype.sum_equiv ((Equiv.refl I).prodCongr (MulAction.toPerm g : Equiv.Perm M)) _ _
        fun s => ?_
      exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
        ⟨fun h => by subst h; exact key g s, fun h => by
        exact funext fun v => (ρ₁ v g).injective (congrFun (h.trans (key g s).symm) v)⟩ rfl rfl)
    (by
      rintro (w | _) g x
      · by_cases h : ∃ s, x = φ s w
        · obtain ⟨s, rfl⟩ := h; exact (congrArg (a.wt w) (hρ w g s)).trans (hw w g s)
        · exact congrArg (a.wt w) (hRhoLeLam w g x fun s hs => h ⟨s, hs⟩)
      · rfl) (Sum.inr ()) c (by intros; rfl) q hG
  have hr :
      Set.range (ext a (fun s => μ s.1) φ Prod.snd fun _ : Unit => a.y v₀).y = Set.range a.y := by
    change Set.range (Sum.elim a.y fun _ : Unit => a.y v₀) = _
    rw [Set.Sum.elim_range, Set.range_const, Set.union_eq_left, Set.singleton_subset_iff]
    exact ⟨v₀, rfl⟩
  rw [halfSupport_congr_range _ _ hr, halfSupport_congr_range _ (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hr])] at h2
  have h3 := (hp.diagonalColorTensor (Sum.inr ()) c q).commutant_bound_of_pow_sub
    (extension_representation (μ := fun s => μ s.1) (φ := φ) Prod.snd q)
    (by rintro ((w | _) | p); exacts [(determines_coordinate w).ext _ _, hk.ext _ _, extension_determines_label _ _ p])
    fun s => by
      have t1 := upper_stack_attach_copies (φ := extensionEncoding a _ φ Prod.snd fun _ : Unit => a.y v₀) (Sum.inr ()) c q s
      have t2 := upper_stack_extension_encoding (μ := fun s => μ s.1) (φ := φ) Prod.snd (fun _ : Unit => a.y v₀) s
      have hSndAux := upper_stack_extension_encoding (μ := fun s => μ s.1) (φ := φ) Prod.snd q s
      exact ((t1.trans t2).trans hSndAux.symm).le
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans (h2.trans (h3.ex_le F hG))

end action
end AuxiliaryTheory.PlanarValuation.GaussianLimit
