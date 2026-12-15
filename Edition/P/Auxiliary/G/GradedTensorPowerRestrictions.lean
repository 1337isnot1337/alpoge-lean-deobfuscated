/- Reading edition
Shows tensor powers of a graded family multiply under restriction and stay nonzero, then
builds graded valuations bounded by s from per-power contraction bounds or label-cost
bounds.
-/

module

public import P.Auxiliary.E.ExtensionSupremumValuationBuild

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GradedValuationTheory
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem product_restricts_tensorPow_add (T : StructuralData B Z W V X) (y : V → P) (n m : ℕ) :
    LocallyRestricts (gradedOuterProduct (T.scale2 n) (T.scale2 m)) (Sum.elim y y) (T.scale2 (n + m)) y :=
  (outerProduct_restricts_tensor _ _ y).trans <| LocallyRestricts.reindex_pullback (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    (g := fun a v => Fin.append (a v).1 (a v).2) (fun v a a' H => by simp only [H v rfl])
    fun z w x => by
      simp [StructuralData.tensor2, AuxiliaryTheory.tensor2, StructuralData.scale2, Fin.prod_univ_add, Fin.appendEquiv]

theorem restricts_tensorPow_one (T : StructuralData B Z W V X) (y : V → P) : LocallyRestricts T y (T.scale2 1) y :=
  LocallyRestricts.reindex_pullback (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w) (g := fun a v _ => a v)
    (fun v a a' H => by simp only [H v rfl]) fun z w x => by simp [StructuralData.scale2]

theorem tensorPow_ne_zero {T : StructuralData B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.scale2 n ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := graded_ne_zero_iff.1 h0
  exact graded_ne_zero_iff.2 ⟨fun b _ => z b, fun b _ => w b, fun v _ => x v,
    by simpa [StructuralData.scale2] using pow_ne_zero n hx⟩

variable {P₀ : Type} {F : TensorValuation P₀} (hGPos3 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include hGPos3 hG

theorem exists_functional_of_marginal_bound {J : Type} [Fintype J] (p₀ : P₀) {T : StructuralData B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → DependsOnFibers y φ → contractFibers y φ ((T.scale2 n).weightedContraction u θ) ≠ 0 →
      F.val (mkLabeled (contractFibers y φ ((T.scale2 n).weightedContraction u θ)) (to_combined_input p₀ y)) ≤ n * s) :
    ∃ ψ : GradedValuation (P₀ ⊕ J) B G, ψ.ExtendsTensorValuation F id Sum.inl ∧ ψ.val T y ≤ s := by
  let 𝒲 : Set (LabeledGradedFamily (P₀ ⊕ J) B × ℝ) := Set.range fun n : ℕ =>
    (⟨_, _, _, _, T.scale2 n, y⟩, n * s)
  have hB : AdmissibleBounds F 𝒲 := by
    refine ⟨⟨_, ⟨0, rfl⟩, tensorPow_ne_zero h0 0, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨_, ⟨n + m, rfl⟩, product_restricts_tensorPow_add T y n m, le_of_eq (by push_cast; ring)⟩
    · rintro _ ⟨n, rfl⟩ R hR hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : LocallyRestricts (T.scale2 0) y (scalarFamily B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          LocallyRestricts.reindex_pullback (Equiv.ofUnique _ _) (fun _ => ()) (g := fun _ e => e.elim)
            (fun v => v.elim) fun _ _ _ => by simp [StructuralData.scale2, scalarFamily, StructuralData.trivialGrading]
        obtain ⟨u, θ, φ, -, -, hR'⟩ := exists_contraction_val_ge F p₀ (LocallyRestricts.trans hle h1) hR
        exact hR'.trans ((F.preservesRelation2 _ _ fun u => u.elim).le.trans (by simp))
      · obtain ⟨u, θ, φ, hφ, hNonzero, hR'⟩ := exists_contraction_val_ge F p₀ hle hR
        exact hR'.trans (h n u θ φ hn hφ hNonzero)
  obtain ⟨ψ, hψ, hb⟩ := exists_graded_extension_with_bounds p₀ hGPos3 hG hB
  exact ⟨ψ, hψ, (val_mono2 ψ (restricts_tensorPow_one T y)).trans (by simpa using hb _ ⟨1, rfl⟩ (tensorPow_ne_zero h0 1))⟩

omit hGPos3 hG in
theorem contractFibers_empty (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    contractFibers (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [contractFibers, Fintype.sum_eq_single x fun x' hx' => if_neg fun H => hx' (funext fun v => H v rfl),
    if_pos fun _ _ => rfl]
  simp

omit hGPos3 hG in
theorem labeled_product_restricts_pow_add {M' : Type} [Fintype M] [Fintype M'] (T : StructuralData B Z W V X) (y : V → P)
    (node : A → B) (pos : A → P) (n m : ℕ) (choices : B → Finset M) (extraChoices : B → Finset M') :
    LocallyRestricts (gradedOuterProduct ((T.scale2 n).attachLabels node choices) ((T.scale2 m).attachLabels node extraChoices))
      (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.scale2 (n + m)).attachLabels node fun b => choices b ×ˢ extraChoices b) (Sum.elim y pos) := by
  refine (((attachLabels_le_outerProduct _ node choices _).outerProduct_right.trans
    (attachLabels_le_outerProduct _ node extraChoices _).outerProduct_left).trans
    (LocallyRestricts.reindex_pullback (.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
      (g := fun x => exists_pow_eval_lower_bound (exists_pow_eval_lower_bound (fun v => x (.inl (.inl v))) fun v => x (.inr (.inl v)))
        (exists_pow_eval_lower_bound (fun a => x (.inl (.inr a))) fun a => x (.inr (.inr a)))) (fun p x x' H => ?_)
      fun z w x => ?_)).trans ((product_restricts_tensorPow_add T y n m).outerProduct_right.trans
      ((((outerProduct_restricts_tensor _ _ pos).trans (labelCopy_prod_tensor_equiv node pos choices extraChoices).2).outerProduct_left).trans
        (outerProduct_le_attachLabels _ node _ _)))
  · rcases p with (v | v) | (v | v)
    exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl,
      H (.inr (.inr v)) rfl]
  · simp only [gradedOuterProduct, tensorProduct, appendCoordinates_inl, appendCoordinates_inr, Equiv.prodProdProdComm_apply]
    exact mul_mul_mul_comm ..

theorem exists_functional_of_pow_bound [Nonempty V] {T : StructuralData B Z W V X} (h0 : T ≠ 0) (y : V → P₀)
    (node : A → B) (pos : A → P₀) (s : ℝ) (r : B → ℝ)
    (h : ∀ n : ℕ, HasLabelCostBound F (T.scale2 n) y node pos (n * s) r) :
    ∃ ψ : GradedValuation P₀ B G, ψ.ExtendsTensorValuation F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  have hNonzero : ∀ n (M : Type) [Fintype M] (choices : B → Finset M), (∀ b, (choices b).Nonempty) →
      (T.scale2 n).attachLabels node choices ≠ 0 := fun n M _ choices hM =>
    (outerProduct_le_attachLabels _ _ _ (Sum.elim y pos)).ne_zero_of_ne_zero
      (gradedOuterProduct_ne_zero (tensorPow_ne_zero h0 n) (labelCopy_ne_zero node hM))
  let 𝒲 : Set (LabeledGradedFamily (P₀ ⊕ Empty) B × ℝ) := {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M)
    (choices : B → Finset M), (∀ b, (choices b).Nonempty) ∧ w = (⟨_, _, _, _, (T.scale2 n).attachLabels node choices,
      Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)⟩, n * s + ∑ b, r b * Real.log (choices b).card)}
  have hB : AdmissibleBounds F 𝒲 := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩,
      hNonzero 0 Unit _ fun _ => univ_nonempty, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, choices, hM, rfl⟩ _ ⟨m, M', _, extraChoices, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => choices b ×ˢ extraChoices b,
        fun b => (hM b).product (hM' b), rfl⟩, labeled_product_restricts_pow_add T _ node _ n m choices extraChoices, le_of_eq ?_⟩
      have hl : ∀ b, Real.log (choices b ×ˢ extraChoices b).card =
          Real.log (choices b).card + Real.log (extraChoices b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (by exact_mod_cast (hM b).card_pos.ne')
          (by exact_mod_cast (hM' b).card_pos.ne')]
      simp only [hl, mul_add, sum_add_distrib]
      push_cast
      ring
    · rintro _ ⟨n, M, _, choices, hM, rfl⟩ R hR hle
      rw [← Sum.comp_elim] at hle
      obtain ⟨u, θ, φ, -, hne', hR'⟩ := exists_contraction_val_ge F p₀ hle hR
      rw [contractFibers_empty] at hne' hR'
      exact hR'.trans (h n M choices u θ hne')
  obtain ⟨ψ, hψ, hb⟩ := exists_graded_extension_with_bounds p₀ hGPos3 hG hB
  have key : ∀ (n : ℕ) (M : Type) [Fintype M] (choices : B → Finset M), (∀ b, (choices b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (component2 node choices) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (choices b).card := by
    intro n M _ choices hM
    have := hb _ ⟨n, M, inferInstance, choices, hM, rfl⟩ (hNonzero n M choices hM)
    rwa [val_eq_of_mutual_local_restrictions ψ (attachLabels_le_outerProduct _ _ _ _) (outerProduct_le_attachLabels _ _ _ _),
      val_gradedOuterProduct ψ (tensorPow_ne_zero h0 n) (labelCopy_ne_zero node hM), pow ψ] at this
  refine ⟨ψ.comap2 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := key 1 Unit (fun _ => univ) fun _ => univ_nonempty
    simp at this
    exact (le_add_of_nonneg_right (nonneg2 ψ _ _)).trans this
  · have hs : ∑ b', r b' * Real.log (binaryLabelSet b b').card = r b * Real.log 2 := by
      rw [Fintype.sum_eq_single b fun b' hb' => by simp [binaryLabelSet, hb']]
      simp [binaryLabelSet]
    have := key 0 Bool (binaryLabelSet b) fun b' => by by_cases hb : b' = b <;> simp [binaryLabelSet, hb]
    simp only [hs, Nat.cast_zero, zero_mul, zero_add] at this
    rw [GradedValuation.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (val_mono2 ψ (binaryCopy_le_labelCopy node _ b)).trans this

end AuxiliaryTheory.PlanarValuation.GradedValuationTheory
