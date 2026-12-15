/- Reading edition
Studies top differential forms built from two embeddings into a compositum, proving
compatibility with base change and endomorphisms, regularity of product forms, and finally
the translation invariance statement.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual

namespace BaseChangeCompatibility3

variable {F Φ Ω : Type} [Field F] [Algebra AlgebraicNumbers3 F] [Field Φ] [Algebra AlgebraicNumbers3 Φ] [Field Ω] [Algebra AlgebraicNumbers3 Ω] {g : ℕ}

theorem triple_form_mul {K : Type} [Field K] [Algebra AlgebraicNumbers3 K] {n : ℕ} (u ψ : K) (y : Fin n → K) :
    tripleForm AlgebraicNumbers3 (u * ψ) y = u • tripleForm AlgebraicNumbers3 ψ y :=
  mul_smul _ _ _

theorem triple_form_ne_zero_of_algebraic_independent2 (hB : TopFormCoordinates) {K : Type} [Field K] [Algebra AlgebraicNumbers3 K] {n : ℕ} {ψ : K} {y : Fin n → K}
    (hy : AlgebraicIndependent AlgebraicNumbers3 y) (hψ : ψ ≠ 0) : tripleForm AlgebraicNumbers3 ψ y ≠ 0 := by
  rw [← mul_one ψ, triple_form_mul]
  exact smul_ne_zero hψ ((hB AlgebraicNumbers3 K n y).2.1.1 hy)

theorem triple_form_eq_map_of_eq (hM : TopFormBaseChange) (l : Φ →ₐ[AlgebraicNumbers3] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ}
    (h : tripleForm AlgebraicNumbers3 ψ₁ y₁ = tripleForm AlgebraicNumbers3 ψ₂ y₂) : tripleForm AlgebraicNumbers3 (l ψ₁) (l ∘ y₁) = tripleForm AlgebraicNumbers3 (l ψ₂) (l ∘ y₂) := by
  have h0 : ∑ j, tripleForm AlgebraicNumbers3 ((![ψ₁, -ψ₂] : Fin 2 → Φ) j) ((![y₁, y₂] : Fin 2 → Fin n → Φ) j) = 0 := by
    rw [Fin.sum_univ_two]
    change tripleForm AlgebraicNumbers3 ψ₁ y₁ + tripleForm AlgebraicNumbers3 (-ψ₂) y₂ = 0
    rw [h]
    unfold tripleForm
    rw [neg_smul, add_neg_cancel]
  have := (hM AlgebraicNumbers3 Φ AlgebraicNumbers3 Ω (RingHom.id AlgebraicNumbers3) (l : Φ →+* Ω) n 2 ![ψ₁, -ψ₂] ![y₁, y₂]
    (RingHom.ext fun c => by simp)).1 h0
  rw [Fin.sum_univ_two] at this
  change tripleForm AlgebraicNumbers3 (l ψ₁) (l ∘ y₁) + tripleForm AlgebraicNumbers3 (l (-ψ₂)) (l ∘ y₂) = 0 at this
  unfold tripleForm at this ⊢
  rwa [map_neg, neg_smul, add_neg_eq_zero] at this

theorem invariant_form_map_smul (hM : TopFormBaseChange) (l : Φ →ₐ[AlgebraicNumbers3] Ω) {n : ℕ} {ψ₁ ψ₂ : Φ} {y₁ y₂ : Fin n → Φ} (c : AlgebraicNumbers3)
    (h : tripleForm AlgebraicNumbers3 ψ₁ y₁ = tripleForm AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 Φ c * ψ₂) y₂) :
    tripleForm AlgebraicNumbers3 (l ψ₁) (l ∘ y₁) = algebraMap AlgebraicNumbers3 Ω c • tripleForm AlgebraicNumbers3 (l ψ₂) (l ∘ y₂) := by
  rw [triple_form_eq_map_of_eq hM l h, map_mul, AlgHom.commutes, triple_form_mul]

theorem productForm_comp (l : Φ →ₐ[AlgebraicNumbers3] Ω) (a b : F →ₐ[AlgebraicNumbers3] Φ) (φ : F) (x : Fin g → F) :
    productTripleForm (l.comp a) (l.comp b) φ x = tripleForm AlgebraicNumbers3 (l (a φ * b φ)) (l ∘ Fin.append (a ∘ x) (b ∘ x)) := by
  have e : l ∘ Fin.append (a ∘ x) (b ∘ x) = Fin.append ((l.comp a) ∘ x) ((l.comp b) ∘ x) := by
    funext n
    refine Fin.addCases (fun k => ?_) (fun k => ?_) n
    · simp only [Function.comp_apply, Fin.append_left]; rfl
    · simp only [Function.comp_apply, Fin.append_right]; rfl
  rw [e, map_mul]
  rfl

def prodEquiv2 (g : ℕ) : Fin (g + g) ≃ Bool × Fin g :=
  finSumFinEquiv.symm.trans (Equiv.boolProdEquivSum (Fin g)).symm

theorem cond_family_eq_append (a b : F →ₐ[AlgebraicNumbers3] Φ) (u v : Fin g → F) :
    (fun n => (cond (prodEquiv2 g n).1 b a) (cond (prodEquiv2 g n).1 v u (prodEquiv2 g n).2)) =
      Fin.append (a ∘ u) (b ∘ v) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [prodEquiv2, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [prodEquiv2, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem cond_family_eq_append_diag (a b : F →ₐ[AlgebraicNumbers3] Φ) (x : Fin g → F) :
    (fun n => (cond (prodEquiv2 g n).1 b a) (x (prodEquiv2 g n).2)) = Fin.append (a ∘ x) (b ∘ x) := by
  funext n
  refine Fin.addCases (fun k => ?_) (fun k => ?_) n
  · simp only [prodEquiv2, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Fin.append_left,
      Function.comp_apply]
    rfl
  · simp only [prodEquiv2, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Fin.append_right,
      Function.comp_apply]
    rfl

theorem linear_disjoint_comp_left {a : F →ₐ[AlgebraicNumbers3] Φ} {b : F →ₐ[AlgebraicNumbers3] Φ} (ι : F →ₐ[AlgebraicNumbers3] F) (h : isLinearlyDisjoint a b) :
    isLinearlyDisjoint (a.comp ι) b := fun n y hy =>
  h n (ι ∘ y) (hy.map' ι.toLinearMap (LinearMap.ker_eq_bot.2 (ι : F →+* F).injective))

theorem linear_independent_comp_over_adjoin_range {a b : F →ₐ[AlgebraicNumbers3] Φ} (h : isLinearlyDisjoint a b) {n : ℕ} {y : Fin n → F}
    (hy : LinearIndependent AlgebraicNumbers3 y) :
    LinearIndependent (IntermediateField.adjoin AlgebraicNumbers3 (Set.range b)) (a ∘ y) := by
  letI := (b : F →+* Φ).toAlgebra
  have h' := h n y hy
  rw [Fintype.linearIndependent_iff] at h' ⊢
  intro c hc i
  have hle : IntermediateField.adjoin AlgebraicNumbers3 (Set.range b) ≤ b.fieldRange :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact AlgHom.mem_fieldRange.2 ⟨z, rfl⟩)
  choose f hf using fun j => AlgHom.mem_fieldRange.1 (hle (c j).2)
  have hApplied := h' f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hf] using hc)
  have hi := congrArg b (hApplied i)
  rw [map_zero, hf i] at hi
  exact Subtype.ext hi

theorem independence_of_pair (hPL : PiMeasureBox) {a b : F →ₐ[AlgebraicNumbers3] Φ} (h : isCompositumPair a b) :
    AreLinearlyDisjointEmbeddings (E := fun _ : Bool => F) fun j => cond j b a := by
  have hd : isLinearlyDisjoint a b := (((hPL F F).2 Φ a b).2.1.1 h).1
  have hd' : isLinearlyDisjoint b a := ((hPL F F).2 Φ a b).1 hd
  intro j n y hy
  dsimp only
  cases j
  · have e : (⋃ (j' : Bool) (_ : j' ≠ false), Set.range ⇑(cond j' b a)) = Set.range b := by ext; simp
    rw [e]
    exact linear_independent_comp_over_adjoin_range hd hy
  · have e : (⋃ (j' : Bool) (_ : j' ≠ true), Set.range ⇑(cond j' b a)) = Set.range a := by ext; simp
    rw [e]
    exact linear_independent_comp_over_adjoin_range hd' hy

theorem adjoin_iunion_pair_range_eq_top (hPL : PiMeasureBox) {a b : F →ₐ[AlgebraicNumbers3] Φ} (h : isCompositumPair a b) :
    IntermediateField.adjoin AlgebraicNumbers3 (⋃ j : Bool, Set.range ⇑(cond j b a)) = ⊤ := by
  have e : (⋃ j : Bool, Set.range ⇑(cond j b a)) = Set.range a ∪ Set.range b := by
    ext; simp [Bool.exists_bool]
  rw [e]
  exact (((hPL F F).2 Φ a b).2.1.1 h).2

theorem isRegular_product_form (hb : ProductIndependence) (ha : ProductModel) (hPL : PiMeasureBox) {a b : F →ₐ[AlgebraicNumbers3] Φ}
    (h : isCompositumPair a b) {φ : F} {x : Fin g → F} (hr : HasPositiveFiniteArchNorms φ x) :
    HasPositiveFiniteArchNorms (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x)) := by
  obtain ⟨hx, hφ, hσ⟩ := hr
  have hB : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (fun n => (cond (prodEquiv2 g n).1 b a) (x (prodEquiv2 g n).2)) :=
    hb Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (prodEquiv2 g) (fun _ => φ) (fun _ => x)
      (independence_of_pair hPL h) (adjoin_iunion_pair_range_eq_top hPL h) (fun _ => hx) (fun _ => hφ)
  have hA : ∀ σ : AlgebraicNumbers3 →+* ℂ, (∀ _ : Bool, archimedeanFormNorm σ φ x < ⊤) →
      archimedeanFormNorm σ (∏ j : Bool, (cond j b a) φ) (fun n => (cond (prodEquiv2 g n).1 b a) (x (prodEquiv2 g n).2)) =
        ∏ _j : Bool, archimedeanFormNorm σ φ x :=
    ha Bool (fun _ => F) Φ (fun j => cond j b a) g (g + g) (prodEquiv2 g) (fun _ => φ) (fun _ => x)
      (independence_of_pair hPL h) (adjoin_iunion_pair_range_eq_top hPL h) (fun _ => hx) (fun _ => hφ)
  rw [cond_family_eq_append_diag] at hB hA
  have e : a φ * b φ = ∏ j : Bool, (cond j b a) φ := by simp [Fintype.prod_bool, mul_comm]
  refine ⟨hB, mul_ne_zero ((map_ne_zero a).2 hφ) ((map_ne_zero b).2 hφ), fun σ => ?_⟩
  rw [e, hA σ fun _ => (hσ σ).2, Fintype.prod_bool]
  exact ⟨ENNReal.mul_pos (hσ σ).1.ne' (hσ σ).1.ne', ENNReal.mul_lt_top (hσ σ).2 (hσ σ).2⟩

theorem productForm_comp_endomorphism (hSystem6 : DifferentialTransfer) {φ : F} {x : Fin g → F} (hx : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x) (hφ : φ ≠ 0)
    {ι : F →ₐ[AlgebraicNumbers3] F} {k : F} (hk : tripleForm AlgebraicNumbers3 (ι φ) (ι ∘ x) = tripleForm AlgebraicNumbers3 k x) (α β : F →ₐ[AlgebraicNumbers3] Φ) :
    productTripleForm α (β.comp ι) φ x = β (k / φ) • productTripleForm α β φ x := by
  have hP : tripleForm AlgebraicNumbers3 (∏ j : Bool, (cond j β α) (cond j k φ))
      (fun n => (cond (prodEquiv2 g n).1 β α) (x (prodEquiv2 g n).2)) =
      tripleForm AlgebraicNumbers3 (∏ j : Bool, (cond j β α) (cond j (ι φ) φ))
        (fun n => (cond (prodEquiv2 g n).1 β α) (cond (prodEquiv2 g n).1 (ι ∘ x) x (prodEquiv2 g n).2)) :=
    hSystem6 Bool (fun _ => F) Φ (fun j => cond j β α) g (g + g) (prodEquiv2 g) (fun j => cond j k φ)
      (fun j => cond j (ι φ) φ) (fun _ => x) (fun j => cond j (ι ∘ x) x) (fun _ => hx)
      (fun j => by cases j; exacts [rfl, hk.symm])
  rw [cond_family_eq_append_diag, cond_family_eq_append] at hP
  simp only [Fintype.prod_bool, cond_true, cond_false] at hP
  have hβ : β k = β (k / φ) * β φ := by rw [← map_mul, div_mul_cancel₀ k hφ]
  change tripleForm AlgebraicNumbers3 (α φ * β (ι φ)) (Fin.append (α ∘ x) (β ∘ (ι ∘ x))) = _
  rw [mul_comm, ← hP, hβ, productTripleForm, ← triple_form_mul]
  congr 1
  ring

end BaseChangeCompatibility3

open BaseChangeCompatibility3 in
public theorem translation_invariance_holds : TranslationInvarianceFromDistanceBounds := by
  intro hF hPL hT F _ _ G s g φ x Φ _ _ i₁ i₂ φ' x' hr hXSpec hS
  have hx : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 x := hr.1
  have hφ : φ ≠ 0 := hr.2.1
  have hB := hF.dual_foundation
  have hM := hF.dual_foundation_step
  obtain ⟨τ, -, hμ, hTau5⟩ := hT F G s g x F Φ i₁ i₂ (AlgHom.id AlgebraicNumbers3 F) hx hXSpec
  rw [AlgHom.comp_id] at hTau5
  generalize (τ : Φ →ₐ[AlgebraicNumbers3] Φ).comp i₁ = μ at hμ hTau5
  have R₁ := isRegular_product_form hF.dual_imported_points hF.dual_points_pair hPL hXSpec hr
  have R₂ := isRegular_product_form hF.dual_imported_points hF.dual_points_pair hPL hμ hr
  obtain ⟨c₁, hc₁⟩ := (hS.2.2 _ _).1 R₁
  obtain ⟨c₂, hc₂⟩ := (hS.2.2 _ _).1 R₂
  have P₁ : tripleForm AlgebraicNumbers3 (i₁ φ * i₂ φ) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) ≠ 0 := triple_form_ne_zero_of_algebraic_independent2 hB R₁.1.1 R₁.2.1
  have hC1Ne : c₁ ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul, ← zero_mul (0 : Φ), triple_form_mul (0 : Φ), zero_smul] at hc₁
    exact P₁ hc₁
  have hEvalAppend : tripleForm AlgebraicNumbers3 (μ φ * i₂ φ) (Fin.append (μ ∘ x) (i₂ ∘ x)) =
      tripleForm AlgebraicNumbers3 (algebraMap AlgebraicNumbers3 Φ (c₂ / c₁) * (i₁ φ * i₂ φ)) (Fin.append (i₁ ∘ x) (i₂ ∘ x)) := by
    rw [hc₂, triple_form_mul (algebraMap AlgebraicNumbers3 Φ c₂), triple_form_mul (algebraMap AlgebraicNumbers3 Φ (c₂ / c₁)), hc₁,
      triple_form_mul (algebraMap AlgebraicNumbers3 Φ c₁), smul_smul, ← map_mul, div_mul_cancel₀ c₂ hC1Ne]
  have carry : ∀ {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers3 Ω] (a b c : F →ₐ[AlgebraicNumbers3] Ω), isLinearlyDisjoint a b →
      G.pt c = G.pt a + G.pt b → productTripleForm c b φ x = algebraMap AlgebraicNumbers3 Ω (c₂ / c₁) • productTripleForm a b φ x := by
    intro Ω _ _ a b c hd hc
    obtain ⟨l, rfl, rfl⟩ := ((hPL F F).2 Ω a b).2.2 Φ i₁ i₂ hXSpec hd
    have hCEq : c = l.comp μ := G.injective _ _ (by
      rw [hc, ← G.map_pt l i₁, ← G.map_pt l i₂, ← G.map_pt l μ, hTau5, map_add])
    subst hCEq
    rw [productForm_comp l μ i₂ φ x, productForm_comp l i₁ i₂ φ x]
    exact invariant_form_map_smul hM l _ hEvalAppend
  obtain ⟨ι, hι⟩ := G.neg
  obtain ⟨k, hk, -⟩ := ((hB AlgebraicNumbers3 F g x).2.2 hx).1 (tripleForm AlgebraicNumbers3 (ι φ) (ι ∘ x))
  have hKNeZero : k ≠ 0 := by
    rintro rfl
    rw [← zero_mul (0 : F), triple_form_mul (0 : F), zero_smul] at hk
    exact triple_form_ne_zero_of_algebraic_independent2 hB (hx.1.map' (ι : F →+* F).injective) ((map_ne_zero ι).2 hφ) hk
  have hMuI2 : isLinearlyDisjoint μ i₂ := (((hPL F F).2 Φ μ i₂).2.1.1 hμ).1
  have hd' : isLinearlyDisjoint μ (i₂.comp ι) :=
    ((hPL F F).2 Φ (i₂.comp ι) μ).1 (linear_disjoint_comp_left ι (((hPL F F).2 Φ μ i₂).1 hMuI2))
  have hPtEq : G.pt i₁ = G.pt μ + G.pt (i₂.comp ι) := by
    rw [hTau5, ← G.map_pt i₂ ι, hι, map_neg, G.map_pt i₂ (AlgHom.id AlgebraicNumbers3 F), AlgHom.comp_id, add_neg_cancel_right]
  have K := carry μ (i₂.comp ι) i₁ hd' hPtEq
  rw [productForm_comp_endomorphism hF.dual_foundation_pair hx hφ hk i₁ i₂, productForm_comp_endomorphism hF.dual_foundation_pair hx hφ hk μ i₂]
    at K
  have key₁ : productTripleForm μ i₂ φ x = algebraMap AlgebraicNumbers3 Φ (c₂ / c₁) • productTripleForm i₁ i₂ φ x :=
    hEvalAppend.trans (triple_form_mul _ _ _)
  rw [key₁, smul_smul, smul_smul, ← sub_eq_zero, ← sub_smul] at K
  have hu : i₂ (k / φ) ≠ 0 := (map_ne_zero i₂).2 (div_ne_zero hKNeZero hφ)
  have hε : c₂ / c₁ * (c₂ / c₁) = 1 := by
    have h0 := (smul_eq_zero.1 K).resolve_right P₁
    have h1 : i₂ (k / φ) * (1 - algebraMap AlgebraicNumbers3 Φ (c₂ / c₁ * (c₂ / c₁))) = 0 := by
      rw [map_mul, ← h0]; ring
    have h2 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hu)
    exact (algebraMap AlgebraicNumbers3 Φ).injective (by rw [← h2, map_one])
  refine ⟨hx, hφ, ?_⟩
  intro Ω _ _ a b c hab hc
  show productTripleForm c b φ x = productTripleForm a b φ x ∨ productTripleForm c b φ x = -productTripleForm a b φ x
  rw [carry a b c (((hPL F F).2 Ω a b).2.1.1 hab).1 hc]
  rcases mul_self_eq_one_iff.1 hε with h | h
  · left; rw [h, map_one, one_smul]
  · right; rw [h, map_neg, map_one, neg_one_smul]

end ArithmeticCore.AbelianHeights2.Semistable2
