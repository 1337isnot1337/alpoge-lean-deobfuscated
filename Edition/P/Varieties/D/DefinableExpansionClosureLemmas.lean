/- Reading edition
Shows that scaled homogeneous expansions of indexed polynomial families survive definable
specialization and reindexing along morphisms, and that such expansions yield definable
vanishing, injectivity and proportionality statements.
-/

import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E.LadderCompactness
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi

variable (K : GaloisBasis) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, NatCoded (J a)] [∀ a, NatCoded (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {e : Γ.α → ℕ} {x y : ∀ a, V a → ℂ} {S : ∀ a, Set (V a → ℂ)}
include K
theorem hasExpansion_comp_of_homogeneousSelfMap (m : HomogeneousSelfMap Γ Δ σ) (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : Datum2 Δ j) : IsDefinablePolynomialFamily Δ fun b => G (σ b) (j b) :=
  (isPolynomial_pullback K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem expansion_eval_definable_index (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) {j : ∀ a, J a} (hj : Datum2 Γ j) : IsDefinablePolynomialFamily Γ fun a => G a (j a) := (hasExpansion_comp_of_homogeneousSelfMap K (K.mor Γ J).1 h hj :)
theorem hPointwise6 (m : HomogeneousSelfMap Γ Δ σ) (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) : IsDefinablePolynomialFamily (Δ.finiteIndex fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (hasExpansion_comp_of_homogeneousSelfMap K (computable_comp3 K m (index_projection_morphism K Δ fun b => J (σ b))) h (isIndex_snd K Δ fun b => J (σ b)) :)
theorem hasExpansion_comp_index (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) {ι : ∀ a, Fin (e a) → J a} (hι : Datum2 Γ ι) : IsDefinablePolynomialFamily (Γ.finiteIndex fun a => Fin (e a)) fun z => (G z.1 ∘ ι z.1) z.2 :=
  (hasExpansion_comp_of_homogeneousSelfMap K (index_projection_morphism K Γ fun a => Fin (e a)) h (isIndex_fin_apply K (hSizeBound17 K (index_projection_morphism K Γ fun a => Fin (e a)) hι) (isIndex_snd K Γ fun a => Fin (e a))) :)
theorem definable_sum_inr {v : ∀ a, V a} (h : Datum2 Γ v) : Datum2 Γ fun a => (.inr (v a) : J a ⊕ V a) := ((K.sort_closure_properties Γ V J fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem unit_univ_has_local_expansion (Γ : EncodedContext) : DefinableSetFamily Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := isFormula_congr (eq K (definable_zero2 K _) (definable_zero2 K _)) fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
theorem hasExpansion_prod_translates (he : bigN Γ e) (hx : Vec2 Γ x) : IsDefinablePolynomialFamily (Γ.finiteIndex fun a => Fin (e a) → V a) fun z => ∏ i, (X (z.2 i) - C (x z.1 (z.2 i)) : MvPolynomial (V z.1) ℂ) := by
  have m := index_projection_morphism K Γ fun a => Fin (e a) → V a
  refine ⟨⟨_, is_nat_comp K m he, fun z => (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ((totalDegree_C _).trans_le zero_le_one))).trans (by simp))⟩, ?_⟩
  have m1 := morphism_sigma_fst K (Γ.finiteIndex fun a => Fin (e a) → V a) fun z => V z.1
  have hSigmaIso := index_projection_morphism K ((Γ.finiteIndex fun a => Fin (e a) → V a).flattenMatrix fun z => V z.1) fun z => Fin (e z.1.1)
  have d := isIndex_fin_apply K (hSizeBound17 K (computable_comp3 K m1 hSigmaIso) (isIndex_snd K Γ fun a => Fin (e a) → V a)) (isIndex_snd K ((Γ.finiteIndex fun a => Fin (e a) → V a).flattenMatrix fun z => V z.1) fun z => Fin (e z.1.1))
  have s := pathValue K (definable_comp_apply2 K hSigmaIso (family_snd2 K (Γ.finiteIndex fun a => Fin (e a) → V a) fun z => V z.1) d) (definable_comp_apply2 K (computable_comp3 K (computable_comp3 K m m1) hSigmaIso) hx d)
  exact isScalar_congr (prob K (sort_fin2 K (is_nat_comp K (computable_comp3 K m m1) he)) s) fun z => by simp
variable [∀ a, Fintype (V a)] (t : IsPrimrecBoundedIndex Γ V)
include t
theorem isFormula_exists_of_pullbacks {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, V (σ b), Datum2 Δ i → IsFormula Δ fun b => Φ (σ b) (i b)) : IsFormula Γ fun a => ∃ i, Φ a i :=
  (isFormula_exists_index2 K t (h _ _ (index_projection_morphism K Γ V) _ (isIndex_snd K Γ V)) :)
theorem admissible_dot_product (hx : Vec2 Γ x) (hy : Vec2 Γ y) : AdmissibleSubspaceSequence Γ fun a => ∑ i, x a i * y a i := (scaleChain K t (segmentProfile K hx hy) :)
theorem isFormula_forall_mem_of_pointwise (s : DefinableSetFamily Γ S) {Φ : ∀ a, (V a → ℂ) → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, Vec2 Δ x → IsFormula Δ fun b => Φ (σ b) (x b)) :
    IsFormula Γ fun a => ∀ x ∈ S a, Φ a x :=
  is_formula_forall_vector K t fun Δ σ m x hx => isFormula_imp K (mem_hom_iff_intertwines K (hOrth3 K m t) (pS K m s) hx) (h Δ σ m x hx)
theorem isFormula_linear_form_vanishing_eq_zero (s : DefinableSetFamily Γ S) : IsFormula Γ fun a => ∀ l : V a → ℂ, (∀ x ∈ S a, ∑ i, l i * x i = 0) → l = 0 :=
  is_formula_forall_vector K t fun Δ _ m _ hl => isFormula_imp K (isFormula_forall_mem_of_pointwise K (hOrth3 K m t) (pS K m s) fun Θ _ m' _ hx => eq K (admissible_dot_product K (hOrth3 K (computable_comp3 K m m') t) (isVector_pullback K m' hl) hx) (definable_zero2 K Θ))
    (isFormula_family_eq K (hOrth3 K m t) hl (y := fun _ => 0) (definable_zero2 K _))
theorem vanishing_characterization (s : DefinableSetFamily Γ S) {f : ∀ a, MvPolynomial (V a) ℂ} (hf : IsDefinablePolynomialFamily Γ f) : IsFormula Γ fun a => ∀ x ∈ S a, eval x (f a) = 0 :=
  isFormula_forall_mem_of_pointwise K t s fun Δ _ m _ hx => eq K (definable_eval K (hOrth3 K m t) (isPolynomial_pullback K m hf) hx) (definable_zero2 K Δ)
theorem isFormula_exists_linear_form_of_proportional (s : DefinableSetFamily Γ S) (he : bigN Γ e) {g : ∀ a, V a → MvPolynomial (V a) ℂ} (hg : IsDefinablePolynomialFamily (Γ.finiteIndex V) fun z => g z.1 z.2) :
    IsFormula Γ fun a => (∀ x ∈ S a, ∀ l l', x l' ^ e a * eval x (g a l) = x l ^ e a * eval x (g a l')) →
      ∃ f : V a → ℂ, ∀ x ∈ S a, ∀ l, eval x (g a l) = x l ^ e a * ∑ i, f i * x i := by
  have k : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ (x : ∀ b, V (σ b) → ℂ) (l l' : ∀ b, V (σ b)), Vec2 Δ x → Datum2 Δ l → Datum2 Δ l' →
      AdmissibleSubspaceSequence Δ fun b => x b (l' b) ^ e (σ b) * eval (x b) (g (σ b) (l b)) := fun Δ σ m x l l' hx hl hl' =>
    segmentProfile K (scale2 K (definable_apply K hx hl') (is_nat_comp K m he)) (definable_eval K (hOrth3 K m t) (hasExpansion_comp_of_homogeneousSelfMap K m hg hl) hx)
  refine isFormula_imp K (isFormula_forall_mem_of_pointwise K t s fun Δ σ m x hx => hActive K (hOrth3 K m t) fun Θ τ m₁ l hl => hActive K (hOrth3 K (computable_comp3 K m m₁) t) fun Ξ ρ m₂ l' hl' => ?_)
    (is_formula_exists_vector K t fun Δ σ m f hf => isFormula_forall_mem_of_pointwise K (hOrth3 K m t) (pS K m s) fun Θ τ m₁ x hx => hActive K (hOrth3 K (computable_comp3 K m m₁) t) fun Ξ ρ m₂ l hl => ?_)
  · have hx' := isVector_pullback K (computable_comp3 K m₁ m₂) hx
    have hl₂ := hSizeBound17 K m₂ hl
    exact (eq K (k Ξ _ (computable_comp3 K (computable_comp3 K m m₁) m₂) _ _ _ hx' hl₂ hl') (k Ξ _ (computable_comp3 K (computable_comp3 K m m₁) m₂) _ _ _ hx' hl' hl₂) :)
  · have M := computable_comp3 K (computable_comp3 K m m₁) m₂
    have hx' := isVector_pullback K m₂ hx
    have hf' := isVector_pullback K (computable_comp3 K m₁ m₂) hf
    exact (eq K (definable_eval K (hOrth3 K M t) (hasExpansion_comp_of_homogeneousSelfMap K M hg hl) hx') (segmentProfile K (scale2 K (definable_apply K hx' hl) (is_nat_comp K M he)) (admissible_dot_product K (hOrth3 K M t) hf' hx')) :)
end ProjectiveVarieties2.E.LadderCompactness
