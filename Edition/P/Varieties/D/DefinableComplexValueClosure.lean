/- Reading edition
Proves definable complex values are closed under conditionals, finite sums and products,
row products and composition, and that vanishing, injectivity and a dual basis identity
are definable formulas.
-/

import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults
import P.Hypersurfaces.D.DefinabilityApiReexports
import P.Varieties.A.AnalyticBoundsAndLogarithmicTensors

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E.RationalCertificateDefinability
open Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi

variable (K : GaloisBasis) {Γ : EncodedContext} {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] {m p k q c : Γ.α → ℕ} {F G : Γ.α → ℂ}
include K

theorem definable_ite3 {P : Γ.α → Prop} (d : DecidablePred P) (h : IsFormula Γ P) (hF : AdmissibleSubspaceSequence Γ F) (hG : AdmissibleSubspaceSequence Γ G) :
    AdmissibleSubspaceSequence Γ fun a => @ite _ (P a) (d a) (F a) (G a) := (K.termClosure_of_core.1 Γ F G hF hG).2.2.2.2.2 P h

section
variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem isFormula_exists_of_pullbacks {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → IsFormula Δ fun b => Φ (σ b) (i b)) :
    IsFormula Γ fun a => ∃ i, Φ a i :=
  isFormula_exists_index2 K t (P := fun z => Φ z.1 z.2) (h _ _ (index_projection_morphism K Γ ι) _ (isIndex_snd K Γ ι))
theorem admissible_sum_of_pullbacks {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → AdmissibleSubspaceSequence Δ fun b => x (σ b) (i b)) :
    AdmissibleSubspaceSequence Γ fun a => ∑ i, x a i := (K.termClosure_of_core.2.2.2 Γ ι t x (isVector_of_coords K h)).1
theorem definable_prod3 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, ι (σ b), Datum2 Δ i → AdmissibleSubspaceSequence Δ fun b => x (σ b) (i b)) :
    AdmissibleSubspaceSequence Γ fun a => ∏ i, x a i := (K.termClosure_of_core.2.2.2 Γ ι t x (isVector_of_coords K h)).2.1
theorem formula_eq_zero {x : ∀ a, ι a → ℂ} (h : Vec2 Γ x) : IsFormula Γ fun a => x a = 0 := isFormula_family_eq K t (y := fun _ _ => 0) h (definable_zero2 K _)
end

theorem definable_vectorTimesRow {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {w : ∀ a, Fin (m a) → Fin (p a) → ℂ} (hm : bigN Γ m) (hp : bigN Γ p) (hπ : Vec2 Γ π)
    (hw : Vec2 Γ fun a (r : Fin (m a) × Fin (p a)) => w a r.1 r.2) : AdmissibleSubspaceSequence Γ fun a => multilinearContract (π a) (w a) :=
  admissible_sum_of_pullbacks K (isType_fin_arrow K (sort_fin2 K hp) hm) (x := fun a I => π a I * ∏ i, w a i (I i)) fun _ σ s I hI =>
    segmentProfile K (definable_comp_apply2 K s hπ hI :) (definable_prod3 K (sort_fin2 K (is_nat_comp K s hm)) (x := fun e i => w (σ e) i (I e i)) fun _ _ s' _ hi =>
      (definable_comp_apply2 K (computable_comp3 K s s') hw (hCofWeight K hi (isIndex_fin_apply K (hSizeBound17 K s' hI :) hi)) :))

theorem inj {f : ∀ a, Fin (p a) → Fin (k a)} (hp : bigN Γ p) (hf : Datum2 Γ f) : IsFormula Γ fun a => (f a).Injective :=
  hActive K (sort_fin2 K hp) (Φ := fun a i => ∀ j, f a i = f a j → i = j) fun _ σ s i hi =>
    hActive K (sort_fin2 K (is_nat_comp K s hp)) (Φ := fun e j => f (σ e) (i e) = f (σ e) j → i e = j) fun _ _ s' _ hj =>
      isFormula_imp K (isFormula_index_eq3 K (isIndex_fin_apply K (hSizeBound17 K (computable_comp3 K s s') hf :) (hSizeBound17 K s' hi :)) (isIndex_fin_apply K (hSizeBound17 K (computable_comp3 K s s') hf :) hj)) (isFormula_index_eq3 K (hSizeBound17 K s' hi :) hj)

theorem admissible_comp {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} (hf : Datum2 Γ f) (hξ : Vec2 Γ ξ) : Vec2 Γ fun a => ξ a ∘ f a :=
  isVector_of_coords K fun _ _ s _ hi => (definable_comp_apply2 K s hξ (isIndex_fin_apply K (hSizeBound17 K s hf :) hi) :)

theorem definable_option_mul_multilinear_contract {τ : ∀ a, Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hm : bigN Γ m)
    (hp : bigN Γ p) (hτ : Vec2 Γ τ) (hπ : Vec2 Γ π) (ht : Vec2 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    Vec2 Γ fun a (u : Option (Fin (p a)) × (Fin (m a) → Fin (q a))) => u.1.elim 1 (τ a) * multilinearContract (π a) (t a ∘ u.2) :=
  isVector_of_coords K fun _ σ s u hu => segmentProfile K (definable_comp_apply2 K s (isVector_option_elim_one K (sort_fin2 K hp) hτ) (isIndex_prod_components K hu).1 :)
    (definable_vectorTimesRow K (w := fun e => t (σ e) ∘ (u e).2) (is_nat_comp K s hm) (is_nat_comp K s hp) (isVector_pullback K s hπ :) (isVector_of_coords K fun _ _ s' _ hr =>
      (definable_comp_apply2 K (computable_comp3 K s s') ht (hCofWeight K (isIndex_fin_apply K (hSizeBound17 K s' (isIndex_prod_components K hu).2 :) (isIndex_prod_components K hr).1) (isIndex_prod_components K hr).2) :)))

theorem formula_dual_basis_identity (M : FormulaClosureProperties) {f : ∀ a, Fin (p a) → Fin (k a)} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
    {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : bigN Γ p) (hk : bigN Γ k) (hq : bigN Γ q) (hf : Datum2 Γ f) (hz : Vec2 Γ z)
    (hWitness : Vec2 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) (ht : Vec2 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    IsFormula Γ fun a => ∀ j i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0 :=
  hActive K (sort_fin2 K hp) (Φ := fun a j => ∀ i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0) fun _ σ s j hj =>
    hActive K (sort_fin2 K (is_nat_comp K s hk)) (Φ := fun e i => ∑ l, t (σ e) l (j e) * (v (σ e) l i / z (σ e) l) = if i = f (σ e) (j e) then 1 else 0)
      fun _ ρ s' i hi => by
        have s₂ := computable_comp3 K s s'
        have a := admissible_sum_of_pullbacks K (sort_fin2 K (is_nat_comp K s₂ hq)) (x := fun e l => t (σ (ρ e)) l (j (ρ e)) * (v (σ (ρ e)) l (i e) / z (σ (ρ e)) l))
          fun _ _ s₃ _ hl => segmentProfile K (definable_comp_apply2 K (computable_comp3 K s₂ s₃) ht (hCofWeight K hl (hSizeBound17 K (computable_comp3 K s' s₃) hj :)) :)
            (M.2.1 _ _ _ (definable_comp_apply2 K (computable_comp3 K s₂ s₃) hWitness (hCofWeight K hl (hSizeBound17 K s₃ hi :)) :) (definable_comp_apply2 K (computable_comp3 K s₂ s₃) hz hl :)).2
        exact eq K a (definable_ite3 K _ (isFormula_index_eq3 K hi (isIndex_fin_apply K (hSizeBound17 K s₂ hf :) (hSizeBound17 K s' hj :))) (definable_one2 K _) (definable_zero2 K _))

end ProjectiveVarieties2.E.RationalCertificateDefinability
