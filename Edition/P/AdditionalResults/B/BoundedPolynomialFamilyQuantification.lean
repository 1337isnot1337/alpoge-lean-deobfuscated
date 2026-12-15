/- Reading edition
Uses finite coefficient arrays to establish definability of existential quantification
over polynomial families with a prescribed total degree bound.
-/

import P.AdditionalResults.U.UniformDefinabilityOfDynamicalPredicates
import P.AdditionalResults.D.DefinabilityRulesForIndexedFamilies

set_option autoImplicit false
noncomputable section
namespace Complexes.EffectiveFieldBounds
open MvPolynomial Bound2.A Complexes.FirstOrder3 Complexes.IndexedDefinability
section
variable (K : GaloisBasis) {Γ Δ Θ : EncodedContext} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {n : Γ.α → ℕ} {σ : Δ.α → Γ.α}
include K
theorem morphism_comp2 (s : HomogeneousSelfMap Γ Δ σ) {τ : Θ.α → Δ.α} (t : HomogeneousSelfMap Δ Θ τ) : HomogeneousSelfMap Γ Θ fun b => σ (τ b) := morphism_comp K s t
theorem hFactorPos2 (s : HomogeneousSelfMap Γ Δ σ) {v : ∀ b, ι (σ b)} (h : Datum2 Δ v) : HomogeneousSelfMap (Γ.finiteIndex ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ s).2.1 v h
theorem sort_word2 (t : IsPrimrecBoundedIndex Γ ι) (h : bigN Γ n) : IsPrimrecBoundedIndex Γ fun a => Fin (n a) → Option (ι a) := ((K.sort_closure_properties Γ _ ι n).2.2.1 ((K.sort_closure_properties Γ ι ι n).2.2.1 t).1).2.1 h
theorem row {x : ∀ a, κ a × ι a → ℂ} (h : Vec2 Γ x) : Vec2 (Γ.finiteIndex κ) fun z i => x z.1 (z.2, i) := by
  have s := index_projection_morphism K (Γ.finiteIndex κ) fun z => ι z.1
  exact (definable_comp_apply2 K (morphism_comp2 K (index_projection_morphism K Γ κ) s) h (v := fun b => (b.1.2, b.2)) (hCofWeight K (hSizeBound17 K s (isIndex_snd K Γ κ)) (isIndex_snd K (Γ.finiteIndex κ) fun z => ι z.1) :) :)
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : IsPrimrecBoundedIndex Γ ι) (t' : IsPrimrecBoundedIndex Γ κ)
include t t'
theorem constructible_zeroLocus {P : ∀ a, κ a → Place2 (ι a)} (p : IsDefinablePolynomialFamily (Γ.finiteIndex κ) fun z => P z.1 z.2) : DefinableSetFamily Γ fun a => {x | ∀ i, eval x (P a i) = 0} := by
  have s := morphism_sigma_fst K Γ ι
  have s' := index_projection_morphism K (Γ.flattenMatrix ι) fun z => κ z.1
  have q := isPolynomial_pullback K (hFactorPos2 K (morphism_comp2 K s s') (isIndex_snd K (Γ.flattenMatrix ι) fun z => κ z.1)) p
  have x := isVector_pullback K s' (family_snd2 K Γ ι)
  have y := hOrth3 K (morphism_comp2 K s s') t
  have z := eq K (definable_eval K y q x) (definable_zero2 K _)
  exact (isFormula_forall_index3 K (hOrth3 K s t') z :)
theorem isFormula_exists_bounded_poly_family (hn : bigN Γ n) (Φ : ∀ a, (κ a → Place2 (ι a)) → Prop)
    (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ P : ∀ b, κ (σ b) → Place2 (ι (σ b)), (IsDefinablePolynomialFamily (Δ.finiteIndex fun b => κ (σ b)) fun z => P z.1 z.2) → IsFormula Δ fun b => Φ (σ b) (P b)) :
    IsFormula Γ fun a => ∃ P : κ a → Place2 (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P := by
  have w := ((K.right_base_of_compatible_forms Γ ι t).1 n hn).1
  have s := morphism_sigma_fst K Γ fun a => κ a × (Fin (n a) → Option (ι a))
  have s' := morphism_comp2 K s (index_projection_morphism K (Γ.flattenMatrix fun a => κ a × (Fin (n a) → Option (ι a))) fun z => κ z.1)
  have x := row K (κ := fun z => κ z.1) (ι := fun z => Fin (n z.1) → Option (ι z.1)) (Γ := Γ.flattenMatrix fun a => κ a × (Fin (n a) → Option (ι a))) (family_snd2 K Γ _)
  have q := ((K.right_base_of_compatible_forms _ _ (hOrth3 K s' t)).1 _ (hSizeBound17 K s' hn)).2.1 _ x
  have r := h _ _ s (fun z k => polyOfCoeffs9 fun u => z.2 (k, u)) q
  refine isFormula_congr (isFormula_exists_point K (lift6 K t' (sort_word2 K t hn)) r) fun a => ⟨fun ⟨P, d, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, fun k => (w a _).2 ⟨_, rfl⟩, e⟩⟩
  choose c hc using fun k => (w a (P k)).1 (d k)
  exact ⟨fun q => c q.1 q.2, (congrArg (Φ a) (_root_.funext hc)).mp e⟩
end

theorem bounded_quantifier_definability : ClosureComparison.BoundedQuantifierDefinability := by
  intro K Γ ι _ _ t n hn
  refine ⟨fun Φ h => (K.bdd Γ ι t n hn).1 Φ (h _ _ (index_projection_morphism K Γ fun _ => ℕ) _ (isIndex_snd K Γ fun _ => ℕ)), fun κ _ _ Φ t' => isFormula_exists_bounded_poly_family K t t' hn Φ, fun U Φ u h => ?_⟩
  exact isFormula_congr (isFormula_exists_bounded_poly_family K t (sort_fin2 K hn) hn (fun a A => Φ a {x ∈ U a | ∀ i, eval x (A i) = 0}) fun Δ σ s P p =>
    h Δ σ s (fun b => {x ∈ U (σ b) | ∀ i, eval x (P b i) = 0}) (isFormula_and2 K (pS K s u) (constructible_zeroLocus K (hOrth3 K s t) (hOrth3 K s (sort_fin2 K hn)) (P := P) p) :)) fun a => ⟨fun ⟨_, ⟨A, d, e⟩, f⟩ => ⟨A, d, e ▸ f⟩, fun ⟨A, d, f⟩ => ⟨_, ⟨A, d, rfl⟩, f⟩⟩
end Complexes.EffectiveFieldBounds
