/- Reading edition
Proves that conditions on evaluated partial derivatives, linear independence of jets and
scaled homogeneous expansions are definable uniformly in families of complex polynomial
systems with bounded data.
-/

import P.Varieties.D.DefinableExpansionClosureLemmas
import P.Varieties.D.DefinableScalarSetCharacterization

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.C.Weighted3
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi ProjectiveVarieties2.E
attribute [local irreducible] IsDefinablePolynomialFamily AdmissibleSubspaceSequence IsFormula Datum2 IsPrimrecBoundedIndex HomogeneousSelfMap

variable (K : GaloisBasis) {Γ : EncodedContext} {V A B I : Γ.α → Type} [∀ a, NatCoded (V a)] [∀ a, NatCoded (A a)] [∀ a, NatCoded (B a)] [∀ a, NatCoded (I a)] [∀ a, Fintype (V a)]
  (t : IsPrimrecBoundedIndex Γ V) {x : ∀ a, V a → ℂ} {E m : Γ.α → ℕ} {S : ∀ a, Set (V a → ℂ)}
include K t

theorem directional_derivative_mem {f : ∀ a, MvPolynomial (V a) ℂ} (hf : IsDefinablePolynomialFamily Γ f) (hx : Vec2 Γ x) {w : ∀ a, V a → ℂ} (hw : Vec2 Γ w) :
    AdmissibleSubspaceSequence Γ fun a => ∑ i, eval (x a) (pderiv i (f a)) * w a i :=
  FermionicMatrices.admissible_sum_of_pointwise K t (x := fun a i => eval (x a) (pderiv i (f a)) * w a i) fun _ σ m _ hi =>
    segmentProfile K (definable_eval K (x := fun b => x (σ b)) (hOrth3 K m t) (isPolynomial_pderiv K (hOrth3 K m t) (isPolynomial_pullback K m hf) hi) (isVector_pullback K m hx)) (definable_comp_apply2 K m hw hi)

theorem cross_term_mem {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ} (hh : IsDefinablePolynomialFamily (Γ.finiteIndex fun a => V a × A a) fun z => h z.1 z.2)
    (hM : IsDefinablePolynomialFamily (Γ.finiteIndex fun a => A a × B a) fun z => M z.1 z.2) (hE : bigN Γ E) (hm : bigN Γ m) (hx : Vec2 Γ x) {u u' : ∀ a, V a × A a} {κ : ∀ a, B a} (hu : Datum2 Γ u)
    (hu' : Datum2 Γ u') (hκ : Datum2 Γ κ) : AdmissibleSubspaceSequence Γ fun a => x a (u' a).1 ^ E a * eval (x a) (h a (u a)) * eval (x a) (M a ((u' a).2, κ a)) ^ m a := by
  have a1 := scale2 K (definable_apply K hx (isIndex_prod_components K hu').1) hE
  have a2 := definable_eval K (x := x) t (LadderCompactness.expansion_eval_definable_index K (G := h) hh hu) hx
  have a3 := definable_eval K (x := x) t (LadderCompactness.expansion_eval_definable_index K (G := M) hM (hCofWeight K (isIndex_prod_components K hu').2 hκ)) hx
  exact segmentProfile K (segmentProfile K a1 a2) (scale2 K a3 hm)

variable [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (I a)] (hAIdx : IsPrimrecBoundedIndex Γ A) (hBIdx : IsPrimrecBoundedIndex Γ B) (hIIdx : IsPrimrecBoundedIndex Γ I)

include hAIdx hBIdx in
theorem cross_term_eq_of_localExpansion (s : DefinableSetFamily Γ S) {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ}
    (hh : IsDefinablePolynomialFamily (Γ.finiteIndex fun a => V a × A a) fun z => h z.1 z.2) (hM : IsDefinablePolynomialFamily (Γ.finiteIndex fun a => A a × B a) fun z => M z.1 z.2) (hE : bigN Γ E) (hm : bigN Γ m) {u : ∀ a, V a × A a} (hu : Datum2 Γ u) :
    IsFormula Γ fun a => ∀ v : (V a × A a) × B a, ∀ x ∈ S a, x v.1.1 ^ E a * eval x (h a (u a)) * eval x (M a (v.1.2, v.2)) ^ m a =
      x (u a).1 ^ E a * eval x (h a v.1) * eval x (M a ((u a).2, v.2)) ^ m a := by
  refine hActive K (lift6 K (lift6 K t hAIdx) hBIdx) fun Δ σ n v hvType => ?_
  refine LadderCompactness.isFormula_forall_mem_of_pointwise K (hOrth3 K n t) (pS K n s) (Φ := fun b x => x (v b).1.1 ^ E (σ b) * eval x (h (σ b) (u (σ b))) * eval x (M (σ b) ((v b).1.2, (v b).2)) ^ m (σ b) =
    x (u (σ b)).1 ^ E (σ b) * eval x (h (σ b) (v b).1) * eval x (M (σ b) ((u (σ b)).2, (v b).2)) ^ m (σ b)) fun Θ τ n' x hx => ?_
  have c := computable_comp3 K n n'
  have k := fun u u' hu hu' => cross_term_mem K (hOrth3 K c t) (h := fun b => h (σ (τ b))) (M := fun b => M (σ (τ b))) (LadderCompactness.hPointwise6 K c (G := h) hh) (LadderCompactness.hPointwise6 K c (G := M) hM)
    (is_nat_comp K c hE) (is_nat_comp K c hm) hx (u := u) (u' := u') hu hu' (hSizeBound17 K n' (isIndex_prod_components K hvType).2 :)
  exact eq K (k _ _ (hSizeBound17 K c hu :) (hSizeBound17 K n' (isIndex_prod_components K hvType).1 :)) (k _ _ (hSizeBound17 K n' (isIndex_prod_components K hvType).1 :) (hSizeBound17 K c hu :))

variable {g : ∀ a, I a → MvPolynomial (V a) ℂ} (hg : IsDefinablePolynomialFamily (Γ.finiteIndex I) fun z => g z.1 z.2) (hx : Vec2 Γ x) {w : ∀ a, B a → V a → ℂ}
  (hw : Vec2 Γ fun a (u : B a × V a) => w a u.1 u.2)
include hBIdx hIIdx hg hx hw

theorem isFormula_tangent_vanishing : IsFormula Γ fun a => ∀ b j, ∑ i, eval (x a) (pderiv i (g a j)) * w a b i = 0 := by
  refine hActive K hBIdx fun Δ σ n b hb => ?_
  refine hActive K (hOrth3 K n hIIdx) (Φ := fun z j => ∑ i, eval (x (σ z)) (pderiv i (g (σ z) j)) * w (σ z) (b z) i = 0) fun Θ τ n' j hj => ?_
  have c := computable_comp3 K n n'
  exact eq K (directional_derivative_mem K (hOrth3 K c t) (x := fun z => x (σ (τ z))) (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K c (G := g) hg hj) (isVector_pullback K c hx) (FermionicMatrices.row K c (g := w) hw (hSizeBound17 K n' hb :))) (definable_zero2 K Θ)

theorem isFormula_independence_condition : IsFormula Γ fun a => ∀ c : I a → ℂ, ∑ i, c i * eval (x a) (g a i) = 0 →
    (∀ b, ∑ i, c i * ∑ j, eval (x a) (pderiv j (g a i)) * w a b j = 0) → c = 0 := by
  refine is_formula_forall_vector K hIIdx fun Δ σ n c hc => isFormula_imp K (eq K ?_ (definable_zero2 K Δ)) (isFormula_imp K ?_ ?_)
  · refine FermionicMatrices.admissible_sum_of_pointwise K (hOrth3 K n hIIdx) (x := fun z i => c z i * eval (x (σ z)) (g (σ z) i)) fun Θ τ n' i hi => ?_
    have k := computable_comp3 K n n'
    exact segmentProfile K (definable_comp_apply2 K n' hc hi) (definable_eval K (x := fun z => x (σ (τ z))) (hOrth3 K k t) (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K k (G := g) hg hi) (isVector_pullback K k hx))
  · refine hActive K (hOrth3 K n hBIdx) (Φ := fun z b => ∑ i, c z i * ∑ j, eval (x (σ z)) (pderiv j (g (σ z) i)) * w (σ z) b j = 0)
      fun Θ τ n' b hb => eq K ?_ (definable_zero2 K Θ)
    have k := computable_comp3 K n n'
    refine FermionicMatrices.admissible_sum_of_pointwise K (hOrth3 K k hIIdx) (x := fun z i => c (τ z) i * ∑ j, eval (x (σ (τ z))) (pderiv j (g (σ (τ z)) i)) * w (σ (τ z)) (b z) j)
      fun Λ ρ n'' i hi => ?_
    have k' := computable_comp3 K k n''
    exact segmentProfile K (definable_comp_apply2 K (computable_comp3 K n' n'') hc hi) (directional_derivative_mem K (hOrth3 K k' t) (x := fun z => x (σ (τ (ρ z)))) (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K k' (G := g) hg hi) (isVector_pullback K k' hx)
      (FermionicMatrices.row K k' (g := w) hw (hSizeBound17 K n'' hb :)))
  · exact isFormula_congr (hActive K (hOrth3 K n hIIdx) (Φ := fun z i => c z i = 0) fun Θ τ n' i hi => eq K (definable_comp_apply2 K n' hc hi) (definable_zero2 K Θ)) fun _ => funext_iff

omit hx hw in
include hAIdx in
theorem ex (s : DefinableSetFamily Γ S) {U : Γ.α → Type} [∀ a, NatCoded (U a)] [∀ a, Fintype (U a)] (hUIdx : IsPrimrecBoundedIndex Γ U) {h : ∀ a, A a × U a → MvPolynomial (V a) ℂ}
    (hh : IsDefinablePolynomialFamily (Γ.finiteIndex fun a => A a × U a) fun z => h z.1 z.2) : IsFormula Γ fun a => ∃ (x : V a → ℂ) (u : U a) (w : B a → V a → ℂ), x ∈ S a ∧
      (∀ b j, ∑ i, eval x (pderiv i (g a j)) * w b i = 0) ∧ ∀ c : A a → ℂ, ∑ i, c i * eval x (h a (i, u)) = 0 →
        (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (h a (i, u))) * w b j = 0) → c = 0 := by
  refine is_formula_exists_vector K t fun Δ σ n x hx => ?_
  refine LadderCompactness.isFormula_exists_of_pullbacks K (hOrth3 K n hUIdx) (Φ := fun z u => ∃ w : B (σ z) → V (σ z) → ℂ, x z ∈ S (σ z) ∧ (∀ b j, ∑ i, eval (x z) (pderiv i (g (σ z) j)) * w b i = 0) ∧
    ∀ c : A (σ z) → ℂ, ∑ i, c i * eval (x z) (h (σ z) (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval (x z) (pderiv j (h (σ z) (i, u))) * w b j = 0) → c = 0)
    fun Θ τ n' u hu => ?_
  have k := computable_comp3 K n n'
  refine FermionicMatrices.isFormula_exists_matrix2 K (hOrth3 K k t) (hOrth3 K k hBIdx) (Φ := fun z w => x (τ z) ∈ S (σ (τ z)) ∧ (∀ b j, ∑ i, eval (x (τ z)) (pderiv i (g (σ (τ z)) j)) * w b i = 0) ∧
    ∀ c : A (σ (τ z)) → ℂ, ∑ i, c i * eval (x (τ z)) (h (σ (τ z)) (i, u z)) = 0 →
      (∀ b, ∑ i, c i * ∑ j, eval (x (τ z)) (pderiv j (h (σ (τ z)) (i, u z))) * w b j = 0) → c = 0) fun Λ ρ n'' w hw => ?_
  have k' := computable_comp3 K k n''
  have hPullback : Vec2 Λ fun z => x (τ (ρ z)) := (isVector_pullback K (computable_comp3 K n' n'') hx :)
  have p := FermionicMatrices.hasExpansion_family_of_pointwise K (Γ := Λ) (G := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) fun _ _ o _ hi =>
    (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K (computable_comp3 K k' o) (G := h) hh (hCofWeight K hi (hSizeBound17 K (computable_comp3 K n'' o) hu :) :) :)
  exact isFormula_and2 K (mem_hom_iff_intertwines K (hOrth3 K k' t) (S := fun z => S (σ (τ (ρ z)))) (pS K k' s) hPullback) (isFormula_and2 K
    (isFormula_tangent_vanishing K (hOrth3 K k' t) (hOrth3 K k' hBIdx) (hOrth3 K k' hIIdx) (g := fun z => g (σ (τ (ρ z)))) (LadderCompactness.hPointwise6 K k' (G := g) hg) hPullback hw)
    (isFormula_independence_condition K (hOrth3 K k' t) (hOrth3 K k' hBIdx) (hOrth3 K k' hAIdx) (g := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) p hPullback hw))
end ProjectiveVarieties2.C.Weighted3
