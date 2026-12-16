/- Reading edition
Defines chart relations and linear projection data for point-count hypotheses, and proves
these conditions and their existence statements are definable uniformly across families
with bounded parameters.
-/

import P.Varieties.D.DefinableRationalCertificates
import P.Varieties.D.DefinableExpansionClosureLemmas
import P.Varieties.D.DefinableScalarSetCharacterization

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.C.degreeData2
open MvPolynomial Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi ProjectiveVarieties2.E

section
variable {N r : ℕ} {J : Type} (Z Z' : Set ℂ) (e k : ℕ) (G : J → Poly2 N ℂ) (χ : Poly2 r ℂ) (a₀ : Poly2 N ℂ) (a : Fin r → Poly2 N ℂ) (f : Fin N → Poly2 r ℂ) (x : Fin N → ℂ) (t : Fin r → ℂ)
def IsRationalMapRelation : Prop := CoordinateFamily G x ∧ eval x a₀ ≠ 0 ∧ ∀ o, eval x (a o) = eval x a₀ * t o
def IsChartRelation : Prop := eval t χ = 0 ∧ ∀ u : Fin N × Fin N, x u.1 * eval t (f u.2) = x u.2 * eval t (f u.1)
def Control : Prop := χ ≠ 0 ∧ HasBoundedDegreeCoeffsIn Z k χ ∧ (a₀.IsHomogeneous e ∧ HasBoundedDegreeCoeffsIn Z' k a₀) ∧ (∀ o, (a o).IsHomogeneous e ∧ HasBoundedDegreeCoeffsIn Z' k (a o)) ∧ (∀ i, HasBoundedDegreeCoeffsIn Z' k (f i)) ∧
  (∀ x t, IsRationalMapRelation G a₀ a x t → IsChartRelation χ f x t) ∧ ∃ x t, IsRationalMapRelation G a₀ a x t ∧ ∃ i, eval t (f i) ≠ 0
def HasEffectiveExpansion : Prop := ∃ (a : Fin r → Poly2 N ℂ) (f : Fin N → Poly2 r ℂ), Control Z Z' e k G χ a₀ a f
end

structure UniformParameterBounds (Γ : EncodedContext) {J : Γ.α → Type} [∀ z, NatCoded (J z)] {N : Γ.α → ℕ} (r e k : Γ.α → ℕ) (Z Z' : Γ.α → Set ℂ) (G : ∀ z, J z → Poly2 (N z) ℂ) : Prop where
  t : IsPrimrecBoundedIndex Γ J
  N : bigN Γ N
  r : bigN Γ r
  e : bigN Γ e
  k : bigN Γ k
  Z : IsSizeBounded2 Γ Z
  Z' : IsSizeBounded2 Γ Z'
  G : HasScaledHomogeneousFamily Γ G

variable (K : GaloisBasis) (hData22 : CoefficientLaws) (pf : PolynomialClosureLaws) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {J : Γ.α → Type} [∀ z, NatCoded (J z)] {N r e k : Γ.α → ℕ} {Z Z' : Γ.α → Set ℂ} {G : ∀ z, J z → Poly2 (N z) ℂ}
  {χ : ∀ z, Poly2 (r z) ℂ} {a₀ : ∀ z, Poly2 (N z) ℂ} {a : ∀ z, Fin (r z) → Poly2 (N z) ℂ} {f : ∀ z, Fin (N z) → Poly2 (r z) ℂ} {x : ∀ z, Fin (N z) → ℂ} {t : ∀ z, Fin (r z) → ℂ}
include K
theorem UniformParameterBounds.comp_selfMap (h : UniformParameterBounds Γ r e k Z Z' G) (w : HomogeneousSelfMap Γ Δ σ) : UniformParameterBounds Δ (fun b => r (σ b)) (fun b => e (σ b)) (fun b => k (σ b)) (fun b => Z (σ b)) (fun b => Z' (σ b)) fun b => G (σ b) :=
  ⟨hOrth3 K w h.t, is_nat_comp K w h.N, is_nat_comp K w h.r, is_nat_comp K w h.e, is_nat_comp K w h.k, (pS K w h.Z :), (pS K w h.Z' :), (LadderCompactness.hPointwise6 K w h.G :)⟩
include hData22 in
theorem isFormula_supported_homogeneous_zero (hN : bigN Γ N) (hDataZ : IsSizeBounded2 Γ Z) (h : IsDefinablePolynomialFamily Γ a₀) (hk : bigN Γ k) : (IsFormula Γ fun z => HasBoundedDegreeCoeffsIn (Z z) (k z) (a₀ z)) ∧ (IsFormula Γ fun z => (a₀ z).IsHomogeneous (k z)) ∧ IsFormula Γ fun z => a₀ z = 0 :=
  ((hData22.1 Γ _ (sort_fin2 K hN)).2 Z a₀ k hDataZ h hk).2
include pf
theorem ev (hN : bigN Γ N) (h : IsDefinablePolynomialFamily Γ a₀) (hx : Vec2 Γ x) : AdmissibleSubspaceSequence Γ fun z => eval (x z) (a₀ z) := ((pf.1 Γ _ (sort_fin2 K hN)).2.2.1 a₀ a₀ h h).2.2.2.2 x hx
theorem chart_relation_isFormula (h : UniformParameterBounds Γ r e k Z Z' G) (hχ : IsDefinablePolynomialFamily Γ χ) (hf : HasScaledHomogeneousFamily Γ f) (hx : Vec2 Γ x) (ht : Vec2 Γ t) : (IsFormula Γ fun z => IsChartRelation (χ z) (f z) (x z) (t z)) ∧ IsFormula Γ fun z => ∃ i, eval (t z) (f z i) ≠ 0 := by
  have v : Vec2 Γ fun z i => eval (t z) (f z i) := isVector_of_coords K fun _ _ w _ hi => ev K pf (is_nat_comp K w h.r) (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K w hf hi) (isVector_pullback K w ht :)
  exact ⟨isFormula_and2 K (eq K (ev K pf h.r hχ ht) (definable_zero2 K Γ)) (hActive K (lift6 K (sort_fin2 K h.N) (sort_fin2 K h.N)) (Φ := fun z u => x z u.1 * eval (t z) (f z u.2) = x z u.2 * eval (t z) (f z u.1))
    fun _ _ w _ hu => eq K (segmentProfile K (definable_comp_apply2 K w hx (isIndex_prod_components K hu).1 :) (definable_comp_apply2 K w v (isIndex_prod_components K hu).2 :)) (segmentProfile K (definable_comp_apply2 K w hx (isIndex_prod_components K hu).2 :) (definable_comp_apply2 K w v (isIndex_prod_components K hu).1 :))),
    RationalCertificateDefinability.isFormula_exists_of_pullbacks K (sort_fin2 K h.N) (Φ := fun z i => eval (t z) (f z i) ≠ 0) fun _ _ w _ hi => isFormula_ne_zero K (definable_comp_apply2 K w v hi :)⟩
variable [∀ z, Fintype (J z)]
theorem isFormula_height_conductor_bound (h : UniformParameterBounds Γ r e k Z Z' G) (h0 : IsDefinablePolynomialFamily Γ a₀) (ha : HasScaledHomogeneousFamily Γ a) (hx : Vec2 Γ x) (ht : Vec2 Γ t) : IsFormula Γ fun z => IsRationalMapRelation (G z) (a₀ z) (a z) (x z) (t z) :=
  isFormula_and2 K (isFormula_and2 K (isFormula_not2 K (RationalCertificateDefinability.formula_eq_zero K (sort_fin2 K h.N) hx)) (hActive K h.t (Φ := fun z j => eval (x z) (G z j) = 0) fun _ _ w _ hj =>
    eq K (ev K pf (is_nat_comp K w h.N) (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K w h.G hj) (isVector_pullback K w hx :)) (definable_zero2 K _))) (isFormula_and2 K (isFormula_ne_zero K (ev K pf h.N h0 hx))
      (hActive K (sort_fin2 K h.r) (Φ := fun z o => eval (x z) (a z o) = eval (x z) (a₀ z) * t z o) fun _ _ w _ ho =>
        eq K (ev K pf (is_nat_comp K w h.N) (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K w ha ho) (isVector_pullback K w hx :)) (segmentProfile K (hAbsBound4 K w (ev K pf h.N h0 hx) :) (definable_comp_apply2 K w ht ho :))))
include hData22
theorem rowSchedule (h : UniformParameterBounds Γ r e k Z Z' G) (hχ : IsDefinablePolynomialFamily Γ χ) (h0 : IsDefinablePolynomialFamily Γ a₀) (ha : HasScaledHomogeneousFamily Γ a) (hf : HasScaledHomogeneousFamily Γ f) : IsFormula Γ fun z => Control (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) (a z) (f z) := by
  have hFormulaHom := hActive K (sort_fin2 K h.r) (Φ := fun z o => (a z o).IsHomogeneous (e z) ∧ HasBoundedDegreeCoeffsIn (Z' z) (k z) (a z o)) fun _ _ w _ ho =>
    isFormula_and2 K (isFormula_supported_homogeneous_zero K hData22 (is_nat_comp K w h.N) (h.comp_selfMap K w).Z' (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K w ha ho) (is_nat_comp K w h.e)).2.1 (isFormula_supported_homogeneous_zero K hData22 (is_nat_comp K w h.N) (h.comp_selfMap K w).Z' (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K w ha ho) (is_nat_comp K w h.k)).1
  have hFormulaSupp := hActive K (sort_fin2 K h.N) (Φ := fun z i => HasBoundedDegreeCoeffsIn (Z' z) (k z) (f z i)) fun _ _ w _ hi => (isFormula_supported_homogeneous_zero K hData22 (is_nat_comp K w h.r) (h.comp_selfMap K w).Z' (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K w hf hi) (is_nat_comp K w h.k)).1
  have hFormulaBound := is_formula_forall_vector K (sort_fin2 K h.N) (Φ := fun z x => ∀ t, IsRationalMapRelation (G z) (a₀ z) (a z) x t → IsChartRelation (χ z) (f z) x t) fun _ σ w x hx =>
    is_formula_forall_vector K (sort_fin2 K (is_nat_comp K w h.r)) (Φ := fun b t => IsRationalMapRelation (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t → IsChartRelation (χ (σ b)) (f (σ b)) (x b) t) fun _ _ w' _ ht =>
      have m := computable_comp3 K w w'
      isFormula_imp K (isFormula_height_conductor_bound K pf (h.comp_selfMap K m) (isPolynomial_pullback K m h0 :) (LadderCompactness.hPointwise6 K m ha :) (isVector_pullback K w' hx :) ht) (chart_relation_isFormula K pf (h.comp_selfMap K m) (isPolynomial_pullback K m hχ :) (LadderCompactness.hPointwise6 K m hf :) (isVector_pullback K w' hx :) ht).1
  have hFormulaExists := is_formula_exists_vector K (sort_fin2 K h.N) (Φ := fun z x => ∃ t, IsRationalMapRelation (G z) (a₀ z) (a z) x t ∧ ∃ i, eval t (f z i) ≠ 0) fun _ σ w x hx =>
    is_formula_exists_vector K (sort_fin2 K (is_nat_comp K w h.r)) (Φ := fun b t => IsRationalMapRelation (G (σ b)) (a₀ (σ b)) (a (σ b)) (x b) t ∧ ∃ i, eval t (f (σ b) i) ≠ 0) fun _ _ w' _ ht =>
      have m := computable_comp3 K w w'
      isFormula_and2 K (isFormula_height_conductor_bound K pf (h.comp_selfMap K m) (isPolynomial_pullback K m h0 :) (LadderCompactness.hPointwise6 K m ha :) (isVector_pullback K w' hx :) ht) (chart_relation_isFormula K pf (h.comp_selfMap K m) (isPolynomial_pullback K m hχ :) (LadderCompactness.hPointwise6 K m hf :) (isVector_pullback K w' hx :) ht).2
  have c := isFormula_supported_homogeneous_zero K hData22 h.r h.Z hχ h.k
  have s := isFormula_and2 K (isFormula_not2 K c.2.2) (isFormula_and2 K c.1 (isFormula_and2 K (isFormula_and2 K (isFormula_supported_homogeneous_zero K hData22 h.N h.Z' h0 h.e).2.1 (isFormula_supported_homogeneous_zero K hData22 h.N h.Z' h0 h.k).1) (isFormula_and2 K hFormulaHom (isFormula_and2 K hFormulaSupp (isFormula_and2 K hFormulaBound hFormulaExists)))))
  exact s
theorem isFormula_effective_form (h : UniformParameterBounds Γ r e k Z Z' G) (hχ : IsDefinablePolynomialFamily Γ χ) (h0 : IsDefinablePolynomialFamily Γ a₀) : IsFormula Γ fun z => HasEffectiveExpansion (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) := by
  have s := hData22.2.2 Γ (fun z => Fin (r z)) (sort_fin2 K h.r) N k (fun z a => ∃ f : Fin (N z) → Poly2 (r z) ℂ, (∀ i, (f i).totalDegree ≤ k z) ∧
      Control (Z z) (Z' z) (e z) (k z) (G z) (χ z) (a₀ z) a f) h.N h.k fun Δ σ a w ha =>
    hData22.2.2 Δ (fun b => Fin (N (σ b))) (sort_fin2 K (is_nat_comp K w h.N)) (fun b => r (σ b)) (fun b => k (σ b))
      (fun b f => Control (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ (σ b)) (a₀ (σ b)) (a b) f) (is_nat_comp K w h.r) (is_nat_comp K w h.k) fun _ _ _ w' hf =>
        rowSchedule K hData22 pf (h.comp_selfMap K (computable_comp3 K w w')) (isPolynomial_pullback K (computable_comp3 K w w') hχ :) (isPolynomial_pullback K (computable_comp3 K w w') h0 :) (LadderCompactness.hPointwise6 K w' ha :) hf
  exact isFormula_congr s fun z => ⟨fun ⟨a, f, u⟩ => ⟨a, fun o => (u.2.2.2.1 o).2.1, f, fun i => (u.2.2.2.2.1 i).1, u⟩, fun ⟨a, _, f, _, u⟩ => ⟨a, f, u⟩⟩
theorem isFormula_exists_effective_form (h : UniformParameterBounds Γ r e k Z Z' G) : IsFormula Γ fun z => ∃ (χ : Poly2 (r z) ℂ) (a₀ : Poly2 (N z) ℂ), HasEffectiveExpansion (Z z) (Z' z) (e z) (k z) (G z) χ a₀ := by
  have s := hData22.2.2 Γ (fun _ => Unit) (embed4 K Γ) r k (fun z χ => ∃ a₀ : Unit → Poly2 (N z) ℂ, (∀ i, (a₀ i).totalDegree ≤ k z) ∧
      HasEffectiveExpansion (Z z) (Z' z) (e z) (k z) (G z) (χ ()) (a₀ ())) h.r h.k fun Δ σ χ w hχ =>
    hData22.2.2 Δ (fun _ => Unit) (embed4 K Δ) (fun b => N (σ b)) (fun b => k (σ b))
      (fun b a₀ => HasEffectiveExpansion (Z (σ b)) (Z' (σ b)) (e (σ b)) (k (σ b)) (G (σ b)) (χ b ()) (a₀ ())) (is_nat_comp K w h.N) (is_nat_comp K w h.k) fun Θ _ _ w' h0 =>
        isFormula_effective_form K hData22 pf (h.comp_selfMap K (computable_comp3 K w w')) (LadderCompactness.hasExpansion_comp_of_homogeneousSelfMap K w' hχ (index_const Θ ()) :) (LadderCompactness.expansion_eval_definable_index K h0 (index_const Θ ()) :)
  exact isFormula_congr s fun z => ⟨fun ⟨χ, a₀, a, f, u⟩ => ⟨fun _ => χ, fun _ => u.2.1.1, fun _ => a₀, fun _ => u.2.2.1.2.1, a, f, u⟩, fun ⟨_, _, _, _, u⟩ => ⟨_, _, u⟩⟩
theorem isFormula_exists_bounded_effective_form (hStep64 : BoundedValueFormulas) {T p : Γ.α → ℕ} {y : ∀ z, Fin (T z) → ℂ} {τ : ∀ z, Fin (p z) → ℂ} (hIndexPrimrec : IsPrimrecBoundedIndex Γ J) (hN : bigN Γ N) (hr : bigN Γ r) (hk : bigN Γ k) (hT : bigN Γ T) (hp : bigN Γ p)
    (hG : HasScaledHomogeneousFamily Γ G) (hy : Vec2 Γ y) (hτ : Vec2 Γ τ) : IsFormula Γ fun z => ∃ e ≤ k z, ∃ (χ : Poly2 (r z) ℂ) (a₀ : Poly2 (N z) ℂ),
      HasEffectiveExpansion {s | Vojta.Val (k z) (τ z) s} {s | HasBoundedAlgebraicRelation (k z) (y z) s} e (k z) (G z) χ a₀ := by
  have h : UniformParameterBounds Γ r k k (fun z => {s | Vojta.Val (k z) (τ z) s}) (fun z => {s | HasBoundedAlgebraicRelation (k z) (y z) s}) G := ⟨hIndexPrimrec, hN, hr, hk, hk,
    FermionicMatrices.local_expansion_of_pointwise_membership K (Z := fun z => {s | Vojta.Val (k z) (τ z) s}) fun Δ _ w c hc => ((hStep64 Δ _ (hOrth3 K w (sort_fin2 K hp) :) _ _ c (is_nat_comp K w hk :) (isVector_pullback K w hτ :) hc).1 :),
    FermionicMatrices.local_expansion_of_pointwise_membership K (Z := fun z => {s | HasBoundedAlgebraicRelation (k z) (y z) s}) fun Δ _ w c hc => ((hStep64 Δ _ (hOrth3 K w (sort_fin2 K hT) :) _ _ c (is_nat_comp K w hk :) (isVector_pullback K w hy :) hc).2.2 :), hG⟩
  exact isFormula_exists_le K hk (Φ := fun z e => ∃ (χ : Poly2 (r z) ℂ) (a₀ : Poly2 (N z) ℂ), HasEffectiveExpansion {s | Vojta.Val (k z) (τ z) s} {s | HasBoundedAlgebraicRelation (k z) (y z) s} e (k z) (G z) χ a₀) fun _ _ w _ he =>
    have h' := h.comp_selfMap K w
    isFormula_exists_effective_form K hData22 pf ⟨h'.t, h'.N, h'.r, he, h'.k, h'.Z, h'.Z', h'.G⟩

end ProjectiveVarieties2.C.degreeData2
