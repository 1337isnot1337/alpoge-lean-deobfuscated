/- Reading edition
Proves that existence of bounded rational expression certificates for a tuple is uniformly
definable over parametrized families, assembling definability of each certificate
component.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.D.DefinableComplexValueClosure

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E
open Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi
namespace RationalCertificateDefinability

def IsRationalCertificate {ι : Type} [Fintype ι] {p k q c m : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (f : Fin p → Fin k) (ξ : Fin k → ℂ)
    (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ) : Prop :=
  Vojta.GridBoundary E ξ ∧ f.Injective ∧ τ = ξ ∘ f ∧ π ≠ 0 ∧ (∀ I, HasBoundedRationalExpression e y (π I)) ∧ (∀ i, ξ i ≠ 0 ∧ HasBoundedRationalExpression e y (ξ i)) ∧
    (∀ l, z l ≠ 0 ∧ HasBoundedRationalExpression e y (z l) ∧ Vojta.HasBoundedImplicitDerivative e ξ (z l) (v l) ∧ ∀ h a, HasBoundedRationalExpression e y (t h l a)) ∧
    (∀ h a i, ∑ l, t h l a * (v l i / z l) = if i = f a then 1 else 0) ∧
    RestrictsWithDiagonal e (fun _ : Unit => (0 : ℂ)) (fun h (u : Option (Fin p) × (Fin m → Fin q)) =>
      invOrOne (u.1.elim 1 τ * multilinearContract π (t h ∘ u.2))) (fun _ _ => 0) ∧
    RestrictsWithDiagonal e y (fun h => Sum.elim (fun u : Option (Fin p) × (Fin m → Fin q) => invOrOne (u.1.elim 1 τ * multilinearContract π (t h ∘ u.2)))
      fun l : Fin q ⊕ Fin q => guardByZero (t h (l.elim id id)) (l.elim z fun l => (z l)⁻¹)) fun _ _ => 0

structure UniformParameterBounds (Γ : EncodedContext) {ι : Γ.α → Type} [∀ a, NatCoded (ι a)] (E b k q c m : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : IsPrimrecBoundedIndex Γ ι
  E : bigN Γ E
  b : bigN Γ b
  k : bigN Γ k
  q : bigN Γ q
  c : bigN Γ c
  m : bigN Γ m
  p : bigN Γ p
  y : Vec2 Γ y
  τ : Vec2 Γ τ

variable (K : GaloisBasis) (M : FormulaClosureProperties) (V : BoundedValueFormulas) (R : IndependenceAndDerivativeFormulas) (C : DiagonalRestrictionFormulas2) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, NatCoded (ι a)] {E b k q c m p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {g : Γ.α → ℂ}

include K
theorem UniformParameterBounds.comp_selfMap (h : UniformParameterBounds Γ E b k q c m y τ) (w : HomogeneousSelfMap Γ Δ σ) : UniformParameterBounds Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => k (σ e))
    (fun e => q (σ e)) (fun e => c (σ e)) (fun e => m (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨hOrth3 K w h.t, is_nat_comp K w h.E, is_nat_comp K w h.b, is_nat_comp K w h.k, is_nat_comp K w h.q, is_nat_comp K w h.c, is_nat_comp K w h.m, is_nat_comp K w h.p, (isVector_pullback K w h.y :), (isVector_pullback K w h.τ :)⟩

theorem admissible_guardByZero (hp : bigN Γ p) (hτ : Vec2 Γ τ) (hg : AdmissibleSubspaceSequence Γ g) : AdmissibleSubspaceSequence Γ fun a => guardByZero (τ a) (g a) :=
  isScalar_congr (definable_ite3 K (P := fun a => τ a = 0) (fun _ => Classical.propDecidable _) (formula_eq_zero K (sort_fin2 K hp) hτ) (definable_one2 K Γ) hg) fun a => by
    unfold guardByZero
    split_ifs <;> rfl

include M
theorem admissible_cast_inv (hg : AdmissibleSubspaceSequence Γ g) : AdmissibleSubspaceSequence Γ fun a => invOrOne (g a) :=
  definable_ite3 K (P := fun a => g a = 0) (fun _ => Classical.propDecidable _) (eq K hg (definable_zero2 K Γ)) (definable_one2 K Γ) (M.2.1 Γ g g hg hg).1

theorem guardByZero_inverse_admissible {z : ∀ a, Fin (q a) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : bigN Γ p) (hq : bigN Γ q) (hz : Vec2 Γ z)
    (ht : Vec2 Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) : Vec2 Γ fun a (l : Fin (q a) ⊕ Fin (q a)) =>
      guardByZero (t a (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹) := by
  have s : ∀ {x : ∀ a, Fin (q a) → ℂ}, Vec2 Γ x → Vec2 Γ fun a l => guardByZero (t a l) (x a l) := fun hx => isVector_of_coords K fun _ σ w l hl =>
    admissible_guardByZero K (τ := fun e => t (σ e) (l e)) (is_nat_comp K w hp) (is_vector_fixed_row K (isVector_pullback K w ht :) hl :) (definable_comp_apply2 K w hx hl :)
  have s2 : Vec2 Γ fun a l => (z a l)⁻¹ := (M.2.1 _ _ _ hz hz).1
  exact isScalar_congr (DefinabilityApi.isVector_sum_elim K (sort_fin2 K hq) (s hz) (s s2)) (by rintro ⟨a, l | l⟩ <;> rfl)

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem isFormula_hasBoundedRationalExpression (h : UniformParameterBounds Γ E b k q c m y τ) (hg : AdmissibleSubspaceSequence Γ g) : IsFormula Γ fun a => HasBoundedRationalExpression (b a) (y a) (g a) := (V Γ ι h.t b y g h.b h.y hg).2.1

variable {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
  {t : ∀ a, Fin (c a) → Fin (q a) → Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ}

omit M in
include V in
theorem isFormula_boundedRationalExpression_entries {l : ∀ a, Fin (q a)} (h : UniformParameterBounds Γ E b k q c m y τ)
    (ht : Vec2 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hl : Datum2 Γ l) :
    IsFormula Γ fun a => ∀ j i, HasBoundedRationalExpression (b a) (y a) (t a j (l a) i) :=
  hActive K (sort_fin2 K h.c) (Φ := fun a j => ∀ i, HasBoundedRationalExpression (b a) (y a) (t a j (l a) i)) fun _ σ w j hj =>
    hActive K (sort_fin2 K (is_nat_comp K w h.p)) (Φ := fun e i => HasBoundedRationalExpression (b (σ e)) (y (σ e)) (t (σ e) (j e) (l (σ e)) i)) fun _ _ w' _ hi =>
      (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K (computable_comp3 K w w')) (definable_comp_apply2 K (computable_comp3 K w w') ht (hCofWeight K (hSizeBound17 K w' hj :) (hCofWeight K (hSizeBound17 K (computable_comp3 K w w') hl :) hi)) :) :)

include V R C
theorem isFormula_isRationalCertificate (h : UniformParameterBounds Γ E b k q c m y τ) (hf : Datum2 Γ f) (hξ : Vec2 Γ ξ) (hz : Vec2 Γ z)
    (hWitness : Vec2 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2)
    (ht : Vec2 Γ fun a (r : Fin (c a) × Fin (q a) × Fin (p a)) => t a r.1 r.2.1 r.2.2) (hπ : Vec2 Γ π) :
    IsFormula Γ fun a => IsRationalCertificate (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (t a) (π a) := by
  have yp := sort_fin2 K h.p
  have hSheared := sort_fin2 K h.q
  have hType := isType_fin_arrow K yp h.m
  have hTypeAux2 := lift6 K (isType_option K yp) (isType_fin_arrow K hSheared h.m)
  have s1 := (R Γ (fun a => Fin (k a)) (sort_fin2 K h.k) E ξ h.E hξ).1
  have hFormula := hActive K hType (Φ := fun a I => HasBoundedRationalExpression (b a) (y a) (π a I)) fun _ _ w _ hi => (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K w) (definable_comp_apply2 K w hπ hi :) :)
  have hFormulaXi := hActive K (sort_fin2 K h.k) (Φ := fun a i => ξ a i ≠ 0 ∧ HasBoundedRationalExpression (b a) (y a) (ξ a i)) fun _ _ w _ hi =>
    isFormula_and2 K (isFormula_ne_zero K (definable_comp_apply2 K w hξ hi :) :) (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K w) (definable_comp_apply2 K w hξ hi :) :)
  have hFormulaZ := hActive K hSheared (Φ := fun a l => z a l ≠ 0 ∧ HasBoundedRationalExpression (b a) (y a) (z a l) ∧ Vojta.HasBoundedImplicitDerivative (b a) (ξ a) (z a l) (v a l) ∧
      ∀ j i, HasBoundedRationalExpression (b a) (y a) (t a j l i)) fun Δ σ w l hl => by
    have x := definable_comp_apply2 K w hz hl
    have hWeight : Vec2 Δ fun e => v (σ e) (l e) := (is_vector_fixed_row K (isVector_pullback K w hWitness :) hl :)
    exact isFormula_and2 K (isFormula_ne_zero K x) (isFormula_and2 K (isFormula_hasBoundedRationalExpression V (h.comp_selfMap K w) x) (isFormula_and2 K
      ((R Δ (fun e => Fin (k (σ e))) (sort_fin2 K (is_nat_comp K w h.k)) _ _ (is_nat_comp K w h.b) (isVector_pullback K w hξ :)).2 _ _ x hWeight)
      (isFormula_boundedRationalExpression_entries K V (t := fun e => t (σ e)) (h.comp_selfMap K w) (isVector_pullback K w ht :) hl)))
  have hFormulaT := hActive K (sort_fin2 K h.c) (Φ := fun a j => ∀ i l, ∑ r, t a j r i * (v a r l / z a r) = if l = f a i then 1 else 0)
    fun _ σ w j hj => formula_dual_basis_identity K M (t := fun e => t (σ e) (j e)) (v := fun e => v (σ e)) (is_nat_comp K w h.p) (is_nat_comp K w h.k) (is_nat_comp K w h.q)
      (hSizeBound17 K w hf :) (isVector_pullback K w hz :) (isVector_pullback K w hWitness :) (is_vector_fixed_row K (isVector_pullback K w ht :) hj :)
  have a : ∀ (Δ : EncodedContext) (σ : Δ.α → Γ.α), HomogeneousSelfMap Γ Δ σ → ∀ j : ∀ e, Fin (c (σ e)), Datum2 Δ j →
      Vec2 Δ fun e (u : Option (Fin (p (σ e))) × (Fin (m (σ e)) → Fin (q (σ e)))) =>
        invOrOne (u.1.elim 1 (τ (σ e)) * multilinearContract (π (σ e)) (t (σ e) (j e) ∘ u.2)) := fun _ σ w j hj =>
    admissible_cast_inv K M (definable_option_mul_multilinear_contract K (t := fun e => t (σ e) (j e)) (is_nat_comp K w h.m) (is_nat_comp K w h.p) (isVector_pullback K w h.τ :) (isVector_pullback K w hπ :) (is_vector_fixed_row K (isVector_pullback K w ht :) hj :))
  have hCUnit := C Γ (fun _ => Unit) (embed4 K Γ) (fun a => Option (Fin (p a)) × (Fin (m a) → Fin (q a))) b c (fun _ _ => 0)
    (fun a j u => invOrOne (u.1.elim 1 (τ a) * multilinearContract (π a) (t a j ∘ u.2))) (fun _ _ _ => 0) hTypeAux2 h.b h.c (definable_zero2 K _)
    (isVector_of_coords K fun Δ σ w _ hr => (definable_apply K (a Δ σ w _ (isIndex_prod_components K hr).1) (isIndex_prod_components K hr).2 :)) (definable_zero2 K _)
  have hCSum := C Γ ι h.t (fun a => (Option (Fin (p a)) × (Fin (m a) → Fin (q a))) ⊕ (Fin (q a) ⊕ Fin (q a))) b c y
    (fun a j => Sum.elim (fun u => invOrOne (u.1.elim 1 (τ a) * multilinearContract (π a) (t a j ∘ u.2)))
      fun l => guardByZero (t a j (l.elim id id)) (l.elim (z a) fun l => (z a l)⁻¹)) (fun _ _ _ => 0) (is_index_sum K hTypeAux2 (is_index_sum K hSheared hSheared)) h.b h.c h.y
    (isVector_of_coords K fun Δ σ w r hr => by
      have j := (isIndex_prod_components K hr).1
      have s := definable_apply K (DefinabilityApi.isVector_sum_elim K (hOrth3 K w hTypeAux2 :) (a Δ σ w _ j) (guardByZero_inverse_admissible K M (t := fun e => t (σ e) (r e).1) (is_nat_comp K w h.p) (is_nat_comp K w h.q)
        (isVector_pullback K w hz :) (is_vector_fixed_row K (isVector_pullback K w ht :) j :))) (isIndex_prod_components K hr).2
      exact s) (definable_zero2 K _)
  have s := isFormula_and2 K s1 (isFormula_and2 K (inj K h.p hf) (isFormula_and2 K (isFormula_family_eq K yp h.τ (admissible_comp K hf hξ)) (isFormula_and2 K (isFormula_not2 K (formula_eq_zero K hType hπ))
    (isFormula_and2 K hFormula (isFormula_and2 K hFormulaXi (isFormula_and2 K hFormulaZ (isFormula_and2 K hFormulaT (isFormula_and2 K hCUnit hCSum))))))))
  exact s

theorem isFormula_exists_certificate_tail (h : UniformParameterBounds Γ E b k q c m y τ) (hf : Datum2 Γ f) (hξ : Vec2 Γ ξ) (hz : Vec2 Γ z)
    (hWitness : Vec2 Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) :
    IsFormula Γ fun a => ∃ (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ),
      IsRationalCertificate (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) t π := by
  have s := is_formula_exists_vector K (lift6 K (sort_fin2 K h.c) (lift6 K (sort_fin2 K h.q) (sort_fin2 K h.p))) (Φ := fun a T => ∃ π : (Fin (m a) → Fin (p a)) → ℂ,
      IsRationalCertificate (E a) (b a) (y a) (τ a) (f a) (ξ a) (z a) (v a) (fun j l i => T (j, l, i)) π) fun _ σ w T hT =>
    is_formula_exists_vector K (hOrth3 K w (isType_fin_arrow K (sort_fin2 K h.p) h.m) :) (Φ := fun e π => IsRationalCertificate (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z (σ e)) (v (σ e))
      (fun j l i => T e (j, l, i)) π) fun _ ρ w' _ hπ =>
        isFormula_isRationalCertificate K M V R C (v := fun e => v (σ (ρ e))) (t := fun e j l i => T (ρ e) (j, l, i)) (h.comp_selfMap K (computable_comp3 K w w'))
          (hSizeBound17 K (computable_comp3 K w w') hf :) (isVector_pullback K (computable_comp3 K w w') hξ :) (isVector_pullback K (computable_comp3 K w w') hz :) (isVector_pullback K (computable_comp3 K w w') hWitness :) (isVector_pullback K w' hT :) hπ
  exact isFormula_congr s fun a => ⟨fun ⟨t, r⟩ => ⟨fun u => t u.1 u.2.1 u.2.2, r⟩, fun ⟨_, r⟩ => ⟨_, r⟩⟩

theorem isFormula_exists_certificate_witnesses (h : UniformParameterBounds Γ E b k q c m y τ) (hf : Datum2 Γ f) (hξ : Vec2 Γ ξ) :
    IsFormula Γ fun a => ∃ (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), IsRationalCertificate (E a) (b a) (y a) (τ a) (f a) (ξ a) z v t π := by
  have s := is_formula_exists_vector K (sort_fin2 K h.q) (Φ := fun a z => ∃ (U : Fin (q a) × Fin (k a) → ℂ) (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ)
      (π : (Fin (m a) → Fin (p a)) → ℂ), IsRationalCertificate (E a) (b a) (y a) (τ a) (f a) (ξ a) z (fun l i => U (l, i)) t π) fun _ σ w z hz =>
    is_formula_exists_vector K (hOrth3 K w (lift6 K (sort_fin2 K h.q) (sort_fin2 K h.k)) :) (Φ := fun e U => ∃ (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ)
      (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ), IsRationalCertificate (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f (σ e)) (ξ (σ e)) (z e) (fun l i => U (l, i)) t π)
      fun _ _ w' U hU => isFormula_exists_certificate_tail K M V R C (v := fun e l i => U e (l, i)) (h.comp_selfMap K (computable_comp3 K w w')) (hSizeBound17 K (computable_comp3 K w w') hf :)
        (isVector_pullback K (computable_comp3 K w w') hξ :) (isVector_pullback K w' hz :) hU
  exact isFormula_congr s fun a => ⟨fun ⟨z, v, r⟩ => ⟨z, fun u => v u.1 u.2, r⟩, fun ⟨z, _, r⟩ => ⟨z, _, r⟩⟩

omit K M V R C in
def HasRationalCertificate2 {ι : Type} [Fintype ι] {p : ℕ} (E e : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (k q c m : ℕ) : Prop := ∃ (f : Fin p → Fin k)
  (ξ : Fin k → ℂ) (z : Fin q → ℂ) (v : Fin q → Fin k → ℂ) (t : Fin c → Fin q → Fin p → ℂ) (π : (Fin m → Fin p) → ℂ),
    IsRationalCertificate E e y τ f ξ z v t π

theorem isFormula_hasRationalCertificate (h : UniformParameterBounds Γ E b k q c m y τ) : IsFormula Γ fun a => HasRationalCertificate2 (E a) (b a) (y a) (τ a) (k a) (q a) (c a) (m a) :=
  isFormula_exists_of_pullbacks K (isType_fin_arrow K (sort_fin2 K h.k) h.p) (Φ := fun a f => ∃ (ξ : Fin (k a) → ℂ) (z : Fin (q a) → ℂ) (v : Fin (q a) → Fin (k a) → ℂ)
      (t : Fin (c a) → Fin (q a) → Fin (p a) → ℂ) (π : (Fin (m a) → Fin (p a)) → ℂ), IsRationalCertificate (E a) (b a) (y a) (τ a) f ξ z v t π)
    fun _ σ w f hf => is_formula_exists_vector K (sort_fin2 K (is_nat_comp K w h.k)) (Φ := fun e ξ => ∃ (z : Fin (q (σ e)) → ℂ) (v : Fin (q (σ e)) → Fin (k (σ e)) → ℂ)
      (t : Fin (c (σ e)) → Fin (q (σ e)) → Fin (p (σ e)) → ℂ) (π : (Fin (m (σ e)) → Fin (p (σ e))) → ℂ),
        IsRationalCertificate (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (f e) ξ z v t π) fun _ _ w' _ hξ => isFormula_exists_certificate_witnesses K M V R C (h.comp_selfMap K (computable_comp3 K w w')) (hSizeBound17 K w' hf :) hξ

theorem hDiscrBound3 (h : UniformParameterBounds Γ E b k q b b y τ) : IsFormula Γ fun a => ∃ c ≤ b a, ∃ m ≤ b a, HasRationalCertificate2 (E a) (b a) (y a) (τ a) (k a) (q a) c m :=
  isFormula_exists_le K h.b (Φ := fun a c => ∃ m ≤ b a, HasRationalCertificate2 (E a) (b a) (y a) (τ a) (k a) (q a) c m) fun _ σ w c hc =>
    isFormula_exists_le K (is_nat_comp K w h.b) (Φ := fun e m => HasRationalCertificate2 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k (σ e)) (q (σ e)) (c e) m) fun _ _ w' _ hm =>
      have h' := h.comp_selfMap K (computable_comp3 K w w')
      isFormula_hasRationalCertificate K M V R C ⟨h'.t, h'.E, h'.b, h'.k, h'.q, is_nat_comp K w' hc, hm, h'.p, h'.y, h'.τ⟩
end RationalCertificateDefinability

theorem rational_certificate_definable : DefinabilityToolkit → RationalCertificateDefinable := by
  intro o Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have K := o.toGaloisBasis
  have h : RationalCertificateDefinability.UniformParameterBounds Γ E b b b b b y τ := ⟨t, hE, hb, hb, hb, hb, hb, hp, hy, hτ⟩
  have s := isFormula_exists_le K hb (Φ := fun a k => ∃ q ≤ b a, ∃ c ≤ b a, ∃ m ≤ b a, RationalCertificateDefinability.HasRationalCertificate2 (E a) (b a) (y a) (τ a) k q c m) fun _ σ w k hk =>
    isFormula_exists_le K (is_nat_comp K w hb) (Φ := fun e q => ∃ c ≤ b (σ e), ∃ m ≤ b (σ e), RationalCertificateDefinability.HasRationalCertificate2 (E (σ e)) (b (σ e)) (y (σ e)) (τ (σ e)) (k e) q c m) fun _ _ w' _ hq =>
      have h' := h.comp_selfMap K (computable_comp3 K w w')
      RationalCertificateDefinability.hDiscrBound3 K o.more o.denominatorInput o.valuationInput2 o.specializationInput ⟨h'.t, h'.E, h'.b, is_nat_comp K w' hk, hq, h'.b, h'.b, h'.p, h'.y, h'.τ⟩
  exact s

end ProjectiveVarieties2.E
