/- Reading edition
Proves that definable families of points and polynomials are stable under pullback,
scaling, sum projections and linear substitution, and assembles these into definability of
dimension and bounded presentation predicates.
-/

import P.AdditionalResults.U.UniformDefinabilityOfDynamicalPredicates
import P.AdditionalResults.D.DefinabilityRulesForIndexedFamilies
set_option autoImplicit false
noncomputable section
namespace Complexes.DefinablePolynomialMaps
open MvPolynomial Coordinates4 Bound2.A Complexes.FirstOrder3 Complexes.ClosureComparison
def IsAdmissibleMap (Γ : EncodedContext) {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] (π : ∀ a, κ a → Place2 (ι a)) : Prop := IsDefinablePolynomialFamily (Γ.finiteIndex κ) fun z => π z.1 z.2
section
variable (K : GaloisBasis) {Γ Δ : EncodedContext} {ι κ : Γ.α → Type} [∀ a, NatCoded (ι a)] [∀ a, NatCoded (κ a)] {F : Γ.α → ℂ} {n r : Γ.α → ℕ}
  {x : ∀ a, ι a → ℂ} {A : ∀ a, Place2 (ι a)} {π : ∀ a, κ a → Place2 (ι a)} {S U : ∀ a, Set (ι a → ℂ)}
include K

theorem polyFamily_comp_morphism {σ : Δ.α → Γ.α} (m : HomogeneousSelfMap Γ Δ σ) (h : IsAdmissibleMap Γ π) : IsAdmissibleMap Δ fun b => π (σ b) :=
  have h : IsDefinablePolynomialFamily (Γ.finiteIndex κ) fun z => π z.1 z.2 := h
  (IndexedDefinability.isPolynomial_pullback K (((K.mor Γ κ).2.2.2.2.2 _ _ (IndexedDefinability.morphism_comp K m (IndexedDefinability.index_projection_morphism K Δ fun b => κ (σ b)))).2.1 _ (IndexedDefinability.isIndex_snd K Δ fun b => κ (σ b))) h :)
theorem definable_unit_coord2 (Γ : EncodedContext) : AdmissibleSubspaceSequence (Γ.flattenMatrix fun _ => Unit) fun z => z.2 () := (IndexedDefinability.definable_apply K (IndexedDefinability.family_snd2 K Γ fun _ => Unit) (IndexedDefinability.index_const _ ()) :)
theorem isFormula_forall_scalar2 {Φ : Γ.α → ℂ → Prop} (h : IsFormula (Γ.flattenMatrix fun _ => Unit) fun z => Φ z.1 (z.2 ())) : IsFormula Γ fun a => ∀ c, Φ a c :=
  IndexedDefinability.isFormula_congr (IndexedDefinability.isFormula_forall_vector2 K (IndexedDefinability.embed4 K Γ) h) fun _ => ⟨fun o _ => o _, fun o c => o fun _ => c⟩
theorem point_smul (h : AdmissibleSubspaceSequence Γ F) (h' : Vec2 Γ x) : Vec2 Γ fun a => F a • x a := (IndexedDefinability.segmentProfile K (IndexedDefinability.hAbsBound4 K (IndexedDefinability.index_projection_morphism K Γ ι) h) h' :)
theorem evalCoeffs {p : ∀ a, ι a ⊕ κ a → ℂ} (h : Vec2 Γ p) : Vec2 Γ fun a => p a ∘ .inl :=
  (IndexedDefinability.definable_comp_apply2 K (IndexedDefinability.index_projection_morphism K Γ ι) h ((K.sort_closure_properties (Γ.finiteIndex ι) (fun z => ι z.1) (fun z => κ z.1) fun _ => 0).2.2.2.2.2.2.1 _ (IndexedDefinability.isIndex_snd K Γ ι)).2.1 :)
theorem family_comp_inr {p : ∀ a, ι a ⊕ κ a → ℂ} (h : Vec2 Γ p) : Vec2 Γ fun a => p a ∘ .inr :=
  (IndexedDefinability.definable_comp_apply2 K (IndexedDefinability.index_projection_morphism K Γ κ) h ((K.sort_closure_properties (Γ.finiteIndex κ) (fun z => κ z.1) (fun z => ι z.1) fun _ => 0).2.2.2.2.2.2.1 _ (IndexedDefinability.isIndex_snd K Γ κ)).2.2.1 :)
theorem sort_sum (h : IsPrimrecBoundedIndex Γ ι) (h' : IsPrimrecBoundedIndex Γ κ) : IsPrimrecBoundedIndex Γ fun a => ι a ⊕ κ a := (((K.sort_closure_properties Γ ι κ fun _ => 0).2.2.1 h).2.2 h').2

variable [∀ a, Fintype (ι a)] (t : IsPrimrecBoundedIndex Γ ι)
include t
theorem family_sumElim {y : ∀ a, κ a → ℂ} (h : Vec2 Γ x) (h' : Vec2 Γ y) : Vec2 Γ fun a => Sum.elim (x a) (y a) := (K.termClosure_of_core.2.2.2 Γ ι t x h).2.2.2.1 κ y h'
theorem point_ne_zero_formula (h : Vec2 Γ x) : IsFormula Γ fun a => x a ≠ 0 := IndexedDefinability.isFormula_not2 K (IndexedDefinability.isFormula_family_eq K t h (y := fun _ => 0) (IndexedDefinability.definable_zero2 K _))
theorem family_ev (h : IsAdmissibleMap Γ π) (h' : Vec2 Γ x) : Vec2 Γ fun a => ev (π a) (x a) :=
  have h : IsDefinablePolynomialFamily (Γ.finiteIndex κ) fun z => π z.1 z.2 := h
  (IndexedDefinability.definable_eval K (IndexedDefinability.hOrth3 K (IndexedDefinability.index_projection_morphism K Γ κ) t) h (IndexedDefinability.isVector_pullback K (IndexedDefinability.index_projection_morphism K Γ κ) h') :)
theorem family_ev_point (h : IsAdmissibleMap Γ π) : Vec2 (Γ.flattenMatrix ι) fun z => ev (π z.1) z.2 :=
  family_ev K (π := fun z : (Γ.flattenMatrix ι).α => π z.1) (IndexedDefinability.hOrth3 K (IndexedDefinability.morphism_sigma_fst K Γ ι) t) (polyFamily_comp_morphism K (IndexedDefinability.morphism_sigma_fst K Γ ι) h) (IndexedDefinability.family_snd2 K Γ ι)
theorem poly_ne_zero_formula (h : IsDefinablePolynomialFamily Γ A) : IsFormula Γ fun a => A a ≠ 0 :=
  IndexedDefinability.isFormula_not2 K (IndexedDefinability.isFormula_congr (IndexedDefinability.isFormula_forall_vector2 K t (IndexedDefinability.eq K h.2 (IndexedDefinability.definable_zero2 K _))) fun a => ⟨fun o y => by rw [o, map_zero], fun o => MvPolynomial.funext fun y => (o y).trans (map_zero _).symm⟩)
variable (E : BoundedQuantifierDefinability)
include E
theorem isFormula_exists_bounded_poly2 (hn : bigN Γ n) (Φ : ∀ a, Place2 (ι a) → Prop) (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ P : ∀ b, Place2 (ι (σ b)), IsDefinablePolynomialFamily Δ P → IsFormula Δ fun b => Φ (σ b) (P b)) :
    IsFormula Γ fun a => ∃ P : Place2 (ι a), P.totalDegree ≤ n a ∧ Φ a P :=
  IndexedDefinability.isFormula_congr ((E K Γ ι t n hn).2.1 (fun _ => Unit) (fun a P => Φ a (P ())) (IndexedDefinability.embed4 K Γ) fun Δ σ m P hP => h Δ σ m _
    (IndexedDefinability.isPolynomial_pullback K (((K.mor Δ fun _ => Unit).2.2.2.2.2 Δ id (K.mor Δ fun _ => Unit).1).2.1 (fun _ => ()) (IndexedDefinability.index_const Δ ())) hP :))
    fun _ => ⟨fun ⟨P, a, b⟩ => ⟨fun _ => P, fun _ => a, b⟩, fun ⟨P, a, b⟩ => ⟨P (), a (), b⟩⟩

theorem isFormula_dimension_bound (hn : bigN Γ n) (hr : bigN Γ r) (hS : DefinableSetFamily Γ S) : IsFormula Γ fun a => dimLtWithDegree (n a) (r a) (S a) := by
  refine IndexedDefinability.isFormula_congr (IndexedDefinability.isFormula_not2 K ((E K Γ ι t _ (IndexedDefinability.index_const Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ¬ ∃ A : Place2 (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ x ∈ S a, eval (ev π x) A = 0)
    (IndexedDefinability.sort_fin2 K hr :) fun Δ σ m π hπ => IndexedDefinability.isFormula_not2 K (isFormula_exists_bounded_poly2 K (IndexedDefinability.hOrth3 K m (IndexedDefinability.sort_fin2 K hr :) :) E (IndexedDefinability.hSizeBound17 K m hn :) (fun b A => A ≠ 0 ∧ ∀ x ∈ S (σ b), eval (ev (π b) x) A = 0) fun Θ τ m' A hA => ?_)))
    fun a => ⟨fun h ⟨π, a, b⟩ => b ((h π a).imp fun _ o => ⟨o.2.1, o.1, o.2.2⟩), fun h π a => by_contra fun b => h ⟨π, a, fun ⟨A, o⟩ => b ⟨A, o.2.1, o.1, o.2.2⟩⟩⟩
  replace hπ : IsAdmissibleMap Δ π := hπ
  have hTypeComp := IndexedDefinability.hOrth3 K m' (IndexedDefinability.hOrth3 K m (IndexedDefinability.sort_fin2 K hr :) :)
  have hTypeChain := IndexedDefinability.hOrth3 K m' (IndexedDefinability.hOrth3 K m t :)
  have w := IndexedDefinability.morphism_sigma_fst K Θ fun c => ι (σ (τ c))
  exact (IndexedDefinability.isFormula_and2 K (poly_ne_zero_formula K hTypeComp hA) (IndexedDefinability.isFormula_forall_vector2 K hTypeChain (IndexedDefinability.isFormula_imp K (IndexedDefinability.pS K m' (IndexedDefinability.pS K m hS :) :) (IndexedDefinability.eq K (IndexedDefinability.definable_eval K (IndexedDefinability.hOrth3 K w hTypeComp :) (IndexedDefinability.isPolynomial_pullback K w hA :) (family_ev_point K hTypeChain (polyFamily_comp_morphism K m' hπ :) :) :) (IndexedDefinability.definable_zero2 K _)))) :)

theorem dimGe_formula (hn : bigN Γ n) (hr : bigN Γ r) (hS : DefinableSetFamily Γ S) : IsFormula Γ fun a => dimGeWithDegree (n a) (r a) (S a) := by
  refine IndexedDefinability.isFormula_congr ((E K Γ ι t _ (IndexedDefinability.index_const Γ 1)).2.1 (fun a => Fin (r a)) (fun a π => ∃ A : Place2 (Fin (r a)), A.totalDegree ≤ n a ∧ A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S a, ev π x = u)
    (IndexedDefinability.sort_fin2 K hr :) fun Δ σ m π hπ => isFormula_exists_bounded_poly2 K (IndexedDefinability.hOrth3 K m (IndexedDefinability.sort_fin2 K hr :) :) E (IndexedDefinability.hSizeBound17 K m hn :) (fun b A => A ≠ 0 ∧ ∀ u, eval u A ≠ 0 → ∃ x ∈ S (σ b), ev (π b) x = u) fun Θ τ m' A hA => ?_)
    fun a => ⟨fun ⟨π, B, a, b, c, d⟩ => ⟨π, a, B, c, b, d⟩, fun ⟨π, a, B, c, b, d⟩ => ⟨π, B, a, b, c, d⟩⟩
  replace hπ : IsAdmissibleMap Δ π := hπ
  have hTypeComp := IndexedDefinability.hOrth3 K m' (IndexedDefinability.hOrth3 K m (IndexedDefinability.sort_fin2 K hr :) :)
  have w := IndexedDefinability.morphism_sigma_fst K Θ fun c => Fin (r (σ (τ c)))
  have hTypeChain := IndexedDefinability.hOrth3 K w (IndexedDefinability.hOrth3 K m' (IndexedDefinability.hOrth3 K m t :) :)
  have w' := IndexedDefinability.morphism_sigma_fst K (Θ.flattenMatrix fun c => Fin (r (σ (τ c)))) fun c => ι (σ (τ c.1))
  exact (IndexedDefinability.isFormula_and2 K (poly_ne_zero_formula K hTypeComp hA) (IndexedDefinability.isFormula_forall_vector2 K hTypeComp (IndexedDefinability.isFormula_imp K (IndexedDefinability.isFormula_not2 K (IndexedDefinability.eq K hA.2 (IndexedDefinability.definable_zero2 K _))) (IndexedDefinability.isFormula_exists_point K hTypeChain (IndexedDefinability.isFormula_and2 K (IndexedDefinability.pS K w (IndexedDefinability.pS K m' (IndexedDefinability.pS K m hS :) :) :)
    (IndexedDefinability.isFormula_family_eq K (IndexedDefinability.hOrth3 K w' (IndexedDefinability.hOrth3 K w hTypeComp :) :) (family_ev_point K hTypeChain (polyFamily_comp_morphism K w (polyFamily_comp_morphism K m' hπ :) :) :) (IndexedDefinability.isVector_pullback K w' (IndexedDefinability.family_snd2 K Θ fun c => Fin (r (σ (τ c)))) :) :))))) :)

theorem isFormula_isBoundedIrreducible (hn : bigN Γ n) (hS : DefinableSetFamily Γ S) : IsFormula Γ fun a => IsBoundedIrreducible (n a) (S a) := by
  refine (E K Γ ι t n hn).1 _ fun Δ σ m r hr => (E K Δ _ (IndexedDefinability.hOrth3 K m t :) _ (IndexedDefinability.hSizeBound17 K m hn :)).1 (fun b a => dimGeWithDegree (n (σ b)) (r b) (S (σ b)) ∧ dimLtWithDegree a (r b + 1) (S (σ b)) ∧
    ∀ A : Place2 (ι (σ b)), A.totalDegree ≤ a → (∀ x ∈ S (σ b), eval x A = 0) ∨ dimLtWithDegree (n (σ b)) (r b) {x ∈ S (σ b) | eval x A = 0}) fun Θ τ m' a ha => ?_
  have hTypeChain := IndexedDefinability.hOrth3 K m' (IndexedDefinability.hOrth3 K m t :)
  have h1 := IndexedDefinability.hSizeBound17 K m' (IndexedDefinability.hSizeBound17 K m hn :)
  have h2 := IndexedDefinability.hSizeBound17 K m' hr
  have h3 := IndexedDefinability.pS K m' (IndexedDefinability.pS K m hS :)
  refine IndexedDefinability.isFormula_and2 K (dimGe_formula K hTypeChain E h1 h2 h3) (IndexedDefinability.isFormula_and2 K (isFormula_dimension_bound K hTypeChain E ha (IndexedDefinability.isNat_add2 K h2 (IndexedDefinability.index_const Θ 1) :) h3) (IndexedDefinability.isFormula_congr (IndexedDefinability.isFormula_not2 K (isFormula_exists_bounded_poly2 K hTypeChain E ha
    (fun c A => ¬ ((∀ x ∈ S (σ (τ c)), eval x A = 0) ∨ dimLtWithDegree (n (σ (τ c))) (r (τ c)) {x ∈ S (σ (τ c)) | eval x A = 0})) fun Ξ ρ m'' A hA => ?_))
    fun _ => ⟨fun h ⟨A, a, b⟩ => b (h A a), fun h A a => by_contra fun b => h ⟨A, a, b⟩⟩))
  have z := IndexedDefinability.eq K hA.2 (IndexedDefinability.definable_zero2 K _)
  exact (IndexedDefinability.isFormula_not2 K (IndexedDefinability.isFormula_or2 K (IndexedDefinability.isFormula_forall_vector2 K (IndexedDefinability.hOrth3 K m'' hTypeChain :) (IndexedDefinability.isFormula_imp K (IndexedDefinability.pS K m'' h3 :) z)) (isFormula_dimension_bound K (S := fun c => {x ∈ S (σ (τ (ρ c))) | eval x (A c) = 0}) (IndexedDefinability.hOrth3 K m'' hTypeChain :) E (IndexedDefinability.hSizeBound17 K m'' h1 :) (IndexedDefinability.hSizeBound17 K m'' h2 :)
    (IndexedDefinability.isFormula_and2 K (IndexedDefinability.pS K m'' h3 :) z :))) :)

theorem isFormula_isBoundedZeroLocus (hn : bigN Γ n) (hU : DefinableSetFamily Γ U) (hS : DefinableSetFamily Γ S) : IsFormula Γ fun a => IsBoundedZeroLocus (n a) (U a) (S a) := by
  refine (E K Γ ι t n hn).2.1 (fun a => Fin (n a)) (fun a A => S a = {x ∈ U a | ∀ i, eval x (A i) = 0}) (IndexedDefinability.sort_fin2 K hn :) fun Δ σ m A hA => ?_
  replace hA : IsAdmissibleMap Δ A := hA
  have hTypeChain := IndexedDefinability.hOrth3 K m t
  exact IndexedDefinability.isFormula_congr (IndexedDefinability.isFormula_forall_vector2 K hTypeChain (IndexedDefinability.isFormula_iff2 K (IndexedDefinability.pS K m hS :) (IndexedDefinability.isFormula_and2 K (IndexedDefinability.pS K m hU :) (IndexedDefinability.isFormula_forall_index3 K (IndexedDefinability.hOrth3 K (IndexedDefinability.morphism_sigma_fst K Δ fun b => ι (σ b)) (IndexedDefinability.hOrth3 K m (IndexedDefinability.sort_fin2 K hn :) :) :) (IndexedDefinability.eq K (family_ev_point K hTypeChain hA :) (IndexedDefinability.definable_zero2 K _))))) :)
    fun _ => Set.ext_iff
end

theorem presentation_definable_of_quantifiers (E : BoundedQuantifierDefinability) : PresentationPredicatesDefinable := by
  refine fun K => ⟨fun Γ ι _ _ t n U Z hn hU hDataZ => ⟨isFormula_isBoundedZeroLocus K t E hn hU hDataZ, isFormula_isBoundedIrreducible K t E hn hDataZ⟩, fun Γ n N M hn hN hM => ?_⟩
  have isTerm_nat_binary := IndexedDefinability.sort_fin2 K (IndexedDefinability.isNat_add2 K hN (IndexedDefinability.index_const Γ 1) :)
  have param_M_bounded := IndexedDefinability.sort_fin2 K (IndexedDefinability.isNat_add2 K hM (IndexedDefinability.index_const Γ 1) :)
  have powActRingHom := sort_sum K isTerm_nat_binary param_M_bounded
  have w := IndexedDefinability.morphism_sigma_fst K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have v := IndexedDefinability.family_snd2 K Γ fun a => Fin (N a + 1) ⊕ Fin (M a + 1)
  have pr : DefinableSetFamily Γ fun a => input_bound_double_exp ℂ (N a) (M a) := (IndexedDefinability.isFormula_and2 K (point_ne_zero_formula K (IndexedDefinability.hOrth3 K w isTerm_nat_binary :) (evalCoeffs K v :)) (point_ne_zero_formula K (IndexedDefinability.hOrth3 K w param_M_bounded :) (family_comp_inr K v :)) :)
  refine ⟨fun Z hDataZ => ?_, pr, fun Z hDataZ => ?_⟩
  · have w := IndexedDefinability.morphism_sigma_fst K Γ fun a => Fin (N a + 1)
    have v := IndexedDefinability.family_snd2 K Γ fun a => Fin (N a + 1)
    have w' := IndexedDefinability.morphism_sigma_fst K (Γ.flattenMatrix fun a => Fin (N a + 1)) fun _ => Unit
    have u := definable_unit_coord2 K (Γ.flattenMatrix fun a => Fin (N a + 1))
    exact (IndexedDefinability.isFormula_and2 K (isFormula_isBoundedZeroLocus K (U := fun a => ({x | x ≠ 0} : Set (Fin (N a + 1) → ℂ))) isTerm_nat_binary E hn (point_ne_zero_formula K (IndexedDefinability.hOrth3 K w isTerm_nat_binary :) v :) hDataZ) (IndexedDefinability.isFormula_and2 K (isFormula_isBoundedIrreducible K isTerm_nat_binary E hn hDataZ) (IndexedDefinability.isFormula_forall_vector2 K isTerm_nat_binary (IndexedDefinability.isFormula_imp K hDataZ
      (isFormula_forall_scalar2 K (Γ := Γ.flattenMatrix fun a => Fin (N a + 1)) (Φ := fun z c => c ≠ 0 → c • z.2 ∈ Z z.1) (IndexedDefinability.isFormula_imp K (IndexedDefinability.isFormula_not2 K (IndexedDefinability.eq K u (IndexedDefinability.definable_zero2 K _))) (IndexedDefinability.mem_hom_iff_intertwines K (IndexedDefinability.hOrth3 K w' (IndexedDefinability.hOrth3 K w isTerm_nat_binary :) :) (IndexedDefinability.pS K w' (IndexedDefinability.pS K w hDataZ :) :) (point_smul K u (IndexedDefinability.isVector_pullback K w' v :) :) :) :))))) :)
  · have w' := IndexedDefinability.morphism_sigma_fst K (Γ.flattenMatrix fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) fun _ => Unit
    have w'' := IndexedDefinability.morphism_sigma_fst K ((Γ.flattenMatrix fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).flattenMatrix fun _ => Unit) fun _ => Unit
    have u := IndexedDefinability.hAbsBound4 K w'' (definable_unit_coord2 K _)
    have u' := definable_unit_coord2 K ((Γ.flattenMatrix fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).flattenMatrix fun _ => Unit)
    have v' := IndexedDefinability.isVector_pullback K w'' (IndexedDefinability.isVector_pullback K w' v :)
    have k := IndexedDefinability.isFormula_imp K (IndexedDefinability.isFormula_not2 K (IndexedDefinability.eq K u (IndexedDefinability.definable_zero2 K _))) (IndexedDefinability.isFormula_imp K (IndexedDefinability.isFormula_not2 K (IndexedDefinability.eq K u' (IndexedDefinability.definable_zero2 K _))) (IndexedDefinability.mem_hom_iff_intertwines K (IndexedDefinability.hOrth3 K w'' (IndexedDefinability.hOrth3 K w' (IndexedDefinability.hOrth3 K w powActRingHom :) :) :) (IndexedDefinability.pS K w'' (IndexedDefinability.pS K w' (IndexedDefinability.pS K w hDataZ :) :) :)
      (family_sumElim K (IndexedDefinability.hOrth3 K w'' (IndexedDefinability.hOrth3 K w' (IndexedDefinability.hOrth3 K w isTerm_nat_binary :) :) :) (point_smul K u (evalCoeffs K v' :) :) (point_smul K u' (family_comp_inr K v' :) :) :) :))
    exact (IndexedDefinability.isFormula_and2 K (isFormula_isBoundedZeroLocus K powActRingHom E hn pr hDataZ) (IndexedDefinability.isFormula_and2 K (isFormula_isBoundedIrreducible K powActRingHom E hn hDataZ) (IndexedDefinability.isFormula_forall_vector2 K powActRingHom (IndexedDefinability.isFormula_imp K hDataZ
      (isFormula_forall_scalar2 K (Γ := Γ.flattenMatrix fun a => Fin (N a + 1) ⊕ Fin (M a + 1)) (Φ := fun z s => ∀ t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (z.2 ∘ .inl)) (t • (z.2 ∘ .inr)) ∈ Z z.1)
        (isFormula_forall_scalar2 K (Γ := (Γ.flattenMatrix fun a => Fin (N a + 1) ⊕ Fin (M a + 1)).flattenMatrix fun _ => Unit) (Φ := fun z t => z.2 () ≠ 0 → t ≠ 0 → Sum.elim (z.2 () • (z.1.2 ∘ .inl)) (t • (z.1.2 ∘ .inr)) ∈ Z z.1.1) k))))) :)

end Complexes.DefinablePolynomialMaps
