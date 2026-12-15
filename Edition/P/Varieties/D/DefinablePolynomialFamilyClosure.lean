/- Reading edition
Collects closure properties of uniformly definable polynomial families under sums,
products, powers, determinants, partial derivatives, concatenation and pullback along
morphisms of parameter spaces.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Hypersurfaces.D.DefinablePolynomialPredicates
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace ProjectiveVarieties2.E.operatorChain
open MvPolynomial Complexes.FirstOrder3 SmoothHypersurfaces2.Vojta.Definable2

theorem fin_cons_eq_indicator_sum {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (G : Fin c → MvPolynomial V ℂ) (i : Fin (c + 1)) :
    C (if (i : ℕ) = 0 then 1 else 0) * f + ∑ j : Fin c, C (if (i : ℕ) = j + 1 then 1 else 0) * G j = (Fin.cons f G : Fin (c + 1) → MvPolynomial V ℂ) i := by
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.val_inj, apply_ite C]
theorem cons_pderiv_eq {V : Type} {c : ℕ} (f : MvPolynomial V ℂ) (j : V) (κ : Fin c → V) (i : Fin (c + 1)) :
    (Fin.cons (pderiv j f) fun k => pderiv (κ k) f : Fin (c + 1) → MvPolynomial V ℂ) i = pderiv ((Fin.cons j κ : Fin (c + 1) → V) i) f :=
  Fin.cases rfl (fun _ => rfl) i

variable {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {J J' V : Γ.α → Type} [∀ a, NatCoded (J a)] [∀ a, NatCoded (J' a)] [∀ a, NatCoded (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {f g : ∀ a, MvPolynomial (V a) ℂ} {n u c : Γ.α → ℕ} {F : Γ.α → ℂ}
section
variable (K : GaloisBasis)
include K
theorem hasScaledFamily_of_pointwise (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ b, J (σ b), Datum2 Δ i → IsDefinablePolynomialFamily Δ fun b => G (σ b) (i b)) : HasScaledHomogeneousFamily Γ G := h _ _ (is_morphism_finiteIndex_fst K) _ (isIndex_fiber_snd K)
theorem hasExpansion_apply_of_family (m : HomogeneousSelfMap Γ Δ σ) (h : HasScaledHomogeneousFamily Γ G) {i : ∀ b, J (σ b)} (hi : Datum2 Δ i) : IsDefinablePolynomialFamily Δ fun b => G (σ b) (i b) := by
  have a := is_polynomial_comp K (finiteIndex K m hi) h
  exact a
theorem family_apply_definable (h : HasScaledHomogeneousFamily Γ G) {i : ∀ a, J a} (hi : Datum2 Γ i) : IsDefinablePolynomialFamily Γ fun a => G a (i a) := hasExpansion_apply_of_family K (morphism_id K) h hi
theorem hasScaledFamily_comp_selfMap (m : HomogeneousSelfMap Γ Δ σ) (h : HasScaledHomogeneousFamily Γ G) : HasScaledHomogeneousFamily Δ fun b => G (σ b) :=
  hasScaledFamily_of_pointwise K (G := fun b => G (σ b)) fun Θ θ μ i hi => by
    have a := hasExpansion_apply_of_family K (computable_comp3 K m μ) h hi
    exact a
theorem sizeAtMost_pullback (m : HomogeneousSelfMap Γ Δ σ) {Z : Γ.α → Set ℂ} (h : IsSizeBounded2 Γ Z) : IsSizeBounded2 Δ fun b => Z (σ b) := by
  have a := is_set_comp K m h
  exact a
theorem hasScaledFamily_comp (h : HasScaledHomogeneousFamily Γ G) {ι : ∀ a, Fin (c a) → J a} (hι : Datum2 Γ ι) : HasScaledHomogeneousFamily Γ fun a => G a ∘ ι a :=
  hasScaledFamily_of_pointwise K (G := fun a => G a ∘ ι a) fun Δ σ μ i hi => by
    have s := isIndex_comp K μ hι
    have d := isIndex_fin_apply2 K s hi
    have a := hasExpansion_apply_of_family K μ h d
    exact a
theorem index_inr_definable {v : ∀ a, J a} (h : Datum2 Γ v) : Datum2 Γ fun a => (.inr (v a) : J' a ⊕ J a) := ((K.sort_closure_properties Γ J J' fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem admissible_zero3 : AdmissibleSubspaceSequence Γ fun _ => (0 : ℂ) := isScalar_congr (K.termClosure_of_core.2.1 Γ (fun _ => 0) (index_const (0 : ℤ))) fun _ => Int.cast_zero
theorem scalar_ite_eq (h : bigN Γ n) (h' : bigN Γ u) : AdmissibleSubspaceSequence Γ fun a => if n a = u a then 1 else 0 :=
  (K.termClosure_of_core.1 Γ _ _ (isScalar_one K) (admissible_zero3 K)).2.2.2.2.2 (fun a => n a = u a) (isFormula_index_eq K (ι := fun _ => ℕ) h h')
theorem bound_nat_sub (h : bigN Γ n) (h' : bigN Γ u) : bigN Γ fun a => n a - u a := (K.num.1 Γ n u h h').1 _ Primrec.nat_sub
end

variable [∀ a, Fintype (V a)] [∀ a, Fintype (J a)]
section
variable (P : PolynomialClosureLaws) (t : IsPrimrecBoundedIndex Γ V)
include P t
theorem poly_X2 {i : ∀ a, V a} (h : Datum2 Γ i) : IsDefinablePolynomialFamily Γ fun a => (X (i a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).1 i h
theorem hasExpansion_C2 (h : AdmissibleSubspaceSequence Γ F) : IsDefinablePolynomialFamily Γ fun a => (C (F a) : MvPolynomial (V a) ℂ) := (P.1 Γ V t).2.1 F h
theorem poly_add (h : IsDefinablePolynomialFamily Γ f) (h' : IsDefinablePolynomialFamily Γ g) : IsDefinablePolynomialFamily Γ fun a => f a + g a := ((P.1 Γ V t).2.2.1 f g h h').1
theorem poly_mul (h : IsDefinablePolynomialFamily Γ f) (h' : IsDefinablePolynomialFamily Γ g) : IsDefinablePolynomialFamily Γ fun a => f a * g a := ((P.1 Γ V t).2.2.1 f g h h').2.1
theorem poly_sub (h : IsDefinablePolynomialFamily Γ f) (h' : IsDefinablePolynomialFamily Γ g) : IsDefinablePolynomialFamily Γ fun a => f a - g a := ((P.1 Γ V t).2.2.1 f g h h').2.2.1
theorem poly_pow (h : IsDefinablePolynomialFamily Γ f) (h' : bigN Γ n) : IsDefinablePolynomialFamily Γ fun a => f a ^ n a := ((P.1 Γ V t).2.2.1 f f h h).2.2.2.1 n h'
theorem poly_det (hn : bigN Γ n) {A : ∀ a, Fin (n a) × Fin (n a) → MvPolynomial (V a) ℂ} (h : HasScaledHomogeneousFamily Γ A) : IsDefinablePolynomialFamily Γ fun a => (Matrix.of fun i j => A a (i, j)).det :=
  (P.1 Γ V t).2.2.2.1 n A hn h
theorem poly_sum (t' : IsPrimrecBoundedIndex Γ J) (h : HasScaledHomogeneousFamily Γ G) : IsDefinablePolynomialFamily Γ fun a => ∑ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).1
theorem poly_prod (t' : IsPrimrecBoundedIndex Γ J) (h : HasScaledHomogeneousFamily Γ G) : IsDefinablePolynomialFamily Γ fun a => ∏ j, G a j := ((P.1 Γ V t).2.2.2.2 J G t' h).2.1
theorem family_sum_elim (t' : IsPrimrecBoundedIndex Γ J) (h : HasScaledHomogeneousFamily Γ G) {G' : ∀ a, J' a → MvPolynomial (V a) ℂ} (h' : HasScaledHomogeneousFamily Γ G') : HasScaledHomogeneousFamily Γ fun a => Sum.elim (G a) (G' a) :=
  ((P.1 Γ V t).2.2.2.2 J G t' h).2.2.2 J' G' h'
end

variable (K : GaloisBasis) (P : PolynomialClosureLaws)
include K P
theorem hasExpansion_cons (t : IsPrimrecBoundedIndex Γ V) (hc : bigN Γ c) (hf : IsDefinablePolynomialFamily Γ f) {H : ∀ a, Fin (c a) → MvPolynomial (V a) ℂ} (hH : HasScaledHomogeneousFamily Γ H) {i : ∀ a, Fin (c a + 1)} (hi : Datum2 Γ i) :
    IsDefinablePolynomialFamily Γ fun a => (Fin.cons (f a) (H a) : Fin (c a + 1) → MvPolynomial (V a) ℂ) (i a) := by
  have i₁ : bigN Γ fun a => (i a).1 := (isIndex_fin_iff K (n := fun a => c a + 1)).1 hi
  have c₁ := isType_fin K hc
  have e₁ := scalar_ite_eq K i₁ (constants6 0)
  have a1 := poly_mul P t (hasExpansion_C2 P t e₁) hf
  have a2 : HasScaledHomogeneousFamily Γ fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j :=
    hasScaledFamily_of_pointwise K (G := fun a (j : Fin (c a)) => C (if (i a : ℕ) = j + 1 then 1 else 0) * H a j) fun Δ σ μ j hj => by
      have t₂ := is_index_comp K μ t
      have i₂ := is_nat_comp K μ i₁
      have j₁ : bigN Δ fun b => (j b).1 := (isIndex_fin_iff K (n := fun b => c (σ b))).1 hj
      have e₂ := scalar_ite_eq K i₂ (isNat_succ j₁)
      have h₂ := hasExpansion_apply_of_family K μ hH hj
      have a := poly_mul P t₂ (hasExpansion_C2 P t₂ e₂) h₂
      exact a
  have a := poly_add P t a1 (poly_sum P t c₁ a2)
  exact isPolyFamily_congr a fun b => fin_cons_eq_indicator_sum (f b) (H b) (i b)
theorem poly_pderiv_cons (t : IsPrimrecBoundedIndex Γ V) (hc : bigN Γ c) (hf : IsDefinablePolynomialFamily Γ f) {j : ∀ a, V a} (hj : Datum2 Γ j) {κ : ∀ a, Fin (c a) → V a} (hκ : Datum2 Γ κ) {i : ∀ a, Fin (c a + 1)} (hi : Datum2 Γ i) :
    IsDefinablePolynomialFamily Γ fun a => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → V a) (i a)) (f a) := by
  have a1 := isPolyFamily_pderiv K t hf hj
  have a2 : HasScaledHomogeneousFamily Γ fun a (k : Fin (c a)) => pderiv (κ a k) (f a) :=
    hasScaledFamily_of_pointwise K (G := fun a (k : Fin (c a)) => pderiv (κ a k) (f a)) fun Δ σ μ k hk => by
      have t₂ := is_index_comp K μ t
      have f₂ := is_polynomial_comp K μ hf
      have κ₂ := isIndex_comp K μ hκ
      have d := isIndex_fin_apply2 K κ₂ hk
      have a := isPolyFamily_pderiv K t₂ f₂ d
      exact a
  have a := hasExpansion_cons K P t hc a1 a2 hi
  exact isPolyFamily_congr a fun b => cons_pderiv_eq (f b) (j b) (κ b) (i b)

variable {N : Γ.α → ℕ} (hN : bigN Γ N) (hc : bigN Γ c) {H : ∀ a, Fin (c a) → Poly2 (N a) ℂ} (hH : HasScaledHomogeneousFamily Γ H) {κ : ∀ a, Fin (c a) → Fin (N a)} (hκ : Datum2 Γ κ)
include hN hc hH hκ
theorem poly_cons_minor_X {j s : ∀ a, Fin (N a)} (hj : Datum2 Γ j) (hs : Datum2 Γ s) : IsDefinablePolynomialFamily Γ fun a => jacobianDerivation3 (H a) (κ a) (j a) (X (s a)) := by
  have t := isType_fin K hN
  have x := poly_X2 P t hs
  have A : HasScaledHomogeneousFamily Γ fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → Poly2 (N a) ℂ) q.1) :=
    hasScaledFamily_of_pointwise K (G := fun a (q : Fin (c a + 1) × Fin (c a + 1)) => pderiv ((Fin.cons (j a) (κ a) : Fin (c a + 1) → Fin (N a)) q.2)
      ((Fin.cons (X (s a)) (H a) : Fin (c a + 1) → Poly2 (N a) ℂ) q.1)) fun Δ σ μ q hq => by
      have d := (isIndex_prod_iff K).1 hq
      have t₂ := is_index_comp K μ t
      have c₂ := is_nat_comp K μ hc
      have x₂ := is_polynomial_comp K μ x
      have H₂ := hasScaledFamily_comp_selfMap K μ hH
      have j₂ := isIndex_comp K μ hj
      have κ₂ := isIndex_comp K μ hκ
      have b := hasExpansion_cons K P t₂ c₂ x₂ H₂ d.1
      have a := poly_pderiv_cons K P t₂ c₂ b j₂ κ₂ d.2
      exact a
  have a := poly_det P t (isNat_succ hc) A
  exact a
theorem poly_prod_minor_det (hn : bigN Γ n) (hu : bigN Γ u) {ν : ∀ a, Fin (n a) → Fin (N a)} (hν : Datum2 Γ ν) {S : ∀ a, Fin (u a) → Fin (n a) → Fin (N a)} (hS : Datum2 Γ S) :
    IsDefinablePolynomialFamily Γ fun a => ∏ r, (Matrix.of fun i j => jacobianDerivation3 (H a) (κ a) (ν a i) (X (S a r j))).det := by
  have t := isType_fin K hN
  have A : HasScaledHomogeneousFamily Γ fun a (r : Fin (u a)) => (Matrix.of fun i j => jacobianDerivation3 (H a) (κ a) (ν a i) (X (S a r j))).det :=
    hasScaledFamily_of_pointwise K (G := fun a (r : Fin (u a)) => (Matrix.of fun i j => jacobianDerivation3 (H a) (κ a) (ν a i) (X (S a r j))).det) fun Δ σ μ r hr => by
      have t₂ := is_index_comp K μ t
      have n₂ := is_nat_comp K μ hn
      have S₂ := isIndex_comp K μ hS
      have S₃ := isIndex_fin_apply2 K S₂ hr
      have B : HasScaledHomogeneousFamily Δ fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => jacobianDerivation3 (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2)) :=
        hasScaledFamily_of_pointwise K (G := fun b (q : Fin (n (σ b)) × Fin (n (σ b))) => jacobianDerivation3 (H (σ b)) (κ (σ b)) (ν (σ b) q.1) (X (S (σ b) (r b) q.2))) fun Θ θ μ' q hq => by
          have M := computable_comp3 K μ μ'
          have d := (isIndex_prod_iff K).1 hq
          have N₃ := is_nat_comp K M hN
          have c₃ := is_nat_comp K M hc
          have H₃ := hasScaledFamily_comp_selfMap K M hH
          have κ₃ := isIndex_comp K M hκ
          have hSThree := isIndex_comp K M hν
          have S₄ := isIndex_comp K μ' S₃
          have j := isIndex_fin_apply2 K hSThree d.1
          have s := isIndex_fin_apply2 K S₄ d.2
          have a := poly_cons_minor_X K P N₃ c₃ H₃ κ₃ j s
          exact a
      have a := poly_det P t₂ n₂ B
      exact a
  have a := poly_prod P t (isType_fin K hu) A
  exact a
theorem poly_rel (hn : bigN Γ n) (hu : bigN Γ u) {e : Γ.α → ℕ} (he : bigN Γ e) {γ : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a)) → Poly2 (N a) ℂ} (hγ : HasScaledHomogeneousFamily Γ γ)
    {ν : ∀ a, Fin (n a + 1) → Fin (N a)} (hν : Datum2 Γ ν) {v w : ∀ a, Fin (N a) × (Fin (u a) → Fin (n a + 1) → Fin (N a))} (hWitness : Datum2 Γ v) (hw : Datum2 Γ w) :
    IsDefinablePolynomialFamily Γ fun a => rel (e a) (fun l S => γ a (l, S)) (H a) (κ a) (ν a) (v a).1 (w a).1 (v a).2 (w a).2 := by
  have t := isType_fin K hN
  have n₁ := isNat_succ hn
  have d := (isIndex_prod_iff K).1 hWitness
  have d' := (isIndex_prod_iff K).1 hw
  have p := poly_prod_minor_det K P hN hc hH hκ n₁ hu hν d.2
  have p' := poly_prod_minor_det K P hN hc hH hκ n₁ hu hν d'.2
  have x := poly_pow P t (poly_X2 P t d.1) he
  have x' := poly_pow P t (poly_X2 P t d'.1) he
  have g₁ := family_apply_definable K hγ hWitness
  have g₂ := family_apply_definable K hγ hw
  have a := poly_sub P t (poly_mul P t (poly_mul P t x' p') g₁) (poly_mul P t (poly_mul P t x p) g₂)
  exact a

end ProjectiveVarieties2.E.operatorChain
