/- Reading edition
Shows that homogeneity, total degree bounds, coefficient membership, vanishing and bounded
ideal membership are uniformly expressible for parametrized families of complex
polynomials, using Euler's identity for homogeneity.
-/

import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties2.E.Weighted3
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta.DefinabilityApi

theorem isHomogeneous_iff_euler {V : Type} [Fintype V] (q : MvPolynomial V ℂ) (b : ℕ) : q.IsHomogeneous b ↔ ∀ x : V → ℂ, ∑ i, x i * eval x (pderiv i q) = b * eval x q := by
  classical
  have e : ∀ (q : MvPolynomial V ℂ) α, (∑ i, X i * pderiv i q).coeff α = (α.degree : ℕ) * q.coeff α := fun q α => by
    induction q using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [Finset.sum_congr rfl fun i _ => X_mul_pderiv_monomial, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, ← map_nsmul, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h, nsmul_eq_mul]
      · rw [mul_zero]
    | add p q a b =>
      have ad : ∀ u v : MvPolynomial V ℂ, (u + v).coeff α = u.coeff α + v.coeff α := fun u v => (lcoeff ℂ α).map_add u v
      simp only [map_add, mul_add, Finset.sum_add_distrib, ad, a, b]
  refine ⟨fun h x => by simpa using congrArg (eval x) h.sum_X_mul_pderiv, fun h => q.as_sum ▸ IsHomogeneous.sum _ _ _ fun α m => isHomogeneous_monomial _ ?_⟩
  have := e q α
  rw [show ∑ i, X i * pderiv i q = C (b : ℂ) * q from MvPolynomial.funext fun x => by simpa using h x, coeff_C_mul] at this
  exact_mod_cast (mul_right_cancel₀ (mem_support_iff.1 m) this).symm

variable (K : GaloisBasis) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {V J : Γ.α → Type} [∀ a, NatCoded (V a)] [∀ a, NatCoded (J a)] {b : Γ.α → ℕ} {q f : ∀ a, MvPolynomial (V a) ℂ} {Z : Γ.α → Set ℂ}
include K
theorem hasExpansion_comp_selfMap (m : HomogeneousSelfMap Γ Δ σ) {G : ∀ a, J a → MvPolynomial (V a) ℂ} (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) {j : ∀ z, J (σ z)} (hj : Datum2 Δ j) : IsDefinablePolynomialFamily Δ fun z => G (σ z) (j z) :=
  (isPolynomial_pullback K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : IsPrimrecBoundedIndex Γ V)
include t
theorem isFormula_exists_index3 {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ z, V (σ z), Datum2 Δ i → IsFormula Δ fun z => Φ (σ z) (i z)) : IsFormula Γ fun a => ∃ i, Φ a i :=
  isFormula_exists_index2 K t (P := fun z => Φ z.1 z.2) (h _ _ (index_projection_morphism K Γ V) _ (isIndex_snd K Γ V))
theorem admissible_sum3 {F : ∀ a, V a → ℂ} (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ i : ∀ z, V (σ z), Datum2 Δ i → AdmissibleSubspaceSequence Δ fun z => F (σ z) (i z)) : AdmissibleSubspaceSequence Γ fun a => ∑ i, F a i :=
  scaleChain K t (F := fun z => F z.1 z.2) (h _ _ (index_projection_morphism K Γ V) _ (isIndex_snd K Γ V))
theorem local_expansion_insert_zero_range {y : ∀ a, V a → ℂ} (h : Vec2 Γ y) : DefinableSetFamily Γ fun a => {u : Unit → ℂ | u () ∈ insert 0 (Set.range (y a))} :=
  isFormula_or2 K (eq K (is_scalar_unit_coordinate K Γ) (definable_zero2 K _)) (isFormula_exists_index3 K (hOrth3 K (morphism_sigma_fst K Γ fun _ => Unit) t) (Φ := fun z i => y z.1 i = z.2 ()) fun _ _ m _ hi =>
    eq K (definable_comp_apply2 K (computable_comp3 K (morphism_sigma_fst K Γ fun _ => Unit) m) h hi) (hAbsBound4 K m (is_scalar_unit_coordinate K Γ)))
theorem isFormula_coeff_mem (hDataZ : DefinableSetFamily Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (h : IsDefinablePolynomialFamily Γ q) : IsFormula Γ fun a => ∀ α, (q a).coeff α ∈ Z a :=
  isFormula_congr (isFormula_forall_vector2 K (embed4 K Γ) (isFormula_imp K ((K.right_base_of_compatible_forms Γ V t).2 q h).2.1 hDataZ)) fun a => ⟨fun p _ ⟨m, e⟩ => (e ▸ p m : _ ∈ Z a), fun p α => p (fun _ => (q a).coeff α) ⟨α, rfl⟩⟩
theorem isFormula_eq (h : IsDefinablePolynomialFamily Γ q) (h' : IsDefinablePolynomialFamily Γ f) : IsFormula Γ fun a => q a = f a := isFormula_congr (isFormula_forall_vector2 K t (eq K h.2 h'.2)) fun _ => MvPolynomial.funext_iff
theorem isFormula_eq_zero2 (h : IsDefinablePolynomialFamily Γ q) : IsFormula Γ fun a => q a = 0 := isFormula_congr (isFormula_forall_vector2 K t (eq K h.2 (definable_zero2 K _))) fun _ => by simp only [MvPolynomial.funext_iff, map_zero]
theorem isFormula_totalDegree_le (h : IsDefinablePolynomialFamily Γ q) (hb : bigN Γ b) : IsFormula Γ fun a => (q a).totalDegree ≤ b a :=
  isFormula_congr (is_formula_exists_vector K (isType_fin_arrow K (isType_option K t) hb) (Φ := fun a c => q a = polyOfCoeffs9 c) fun Δ _ m c hc => isFormula_eq K (hOrth3 K m t) (isPolynomial_pullback K m h) (((K.right_base_of_compatible_forms Δ _ (hOrth3 K m t)).1 _ (is_nat_comp K m hb)).2.1 c hc))
    fun a => ((K.right_base_of_compatible_forms Γ V t).1 b hb).1 a _
theorem hom (h : IsDefinablePolynomialFamily Γ q) (hb : bigN Γ b) : IsFormula Γ fun a => (q a).IsHomogeneous (b a) :=
  isFormula_congr (is_formula_forall_vector K t (Φ := fun a x => ∑ i, x i * eval x (pderiv i (q a)) = b a * eval x (q a)) fun _ σ m x hx => eq K
    (admissible_sum3 K (hOrth3 K m t) (F := fun z i => x z i * eval (x z) (pderiv i (q (σ z)))) fun _ _ m' _ hi => segmentProfile K (definable_comp_apply2 K m' hx hi)
      (definable_eval K (hOrth3 K (computable_comp3 K m m') t) (isPolynomial_pderiv K (hOrth3 K (computable_comp3 K m m') t) (isPolynomial_pullback K (computable_comp3 K m m') h) hi) (isVector_pullback K m' hx)))
    (segmentProfile K (is_scalar_nat_cast K (is_nat_comp K m hb)) (definable_eval K (hOrth3 K m t) (isPolynomial_pullback K m h) hx))) fun _ => isHomogeneous_iff_euler _ _
variable [∀ a, Fintype (J a)] (t' : IsPrimrecBoundedIndex Γ J) (hb : bigN Γ b)
include t' hb
theorem isFormula_exists_bounded_family {P : ∀ a, (J a → MvPolynomial (V a) ℂ) → Prop} (h : ∀ Δ σ (q : ∀ z, J (σ z) → MvPolynomial (V (σ z)) ℂ), HomogeneousSelfMap Γ Δ σ →
    (IsDefinablePolynomialFamily (Δ.finiteIndex fun z => J (σ z)) fun z => q z.1 z.2) → IsFormula Δ fun z => P (σ z) (q z)) : IsFormula Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q := by
  refine isFormula_congr (is_formula_exists_vector K (lift6 K t' (isType_fin_arrow K (isType_option K t) hb)) (Φ := fun a c => P a fun j => polyOfCoeffs9 fun w => c (j, w)) fun Δ σ m c hc => h Δ σ _ m ?_) fun a => ⟨fun ⟨q, d, p⟩ => ?_,
    fun ⟨c, p⟩ => ⟨_, fun j => (((K.right_base_of_compatible_forms Γ V t).1 b hb).1 a _).2 ⟨_, rfl⟩, p⟩⟩
  · have m' := index_projection_morphism K Δ fun z => J (σ z)
    exact ((K.right_base_of_compatible_forms _ _ (hOrth3 K (computable_comp3 K m m') t)).1 _ (is_nat_comp K (computable_comp3 K m m') hb)).2.1 (fun z w => c z.1 (z.2, w)) (is_vector_fixed_row K (isVector_pullback K m' hc) (isIndex_snd K Δ fun z => J (σ z)))
  · choose c hc using fun j => (((K.right_base_of_compatible_forms Γ V t).1 b hb).1 a _).1 (d j)
    exact ⟨fun u => c u.1 u.2, (funext hc : q = _) ▸ p⟩
theorem isFormula_bounded_representation {H : ∀ a, J a → MvPolynomial (V a) ℂ} (hH : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => H z.1 z.2) (hDataZ : DefinableSetFamily Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (hf : IsDefinablePolynomialFamily Γ f) :
    IsFormula Γ fun a => ∃ q : J a → MvPolynomial (V a) ℂ, (∀ j, (q j).totalDegree ≤ b a ∧ ∀ α, (q j).coeff α ∈ Z a) ∧ f a = ∑ j, q j * H a j :=
  isFormula_congr (isFormula_exists_bounded_family K t t' hb (P := fun a q => (∀ j α, (q j).coeff α ∈ Z a) ∧ ∀ x, eval x (f a) = ∑ j, eval x (q j) * eval x (H a j)) fun _ σ q m hq => isFormula_and2 K
    (hActive K (hOrth3 K m t') (Φ := fun z j => ∀ α, (q z j).coeff α ∈ Z (σ z)) fun _ _ m' _ hj => isFormula_coeff_mem K (hOrth3 K (computable_comp3 K m m') t) (pS K (computable_comp3 K m m') hDataZ) (hasExpansion_comp_selfMap K m' hq hj))
    (is_formula_forall_vector K (hOrth3 K m t) (Φ := fun z x => eval x (f (σ z)) = ∑ j, eval x (q z j) * eval x (H (σ z) j)) fun _ τ m' x hx => eq K (definable_eval K (hOrth3 K (computable_comp3 K m m') t) (isPolynomial_pullback K (computable_comp3 K m m') hf) hx)
      (admissible_sum3 K (hOrth3 K (computable_comp3 K m m') t') (F := fun z j => eval (x z) (q (τ z) j) * eval (x z) (H (σ (τ z)) j)) fun _ _ m'' _ hj =>
        segmentProfile K (definable_eval K (hOrth3 K (computable_comp3 K m (computable_comp3 K m' m'')) t) (hasExpansion_comp_selfMap K (computable_comp3 K m' m'') hq hj) (isVector_pullback K m'' hx)) (definable_eval K (hOrth3 K (computable_comp3 K m (computable_comp3 K m' m'')) t) (hasExpansion_comp_selfMap K (computable_comp3 K m (computable_comp3 K m' m'')) hH hj) (isVector_pullback K m'' hx)))))
    fun _ => exists_congr fun _ => by simp only [forall_and, and_assoc, MvPolynomial.funext_iff, map_sum, map_mul]

end ProjectiveVarieties2.E.Weighted3
