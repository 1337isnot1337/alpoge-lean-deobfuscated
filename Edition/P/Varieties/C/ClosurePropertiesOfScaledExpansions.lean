/- Reading edition
Bounds total degrees under substitution and determinants, and proves families of complex
polynomials with scaled homogeneous expansions are closed under sums, products, powers,
substitution, reindexing and Jacobian minors.
-/

import P.Hypersurfaces.F.FormulaClosureAndEffectiveFormResults
import P.Hypersurfaces.D.DefinabilityApiReexports

set_option autoImplicit false

noncomputable section

namespace ProjectiveVarieties2.E.modelInput2
open MvPolynomial Complexes Complexes.FirstOrder3 Complexes.IndexedDefinability SmoothHypersurfaces2.Vojta SmoothHypersurfaces2.Vojta.DefinabilityApi

theorem totalDegree_aeval_le2 {J V : Type} [Fintype J] (G : J → MvPolynomial V ℂ) (f : MvPolynomial J ℂ) {N : ℕ}
    (h : ∀ j, (G j).totalDegree ≤ N) : (aeval G f).totalDegree ≤ f.totalDegree * N := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun d m => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun j _ =>
    (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h j))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((Finsupp.sum_fintype d (fun _ e => e) fun _ => rfl).ge.trans (le_totalDegree m))

theorem totalDegree_det_le4 {V : Type} {p N : ℕ} (M : Matrix (Fin p) (Fin p) (MvPolynomial V ℂ)) (h : ∀ i j, (M i j).totalDegree ≤ N) :
    M.det.totalDegree ≤ p * N := by
  rw [Matrix.det_apply']
  refine totalDegree_finsetSum_le fun s _ => (totalDegree_mul _ _).trans ?_
  rw [← map_intCast (C : ℂ →+* MvPolynomial V ℂ), totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ N fun i _ => h _ _).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]

variable (K : GaloisBasis) {Γ Δ : EncodedContext} {σ : Δ.α → Γ.α} {V J J' : Γ.α → Type} [∀ a, NatCoded (V a)] [∀ a, NatCoded (J a)] [∀ a, NatCoded (J' a)]
  {f g : ∀ a, MvPolynomial (V a) ℂ} {G : ∀ a, J a → MvPolynomial (V a) ℂ} {G' : ∀ a, J' a → MvPolynomial (V a) ℂ}
  {N : Γ.α → ℕ}
include K

theorem expansion_of_eval (n : bigN Γ N) (d : ∀ a, (f a).totalDegree ≤ N a) (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, Vec2 Δ x →
    AdmissibleSubspaceSequence Δ fun b => eval (x b) (f (σ b))) : IsDefinablePolynomialFamily Γ f := ⟨⟨N, n, d⟩, h _ _ (morphism_sigma_fst K Γ V) _ (family_snd2 K Γ V)⟩

theorem expansion_sigma_of_slices (h : ∀ Δ σ, HomogeneousSelfMap Γ Δ σ → ∀ j : ∀ b, J (σ b), Datum2 Δ j → IsDefinablePolynomialFamily Δ fun b => G (σ b) (j b)) :
    IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2 := h _ _ (index_projection_morphism K Γ J) _ (isIndex_snd K Γ J)

theorem expansion_slice_of_sigma (m : HomogeneousSelfMap Γ Δ σ) (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : Datum2 Δ j) :
    IsDefinablePolynomialFamily Δ fun b => G (σ b) (j b) := (isPolynomial_pullback K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)

theorem exists_degree_bound2 [∀ a, Fintype (J a)] (t : IsPrimrecBoundedIndex Γ J) (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) :
    ∃ N, bigN Γ N ∧ ∀ a, ∑ j, (G a j).totalDegree ≤ N a ∧ ∀ j, (G a j).totalDegree ≤ N a := by
  obtain ⟨⟨N, n, d⟩, -⟩ := h
  have k : ∀ a, ∑ j, (G a j).totalDegree ≤ ∑ j, N ⟨a, j⟩ := fun a => Finset.sum_le_sum fun j _ => d ⟨a, j⟩
  exact ⟨fun a => ∑ j, N ⟨a, j⟩, (K.num.2.2.2.2 Γ J t).1 (fun a j => N ⟨a, j⟩) n, fun a => ⟨k a, fun j =>
    (Finset.single_le_sum (f := fun j => (G a j).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (k a)⟩⟩

theorem hasExpansion_X {i : ∀ a, V a} (h : Datum2 Γ i) : IsDefinablePolynomialFamily Γ fun a => X (i a) :=
  expansion_of_eval K (constants6 1) (fun _ => (totalDegree_X _).le) fun _ _ m _ hx => isScalar_congr (definable_apply K hx (hSizeBound17 K m h)) fun _ => eval_X _

theorem hasExpansion_C {t : Γ.α → ℂ} (h : AdmissibleSubspaceSequence Γ t) : IsDefinablePolynomialFamily Γ fun a => (C (t a) : MvPolynomial (V a) ℂ) :=
  expansion_of_eval K (constants6 0) (fun _ => (totalDegree_C _).le) fun _ _ m _ _ => isScalar_congr (hAbsBound4 K m h) fun _ => eval_C _

theorem hasExpansion_add (h : IsDefinablePolynomialFamily Γ f) (h' : IsDefinablePolynomialFamily Γ g) : IsDefinablePolynomialFamily Γ fun a => f a + g a := by
  obtain ⟨⟨N, n, d⟩, t⟩ := h
  obtain ⟨⟨N', n', d'⟩, t'⟩ := h'
  exact ⟨⟨_, isNat_add2 K n n', fun a => (totalDegree_add _ _).trans (max_le ((d a).trans (Nat.le_add_right _ _))
    ((d' a).trans (Nat.le_add_left _ _)))⟩, isScalar_congr (ad K t t') fun _ => map_add _ _ _⟩

theorem expansion_pow (h : IsDefinablePolynomialFamily Γ f) (k : bigN Γ N) : IsDefinablePolynomialFamily Γ fun a => f a ^ N a := by
  obtain ⟨⟨N', n, d⟩, t⟩ := h
  exact ⟨⟨_, isNat_mul2 K k n, fun a => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (d a))⟩,
    isScalar_congr (scale2 K t (is_nat_comp K (morphism_sigma_fst K Γ V) k)) fun _ => map_pow _ _ _⟩

variable [∀ a, Fintype (V a)] (v : IsPrimrecBoundedIndex Γ V)
include v

theorem eval_family_adapted (m : HomogeneousSelfMap Γ Δ σ) (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2) {x : ∀ b, V (σ b) → ℂ} (hx : Vec2 Δ x) :
    Vec2 Δ fun b j => eval (x b) (G (σ b) j) :=
  isVector_of_coords K fun _ _ m' _ hj => definable_eval K (hOrth3 K (computable_comp3 K m m') v) (expansion_slice_of_sigma K (computable_comp3 K m m') h hj) (isVector_pullback K m' hx)

theorem hasExpansion_det (hClosure30 : FormulaClosureProperties) {p : Γ.α → ℕ} {M : ∀ a, Fin (p a) × Fin (p a) → MvPolynomial (V a) ℂ} (hp : bigN Γ p)
    (h : IsDefinablePolynomialFamily (Γ.finiteIndex fun a => Fin (p a) × Fin (p a)) fun z => M z.1 z.2) : IsDefinablePolynomialFamily Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  obtain ⟨N, n, d⟩ := exists_degree_bound2 K (lift6 K (sort_fin2 K hp) (sort_fin2 K hp)) h
  exact expansion_of_eval K (isNat_mul2 K hp n) (fun a => totalDegree_det_le4 _ fun i j => (d a).2 (i, j)) fun _ _ m _ hx =>
    isScalar_congr (hClosure30.2.2.2 _ _ _ (is_nat_comp K m hp) (eval_family_adapted K v m h hx)) fun _ => RingHom.map_det _ _

variable [∀ a, Fintype (J a)] (t : IsPrimrecBoundedIndex Γ J) (h : IsDefinablePolynomialFamily (Γ.finiteIndex J) fun z => G z.1 z.2)
include t h

theorem hasExpansion_sum : IsDefinablePolynomialFamily Γ fun a => ∑ j, G a j := by
  obtain ⟨N, n, d⟩ := exists_degree_bound2 K t h
  exact expansion_of_eval K n (fun a => totalDegree_finsetSum_le fun j _ => (d a).2 j) fun _ _ m _ hx =>
    isScalar_congr (scaleChain K (hOrth3 K m t) (eval_family_adapted K v m h hx)) fun _ => map_sum _ _ _

theorem expansion_prod : IsDefinablePolynomialFamily Γ fun a => ∏ j, G a j := by
  obtain ⟨N, n, d⟩ := exists_degree_bound2 K t h
  exact expansion_of_eval K n (fun a => (totalDegree_finsetProd _ _).trans (d a).1) fun _ _ m _ hx =>
    isScalar_congr (prob K (hOrth3 K m t) (eval_family_adapted K v m h hx)) fun _ => map_prod _ _ _

theorem expansion_aeval2 {f : ∀ a, MvPolynomial (J a) ℂ} (hf : IsDefinablePolynomialFamily Γ f) : IsDefinablePolynomialFamily Γ fun a => aeval (G a) (f a) := by
  obtain ⟨N, n, d⟩ := exists_degree_bound2 K t h
  obtain ⟨N', n', d'⟩ := hf.1
  exact expansion_of_eval K (isNat_mul2 K n' n) (fun a => (totalDegree_aeval_le2 _ _ (d a).2).trans (Nat.mul_le_mul_right _ (d' a))) fun _ _ m _ hx =>
    isScalar_congr (definable_eval K (hOrth3 K m t) (isPolynomial_pullback K m hf) (eval_family_adapted K v m h hx)) fun _ => eval₂Hom_bind₁ _ _ _ _

theorem expansion_sum_elim (h' : IsDefinablePolynomialFamily (Γ.finiteIndex J') fun z => G' z.1 z.2) :
    IsDefinablePolynomialFamily (Γ.finiteIndex fun a => J a ⊕ J' a) fun z => Sum.elim (G z.1) (G' z.1) z.2 := by
  obtain ⟨N, ⟨r, pr, e⟩, d⟩ := h.1
  obtain ⟨N', ⟨r', hrMem, e'⟩, d'⟩ := h'.1
  have q : Primrec fun c : ℕ => c.unpair.1.pair (c.unpair.2 / 2) := Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.nat_div.comp (Primrec.snd.comp Primrec.unpair) (.const 2))
  have up : ∀ a n c : ℕ, c / 2 = n → (a.pair c).unpair.1.pair ((a.pair c).unpair.2 / 2) = a.pair n := fun a n c e => by
    rw [Nat.unpair_pair, e]
  refine expansion_of_eval K (Γ := Γ.finiteIndex fun a => J a ⊕ J' a) (V := fun z => V z.1) ⟨_, Primrec.nat_add.comp (pr.comp q) (hrMem.comp q), fun _ => rfl⟩ ?_
    fun Δ σ m x hx => ?_
  · rintro ⟨a, j | j⟩
    · refine ((d ⟨a, j⟩).trans_eq ((e ⟨a, j⟩).trans (congrArg r ?_))).trans (Nat.le_add_right _ _)
      exact (up (Γ.enc a) (NatCoded.cd j) (2 * NatCoded.cd j) (by omega)).symm
    · refine ((d' ⟨a, j⟩).trans_eq ((e' ⟨a, j⟩).trans (congrArg r' ?_))).trans (Nat.le_add_left _ _)
      exact (up (Γ.enc a) (NatCoded.cd j) (2 * NatCoded.cd j + 1) (by omega)).symm
  · have m' := computable_comp3 K (index_projection_morphism K Γ fun a => J a ⊕ J' a) m
    refine isScalar_congr (definable_apply K (isVector_sum_elim K (hOrth3 K m' t) (eval_family_adapted K v m' h hx) (eval_family_adapted K v m' h' hx)) (hSizeBound17 K m (isIndex_snd K Γ fun a => J a ⊕ J' a))) fun b => ?_
    show eval (x b) (Sum.elim _ _ (σ b).2) = Sum.elim _ _ (σ b).2
    rcases (σ b).2 with j | j <;> rfl

theorem hasLocalProduct_zeroSet : DefinableSetFamily Γ fun a => {x | x ≠ 0 ∧ ∀ j, eval x (G a j) = 0} :=
  isFormula_and2 K (isFormula_not2 K (isFormula_family_eq K (hOrth3 K (morphism_sigma_fst K Γ V) v) (family_snd2 K Γ V) (y := fun _ _ => 0) (definable_zero2 K _)))
    (isFormula_forall_index3 K (hOrth3 K (morphism_sigma_fst K Γ V) t) (eq K (eval_family_adapted K v (morphism_sigma_fst K Γ V) h (family_snd2 K Γ V)) (definable_zero2 K _)))

omit t [∀ a, Fintype (J a)] in
theorem expansion_jacobian_minor (hClosure30 : FormulaClosureProperties) {c : Γ.α → ℕ} (hc : bigN Γ c) :
    IsDefinablePolynomialFamily (Γ.finiteIndex fun a => (Fin (c a) → J a) × (Fin (c a) → V a)) fun z =>
      (Matrix.of fun i j => pderiv (z.2.2 j) (G z.1 (z.2.1 i))).det :=
  expansion_sigma_of_slices K (G := fun a (u : (Fin (c a) → J a) × (Fin (c a) → V a)) => (Matrix.of fun i j => pderiv (u.2 j) (G a (u.1 i))).det)
    fun _ σ m u hu => hasExpansion_det K (hOrth3 K m v) hClosure30 (M := fun b w => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) (is_nat_comp K m hc)
      (expansion_sigma_of_slices K (G := fun b (w : Fin (c (σ b)) × Fin (c (σ b))) => pderiv ((u b).2 w.2) (G (σ b) ((u b).1 w.1))) fun _ _ m' _ hw =>
        isPolynomial_pderiv K (hOrth3 K (computable_comp3 K m m') v) (expansion_slice_of_sigma K (computable_comp3 K m m') h (isIndex_fin_apply K (hSizeBound17 K m' (isIndex_prod_components K hu).1) (isIndex_prod_components K hw).1))
          (isIndex_fin_apply K (hSizeBound17 K m' (isIndex_prod_components K hu).2) (isIndex_prod_components K hw).2))

end ProjectiveVarieties2.E.modelInput2
