/- Reading edition
Defines the dehomogenized polynomial built from coefficients indexed by exponent vectors
and proves coefficient, base change and evaluation identities, bounded universal forms,
and existence of roots over algebraically independent points.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.H.HomogeneousCoefficientEncodingCopy
import P.AdditionalResults.B.BoundedPolynomialRelationsAndQuotients
import P.AdditionalResults.A.AlgebraicHeightsOfDefinableSolutions
set_option autoImplicit false

namespace ValuationHeights3.M.P
end ValuationHeights3.M.P
namespace DynamicalHeightDescent.M.P
open ValuationHeights3 ValuationHeights3.M.P
variable [HeightEliminationData]
open MvPolynomial IntermediateField BoundContext DerivationHeights SupplementaryConsequences ArithmeticCore.V.Vojta SupplementaryConsequences.B.Z DynamicalHeightDescent.M.K
open SupplementaryConsequences.C (polynomialFromCoefficients)
noncomputable section
attribute [local irreducible] SupplementaryConsequences.slotDegree
variable {K L F R A τ τ' : Type} [Field K] [Field L] [Field F] [CommRing R] [CommRing A] {N d g : ℕ}

def dehomogenizedForm (u : ExponentVector (N + 1) d → R) : FinSuccPolynomial N R := ∑ μ : ExponentVector (N + 1) d with ∑ i, (μ i : ℕ) = d, monomial (toFinsupp2 μ).tail (u μ)
theorem dehomogenize_eq_dehomogenized_form (u : ExponentVector (N + 1) d → K) : dehomogenize11 (polynomialFromCoefficients u) = dehomogenizedForm u := dehomogenize_form_eq_sum_monomial u
theorem map_dehomogenized_form (φ : R →+* A) (u : ExponentVector (N + 1) d → R) : MvPolynomial.map φ (dehomogenizedForm u) = dehomogenizedForm (φ ∘ u) := by
  simp only [dehomogenizedForm, map_sum, map_monomial, Function.comp]
theorem coeff_dehomogenized_form (u : ExponentVector (N + 1) d → R) {μ : ExponentVector (N + 1) d} (e : ∑ i, (μ i : ℕ) = d) : (dehomogenizedForm u).coeff (toFinsupp2 μ).tail = u μ :=
  coeff_sum_monomial_of_inj_on2 _ (fun μ : ExponentVector (N + 1) d => (toFinsupp2 μ).tail) u inj_on_tail_of_sum_eq (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
theorem aeval_dehomogenized_form [Algebra R A] (u : ExponentVector (N + 1) d → R) (w : Fin (N + 1) → A) : aeval w (dehomogenizedForm u) = eval w (dehomogenizedForm (algebraMap R A ∘ u)) := by
  rw [← map_dehomogenized_form, eval_map, aeval_def]
def up (a : ExponentVector (N + 1) d → τ) (b : Fin (N + 1) → τ) : MvPolynomial τ ℤ :=
  ∑ μ : ExponentVector (N + 1) d with ∑ i, (μ i : ℕ) = d, X (a μ) * ∏ i, X (b i) ^ (μ i.succ : ℕ)
theorem aeval_up2 (v : τ → A) (a : ExponentVector (N + 1) d → τ) (b : Fin (N + 1) → τ) : aeval v (up a b) = eval (v ∘ b) (dehomogenizedForm (v ∘ a)) := by
  simp only [up, dehomogenizedForm, map_sum, eval_monomial, map_mul, map_prod, map_pow, aeval_X]
  exact Finset.sum_congr rfl fun μ _ => by rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem bounded_up (a : ExponentVector (N + 1) d → τ) (b : Fin (N + 1) → τ) (h : N ≤ g) (h' : d ≤ g) : Bounded2 (T 5 g) (up a b) := by
  refine bounded_mono183 ((shiftedVertexProduct τ _ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => bounded_mul49 (bounded_X7 _) ((shiftedVertexProduct τ _ d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i _ =>
    bounded_mono183 ((shiftedVertexProduct τ τ 1 0 _ 0).2.2.2.2.2.2.2.1 (bounded_X7 (b i)) _) ((mul_one _).trans_le (μ i.succ).is_le)).2).1 ?_
  have x : ∀ {j a}, a ≤ g → Le j (T 0 g) a := fun l => .pairSub (l.trans (self_le_T 0 g))
  refine boostedConfig 4 0 (.add (.add .discriminant_estimates_le_bound (.mul (.of_le2 (Finset.card_fin _).le (.add (x h) .discriminant_estimates_le_bound)) (x h'))) (.of_le2 ((Finset.card_filter_le _ _).trans_eq ?_)
    (.pow (b := N + 2) (.add (x h') (b := 1) .discriminant_estimates_le_bound) (.add (x h) .discriminant_estimates_le_bound))))
  simp
theorem denominator_mul_inv_height_pow_le {v : τ → L} {v' : τ → F} (h : Specialises2 v v') {x : τ' → L} {x' : τ' → F} (q : ∀ i, ∃ p q : MvPolynomial τ ℤ,
    aeval v' q ≠ 0 ∧ aeval v q * x i = aeval v p ∧ aeval v' q * x' i = aeval v' p) : Specialises2 x x' := fun f e => by
  obtain ⟨p, q, n, a, b⟩ : ∃ p q : MvPolynomial τ ℤ, aeval v' q ≠ 0 ∧ aeval v q * aeval x f = aeval v p ∧ aeval v' q * aeval x' f = aeval v' p := by
    clear e
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 1, by simp, by simp, by simp⟩
    | add f f' a b =>
      obtain ⟨p, q, n, a1, a2⟩ := a
      obtain ⟨p', q', n', b1, b2⟩ := b
      exact ⟨p * q' + p' * q, q * q', by simp [n, n'], by simp only [map_add, map_mul, ← a1, ← b1]; ring,
        by simp only [map_add, map_mul, ← a2, ← b2]; ring⟩
    | mul_X f i a =>
      obtain ⟨p', q', n', b1, b2⟩ := q i
      obtain ⟨p, q, n, a1, a2⟩ := a
      exact ⟨p * p', q * q', by simp [n, n'], by simp only [map_mul, aeval_X, ← a1, ← b1]; ring, by simp only [map_mul, aeval_X, ← a2, ← b2]; ring⟩
  rw [e, mul_zero] at a
  exact (mul_eq_zero.1 (b.trans (h p a.symm))).resolve_left n
theorem eval_sum_alg_equiv_eq_aeval (ψ : MvPolynomial τ ℤ →+* A) (x : τ' → A) (f : MvPolynomial (τ' ⊕ τ) ℤ) :
    eval₂ ψ x (sumAlgEquiv ℤ τ' τ f) = aeval (Sum.elim x fun t => ψ (X t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← coe_eval₂Hom]
  | add p q a b => rw [map_add, eval₂_add, a, b, map_add]
  | mul_X p i a => rw [map_mul, eval₂_mul, a, map_mul]; rcases i with i | i <;> simp
theorem exponent_arith_bound [Algebra K L] {v : τ → K} {v' : τ → F} (h : Specialises2 v v') (u : ExponentVector (N + 1) d → τ) {μ : ExponentVector (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (o : v (u μ) = 1) {w : Fin (N + 1) → L} {w' : Fin (N + 1) → F} (G : ∀ P : FinSuccPolynomial N K, aeval w P = 0 → dehomogenizedForm (v ∘ u) ∣ P)
    (z : eval w' (dehomogenizedForm (v' ∘ u)) = 0) : Specialises2 (Sum.elim w (algebraMap K L ∘ v)) (Sum.elim w' v') := fun f q => by
  let ε : MvPolynomial τ ℤ →+* K := (aeval v : _ →ₐ[ℤ] K).toRingHom
  let π := Ideal.Quotient.mk (RingHom.ker ε)
  let φ : _ →+* F := Ideal.Quotient.lift (RingHom.ker ε) (aeval v' : _ →ₐ[ℤ] F).toRingHom h
  have a : ∀ t, ε.kerLift (π (X t)) = v t := fun t => aeval_X v t
  have b : ∀ t, φ (π (X t)) = v' t := fun t => aeval_X v' t
  obtain ⟨Q, c⟩ := dvd_of_map_dvd_map_of_coeff_eq_one _ K ε.kerLift N (dehomogenizedForm fun m => π (X (u m))) (MvPolynomial.map π (sumAlgEquiv ℤ _ _ f)) _ ε.kerLift_injective
    ((coeff_dehomogenized_form _ e).trans (ε.kerLift_injective (by rw [a, o, map_one]))) (by
      rw [map_dehomogenized_form, show ε.kerLift ∘ (fun m => π (X (u m))) = v ∘ u from funext fun m => a _]
      refine G _ ?_
      rw [aeval_def, eval₂_map, eval₂_map, eval_sum_alg_equiv_eq_aeval, ← q]
      exact congrArg (fun t => aeval (Sum.elim w t) f) (funext fun t => congrArg (algebraMap K L) (a t)))
  have := congrArg (eval₂ φ w') c
  rw [eval₂_map, eval_sum_alg_equiv_eq_aeval, eval₂_mul, ← eval_map, map_dehomogenized_form, show φ ∘ (fun m => π (X (u m))) = v' ∘ u from funext fun m => b _, z, zero_mul] at this
  exact (congrArg (fun t => aeval (Sum.elim w' t) f) (funext b)).symm.trans this
theorem exists_double_option_extension (a b : τ') (f : τ → τ') : ∃ Y : Option (Option τ) → τ', Y none = a ∧ Y (some none) = b ∧ ∀ l, Y (some (some l)) = f l :=
  ⟨fun o => o.elim a fun o => o.elim b f, rfl, rfl, fun _ => rfl⟩
variable [Algebra K L]
theorem algebraic_independent_over_closure_adjoin {c : τ → L} (i : AlgebraicIndependent K c) (s : Set τ) {f : τ' → τ} (j : f.Injective) (h : ∀ a, f a ∉ s) :
    AlgebraicIndependent (algebraicClosure (adjoin K (c '' s)) L) (c ∘ f) :=
  (IntermediateField.algebraicIndependent_adjoin_iff.2 ((i.adjoin_of_disjoint (s := s) (t := sᶜ) disjoint_compl_right).comp
    (fun a => ⟨f a, h a⟩) fun _ _ e => j (congrArg Subtype.val e))).algebraicClosure
theorem exists_root_of_pow_eq [IsAlgClosed L] {y : Fin N → L} (i : AlgebraicIndependent K y) (u : ExponentVector (N + 1) d → K) {μ : ExponentVector (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (p : (μ 1 : ℕ) ≠ 0) (o : u μ = 1) : ∃ θ, aeval (Fin.cons θ y : Fin (N + 1) → L) (dehomogenizedForm u) = 0 := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (aeval y : _ →ₐ[K] L).toRingHom i (finSuccEquiv K N (dehomogenizedForm u)) fun z => by
    have := finSuccEquiv_coeff_coeff (toFinsupp2 μ).tail.tail (dehomogenizedForm u) ((toFinsupp2 μ).tail 0)
    rw [Finsupp.cons_tail, coeff_dehomogenized_form _ e, o, Polynomial.coeff_eq_zero_of_degree_lt (z ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero p))] at this
    exact zero_ne_one this
  exact ⟨θ, (eval_fin_succ_equiv_eq_aeval _ _).symm.trans h⟩
theorem vertexProduct (K ι : Type) [Field K] : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L) (y : ι → L), IsTranscendenceBasis K y :=
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial ι K)) (nonZeroDivisors (MvPolynomial ι K))
  ⟨AlgebraicClosure (FractionRing (MvPolynomial ι K)), _, inferInstance, _, _,
    ((IsTranscendenceBasis.mvPolynomial ι K).algebraMap_comp (A := FractionRing (MvPolynomial ι K))).algebraMap_comp⟩
variable [CharZero L]
theorem is_algebraic_of_alg_of_size3 [Finite τ] {y : τ → L} (i : AlgebraicIndependent ℚ y) {x : L} (h : AlgOfSize2 g y x) (m : ∀ t, ∃ a, algebraMap K L a = y t) :
    IsAlgebraic K x := by
  choose a m using m
  obtain rfl : y = algebraMap K L ∘ a := (funext m).symm
  obtain ⟨H, n, -, e⟩ := h
  refine ⟨(optionEquivLeft ℤ τ H).map (aeval a : _ →ₐ[ℤ] K).toRingHom, fun z => lead i n ?_, ?_⟩
  · rw [← aeval_mem_of_total_degree_le, map_eq_zero]
    exact (Polynomial.coeff_map _ _).symm.trans (by rw [z]; rfl)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← e, ← eval_optionEquivLeft_eq_aeval2]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext (aeval_mem_of_total_degree_le _ a))
def affineVariableIndex (q N : ℕ) : Fin (N + 1) → Option (Fin q ⊕ Fin N) := Fin.cons none fun p => some (.inr p)
theorem dependsOn {s q : ℕ} {c : Option (Fin q ⊕ Fin N) → L} {b : Fin s → L} (i : AlgebraicIndependent ℚ c)
    (a : ∀ l, AlgOfSize2 g (c ∘ fun t => some (.inl t)) (b l)) (u : ExponentVector (N + 1) d → Fin s) {μ : ExponentVector (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (z : eval (c ∘ affineVariableIndex q N) (dehomogenizedForm (b ∘ u)) = 0) : b (u μ) = 0 := by
  have m : ∀ l, b l ∈ algebraicClosure (adjoin ℚ (c '' Set.range fun t => some (.inl t))) L := fun l => mem_algebraicClosure_iff.2
    (is_algebraic_of_alg_of_size3 (i.comp _ fun _ _ e => by simpa using e) (a l) fun t => ⟨⟨_, subset_adjoin _ _ ⟨_, ⟨t, rfl⟩, rfl⟩⟩, rfl⟩)
  have := algebraicIndependent_iff.1 (algebraic_independent_over_closure_adjoin i (Set.range fun t => some (.inl t)) (f := affineVariableIndex q N) (Fin.cons_injective_iff.2 ⟨by simp, fun _ _ e => by
    simpa using e⟩) (Fin.cases (by simp [affineVariableIndex]) (by simp [affineVariableIndex]))) (dehomogenizedForm fun m' => ⟨b (u m'), m _⟩) ((aeval_dehomogenized_form _ _).trans z)
  have o := coeff_dehomogenized_form (fun m' => (⟨b (u m'), m _⟩ : algebraicClosure _ L)) e
  rw [this] at o
  simpa using congrArg Subtype.val o.symm
theorem budget {s q : ℕ} {β : Fin s → L} {S : Fin q → Fin s} (f : B.StructuralData g (β ∘ S) β) (u : ExponentVector (N + 1) d → Fin s) {μ : ExponentVector (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (o : β (u μ) = 1) {w : Fin (N + 1) → L} (z : eval w (dehomogenizedForm (β ∘ u)) = 0) (h : N ≤ g) (h' : d ≤ g) :
    AlgOfSize2 (T 11 g) (Sum.elim (β ∘ S) fun p : Fin N => w p.succ) (w 0) := by
  refine exceptional_mono3 ?_ (boostedConfig 5 5 (C.le_certificateBound_step (a := T 5 g) (.add (j := 0) (.pairSub le_rfl) .discriminant_estimates_le_bound)))
  choose H H0 hDegLe54 hHeightLe42 using f.2.2
  have c := f.2.1
  have t := self_le_T 5 g
  have t' : 65536 ≤ T 5 g := large_T 5 g
  have ub := bounded_up (τ := Option (Fin q ⊕ Fin N) ⊕ Fin s) (.inr ∘ u) (.inl ∘ affineVariableIndex q N) h h'
  generalize T 5 g = G at t t' ub
  let ρ : Fin s → Option (Fin q) → Option (Fin q ⊕ Fin N) ⊕ Fin s := fun l o => o.elim (.inr l) fun t => .inl (some (.inl t))
  have k : ∀ (A : Type) [Field A] (c : Option (Fin q ⊕ Fin N) → A) (b : Fin s → A) l, aeval (Sum.elim c b) (rename (ρ l) (H l)) =
      aeval (fun o : Option (Fin q) => o.elim (b l) (c ∘ fun t => some (.inl t))) (H l) :=
    fun _ _ _ _ l => (aeval_rename _ _ _).trans (congrArg (aeval · (H l)) (funext (by rintro (_ | _) <;> rfl)))
  obtain ⟨Y, hYNone, y2, hYSpec⟩ : ∃ Y : Option (Option (Fin s)) → MvPolynomial (Option (Fin q ⊕ Fin N) ⊕ Fin s) ℤ, Y none = X (.inr (u μ)) - 1 ∧
      Y (some none) = up (.inr ∘ u) (.inl ∘ affineVariableIndex q N) ∧ ∀ l, Y (some (some l)) = rename (ρ l) (H l) :=
    exists_double_option_extension _ _ _
  obtain ⟨m, m0, hMSpec, hMBound⟩ := B.rel _ _ _ G G Y (by omega) (by
      rintro (_ | _ | l)
      exacts [hYNone ▸ bounded_mono183 (bounded_sub6 (bounded_X7 _) b1) (by omega), y2 ▸ ub, hYSpec l ▸ bounded_mono183 (bounded_rename23 (hDegLe54 l) _) t]) (by
      rintro Ω _ _ c ⟨b, r⟩ i
      have := dependsOn i (fun l => ⟨H l, H0 l, hDegLe54 l, by rw [← k, ← hYSpec]; exact r _⟩) u e ((aeval_up2 (Sum.elim c b) (.inr ∘ u) (.inl ∘ affineVariableIndex q N)).symm.trans (y2 ▸ r _))
      simpa [hYNone, this] using r none)
  refine ⟨m, m0, hMSpec, hMBound L _ ⟨β, ?_⟩⟩
  rintro (_ | _ | l)
  · simp [hYNone, o]
  · rw [y2, aeval_up2]
    exact Eq.trans (congrArg (eval · _) (funext (Fin.cases rfl fun _ => rfl))) z
  · rw [hYSpec, k]; exact hHeightLe42 l

end
end DynamicalHeightDescent.M.P
