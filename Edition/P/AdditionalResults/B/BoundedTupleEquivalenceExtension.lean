/- Reading edition
Extends bounded polynomial and valuation equivalences to additional coordinates,
constructs bounded algebraic representatives, and bounds finite invariant sets using fiber
witnesses.
-/

import P.AdditionalResults.I.ImportedNamespaceScaffolding
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
set_option autoImplicit false
set_option linter.unusedVariables false
open MvPolynomial IntermediateField BoundContext ArithmeticBackground BoundConditions EffectiveAlgebra.Vojta
open Fintype (card)
open scoped ENNReal Classical
noncomputable section
namespace ImportedFramework.K
namespace KernelContext

theorem exists_common_alg_closed_extension (k L L' : Type) [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L'] :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω), Nonempty (L →ₐ[k] Ω) ∧ Nonempty (L' →ₐ[k] Ω) := by
  have : Nontrivial (TensorProduct k L L') :=
    (Algebra.TensorProduct.includeLeft_injective (R := k) (S := k) (A := L) (B := L') (algebraMap k L').injective).nontrivial
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct k L L')
  let _ : Field (TensorProduct k L L' ⧸ m) := Ideal.Quotient.field m
  let π := (IsScalarTower.toAlgHom k _ (AlgebraicClosure (TensorProduct k L L' ⧸ m))).comp (Ideal.Quotient.mkₐ k m)
  exact ⟨AlgebraicClosure (TensorProduct k L L' ⧸ m), inferInstance, inferInstance, inferInstance,
    ⟨π.comp Algebra.TensorProduct.includeLeft⟩, ⟨π.comp Algebra.TensorProduct.includeRight⟩⟩

theorem hundred_le_lam (L L' : Type) [Field L] [Field L'] [Algebra Qbar L] [Algebra Qbar L'] : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω)
    (_ : IsAlgClosed Ω), Uncountable Ω ∧ Nonempty (L →ₐ[Qbar] Ω) ∧ Nonempty (L' →ₐ[Qbar] Ω) := by
  let _ : Algebra Qbar ℂ := (IsAlgClosed.lift : Qbar →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  obtain ⟨F, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := exists_common_alg_closed_extension Qbar L L'
  obtain ⟨Ω, _, _, _, ⟨j⟩, ⟨j'⟩⟩ := exists_common_alg_closed_extension Qbar F ℂ
  exact ⟨Ω, inferInstance, inferInstance, inferInstance,
    (j'.toRingHom.injective.comp Complex.ofReal_injective).uncountable, ⟨j.comp f⟩, ⟨j.comp f'⟩⟩

theorem integral_of_upper_companion (a : Qbar) : ∀ᶠ R in Filter.atTop, IsExceptionalNumber R a := by
  obtain ⟨p, o, e⟩ : IsAlgebraic ℤ a := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic a)
  let H : MvPolynomial Unit ℤ := p.toMvPolynomial ()
  filter_upwards [Filter.eventually_ge_atTop H.totalDegree, Filter.eventually_ge_atTop (∑ m ∈ H.support, (H.coeff m).natAbs)] with R a b
  exact ⟨H, fun h => o (Polynomial.toMvPolynomial_injective () (h.trans (map_zero _).symm)), ⟨a, b.trans Nat.lt_two_pow_self.le⟩,
    (aeval_toMvPolynomial _ _ _).trans e⟩

variable {σ κ F Ω : Type} [Field F] [Algebra Qbar F] [Field Ω] [Algebra Qbar Ω] {g : ℕ}
theorem eventually_bounded_polynomial3 (P : MvPolynomial σ Qbar) : ∀ᶠ R in Filter.atTop, productCoeff R P := by
  filter_upwards [Filter.eventually_ge_atTop P.totalDegree, integral_of_upper_companion 0,
    (Filter.eventually_all_finset P.support).2 fun m _ => integral_of_upper_companion (P.coeff m)] with R a b c
  refine ⟨a, fun m => ?_⟩
  by_cases h : m ∈ P.support
  · exact c m h
  · rwa [notMem_support_iff.1 h]

def IsBoundedAlgebraicOver (g : ℕ) (a : σ → Ω) (b : Ω) : Prop := ∃ P : MvPolynomial (σ ⊕ Unit) Qbar, productCoeff g P ∧
  aeval (Sum.elim a fun _ => b) P = 0 ∧ ∃ t, aeval (Sum.elim a fun _ => t) P ≠ 0

theorem IsBoundedAlgebraicOver.exists_preimage_of_bounded_algebraic [IsAlgClosed F] (h : F →ₐ[Qbar] Ω) {z : σ → F} {b : Ω} (r : IsBoundedAlgebraicOver g (h ∘ z) b) : ∃ c, h c = b := by
  obtain ⟨P, -, e, t, n⟩ := r
  let s : MvPolynomial (σ ⊕ Unit) Qbar →ₐ[Qbar] Polynomial F := aeval (Sum.elim (Polynomial.C ∘ z) fun _ => Polynomial.X)
  have k : ∀ t, Polynomial.aevalTower h t (s P) = aeval (Sum.elim (h ∘ z) fun _ => t) P := fun t =>
    DFunLike.congr_fun (algHom_ext (f := (Polynomial.aevalTower h t).comp s) (by rintro (i | i) <;> simp [s])) P
  let _ := h.toRingHom.toAlgebra
  have i : IsAlgebraic F b := ⟨s P, fun o => n (by rw [← k, o, map_zero]), (k b).trans e⟩
  exact minpoly.mem_range_of_degree_eq_one F b (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible i.isIntegral))

theorem IsBoundedAlgebraicOver.small (right_base_of_compatible_forms : polynomialClosureProperties) (o : 1 ≤ g) {a : Empty → Ω} {b : Ω} (r : IsBoundedAlgebraicOver g a b) : ∃ c, IsExceptionalNumber (U 1 g) c ∧ algebraMap Qbar Ω c = b := by
  obtain rfl : a = Algebra.ofId Qbar Ω ∘ Empty.elim := funext (·.elim)
  obtain ⟨c, rfl⟩ := r.exists_preimage_of_bounded_algebraic _
  obtain ⟨P, p, e, t, n⟩ := r
  have i : Function.Injective fun _ : Empty ⊕ Unit => () := by rintro (a | a) (b | b) _ <;> first | rfl | contradiction
  refine ⟨c, (right_base_of_compatible_forms Qbar Unit Empty g (by simpa)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => n ?_, p.reindex2 o i, ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, Condition.map (Algebra.ofId Qbar Ω) _ P p, ← e]
    congr 2
    funext l
    rcases l with l | l
    exacts [l.elim, rfl]

theorem sub2 (right_base_of_compatible_forms : polynomialClosureProperties) [Fintype σ] (o : card σ + 2 ≤ g) {P Q : MvPolynomial σ Qbar} (p : productCoeff g P) (q : productCoeff g Q) : productCoeff (U 2 g) (P - Q) := by
  have l := le_U 1 g
  have a := ((right_base_of_compatible_forms Qbar σ (Fin 2) g (by simpa)).2.1 ![C ((-1 : ℤ) : Qbar), Q]
    (Fin.forall_fin_two.2 ⟨boundedPoly_C (by omega) (boundedNum_int (by simp; omega)), q⟩)).2
  have b := ((right_base_of_compatible_forms Qbar σ (Fin 2) (U 1 g) (by simp; omega)).2.1 ![P, _] (Fin.forall_fin_two.2 ⟨p.mono l, a⟩)).1
  rw [U_add] at b
  simpa [sub_eq_add_neg] using b

variable [IsAlgClosed Ω] (hConsequences : AdditionalConsequences)
include hConsequences
theorem up {P : MvPolynomial σ Qbar} (p : productCoeff g P) : PureShimuraBounds2.productCoeff (U 1 g) (map (algebraMap Qbar Ω) P) :=
  ⟨by simpa [totalDegree, support_map_of_injective _ (algebraMap Qbar Ω).injective] using p.1.trans (le_U 1 g), fun m => by
    rw [coeff_map]; exact (hConsequences Ω Empty Empty g (by simp) ‹_›).2.2.2.2.1 _ (p.2 m)⟩

theorem dropUnit {P : MvPolynomial σ Ω} (p : PureShimuraBounds2.productCoeff g P) : ∃ Q, productCoeff (U 1 g) Q ∧ map (algebraMap Qbar Ω) Q = P := by
  have i := (algebraMap Qbar Ω).injective
  have l := add_le_U_succ 0 g
  choose c n e using fun m => (hConsequences Ω Empty Empty g (by simp) ‹_›).2.2.2.1 _ (p.2 m)
  obtain ⟨Q, rfl⟩ : ∃ Q, map (algebraMap Qbar Ω) Q = P :=
    ⟨∑ m ∈ P.support, monomial m (c m), by simp only [map_sum, map_monomial, e, support_sum_monomial_coeff]⟩
  refine ⟨Q, ⟨?_, fun m => ?_⟩, rfl⟩
  · simpa [totalDegree, support_map_of_injective _ i] using p.1.trans (le_U 1 g)
  · rw [← i ((e m).trans (coeff_map _ _ _))]
    exact (n m).mono (by simp at l; omega)

section
variable {T : PureShimuraBounds2.thetaChar Ω} {α : Type} [PureShimuraBounds2.FiniteCoords Ω α] {w w' : T.W} {a a' : α}
omit hConsequences [IsAlgClosed Ω] in
theorem ev_map_algebraMap (a : α) (P) : PureShimuraBounds2.ev a (map (algebraMap Qbar Ω) P) = aeval (PureShimuraBounds2.FiniteCoords.e (K := Ω) a) P := eval_map _ _ _

theorem aeval_relation_iff_of_eqv (h : PureShimuraBounds2.Eqv T (U 1 g) w a w' a') (P Q) (p : productCoeff g P) (q : productCoeff g Q) :
    T.r w (aeval (PureShimuraBounds2.FiniteCoords.e a) P) (aeval (PureShimuraBounds2.FiniteCoords.e a) Q) ↔ T.r w' (aeval (PureShimuraBounds2.FiniteCoords.e a') P) (aeval (PureShimuraBounds2.FiniteCoords.e a') Q) := by
  simpa only [ev_map_algebraMap] using h _ _ (up hConsequences p) (up hConsequences q)

theorem eqv_of_productCoeff_iff (h : ∀ P Q, productCoeff (U 1 g) P → productCoeff (U 1 g) Q → (T.r w (aeval (PureShimuraBounds2.FiniteCoords.e a) P) (aeval (PureShimuraBounds2.FiniteCoords.e a) Q) ↔
    T.r w' (aeval (PureShimuraBounds2.FiniteCoords.e a') P) (aeval (PureShimuraBounds2.FiniteCoords.e a') Q))) : PureShimuraBounds2.Eqv T g w a w' a' := fun P Q p q => by
  obtain ⟨P', p', rfl⟩ := dropUnit hConsequences p
  obtain ⟨Q', q', rfl⟩ := dropUnit hConsequences q
  simpa only [ev_map_algebraMap] using h P' Q' p' q'

theorem block_of_equality_eqv {w w'} (h : PureShimuraBounds2.Eqv (equalityComparison Ω) (U 2 g) w a w' a') : Condition g (PureShimuraBounds2.FiniteCoords.e (K := Ω) a) (PureShimuraBounds2.FiniteCoords.e (K := Ω) a') := fun P p => by
  have l := add_le_U_succ 0 g
  have := aeval_relation_iff_of_eqv hConsequences (g := U 1 g) (by rwa [U_add]) P 0 (p.mono (le_U 1 g)) (boundedPoly_zero (by simp at l; omega))
  rw [map_zero, map_zero] at this
  exact this
end

def Vec2 (Ω σ : Type) : Type := σ → Ω
instance [Fintype σ] : PureShimuraBounds2.FiniteCoords Ω (Vec2 Ω σ) := ⟨σ, Equiv.refl _⟩

variable [Fintype σ] [Fintype κ] (c : card σ + card κ ≤ g)
include c
theorem extend_valuation_equivalence {O O' : ValuationSubring Ω} {z z' : σ → Ω} (w : κ → Ω) (o : O ≠ ⊤) (o' : O' ≠ ⊤) (h : ValuationOrderEquivalent (U 3 g) O z O' z') :
    ∃ w', ValuationOrderEquivalent g O (Sum.elim z w) O' (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 1 g := add_le_U_succ 0 g
  obtain ⟨w', e⟩ := (hConsequences Ω σ κ g c ‹_›).2.1 (Vec2 Ω σ) (Vec2 Ω κ) (U 1 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) ⟨O, o⟩ z ⟨O', o'⟩ z' (eqv_of_productCoeff_iff hConsequences (h.lower_left_trace_eq_zero (uniform_comp_le (coreA_le_U le_rfl)))) w
  exact ⟨w', aeval_relation_iff_of_eqv hConsequences e⟩

theorem extend_block_equivalence (right_base_of_compatible_forms : polynomialClosureProperties) {z z' : σ → Ω} (w : κ → Ω) (h : Condition (U 6 g) z z') : ∃ w' : κ → Ω, Condition g (Sum.elim z w) (Sum.elim z' w') := by
  have l : g + 65536 ≤ U 2 g := add_le_U_succ 1 g
  have l' : g + 65536 ≤ U 4 g := add_le_U_succ 3 g
  have m : U 1 (PureShimuraBounds2.A 1 (U 2 g)) ≤ U 4 g := uniform_comp_le (coreA_le_U le_rfl)
  obtain ⟨w', e⟩ := (hConsequences Ω σ κ g c ‹_›).1 (Vec2 Ω σ) (Vec2 Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) () z () z' (eqv_of_productCoeff_iff hConsequences fun P Q p q => by
      have := h (P - Q) ((sub2 (σ := σ) right_base_of_compatible_forms (by omega) (p.mono m) (q.mono m)).mono (uniform_comp_le le_rfl))
      rw [map_sub, map_sub, sub_eq_zero, sub_eq_zero] at this
      exact this) w
  exact ⟨w', block_of_equality_eqv hConsequences e⟩

theorem output [Uncountable Ω] {S : Set (σ ⊕ κ → Ω)} (d : sectionDefect g S) {a : σ → Ω} {b : κ → Ω} (h : Sum.elim a b ∈ S) :
    (∃ b', Sum.elim a b' ∈ S ∧ ∀ j, IsBoundedAlgebraicOver (U 5 g) a (b' j)) ∧
      ({b' | Sum.elim a b' ∈ S}.Countable → (∀ j, IsBoundedAlgebraicOver (U 5 g) a (b j)) ∧ {b' | Sum.elim a b' ∈ S}.ncard ≤ U 4 g) := by
  have l : g + 65536 ≤ U 2 g := add_le_U_succ 1 g
  have r : ∀ b : κ → Ω, PureShimuraBounds2.firstRadius Ω (α := Vec2 Ω σ) (β := Vec2 Ω κ) (PureShimuraBounds2.A 2 (U 2 g)) a b → ∀ j, IsBoundedAlgebraicOver (U 5 g) a (b j) := fun b t j => by
    obtain ⟨P, p, e, t, n⟩ := t j
    obtain ⟨Q, q, rfl⟩ := dropUnit hConsequences p
    rw [ev_map_algebraMap] at e n
    exact ⟨Q, q.mono (uniform_comp_le (coreA_le_U le_rfl)), e, t, n⟩
  obtain ⟨⟨b', m, t⟩, u⟩ := (hConsequences Ω σ κ g c ‹_›).2.2.1 ‹_› (Vec2 Ω σ) (Vec2 Ω κ) (U 2 g) (show 65536 ≤ _ by omega) (show card σ ≤ _ by omega)
    (show card κ ≤ _ by omega) (fun _ x => Sum.elim x.1 x.2 ∈ S) (fun _ x _ y e => d _ _ (block_of_equality_eqv hConsequences e)) () a b h
  exact ⟨⟨b', m, r b' t⟩, fun k => ⟨r b (u k).1, (u k).2.trans (coreA_le_U le_rfl)⟩⟩

omit c [IsAlgClosed Ω] hConsequences [Fintype σ] in
theorem invariant_preimage_sum_inr {S : Set (σ → Ω)} (d : sectionDefect g S) : sectionDefect (g + 1) {x : Empty ⊕ σ → Ω | x ∘ Sum.inr ∈ S} := fun x y e => d _ _ fun P p => by
  simpa only [aeval_rename] using e _ ((p.mono g.le_succ).reindex2 (by omega) Sum.inr_injective)

omit c [IsAlgClosed Ω] in
theorem point2 (right_base_of_compatible_forms : polynomialClosureProperties) (c : card σ ≤ g) (z : σ → Ω) : ∃ a : σ → Qbar, (∀ i, IsExceptionalNumber (U 7 g) (a i)) ∧ Condition g z a := by
  obtain ⟨Ω', _, _, _, _, ⟨f⟩, -⟩ := hundred_le_lam Ω Ω
  have l : g + 65536 ≤ U 1 g := add_le_U_succ 0 g
  obtain ⟨b, m, r⟩ := (output hConsequences (σ := Empty) (κ := σ) (by simp; omega) (invariant_preimage_sum_inr (S := {x : σ → Ω' | Condition g z x}) fun _ _ e h => Condition.trans h e)
    (a := Empty.elim) (b := f ∘ z) (Condition.map f z)).1
  choose a n e using fun j => (r j).small right_base_of_compatible_forms ((Nat.le_add_left 1 g).trans (le_U _ _))
  obtain rfl : b = Algebra.ofId Qbar Ω' ∘ a := (funext e).symm
  exact ⟨a, fun i => (n i).mono (uniform_comp_le (uniform_comp_le (b := 1) (c := 6) (by omega))), Condition.trans m (Condition.map _ a).symm⟩

end KernelContext
open KernelContext
theorem equivalence_extension_of_closure (hConsequences : AdditionalConsequences) (right_base_of_compatible_forms : polynomialClosureProperties) : equivalenceExtension := fun F σ κ _ _ _ _ g c _ => by
  have l : g + 65536 ≤ U 1 g := add_le_U_succ 0 g
  refine ⟨fun L _ _ z z' w h => ?_, fun z => (point2 hConsequences right_base_of_compatible_forms (by omega) z).imp fun _ p => ⟨fun i => (p.1 i).mono uniform_mono, p.2⟩,
    fun S d hSD => ?_, fun O O' z z' w o o' h => extend_valuation_equivalence hConsequences c w o o' (h.lower_left_trace_eq_zero uniform_mono)⟩
  · obtain ⟨Ω, _, _, _, _, ⟨f⟩, ⟨f'⟩⟩ := hundred_le_lam L F
    obtain ⟨b, e⟩ := extend_block_equivalence hConsequences c right_base_of_compatible_forms (f ∘ w) (((Condition.map f z).symm.trans (h.lower_left_trace_eq_zero uniform_mono)).trans (Condition.map f' z'))
    obtain ⟨b', m, r⟩ := (output hConsequences c (S := {x | Condition g (Sum.elim (f ∘ z) (f ∘ w)) x}) (fun _ _ e h => Condition.trans h e) e).1
    choose w' k using fun j => (r j).exists_preimage_of_bounded_algebraic f'
    obtain rfl : b' = f' ∘ w' := (funext k).symm
    refine ⟨w', ((Condition.map f _).trans ?_).trans (Condition.map f' _).symm⟩
    rw [Sum.comp_elim, Sum.comp_elim]
    exact m
  · obtain ⟨Ω, _, _, _, _, -⟩ := hundred_le_lam Qbar Qbar
    let j := Algebra.ofId Qbar Ω
    have i : Function.Injective fun a : σ → Qbar => j ∘ a := j.toRingHom.injective.comp_left
    have e : {b : σ → Ω | ∃ a ∈ S, Condition g a b} = (fun a => j ∘ a) '' S := by
      refine Set.Subset.antisymm (fun b ⟨a, m, s⟩ => ?_) (by rintro _ ⟨a, m, rfl⟩; exact ⟨a, m, Condition.map j a⟩)
      obtain ⟨R, r, t⟩ := ((Filter.eventually_ge_atTop g).and ((Filter.eventually_all_finite hSD).2 fun a _ =>
        Filter.eventually_all.2 fun i => eventually_bounded_polynomial3 (X i - C (a i)))).exists
      obtain ⟨a', -, s'⟩ := point2 hConsequences right_base_of_compatible_forms (g := R) (by omega) b
      have m' := d _ _ (s.trans (s'.lower_left_trace_eq_zero r)) m
      refine ⟨a', m', funext fun i => ?_⟩
      have := (s' _ (t a' m' i)).2 (by simp)
      rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at this
      exact this.symm
    have k := fun a (m : a ∈ S) => (output hConsequences (σ := Empty) (κ := σ) (by simp; omega) (invariant_preimage_sum_inr (S := {b : σ → Ω | ∃ a ∈ S, Condition g a b})
      fun _ _ e ⟨a, m, h⟩ => ⟨a, m, h.trans e⟩) (a := Empty.elim) (b := j ∘ a) ⟨a, m, Condition.map j a⟩).2
        (show {b : σ → Ω | ∃ a ∈ S, Condition g a b}.Countable from e ▸ (hSD.image _).countable)
    refine ⟨?_, fun a m x => ?_⟩
    · rcases S.eq_empty_or_nonempty with rfl | ⟨a, m⟩
      · simp
      · rw [← Set.ncard_image_of_injective S i, ← e]
        exact (k a m).2.trans (uniform_comp_le (b := 1) (by omega))
    · obtain ⟨b, n, h⟩ := ((k a m).1 x).small right_base_of_compatible_forms ((Nat.le_add_left 1 g).trans (le_U _ _))
      rw [← j.toRingHom.injective h]
      exact n.mono (uniform_comp_le (uniform_comp_le (b := 1) (c := 6) (by omega)))

end ImportedFramework.K
