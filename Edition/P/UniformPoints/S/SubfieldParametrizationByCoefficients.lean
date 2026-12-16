/- Reading edition
Clear the common denominator of a tuple of ratios and transfer its polynomial relation
between coefficient arrays that agree on bounded equations. The degree in the distinguished
variable gives an independence test for the remaining ratios.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.UniformPoints.I.IteratedAckermannBounds
import P.UniformPoints.D.DegreeBoundForPolynomialImages
import P.UniformPoints.S.ScaledLocalChartEquations
import P.AdditionalResults.B.BoundedPolynomialMonotonicity

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.SubfieldParametrization.Y
open MvPolynomial Set IntermediateField
open Coordinates4 (Qbar)
open ImportedFramework (productCoeff Condition U)
open Fintype (card)
open UniformPoints2.ScaledLocalCharts.S (gen generalPosition_image_iff)
open UniformPoints2.S (mem_roots_map_of_eval_eq_zero lastGeneratorDegree)
open UniformPoints2.W (ackIterate Control)

section fn
variable {L ω μ : Type} [Field L] [Algebra Qbar L] {g j j' : ℕ} {f f' : (ω → L) → L}
def HasBoundedPolynomialRepresentation (g j : ℕ) (f : (ω → L) → L) : Prop := ∃ P, productCoeff (U j g) P ∧ ∀ z, aeval z P = f z
theorem HasBoundedPolynomialRepresentation.mono (h : HasBoundedPolynomialRepresentation g j f) (e : j ≤ j' := by omega) : HasBoundedPolynomialRepresentation g j' f := h.imp fun _ p => ⟨p.1.mono (ImportedFramework.uniform_mono e le_rfl), p.2⟩
theorem HasBoundedPolynomialRepresentation.coordinate (h : 2 ≤ g) (i : ω) : HasBoundedPolynomialRepresentation g j fun z : ω → L => z i := ⟨X i, ImportedFramework.poly_bound_X (h.trans (ImportedFramework.le_U _ _)) i, fun z => aeval_X z i⟩
theorem HasBoundedPolynomialRepresentation.zero_iff_of_equiv (h : HasBoundedPolynomialRepresentation g j f) {z z' : ω → L} (s : Condition (U j g) z z') : f z = 0 ↔ f z' = 0 := let ⟨P, a, b⟩ := h; b z ▸ b z' ▸ s P a
variable [Fintype ω] (hPolynomialClosure : ImportedFramework.polynomialClosureProperties)
include hPolynomialClosure
theorem HasBoundedPolynomialRepresentation.sum_and_prod [Fintype μ] (c : card ω + card μ ≤ g) {f : μ → (ω → L) → L} (h : ∀ l, HasBoundedPolynomialRepresentation g j (f l)) :
    HasBoundedPolynomialRepresentation g (j + 1) (fun z => ∑ l, f l z) ∧ HasBoundedPolynomialRepresentation g (j + 1) fun z => ∏ l, f l z := by
  choose P a b using h
  have := (hPolynomialClosure L ω μ _ (c.trans (ImportedFramework.le_U j g))).2.1 P a
  exact ⟨⟨_, this.1.mono (ImportedFramework.uniform_comp_le le_rfl), fun z => by simp only [map_sum, b]⟩, _, this.2.mono (ImportedFramework.uniform_comp_le le_rfl), fun z => by simp only [map_prod, b]⟩
theorem HasBoundedPolynomialRepresentation.mul (c : card ω + 2 ≤ g) (h : HasBoundedPolynomialRepresentation g j f) (h' : HasBoundedPolynomialRepresentation g j f') : HasBoundedPolynomialRepresentation g (j + 1) fun z => f z * f' z := by
  simpa using (HasBoundedPolynomialRepresentation.sum_and_prod (μ := Fin 2) hPolynomialClosure (by simpa) (f := ![f, f']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).2
theorem HasBoundedPolynomialRepresentation.pow {n : ℕ} (c : card ω + n ≤ g) (h : HasBoundedPolynomialRepresentation g j f) : HasBoundedPolynomialRepresentation g (j + 1) fun z => f z ^ n := by
  simpa using (HasBoundedPolynomialRepresentation.sum_and_prod (μ := Fin n) hPolynomialClosure (by simpa) (f := fun _ => f) fun _ => h).2
end fn

section polyOfCoeffs
variable {K L ν : Type} [Field K] [Field L] [Algebra K L] (V : Finset (ν →₀ ℕ))
abbrev tagInput (ξ : ν → L) (l : V) : L := l.1.prod fun i e => ξ i ^ e
def polyOfCoeffs (c : V → K) : MvPolynomial ν K := ∑ l : V, monomial l.1 (c l)
theorem aeval_polyOfCoeffs (c : V → K) (ξ : ν → L) : aeval ξ (polyOfCoeffs V c) = ∑ l, c l • tagInput V ξ l := by
  simp only [polyOfCoeffs, map_sum, aeval_monomial, Algebra.smul_def]
theorem coeff_polyOfCoeffs (c : V → K) (l : V) : (polyOfCoeffs V c).coeff l = c l := by
  classical
  simp [polyOfCoeffs, coeff_monomial]
theorem coeff_polyOfCoeffs_of_not_mem (c : V → K) {α : ν →₀ ℕ} (h : α ∉ V) : (polyOfCoeffs V c).coeff α = 0 := by
  classical
  rw [polyOfCoeffs, coeff_sum]
  exact Finset.sum_eq_zero fun l _ => (coeff_monomial _ _ _).trans (ite_eq_right fun e : l.1 = α => h (e ▸ l.2))
theorem totalDegree_polyOfCoeffs_le [Fintype ν] (c : V → K) {n : ℕ} (h : ∀ l ∈ V, ∑ i, l i ≤ n) : (polyOfCoeffs V c).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun l _ => (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (h _ l.2))
theorem degreeOf_polyOfCoeffs_le (c : V → K) {i : ν} {n : ℕ} (h : ∀ l ∈ V, l i ≤ n) : (polyOfCoeffs V c).degreeOf i ≤ n :=
  degreeOf_le_iff.2 fun m a => h m (by_contra fun r => mem_support_iff.1 a (coeff_polyOfCoeffs_of_not_mem V c r))
theorem sup2 [Fintype ν] {a : MvPolynomial ν K} {n : ℕ} (h : a.totalDegree ≤ n) : ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun γ m =>
  (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)

theorem fin [Fintype ν] {N d n : ℕ} (h : d ≤ N) (hV : ∀ l ∈ V, ∑ i, l i ≤ n) (ξ : ν → L) (c : Option (Option (Fin d)) → V → K) (b : ∑ l, c none l • tagInput V ξ l ≠ 0) {Φ : K → Prop}
    (z : Φ 0) (y : ∀ o l, Φ (c o l)) : ∃ a : Option (Fin (N + 1)) → MvPolynomial ν K, (∀ o, (a o).totalDegree ≤ n ∧ ∀ α, Φ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
      adjoin K (range (mem_roots_map_of_eval_eq_zero (tagInput V ξ) c)) = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin d)) (β := Fin (N + 1)) (by simpa)
  refine ⟨fun o => polyOfCoeffs V (c (o.map (Function.invFun e))), fun o => ⟨totalDegree_polyOfCoeffs_le V _ hV, fun α => ?_⟩, (aeval_polyOfCoeffs V _ ξ).trans_ne b, congrArg _ ?_⟩
  · by_cases m : α ∈ V
    exacts [(congrArg Φ (coeff_polyOfCoeffs V _ ⟨α, m⟩)).mpr (y _ _), (congrArg Φ (coeff_polyOfCoeffs_of_not_mem V _ m)).mpr z]
  · simp only [aeval_polyOfCoeffs]
    exact ((Function.invFun_surjective e.injective).range_comp _).symm

theorem exists_irreducible_component [IsAlgClosed K] [Finite ν] {S : Set (ν → K)} {p : ν → K} (m : p ∈ S) : ∃ q ∈ (vanishingIdeal K S).minimalPrimes, p ∈ zeroLocus K q ∧ Coordinates4.Irred2 univ (zeroLocus K q) := by
  obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := K) (singleton_subset_iff.2 m))
  have n : p ∈ zeroLocus K q := fun A r => b r p rfl
  have h := a.1.1
  exact ⟨q, a, n, ⟨q, Set.ext fun x => ⟨fun r => ⟨trivial, r⟩, fun r => r.2⟩⟩, ⟨p, n⟩, fun A A' r =>
    (h.mem_or_mem ((IsPrime.vanishingIdeal_zeroLocus (K := K) q).le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩

theorem ratios_of_generated_extension [CharZero K] (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) {μ : Type} {Γ : MvPolynomial ν K → Prop} {Ψ : (Option μ → MvPolynomial ν K) → Prop}
    (H : ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), (∀ P, aeval ξ P = 0 ↔ Γ P) → adjoin K (range ξ) = ⊤ → ∀ W : IntermediateField K L, GT.GeneralType2 K W →
      ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)))
    (ξ : ν → L) (hVanishIffOnTuple : ∀ P, aeval ξ P = 0 ↔ Γ P) (W : IntermediateField K L) (le : W ≤ adjoin K (range ξ)) (gt : GT.GeneralType2 K W) :
    ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  let η : ν → adjoin K (range ξ) := fun i => ⟨ξ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial ν K, (aeval η P).1 = aeval ξ P := fun P => comp_aeval_apply η (adjoin K (range ξ)).val P
  have j := restrictAlgEquiv le
  have t : adjoin K (range (j : W →ₐ[K] restrict le)) = ⊤ := (congrArg _ j.surjective.range_eq).trans (adjoin_univ _ _)
  obtain ⟨a, a1, a2, a3⟩ := H _ η (fun P => by rw [← hVanishIffOnTuple, ← e, ZeroMemClass.coe_eq_zero]) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (restrict le)
    (sub K K _ W j gt (by
      obtain ⟨s, hs⟩ := gt.1
      rw [UniformBounds2.FinitelyGeneratedExtension, ← show (⊤ : IntermediateField K W).map (j : W →ₐ[K] restrict le) = ⊤ from top_le_iff.1 fun x _ => ⟨j.symm x, trivial, j.apply_symm_apply x⟩, ← hs, adjoin_map]
      exact fg_adjoin_of_finite (s.finite_toSet.image _)) ⟨fun x => isAlgebraic_algebraMap (⟨x, t.ge trivial⟩ : adjoin K _)⟩)
  refine ⟨a, a1, fun z => a2 (Subtype.ext ((e _).trans z)), ?_⟩
  rw [← lift_restrict le, a3, lift_adjoin, ← range_comp]
  exact congrArg _ (congrArg _ (funext fun i => by simp only [← e]; rfl))
theorem nz {σ : Type} {v : σ → L} {R : MvPolynomial σ K} (r : BoundContext.defectIdeal K v = Ideal.span {R}) (n : ¬ AlgebraicIndependent K v) : R ≠ 0 ∧ aeval v R = 0 :=
  ⟨fun o => n ((RingHom.injective_iff_ker_eq_bot _).2 (r.trans (Ideal.span_singleton_eq_bot.2 o))), r.ge (Ideal.mem_span_singleton_self _)⟩
theorem degreeOf_none_pos_of_independent {w : Option ν → L} {R : MvPolynomial (Option ν) K} (i : AlgebraicIndependent K (w ∘ some)) (n : R ≠ 0) (z : aeval w R = 0) : 0 < R.degreeOf none := by
  refine Nat.pos_of_ne_zero fun e => ?_
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range R some (Option.some_injective _) (by
    rintro (_ | o) m
    exacts [(mem_vars_iff_degreeOf_ne_zero.1 m e).elim, ⟨o, rfl⟩])
  exact n (by rw [algebraicIndependent_iff.1 i Q ((aeval_rename _ _ _).symm.trans z), map_zero])
theorem independent_and_degree_ge_of_relation_bounds {d D e : ℕ} {w : Option (Fin d) → L} (hBoundedPrincipalRelation : ∀ m (f : Option (Fin m) → Option (Fin d)), AlgebraicIndependent K ((w ∘ f) ∘ some) → ¬ AlgebraicIndependent K (w ∘ f) →
      ∃ R, BoundContext.defectIdeal K (w ∘ f) = Ideal.span {R} ∧ R.degreeOf none = lastGeneratorDegree K (w ∘ f) ∧ R.totalDegree ≤ D) (e0 : 0 < e) (n : ¬ AlgebraicIndependent K w)
    (h : ∀ Q ≠ (0 : MvPolynomial _ K), Q.totalDegree ≤ D → aeval w Q = 0 → e ≤ Q.degreeOf none) : AlgebraicIndependent K (w ∘ some) ∧ e ≤ lastGeneratorDegree K w := by
  classical
  have i : ∀ m (f : Fin m → Fin d), f.Injective → AlgebraicIndependent K (w ∘ some ∘ f) := by
    intro m
    induction m with
    | zero => exact fun _ _ => algebraicIndependent_empty_type
    | succ m ih =>
      intro f j
      by_contra c
      have j' := j.comp (_root_.finSuccEquiv m).symm.injective
      have j'' := (Option.some_injective _).comp j'
      have c' : ¬ AlgebraicIndependent K (w ∘ some ∘ f ∘ (_root_.finSuccEquiv m).symm) := fun a => c ((algebraicIndependent_equiv (_root_.finSuccEquiv m).symm).1 a)
      obtain ⟨R, r1, -, hRProp4⟩ := hBoundedPrincipalRelation m (some ∘ f ∘ (_root_.finSuccEquiv m).symm) (ih ((f ∘ (_root_.finSuccEquiv m).symm) ∘ some) (j'.comp (Option.some_injective _))) c'
      refine (e0.trans_le (h _ ((map_ne_zero_iff _ (rename_injective _ j'')).2 (nz r1 c').1) ((totalDegree_rename_le _ _).trans hRProp4)
        ((aeval_rename _ _ _).trans (nz r1 c').2))).not_ge (degreeOf_le_iff.2 fun γ a => ?_)
      rw [support_rename_of_injective j''] at a
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 a
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).le
  obtain ⟨R, r1, r2, hRProp4⟩ := hBoundedPrincipalRelation d id (i d id Function.injective_id) n
  exact ⟨i d id Function.injective_id, (h R (nz r1 n).1 hRProp4 (nz r1 n).2).trans r2.le⟩
end polyOfCoeffs

variable {K L ι : Type} [Field K] [Field L] [Algebra Qbar K] [Algebra K L] [Algebra Qbar L] [IsScalarTower Qbar K L]
theorem ev {ν : Type} (z : ι → K) (x : ν → L) (A : MvPolynomial (ι ⊕ ν) Qbar) :
    aeval x (aeval (Sum.elim (C ∘ z) X : _ → MvPolynomial ν K) A) = aeval (Sum.elim (algebraMap K L ∘ z) x) A :=
  (comp_aeval_apply _ ((aeval x : _ →ₐ[K] L).restrictScalars Qbar) A).trans (congrArg (aeval · A) (funext fun o => by cases o <;> simp))
theorem cut_out_in_weight_of_specialization {N s : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) Qbar)} (hT : ∀ A ∈ T, productCoeff s A) (κ : ι → K) : UniformBounds2.GeneralPosition2.CutOutInWeight2 s {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0} := by
  refine ⟨aeval (Sum.elim (C ∘ κ) X) '' T, forall_mem_image.2 fun A m => le_trans ?_ (hT A m).1, Set.ext fun x =>
    ⟨fun h => forall_mem_image.2 fun A m => (ev κ x A).trans (h A m), fun h A m => (ev κ x A).symm.trans (h _ ⟨A, m, rfl⟩)⟩⟩
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m a => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (by cases i <;> simp))).trans (le_totalDegree a))

variable [IsAlgClosed K] [Fintype ι] {N g : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) Qbar)} {κ : ι → K} {ξ : Fin N → L} (hPolynomialClosure : ImportedFramework.polynomialClosureProperties) (hEquivalenceExtension : ImportedFramework.equivalenceExtension) (hT : ∀ A ∈ T, productCoeff g A)
  (hGenericPoint : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 ↔ ∀ x ∈ {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}, eval x P = 0)
include hEquivalenceExtension hT hGenericPoint
theorem equiv_append_generic_point {π : Type} [Fintype π] (c : card (ι ⊕ π) + card (Fin N) ≤ g) (o : 1 ≤ g) {p p' : π → K} (h : Condition (U 9 g) (Sum.elim κ p) (Sum.elim κ p')) :
    Condition g (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) := by
  have key : ∀ {p p' : π → K}, Condition (U 9 g) (Sum.elim κ p) (Sum.elim κ p') → ∀ P, productCoeff g P → aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) P = 0 →
      aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) P = 0 := fun {p p'} h P a e => by
    obtain ⟨x, s⟩ := (hEquivalenceExtension K _ _ g c ‹_›).1 L (algebraMap K L ∘ Sum.elim κ p) _ ξ ((ImportedFramework.Condition.map (IsScalarTower.toAlgHom Qbar K L) _).symm.trans h)
    refine (s P a).2 ((ev (Sum.elim κ p') x P).symm.trans ((hGenericPoint _).1 ((ev (Sum.elim κ p') ξ P).trans e) x fun A m => ?_))
    have := (s _ ((hT A m).reindex2 o (f := Sum.map .inl id) (Sum.inl_injective.sumMap Function.injective_id))).1
    rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at this
    exact this ((ev κ ξ A).symm.trans ((hGenericPoint _).2 fun y r => (ev κ y A).trans (r A m)))
  exact fun P a => ⟨key h.symm P a, key h P a⟩

include hPolynomialClosure
theorem transfer_ratio_relation {σ : Type} [Fintype σ] (V : Finset (Fin N →₀ ℕ)) (τ : Finset (σ →₀ ℕ)) {D : ℕ} (hV : ∀ l ∈ V, ∑ i, l i ≤ D) (hτ : ∀ γ ∈ τ, ∑ i, γ i ≤ D)
    (c : card ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N) + (card V + card τ + card σ + card (Fin N) + D + 2) ≤ g) {p p' : (Option σ × V) ⊕ τ → K}
    (h : Condition (U 18 g) (Sum.elim κ p) (Sum.elim κ p')) (b : ∑ l, p (.inl (none, l)) • tagInput V ξ l ≠ 0) (n : polyOfCoeffs τ (p ∘ .inr) ≠ 0)
    (r : aeval (mem_roots_map_of_eval_eq_zero (tagInput V ξ) fun o l => p (.inl (o, l))) (polyOfCoeffs τ (p ∘ .inr)) = 0) :
    ∑ l, p' (.inl (none, l)) • tagInput V ξ l ≠ 0 ∧ polyOfCoeffs τ (p' ∘ .inr) ≠ 0 ∧ aeval (mem_roots_map_of_eval_eq_zero (tagInput V ξ) fun o l => p' (.inl (o, l))) (polyOfCoeffs τ (p' ∘ .inr)) = 0 := by
  have u := ImportedFramework.le_U 9 g
  have s := equiv_append_generic_point hEquivalenceExtension (fun A m => (hT A m).mono u) hGenericPoint (by rw [← Fintype.card_sum]; omega) (by omega) (h.lower_left_trace_eq_zero (ImportedFramework.uniform_comp_le le_rfl))
  have l1 : ∀ {ν : Type} [Fintype ν] {γ : ν →₀ ℕ}, ∑ i, γ i ≤ D → ∀ i, γ i ≤ D := fun h i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  obtain ⟨a, ha, hASpec⟩ : ∃ a : Option σ → ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N → L) → L, (∀ o, HasBoundedPolynomialRepresentation g 4 (a o)) ∧
      ∀ o (p : _ → K), a o (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) = ∑ l, p (.inl (o, l)) • tagInput V ξ l :=
    ⟨fun o z => ∑ l : V, z (.inl (.inr (.inl (o, l)))) * ∏ i, z (.inr i) ^ l.1 i, fun o => (HasBoundedPolynomialRepresentation.sum_and_prod hPolynomialClosure (by omega) fun l => .mul hPolynomialClosure (by omega) (.coordinate (by omega) _)
      (HasBoundedPolynomialRepresentation.sum_and_prod hPolynomialClosure (by omega) fun i => .pow hPolynomialClosure (by have := l1 (hV _ l.2) i; omega) (.coordinate (by omega) _)).2).1, fun o p => by simp [tagInput, Algebra.smul_def, Finsupp.prod_pow]⟩
  have hH : HasBoundedPolynomialRepresentation g 9 fun z => ∑ γ : τ, z (.inl (.inr (.inr γ))) * ((∏ o, a (some o) z ^ γ.1 o) * a none z ^ (D - ∑ o, γ.1 o)) :=
    (HasBoundedPolynomialRepresentation.sum_and_prod hPolynomialClosure (by omega) fun γ => .mul hPolynomialClosure (by omega) (.coordinate (by omega) _) (.mul hPolynomialClosure (by omega)
      (HasBoundedPolynomialRepresentation.sum_and_prod hPolynomialClosure (by omega) fun o => .pow hPolynomialClosure (by have := l1 (hτ _ γ.2) o; omega) (ha _)).2 (.pow hPolynomialClosure (by omega) (ha _).mono))).1
  have hNonvanish : ∀ p : (Option σ × V) ⊕ τ → K, ∑ l, p (.inl (none, l)) • tagInput V ξ l ≠ 0 → (∑ γ : τ, algebraMap K L (p (.inr γ)) * ((∏ o, (∑ l, p (.inl (some o, l)) • tagInput V ξ l) ^ γ.1 o) *
      (∑ l, p (.inl (none, l)) • tagInput V ξ l) ^ (D - ∑ o, γ.1 o)) = 0 ↔ aeval (mem_roots_map_of_eval_eq_zero (tagInput V ξ) fun o l => p (.inl (o, l))) (polyOfCoeffs τ (p ∘ .inr)) = 0) := fun p b => by
    rw [← mul_eq_zero_iff_left (pow_ne_zero D b) (b := aeval _ _), aeval_polyOfCoeffs, Finset.mul_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Algebra.smul_def, tagInput, Finsupp.prod_pow]
    simp only [mem_roots_map_of_eval_eq_zero, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Function.comp_apply, pow_sub₀ _ b (hτ _ γ.2)]
    ring
  have b' := ((ha none).mono.zero_iff_of_equiv s).not
  have r' := hH.zero_iff_of_equiv s
  simp only [hASpec] at b' r'
  refine ⟨b'.1 b, fun z => n (Finset.sum_eq_zero fun γ _ => monomial_eq_zero.2 ?_), (hNonvanish p' (b'.1 b)).1 (r'.1 ((hNonvanish p b).2 r))⟩
  exact ((HasBoundedPolynomialRepresentation.coordinate (by omega) (Sum.inr (Sum.inr γ))).zero_iff_of_equiv h).2 ((coeff_polyOfCoeffs τ (p' ∘ .inr) γ).symm.trans (by rw [z]; rfl))

theorem exists_bounded_parametrization_of_general_type (hMinimalRelationDegree : UniformPoints2.S.minimalRelationDegreeBound) (hRationalBasis : UniformPoints2.S.boundedRationalTranscendenceBasis) (va : UniformPoints2.CertificateWiring.generalTypeRatiosGenerate) (c0 : card ι + N ≤ g) (top : adjoin K (range ξ) = ⊤) {W : IntermediateField K L} (gt : GT.GeneralType2 K W) :
    ∃ d ≤ N, ∃ (V : Finset (Fin N →₀ ℕ)) (τ : Finset (Option (Fin d) →₀ ℕ)) (p₀ : (Option (Option (Fin d)) × V) ⊕ τ → K), card ι + card ((Option (Option (Fin d)) × V) ⊕ τ) ≤ ackIterate 7 12 g ∧
      (∀ l ∈ V, ∑ i, l i ≤ ackIterate 7 12 g) ∧ (∀ γ ∈ τ, ∑ i, γ i ≤ ackIterate 7 12 g) ∧ adjoin K (range (mem_roots_map_of_eval_eq_zero (tagInput V ξ) fun o l => p₀ (.inl (o, l)))) = W ∧
      ∀ p, Condition (U 27 (ackIterate 7 12 g)) (Sum.elim κ p₀) (Sum.elim κ p) → let w := mem_roots_map_of_eval_eq_zero (tagInput V ξ) fun o l => p (.inl (o, l)); (∑ l, p (.inl (none, l)) • tagInput V ξ l ≠ 0 ∧ map (eval p) (gen K _ τ) ≠ 0 ∧
        AlgebraicIndependent K (w ∘ some) ∧ (gen K (Option (Option (Fin d)) × V) τ).degreeOf none ≤ lastGeneratorDegree K w) ∧ aeval w (map (eval p) (gen K _ τ)) = 0 := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap Qbar K).injective
  obtain ⟨d, hDBound, w, tb, hVanishIff, hw⟩ := hRationalBasis va K L N g _ ξ (cut_out_in_weight_of_specialization hT κ) hGenericPoint top W gt ⟨W.val⟩
  obtain ⟨a, b, a1, hScaledLe, hProdB, e⟩ := hw W.val
  obtain ⟨f1, f2, hModelIds⟩ := UniformPoints2.ScaledLocalCharts.S.basis_generator_properties_under_inclusion tb hVanishIff
  rw [show W.val ∘ w = _ from funext e] at f1 f2 hModelIds
  clear hw e tb hVanishIff
  have c1 : Control 7 4 g ((g + 2) ^ 2 ^ (N + 16)) := .pow (.succ_of_scale_by_q .pairSub) (.pow .discriminant_estimates_le_bound (.add .pairSub .discriminant_estimates_le_bound))
  have hBoundedPrincipalRelation := hMinimalRelationDegree K L N g _ ξ (cut_out_in_weight_of_specialization hT κ) hGenericPoint top _ (le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos (N + 16)).ne' (g + 2)))
  generalize (g + 2) ^ 2 ^ (N + 16) = c at a1 hScaledLe c1 hBoundedPrincipalRelation
  have d1 : Control 7 7 g ((N + 1) * (c + 2) ^ N) := .mul (.succ_of_scale_by_q .pairSub) (.pow (.succ_of_scale_by_q c1) .pairSub)
  generalize (N + 1) * (c + 2) ^ N = D at d1 hBoundedPrincipalRelation
  obtain ⟨V, v1, v2⟩ := UniformPoints2.ScaledLocalCharts.S.box (Fin N) c
  obtain ⟨B, u1, hBoxSpec⟩ := UniformPoints2.ScaledLocalCharts.S.box (Option (Fin d)) D
  simp only [Fintype.card_option, Fintype.card_fin] at hBoxSpec v2
  have v3 : Control 7 9 g V.card := (v2.trans_le (Nat.choose_le_pow _ _)).trans (Control.pow (.add c1.mono .pairSub) .pairSub)
  have hCardBound : Control 7 9 g B.card := (hBoxSpec.trans_le (Nat.choose_le_pow _ _)).trans (Control.pow (.add d1 (.succ_of_scale_by_q .pairSub)) (.succ_of_scale_by_q .pairSub))
  have z : Control 7 12 g ((d + 1 + 1) * V.card + 20 * ackIterate 7 9 g + 9) := .add (.add (.mul (.succ_of_scale_by_q (.succ_of_scale_by_q .pairSub)) v3) (.mul .discriminant_estimates_le_bound le_rfl)) .discriminant_estimates_le_bound
  have c2 : Control 7 9 g c := c1.mono
  have d2 : Control 7 9 g D := d1.mono
  have g2 : Control 7 9 g g := .pairSub
  dsimp only [Control] at v3 hCardBound z c2 d2 g2
  generalize ackIterate 7 12 g = G at z ⊢
  generalize ackIterate 7 9 g = y at v3 hCardBound z c2 d2 g2
  have k : ∀ Q : MvPolynomial (Option (Fin d)) K, Q.totalDegree ≤ D → card Q.support ≤ y := fun Q h =>
    (Fintype.card_coe _).trans_le ((Finset.card_le_card fun γ m => (u1 γ).2 (sup2 h γ m)).trans hCardBound)
  have t := fun Q (h : totalDegree Q ≤ D) => @transfer_ratio_relation K L ι _ _ _ _ _ _ _ _ N G T κ ξ hPolynomialClosure hEquivalenceExtension (fun A m => (hT A m).mono (by omega)) hGenericPoint _ _ V Q.support y (fun l m => ((v1 l).1 m).trans c2)
    (sup2 (h.trans d2)) (by have := k Q h; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]; omega)
  obtain ⟨R, r1, r2, hRProp4⟩ := hBoundedPrincipalRelation _ a b a1 hScaledLe f1 f2
  have hDegLe : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [hScaledLe, a1 o]
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ R.support → K, (∀ o, ∑ l : V, p (.inl (o, l)) • tagInput V ξ l = aeval ξ (o.elim b a)) ∧ polyOfCoeffs _ (p ∘ .inr) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => UniformPoints2.ScaledLocalCharts.S.hStep18 V (R := o.elim b a) (fun γ m => (v1 γ).2 (sup2 (hDegLe o) γ m)) ξ,
      UniformPoints2.ScaledLocalCharts.S.rep _ subset_rfl⟩
  have q : mem_roots_map_of_eval_eq_zero (tagInput V ξ) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b := funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  rw [← q] at f1 f2 hModelIds r1
  have k' : card (ι ⊕ (Option (Option (Fin d)) × V) ⊕ R.support) + y ≤ G := by
    have := k R hRProp4
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]
    omega
  refine ⟨d, hDBound, V, _, p, Fintype.card_sum.ge.trans (le_self_add.trans k'), fun l m => ((v1 l).1 m).trans (by omega), sup2 (hRProp4.trans (by omega)), hModelIds, fun p' h => ?_⟩
  obtain ⟨n0, n1⟩ := nz r1 f2
  obtain ⟨b', n', r'⟩ := t R hRProp4 (h.lower_left_trace_eq_zero ImportedFramework.uniform_mono) ((p1 none).trans_ne hProdB) (p2.trans_ne n0) (p2.symm ▸ n1)
  have := independent_and_degree_ge_of_relation_bounds (D := D) (fun m f => ?_) (degreeOf_none_pos_of_independent f1 n0 n1) (fun i => n' (algebraicIndependent_iff.1 i _ r')) fun Q n h' r => ?_
  · rw [generalPosition_image_iff]
    exact ⟨⟨b', n', this.1, (UniformPoints2.ScaledLocalCharts.S.degreeOf_generic_family_le _ fun γ m => monomial_le_degreeOf none m).trans this.2⟩, r'⟩
  · have := hBoundedPrincipalRelation _ (fun o => polyOfCoeffs V fun l => p' (.inl (some (f o), l))) (polyOfCoeffs V fun l => p' (.inl (none, l))) (fun o => totalDegree_polyOfCoeffs_le V _ fun l => (v1 l).1) (totalDegree_polyOfCoeffs_le V _ fun l => (v1 l).1)
    simp only [aeval_polyOfCoeffs] at this
    exact this
  obtain ⟨x, s⟩ := (hEquivalenceExtension K _ Q.support (U 18 G) ((Nat.add_le_add_left (k Q h') _).trans (k'.trans (ImportedFramework.le_U _ _))) ‹_›).1 K _ _ (fun γ => Q.coeff γ) (h.symm.lower_left_trace_eq_zero (ImportedFramework.uniform_comp_le le_rfl))
  have e := UniformPoints2.ScaledLocalCharts.S.rep (R := Q) _ subset_rfl
  obtain ⟨-, m, m'⟩ := t Q h' (p := Sum.elim (p' ∘ .inl) fun γ => Q.coeff γ) (p' := Sum.elim (p ∘ .inl) x) (fun P a => by
    have := s _ (a.reindex2 (le_trans (by omega) (ImportedFramework.le_U _ G)) (f := Sum.elim (.inl ∘ .inl) (Sum.elim (.inl ∘ .inr ∘ .inl) .inr)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp))
    rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim] at this) b' (e.trans_ne n) ((congrArg _ e).trans r)
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.1 (r1.le m')
  refine le_trans ?_ (degreeOf_polyOfCoeffs_le _ (Sum.elim (p ∘ .inl) x ∘ .inr) fun γ a => monomial_le_degreeOf none a)
  rw [hH, degreeOf_mul_eq n0 (right_ne_zero_of_mul (hH ▸ m))]
  exact le_self_add
end UniformPoints2.SubfieldParametrization.Y
