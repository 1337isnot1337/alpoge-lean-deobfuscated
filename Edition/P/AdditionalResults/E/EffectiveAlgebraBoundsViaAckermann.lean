/- Reading edition
Defines effective degree bounds for minimal primes, algebraic dependence, integrality,
fibers, specializations, self-map degrees, filtrations and homogeneous Nullstellensatz,
proves each with explicit exponents, then dominates them by a fast-growing function.
-/

import P.AdditionalResults.E.EffectiveConstantStatementsCatalog
import P.AdditionalResults.V.ValuationIntegralityAndGenericRealization
import P.AdditionalResults.D.DegreeBoundFromValuationControl
import P.AdditionalResults.B.BigradedHilbertFunctionEstimates
import P.AdditionalResults.H.HomogeneousInterpolationAndPointDetermination
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConsequences.FirstAuxIndex
theorem le_T_of_quadratic_bound {a x : ℕ} (k : ℕ) (hk : 2 ≤ k) (h : a ≤ 65536 * ((x + 65536) * (x + 65536))) : a ≤ Q.T k x :=
  h.trans (Q.boostedConfig 2 0 (Q.Le.mul .discriminant_estimates_le_bound ((Q.Le.pairSub (Q.exponent_le_slotDegree 0 _)).mul (.pairSub (Q.exponent_le_slotDegree 0 _)))))
end SupplementaryConsequences.FirstAuxIndex

namespace SupplementaryConditions.K.FirstAuxIndex
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
noncomputable section

def MinimalPrimeCountBound (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)), 2 ≤ T → filtrationScore S T →
  ∃ Ps : Finset (Ideal (MvPolynomial ι Qbar)), Ps.card ≤ T ^ c ∧
    (∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (z : ι → Ω), Top S z → defectIdeal Qbar z ∈ Ps) ∧ ∀ a : ι → Qbar, On2 S a →
      ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω) (_ : IsAlgClosed Ω) (z : ι → Ω), Top S z ∧ defectIdeal Qbar z ≤ defectIdeal Qbar a
def AlgebraicDependenceBound3 (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω) (q : κ → MvPolynomial ι Qbar), 2 ≤ T → filtrationScore S T → Top S z → (∀ i, (q i).totalDegree ≤ T) →
  ¬ AlgIndependent (fun i => aeval z (q i)) → ∃ χ : MvPolynomial κ Qbar, χ ≠ 0 ∧ χ.totalDegree ≤ T ^ c ∧ aeval (fun i => aeval z (q i)) χ = 0
def GenericSpecializationBound3 (B : ℕ → ℕ) : Prop := ∀ (ι : Type) [Fintype ι], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω), 2 ≤ T → filtrationScore S T → Top S z → ∃ r : MvPolynomial ι Qbar, r.totalDegree ≤ T ^ c ∧ aeval z r ≠ 0 ∧
    ∀ a : ι → Qbar, On2 S a → eval a r ≠ 0 → defectIdeal Qbar z ≤ defectIdeal Qbar a
def IntegralDenominatorBound (B : ℕ → ℕ) : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ], ∃ c ≤ B (Fintype.card ι), ∀ (T : ℕ) (S : Set (MvPolynomial ι Qbar)) (Ω : Type) [Field Ω]
  [Algebra Qbar Ω] (z : ι → Ω) (e : κ → ι) (q : MvPolynomial ι Qbar), 2 ≤ T → filtrationScore S T → Top S z →
  (∀ i, IsAlgebraicOverAdjoin3 Qbar (z ∘ e) (z i)) → q.totalDegree ≤ T → aeval z q ≠ 0 → ∃ r : MvPolynomial κ Qbar, r.totalDegree ≤ T ^ c ∧
    aeval (z ∘ e) r ≠ 0 ∧ (∀ i, BoundedPoleOrder Qbar (z ∘ e) (T ^ c) (aeval (z ∘ e) r * z i)) ∧
      BoundedPoleOrder Qbar (z ∘ e) (T ^ c) (aeval (z ∘ e) r / aeval z q)
def AlgebraicFiberCountBound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ : Fin N → Ω), 2 ≤ T →
  filtrationScore S T → AlgIndependent ξ → {η | Top S (Sum.elim ξ η) ∧ ∀ l, IsAlgebraicOverAdjoin3 Qbar ξ (η l)}.encard ≤ (T ^ c : ℕ)
def GenericSpecializationBound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)), 2 ≤ T → filtrationScore S T → ∃ q q' : hMulBound6 N, q ≠ 0 ∧ q' ≠ 0 ∧
  q.totalDegree ≤ T ^ c ∧ q'.totalDegree ≤ T ^ c ∧ ∀ a b : Fin N → Qbar, On2 S (Sum.elim a b) → eval a q ≠ 0 → eval b q' ≠ 0 →
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω) (_ : IsAlgClosed Ω) (ξ η : Fin N → Ω), AlgIndependent ξ ∧ AlgIndependent η ∧
      On2 S (Sum.elim ξ η) ∧ defectIdeal Qbar (Sum.elim ξ η) ≤ defectIdeal Qbar (Sum.elim a b)
def SelfMapDegreeBound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Φ : ArithmeticBackground.HomogeneousSelfMap Qbar N) (Ω : Type) [Field Ω] [Algebra Qbar Ω]
  [IsAlgClosed Ω] (ξ η : Fin N → Ω) (E : IntermediateField Qbar Ω), 2 ≤ T → filtrationScore S T → den Φ η ≠ 0 →
  Top S (Sum.elim ξ (act2 Φ η)) → (∀ l, ξ l ∈ E) → (∀ x ∈ E, IsAlgebraicOverAdjoin3 Qbar ξ x) →
  (∀ l, η l ∈ E ⊔ IntermediateField.adjoin Qbar (Set.range (act2 Φ η))) → (∃ l, ¬ IsAlgebraicOverAdjoin3 Qbar ξ (act2 Φ η l)) → Φ.d ≤ T ^ c
def FiltrationDimensionBound2 (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (T : ℕ) (S : Set (BinaryPolynomial2 N)) (Ω : Type) [Field Ω] [Algebra Qbar Ω] (ξ η : Fin N → Ω), 2 ≤ T →
  filtrationScore S T → Top S (Sum.elim ξ η) → AlgIndependent ξ → (∀ l, IsAlgebraicOverAdjoin3 Qbar ξ (η l)) → ∃ a : ℕ, 0 < a ∧ a ≤ T ^ c ∧ ∀ p q,
    a * (p + N).choose N ≤ finrank Qbar (bidegreeSpan Qbar ξ η p a) ∧
      finrank Qbar (bidegreeSpan Qbar ξ η p q) ≤ a * (p + (q + 1) * T ^ c + N).choose N
def HomogeneousNullstellensatzBound (B : ℕ → ℕ) : Prop := ∀ N, ∃ c ≤ B N, ∀ (K : Type) [Field K] [CharZero K] (s : ℕ) (F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K),
  2 ≤ s → (∀ i, (F i).IsHomogeneous s) → (∀ x : Fin (N + 1) → AlgebraicClosure K, (∀ i, aeval x (F i) = 0) → x = 0) →
  ∀ (m : ℕ) (G : MvPolynomial (Fin (N + 1)) K), s ^ c ≤ m → G.IsHomogeneous (m + s) →
    ∃ A : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K, (∀ i, (A i).IsHomogeneous m) ∧ G = ∑ i, A i * F i

section
open MvPolynomial Module Set
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open IntermediateField (adjoin)
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']
variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}
theorem genericSpecialization_linear_bound : GenericSpecializationBound3 (fun x => 2 * x + 2 * x) := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, hsSpec, hrSpec⟩ := exists_homogeneous_jet_indicator (top_iff_adjoin_eq_top.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := BoundContext.D.trivialAbelianVariety hQ.1.1
    rw [← BoundContext.exists_common_evaluation_bases.defect_ideal_le_comp (IsScalarTower.toAlgHom Qbar Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact cut2 hT hS (top_iff_adjoin_eq_top.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt mem_defect_ideal_iff.2 hsSpec,
    fun a ha h => hrSpec _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt mem_defect_ideal_iff.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (card_minimalPrimes_le_pow hT hS s s1)⟩
theorem algebraicDependence_bound : AlgebraicDependenceBound3 (fun x => 2 * x) := fun ι κ _ _ => ⟨2 * Fintype.card ι, le_rfl, fun T S Ω _ _ z q hT hS hz hq hn => by
  classical
  obtain ⟨J, -, hDetEq, hDetSpec⟩ := exists_pair_det_eq_vanishingProduct (k := Qbar) (fun i => aeval z (q i)) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨l, hl⟩ : ∃ l, l ∉ J := by
    by_contra! h
    exact hn (hDetEq.comp (fun a => ⟨a, h a⟩) fun _ _ e => congrArg Subtype.val e)
  obtain ⟨I, i0, hIndep, hBound⟩ := exists_pair_det_eq_vanishingProduct (k := Qbar) (fun a : J ⊕ ι => aeval z (Sum.elim (fun j : J => q j) X a))
    (J := Finset.univ.map .inl) (algebraicIndependent_iff2.2 (le_trans (by rw [Fintype.card_coe, Finset.card_map, Finset.card_univ]) ((algebraicIndependent_iff2.1 hDetEq).trans (growthRate_le fun a => isAlgebraic_coord
      (fun b : Finset.univ.map (Function.Embedding.inl : J ↪ J ⊕ ι) => aeval z (Sum.elim (fun j : J => q j) X b.1))
        ⟨.inl a, by simp⟩))))
  obtain ⟨R, r1, r2, hValBound16⟩ := exists_irreducible_relation_bounded (by omega) hS (fun o : Option I => o.elim (q l) fun b => Sum.elim (fun j : J => q j) X b.1)
    (by
      rintro (_ | ⟨b | b, _⟩)
      exacts [hq _, hq _, (totalDegree_X b).trans_le (by omega)]) hz hIndep fun i => by simpa using hBound (.inr i)
  let f : Option J → Option I := Option.map fun j => ⟨.inl j, i0 (by simp)⟩
  have hInjective : Function.Injective f := Option.map_injective fun _ _ e => Sum.inl_injective (congrArg Subtype.val e)
  obtain ⟨P, p1, p0⟩ : ∃ P : MvPolynomial (Option J) Qbar,
      aeval (fun o : Option J => o.elim (aeval z (q l)) fun j => aeval z (q j)) P = 0 ∧ P ≠ 0 := by
    by_contra! h
    exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 h)).2 (hDetSpec l)
  obtain ⟨R', rfl⟩ := exists_rename_eq_of_vars_subset_range R f hInjective fun a ha => by_contra fun n =>
    mem_vars_iff_degreeOf_ne_zero.1 ha (Nat.le_zero.1 ((degreeOf_le_of_dvd ((hValBound16 (rename f P)).1 (by
      rw [aeval_rename, ← p1]; congr 2; funext o; cases o <;> rfl)) (fun e => p0 (rename_injective _ hInjective
        (e.trans (map_zero _).symm))) a).trans_eq (degreeOf_rename_eq_zero_of_not_mem _ _ fun b e => n ⟨b, e⟩)))
  refine ⟨rename (fun o : Option I => o.elim l fun b => Sum.elim (↑) (fun _ => l) b.1) (rename f R'), fun e => r1.ne_zero ?_,
    (totalDegree_rename_le _ _).trans (r2.trans (succ_mul_pow_le_pow_two_mul hT _)), ?_⟩
  · rw [rename_rename] at e
    rw [rename_injective _ ?_ (e.trans (map_zero _).symm), map_zero]
    rintro (_ | a) (_ | b) h
    exacts [rfl, (hl ((show l = b from h) ▸ b.2)).elim, (hl ((show a = l from h) ▸ a.2)).elim, congrArg some (Subtype.ext h)]
  · rw [← (hValBound16 _).2 dvd_rfl, aeval_rename, aeval_rename, aeval_rename]
    congr 2; funext o; cases o <;> rfl⟩
theorem minimalPrime_count_bound : MinimalPrimeCountBound (fun x => 2 * x) := fun ι _ => ⟨2 * Fintype.card ι, le_rfl, fun T S hT hS =>
  ⟨((Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _).toFinset, card_minimalPrimes_le_pow hT hS _ (by simp),
    fun Ω _ _ z hz => (Finite.mem_toFinset _).2 (top_iff_adjoin_eq_top.1 hz), fun a ha => by
      haveI : (defectIdeal Qbar a).IsPrime := RingHom.ker_isPrime _
      obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := defectIdeal Qbar a) (Ideal.span_le.2 ha)
      obtain ⟨L, _, _, _, z, rfl⟩ := BoundContext.D.trivialAbelianVariety hQ.1.1
      exact ⟨L, _, _, ‹_›, z, top_iff_adjoin_eq_top.2 hQ, le⟩⟩⟩
theorem integralDenominator_bound : IntegralDenominatorBound (fun x => 2 * (2 * (x + 1))) := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), le_rfl, fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 hValBound16 using fun o : Option ι => exists_int_matrix_multiple hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (succ_mul_pow_le_pow_two_mul hT _))
  have h : ∀ o : Option ι, BoundedPoleOrder Qbar (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((valuation_aeval_le_of_degree_le _ le_rfl).mul (hValBound16 o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem fiber_count_bound : AlgebraicFiberCountBound (fun N => N + N) := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), (by simp), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (first_joint_of_inputs (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨isAlgebraic_coord ξ, h.2⟩⟩⟩
theorem generic_specialization_bound : GenericSpecializationBound (fun N => 4 * (N + N)) := fun N => by
  obtain ⟨c, hcb, hc⟩ := algebraicDependence_bound (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : hMulBound6 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : hMulBound6 N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := BoundContext.D.trivialAbelianVariety hQ.1.1
      simp only [mem_defect_ideal_iff, aeval_rename]
      by_cases i : AlgIndependent (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (top_iff_adjoin_eq_top.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q quotOfSize_one hDvd28 hUpper39 using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => quotOfSize_one Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => hDvd28 Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => hUpper39 Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (card_minimalPrimes_le_pow hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, quotOfSize_one, hDvd28, hUpper39⟩ := key .inl
  obtain ⟨q', hProduct, hTwoDiv, hQSpec⟩ := key .inr
  refine ⟨q, q', quotOfSize_one, hProduct, hDvd28, hTwoDiv, fun a b h ha hb => ?_⟩
  haveI : (defectIdeal Qbar (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := defectIdeal Qbar (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := BoundContext.D.trivialAbelianVariety hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => hUpper39 _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => hQSpec _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := mem_defect_ideal_iff.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_defect_ideal_iff, aeval_rename]
  · have := mem_defect_ideal_iff.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_defect_ideal_iff, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(top_iff_adjoin_eq_top.2 hQ).1, le⟩
end

section
open MvPolynomial Module
open ArithmeticBackground (Qbar)
open BoundContext (defectIdeal Over maxValuation2)
open BoundContext.D BoundContext.exists_common_evaluation_bases Set
open IntermediateField (adjoin subset_adjoin)
variable {N : ℕ} {Ω : Type} [Field Ω] [Algebra Qbar Ω]
theorem selfMap_degree_bound : SelfMapDegreeBound (fun N => (2 * (2 * (N + N + 1)) + 1) * (N + N)) := fun N => by
  classical
  obtain ⟨c, hcb, int⟩ := integralDenominator_bound (Fin N ⊕ Fin N) (Fin N ⊕ Fin N)
  refine ⟨(c + 1) * Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; exact Nat.mul_le_mul_right _ (by omega)), fun T S Φ Ω _ _ _ ξ η E h d n t m al hMeetEq ⟨l₀, h₀⟩ => ?_⟩
  have fr : ∀ i, Φ.map_mem2 (consOne η) i = consOne (act2 Φ η) i * den Φ η := fun i => by
    cases i using Fin.cases
    exacts [(one_mul _).symm, (div_mul_cancel₀ _ n).symm]
  have hRangeSub4 : range (act2 Φ η) ⊆ valClosure (range η) := range_subset_iff.2 fun l => mem_closure_of_mem_adjoin5
    (iterate_mem_of_mem (a := η) (fun s => subset_adjoin _ _ (mem_range_self s)) (fun _ => Φ) 0 1 l)
  generalize act2 Φ η = ζ at t hMeetEq h₀ fr hRangeSub4
  obtain ⟨A, -, hA⟩ := (toFinite {A : Set (Fin N) | ¬ range ζ ⊆ valClosure (range ξ ∪ ζ '' A)}).exists_le_maximal (a := ∅)
    fun k => h₀ (mem_closure_iff_is_algebraic_adjoin.1 (by simpa using k (mem_range_self l₀)))
  obtain ⟨l, hl⟩ := not_forall.1 (mt range_subset_iff.2 hA.1)
  have h1 : range ζ ⊆ valClosure (range ξ ∪ ζ '' insert l A) := by_contra fun k =>
    hl (subset_closure2 _ (.inr ⟨l, hA.2 k (subset_insert _ _) (mem_insert _ _), rfl⟩))
  obtain ⟨s, hs⟩ : ∃ s, η s ∉ valClosure (E ∪ ζ '' A) := not_forall.1 fun k => hl (closure_subset_closure_of_subset (union_subset
    (fun x hx => generated_closure_mono subset_union_left (mem_closure_iff_is_algebraic_adjoin.2 (al x hx))) (subset_union_right.trans (subset_closure2 _)))
      (closure_subset_closure_of_subset (range_subset_iff.2 k) (hRangeSub4 (mem_range_self l))))
  have hx : Transcendental (adjoin Qbar (E ∪ ζ '' A)) (η s) := fun k =>
    hs (mem_closure_iff_is_algebraic_adjoin.2 (IntermediateField.isAlgebraic_adjoin_iff.1 k))
  have hESubAdjoin : E ≤ adjoin Qbar (E ∪ ζ '' A) := fun x hx => subset_adjoin _ _ (.inl hx)
  obtain ⟨e, e1, e2⟩ : ∃ e : Fin N ⊕ Fin N → Fin N ⊕ Fin N, range (Sum.elim ξ ζ) ⊆ valClosure (range (Sum.elim ξ ζ ∘ e)) ∧
      ∀ i, Sum.elim ξ ζ (e i) ∈ adjoin Qbar (E ∪ ζ '' A) ∨ Sum.elim ξ ζ (e i) = ζ l := by
    refine ⟨Sum.map id fun i => if i ∈ A then i else l, ?_, ?_⟩
    · rw [Sum.elim_comp_map, Sum.elim_range, Sum.elim_range]
      refine union_subset (subset_union_left.trans (subset_closure2 _)) (h1.trans (generated_closure_mono (union_subset_union_right _ ?_)))
      rintro _ ⟨i, rfl | hi, rfl⟩
      · exact ⟨i, by simp⟩
      · exact ⟨i, by simp [hi]⟩
    · rintro (i | i)
      · exact .inl (hESubAdjoin (m i))
      · by_cases k : i ∈ A
        · exact .inl (subset_adjoin _ _ (.inr ⟨i, k, by simp [k]⟩))
        · exact .inr (by simp [k])
  generalize adjoin Qbar (E ∪ ζ '' A) = κ at hx hESubAdjoin e2
  obtain ⟨r, -, r2, hValBound16, hrEval⟩ := int T S Ω _ e 1 h d t (fun i => mem_closure_iff_is_algebraic_adjoin.1 (e1 ⟨i, rfl⟩)) (by simp) (by simp)
  have hTPowPos : 0 < T ^ (c + 1) := by positivity
  have D1 : T ^ c ≤ T ^ (c + 1) := pow_le_pow_of_le h (by omega)
  have D2 : T ≤ T ^ (c + 1) := Nat.le_self_pow (by omega) T
  rw [pow_mul]
  generalize T ^ (c + 1) = D at hTPowPos D1 D2
  haveI : IsScalarTower Qbar (adjoin κ (range ![ζ l ^ D])) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨f1, f2⟩ := finrank_adjoin_le_pow_of_isolated hTPowPos (fun q a => (d q a).trans D2) (fun i => X (e i) ^ D) (fun i => (totalDegree_X_pow _ _).le) t
    (fun i => mem_closure_iff_is_algebraic_adjoin.1 (closure_subset_closure_of_subset (range_subset_iff.2 fun a => mem_closure_iff_is_algebraic_adjoin.2 (IsAlgebraic.of_pow hTPowPos (mem_closure_iff_is_algebraic_adjoin.1
      (subset_closure2 _ (mem_range.2 ⟨a, by simp⟩))))) (e1 ⟨i, rfl⟩))) (adjoin κ (range ![ζ l ^ D])) fun a => by
      rw [map_pow, aeval_X]
      rcases e2 a with k | k
      · exact ⟨⟨_, IntermediateField.algebraMap_mem _ (⟨_, pow_mem k D⟩ : κ)⟩, rfl⟩
      · exact ⟨⟨_, subset_adjoin _ _ (mem_range_self (f := ![ζ l ^ D]) 0)⟩, by rw [k]; rfl⟩
  refine (relfinrank_ge_of_valuation_bounds (u := ζ l ^ D) hx (div_ne_zero r2 n) fun O hO j hj => ?_).trans (le_trans ?_ f2)
  · have o : Over Qbar O := fun a => hO (algebraMap Qbar κ a)
    have v1 : max 1 (maxValuation2 O (Sum.elim ξ ζ ∘ e)) ^ T ^ c ≤ max 1 (O.valuation (ζ l ^ D)) := by
      refine (pow_le_pow_left' (b := max 1 (O.valuation (ζ l))) (max_le (le_max_left _ _) (Finset.sup_le fun a _ => ?_)) _).trans
        ((pow_le_pow_right' (le_max_left _ _) D1).trans ?_)
      · rcases e2 a with k | k
        · exact le_max_of_le_left ((O.valuation_le_one_iff _).2 (hO ⟨_, k⟩))
        · exact le_max_of_le_right (congrArg O.valuation k).le
      · rcases le_total 1 (O.valuation (ζ l)) with k | k <;> simp [k]
    refine valuation_mul_pow_le3 Φ η O o _ _ (fun i => le_trans ?_ v1) s hj
    rw [fr, mul_comm (consOne ζ i), ← mul_assoc, div_mul_cancel₀ _ n]
    cases i using Fin.cases
    · simpa [consOne] using hrEval O o
    · exact hValBound16 (.inr _) O o
  · rw [IntermediateField.relfinrank_eq_finrank_of_le (IntermediateField.adjoin.mono _ _ _ subset_union_left)]
    refine IntermediateField.finrank_le_of_le_right ?_
    have hRangeSub4 : ∀ i, Sum.elim ξ ζ i ∈ ((adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ))).restrictScalars
      κ).restrictScalars Qbar := fun i => (IntermediateField.mem_restrictScalars Qbar).2
        ((IntermediateField.mem_restrictScalars κ).2 (subset_adjoin _ _ (mem_range_self i)))
    generalize adjoin (adjoin κ (range ![ζ l ^ D])) (range (Sum.elim ξ ζ)) = G at hRangeSub4
    have hEtaMem : ∀ i, η i ∈ (G.restrictScalars κ).restrictScalars Qbar := fun i => sup_le (fun x hx =>
      (G.restrictScalars κ).algebraMap_mem ⟨x, hESubAdjoin hx⟩) (IntermediateField.adjoin_le_iff.2
        (range_subset_iff.2 fun a => hRangeSub4 (.inr a))) (hMeetEq i)
    exact fun x hx => (IntermediateField.adjoin_le_iff (T := G.restrictScalars κ)).2 (union_subset
      (fun y hy => G.algebraMap_mem ⟨y, subset_adjoin _ _ hy⟩) (range_subset_iff.2 fun j => mul_mem (S := IntermediateField Qbar Ω)
        (div_mem (aeval_mem_of_mem8 (fun a => hRangeSub4 (e a)) r) (by rw [den, ← aeval_affineComponent]; exact aeval_mem_of_mem8 hEtaMem _)) (pow_mem (hEtaMem s) _))) hx
theorem filtration_dimension_bound : FiltrationDimensionBound2 (fun N => 2 * (2 * (N + N + 1)) + (N + N)) := fun N => by
  obtain ⟨c, hcb, int⟩ := integralDenominator_bound (Fin N ⊕ Fin N) (Fin N)
  refine ⟨c + Fintype.card (Fin N ⊕ Fin N), (by simp only [Fintype.card_sum, Fintype.card_fin] at hcb ⊢; omega), fun T S Ω' _ _ hAlgIndep η' h d t i al => ?_⟩
  obtain ⟨Ω, _, _, _, φ⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Qbar Ω) (_ : IsAlgClosed Ω), Nonempty (Ω' →ₐ[Qbar] Ω) :=
    ⟨AlgebraicClosure Ω', _, _, inferInstance, ⟨IsScalarTower.toAlgHom _ _ _⟩⟩
  obtain ⟨φ⟩ := φ
  have e : ∀ p q, finrank Qbar (bidegreeSpan Qbar hAlgIndep η' p q) = finrank Qbar (bidegreeSpan Qbar (φ ∘ hAlgIndep) (φ ∘ η') p q) := fun p q => by
    refine (Submodule.equivMapOfInjective φ.toLinearMap φ.injective _).finrank_eq.trans (congrArg
      (fun U : Submodule Qbar Ω => finrank Qbar U) ((Submodule.map_span _ _).trans (congrArg _ (Set.ext fun x => ?_))))
    simp only [aeval_comp_alg_hom, ← map_mul]
    exact ⟨fun ⟨_, ⟨A, B, a, b, c⟩, k⟩ => ⟨A, B, a, b, c ▸ k.symm⟩, fun ⟨A, B, a, b, c⟩ => ⟨_, ⟨A, B, a, b, rfl⟩, c.symm⟩⟩
  simp only [e]
  replace t := t.map φ
  rw [Sum.comp_elim] at t
  replace i := i.map' φ.injective
  replace al : ∀ l, IsAlgebraicOverAdjoin3 Qbar (φ ∘ hAlgIndep) ((φ ∘ η') l) := fun l => (al l).map φ
  generalize φ ∘ hAlgIndep = ξ at t i al
  generalize φ ∘ η' = η at t al
  have hAlgAll : ∀ s, IsAlgebraicOverAdjoin3 Qbar ξ (Sum.elim ξ η s) := by rintro (l | l); exacts [isAlgebraic_coord ξ l, al l]
  obtain ⟨r, r1, r2, hValBound16, -⟩ := int T S Ω _ Sum.inl 1 h d t hAlgAll (by simp) (by simp)
  obtain ⟨f1, f2⟩ := finrank_adjoin_le_pow_of_isolated (by omega) d (fun l => X (.inl l)) (fun l => (totalDegree_X _).trans_le (by omega)) t
    (by simp only [aeval_X]; exact hAlgAll) (adjoin Qbar (range ξ)) fun l => ⟨⟨_, subset_adjoin _ _ (mem_range_self l)⟩,
      (aeval_X (Sum.elim ξ η) (.inl l)).symm⟩
  have le : adjoin (adjoin Qbar (range ξ)) (range η) ≤ _ := IntermediateField.adjoin.mono _ _ _ (range_subset_range_sumElim_right ξ η)
  haveI := Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  have a1 := (IntermediateField.finrank_le_of_le_right le).trans f2
  have k := bigraded_rank_bounds_of_denominator (η := η) i r1 r2 (fun l => hValBound16 (.inr l)) rfl
  refine ⟨_, finrank_pos, a1.trans (pow_le_pow_of_le h (by omega)), fun p q => ⟨?_, (finrank_le_of_rank_le (k p q).2).trans
    (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ ?_))⟩⟩
  · exact (Cardinal.toNat_natCast _).ge.trans (Cardinal.toNat_le_toNat (k p 0).1 ((k p _).2.trans_lt Cardinal.natCast_lt_aleph0))
  · have := mul_le_pow_of_le h (le_refl (T ^ c)) a1 le_rfl
    have := Nat.mul_le_mul_right q (pow_le_pow_of_le h (c.le_add_right (Fintype.card (Fin N ⊕ Fin N))))
    nlinarith
end
end
end SupplementaryConditions.K.FirstAuxIndex

namespace SupplementaryConditions.X.FirstAuxIndex
open MvPolynomial Module Finset
open NumberField Height SupplementaryConditions.K
variable {K : Type} [Field K] {N s : ℕ}
noncomputable section
theorem homogeneous_nullstellensatz_bound : SupplementaryConditions.K.FirstAuxIndex.HomogeneousNullstellensatzBound (fun N => 3 * (N + 1)) := fun N => ⟨3 * (N + 1), le_rfl, fun K _ _ s F hs h1 h2 m G hm hG => finite_span_of_slot_degree_bounds ⟨F, h1, h2⟩ (by omega) (by
  have := (Nat.lt_pow_self (n := N + 1) hs).le
  refine le_add_right (le_trans ?_ hm)
  rw [hMeasB, mul_comm 3, pow_mul, mul_left_comm s, ← pow_succ', pow_three]
  gcongr) hG⟩
end
end SupplementaryConditions.X.FirstAuxIndex

namespace SupplementaryConditions.K.FirstAuxIndex
open SupplementaryConditions.X.FirstAuxIndex
theorem effectiveGenericSpecialization_holds : EffectiveGenericSpecialization := fun ι _ =>
  (genericSpecialization_linear_bound ι).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem algebraicDependence_T_bound : EffectiveAlgebraicRelation := fun ι κ _ _ =>
  (algebraicDependence_bound ι κ).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem minimalPrime_count_T_bound : EffectiveMinimalPrimeCount := fun ι _ =>
  (minimalPrime_count_bound ι).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem integralDenominator_T_bound : EffectiveLocalHeightBound := fun ι κ _ _ =>
  (integralDenominator_bound ι κ).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem polynomial_fiber_count_bound : SharpAlgebraicFiberBound := fun N =>
  (fiber_count_bound N).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem generic_specialization_T_bound : EffectiveGenericPairWitness := fun N =>
  (generic_specialization_bound N).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem selfMap_degree_T_bound : SharpDegreeBound := fun N =>
  (selfMap_degree_bound N).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem filtration_dimension_T_bound : EffectiveBigradedHilbertBounds := fun N =>
  (filtration_dimension_bound N).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
theorem homogeneous_nullstellensatz_T_bound : EffectiveMacaulayRepresentation := fun N =>
  (homogeneous_nullstellensatz_bound N).imp fun c h => ⟨h.1.trans (SupplementaryConsequences.FirstAuxIndex.le_T_of_quadratic_bound 20 (by norm_num) (by beta_reduce; nlinarith)), h.2⟩
end SupplementaryConditions.K.FirstAuxIndex
