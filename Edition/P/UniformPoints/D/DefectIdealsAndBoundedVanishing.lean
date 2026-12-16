/- Reading edition
Develops specialization and scalar extension for polynomial relation ideals and constructs
bounded polynomials vanishing on specified subfield points under minimal prime hypotheses.
-/

import P.AdditionalResults.F.FieldOfDefinitionDescent
import P.AdditionalResults.P.ProjectiveFieldDegreesAndFiberLifting
import P.AdditionalResults.B.BoundedPolynomialMonotonicity
import P.UniformPoints.I.IteratedAckermannBounds
set_option autoImplicit false

noncomputable section
namespace UniformPoints2.DefectIdealSpecialization.Y
open MvPolynomial IntermediateField Set GT
open BoundContext (defectIdeal)
open Fintype (card)
section fields
variable {k F K L σ τ : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K]
theorem mem_hom_iff_intertwines {z : σ → K} {P : MvPolynomial σ k} : P ∈ defectIdeal k z ↔ aeval z P = 0 := Iff.rfl
theorem defect_ideal_le_comp {z : σ → K} {x : σ → F} (h : defectIdeal k z ≤ defectIdeal k x) (f : τ → σ) : defectIdeal k (z ∘ f) ≤ defectIdeal k (x ∘ f) := fun P m => by
  rw [mem_hom_iff_intertwines, ← aeval_rename] at m ⊢
  exact h m
theorem constantLift [IsAlgClosed k] {a : K} (h : IsAlgebraic k a) : ∃ c, algebraMap k K c = a :=
  minpoly.mem_range_of_degree_eq_one k a (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible h.isIntegral))
theorem ext [IsAlgClosed F] [Finite τ] {η' : σ → K} {η : σ → F} (h : defectIdeal k η' = defectIdeal k η) (x' : τ → K) {A : MvPolynomial (σ ⊕ τ) k} (hA : A ∉ defectIdeal k (Sum.elim η' x')) :
    ∃ x : τ → F, defectIdeal k (Sum.elim η' x') ≤ defectIdeal k (Sum.elim η x) ∧ A ∉ defectIdeal k (Sum.elim η x) := by
  obtain ⟨K₀, _, _, hBaseFieldSpec, j, j', rfl, rfl⟩ := BoundContext.ProjectiveIncidence.exists_common_model_of_defect_ideal_eq h
  obtain ⟨t, ht⟩ : ∃ t : MvPolynomial (σ ⊕ τ) k → MvPolynomial τ K₀, ∀ (M : Type) [Field M] [Algebra k M] (i : K₀ →ₐ[k] M) (y : τ → M) B,
      eval₂ i.toRingHom y (t B) = aeval (Sum.elim (i ∘ hBaseFieldSpec) y) B := ⟨aeval (Sum.elim (C ∘ hBaseFieldSpec) X), fun M _ _ i y B => by
    induction B using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, eval₂_add, hp, hq, map_add]
    | mul_X p l hp =>
      rw [map_mul, eval₂_mul, hp, map_mul, aeval_X, aeval_X]
      cases l <;> simp⟩
  let _ := j.toRingHom.toAlgebra
  let _ := j'.toRingHom.toAlgebra
  have : (defectIdeal K₀ x').IsPrime := RingHom.ker_isPrime _
  have a : t A ∉ vanishingIdeal K₀ (zeroLocus F (defectIdeal K₀ x')) := by
    rw [IsPrime.vanishingIdeal_zeroLocus]
    exact fun m => hA ((ht K j x' A).symm.trans m)
  obtain ⟨x, hx⟩ := not_forall.1 a
  obtain ⟨m, n⟩ := not_imp.1 hx
  exact ⟨x, fun B b => (ht F j' x B).symm.trans (m _ ((ht K j x' B).trans b)), fun b => n ((ht F j' x A).trans b)⟩
theorem defect_ideal_mem_minimal_primes (hundred_le_lam : ImportedFramework.boundedCommonFieldExtension) [IsAlgClosed F] [Finite σ] [Finite τ] {η : σ → F} {ξ : τ → F} {I : Ideal (MvPolynomial (σ ⊕ τ) k)} (a : I ≤ defectIdeal k (Sum.elim η ξ))
    (b : ∀ A ∈ defectIdeal k η, rename Sum.inl A ∈ I) (c : ∀ x, I ≤ defectIdeal k (Sum.elim η x) → defectIdeal k (Sum.elim η ξ) ≤ defectIdeal k (Sum.elim η x)) : defectIdeal k (Sum.elim η ξ) ∈ I.minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _, a⟩, fun q ⟨p, l⟩ l' A m => by_contra fun n => ?_⟩
  obtain ⟨E, _, _, _, _, _, -, h⟩ := hundred_le_lam k F
  obtain ⟨z, rfl⟩ := (h (σ ⊕ τ)).1 q p
  rw [← Sum.elim_comp_inl_inr z] at n l l'
  obtain ⟨x, u, v⟩ := ext (η := η) (le_antisymm (defect_ideal_le_comp l' Sum.inl) fun B m => by
    have := l (b B m)
    rwa [mem_hom_iff_intertwines, aeval_rename] at this) _ n
  exact v (c x (l.trans u) m)
theorem exists_generating_model_with_nonconstant (ζ : σ → F) {W : IntermediateField k F} (le : W ≤ adjoin k (range ζ)) (hNeBot12 : W ≠ ⊥) : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (z : σ → K) (i : W →ₐ[k] K) (u : W),
    defectIdeal k z = defectIdeal k ζ ∧ adjoin k (range z) = ⊤ ∧ ¬ ∃ c, algebraMap k K c = i u := by
  obtain ⟨u, m, n⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.2 hNeBot12)
  let z : σ → adjoin k (range ζ) := fun i => ⟨ζ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  refine ⟨adjoin k (range ζ), inferInstance, inferInstance, z, inclusion le, ⟨u, m⟩, Ideal.ext fun P => ?_,
    UniformBounds2.GeneralTypeDescentAndProducts.adjoin_eq_top_of_le _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun i => ⟨z i, ⟨i, rfl⟩, rfl⟩)), fun ⟨c, e⟩ => n (mem_bot.2 ⟨c, congrArg Subtype.val e⟩)⟩
  rw [mem_hom_iff_intertwines, mem_hom_iff_intertwines, show aeval ζ P = (adjoin k (range ζ)).val (aeval z P) from (comp_aeval_apply z (adjoin k (range ζ)).val P).symm, map_eq_zero (adjoin k (range ζ)).val]
variable [Algebra F L] [Algebra k L] [IsScalarTower k F L]
theorem eval_eq_zero_of_defect_ideal_le (j : K →ₐ[k] L) (li : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) {z : σ → K} {x : σ → F} (h : defectIdeal k z ≤ defectIdeal k x)
    {P : MvPolynomial σ F} (hP : aeval (j ∘ z) P = 0) : eval x P = 0 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (((LinearMap.ker (aeval z : _ →ₐ[k] K).toLinearMap).liftQ (aeval x : _ →ₐ[k] F).toLinearMap fun Q m => h m).comp
    (aeval z : _ →ₐ[k] K).toLinearMap.quotKerEquivRange.symm.toLinearMap)
  have e : ∀ Q : MvPolynomial σ k, l (aeval z Q) = aeval x Q := fun Q => by
    have := LinearMap.congr_fun hl ⟨aeval z Q, Q, rfl⟩
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at this
    exact this.trans (congrArg _ (LinearMap.quotKerEquivRange_symm_apply_image (aeval z : _ →ₐ[k] K).toLinearMap Q ⟨Q, rfl⟩))
  let ψ := Module.Basis.ofVectorSpace k K
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.2 (li _ ψ ψ.linearIndependent))
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : L →ₗ[F] F, ∀ v, Λ (j v) = l v := ⟨(Finsupp.linearCombination F (l ∘ ψ)).comp r, LinearMap.congr_fun (ψ.ext (f₁ :=
    (((Finsupp.linearCombination F (l ∘ ψ)).comp r).restrictScalars k).comp j.toLinearMap) (f₂ := l) fun b => by
      have := LinearMap.congr_fun hr (Finsupp.single b 1)
      simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Function.comp_apply, LinearMap.id_apply] at this
      simp [this])⟩
  have : ∀ P : MvPolynomial σ F, Λ (aeval (j ∘ z) P) = eval x P := fun P => by
    induction P using MvPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
    | monomial m c =>
      have a : aeval (j ∘ z) (monomial m c) = c • j (aeval z (monomial m (1 : k))) := by simp [aeval_monomial, Algebra.smul_def, map_finsuppProd]
      rw [a, map_smul, hΛ, e]
      simp [aeval_monomial, eval_monomial]
  rw [← this, hP, map_zero]
theorem ev_map_algHom (j : K →ₐ[k] L) (z : σ → K) (P : MvPolynomial σ k) : aeval (j ∘ z) (MvPolynomial.map (algebraMap k F) P) = j (aeval z P) :=
  (aeval_map_algebraMap F _ P).trans (comp_aeval_apply z j P).symm
variable [IsAlgClosed k] [CharZero k]
theorem eq_of_comp_equiv_symm_eq (down : UniformBounds2.GeneralTypeDescends) [Finite σ] (j : K →ₐ[k] L) (algebraic_independent_generators : ∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) (w : σ → K)
    (g : GeneralType2 F (adjoin F (range (j ∘ w)))) {u : K} (u0 : ¬ ∃ c, algebraMap k K c = u) (hu : j u ∈ adjoin F (range (j ∘ w))) :
    GeneralType2 k (adjoin k (range w)) ∧ adjoin k (range w) ≠ ⊥ := by
  rw [range_comp, ← UniformBounds2.AnalyticRelationPropagationProof.adjoin_image_adjoin_eq] at g hu
  refine ⟨?_, fun z => u0 (constantLift (by_contra fun n => ?_))⟩
  · have f := essFiniteType_iff.2 (fg_adjoin_of_finite (F := k) (finite_range w))
    generalize adjoin k (range w) = W at g f
    let j' : W →ₐ[k] adjoin F (j '' W) := ⟨(j.comp W.val : W →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, a.2, rfl⟩, fun c => Subtype.ext ((j.comp W.val).commutes c)⟩
    have t : adjoin F (range j') = ⊤ := UniformBounds2.GeneralTypeDescentAndProducts.adjoin_eq_top_of_le _ _ (adjoin.mono _ _ _ fun _ ⟨a, m, e⟩ => ⟨j' ⟨a, m⟩, ⟨_, rfl⟩, e⟩)
    obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' k W
    have i0 : AlgebraicIndependent k (W.val ∘ y) := hy.1.map' (f := W.val) Subtype.val_injective
    have i : AlgebraicIndependent F (j' ∘ y) := AlgebraicIndependent.of_comp (adjoin F (j '' W)).val (algebraic_independent_generators ι (W.val ∘ y) i0)
    exact down k F _ W j' (fg_top_iff.2 f) ⟨t, (i.isTranscendenceBasis_iff_isAlgebraic.2 (UniformBounds2.FieldTensorLift.curve_valuation_ratio_cases j' hy t)).cardinalMk_eq_trdeg.symm.trans hy.cardinalMk_eq_trdeg⟩ g
  · have a := algebraicIndependent_unique_type_iff.1 (algebraic_independent_generators Unit (fun _ => u) (algebraicIndependent_unique_type_iff.2 n))
    rw [z, ← adjoin_empty, UniformBounds2.AnalyticRelationPropagationProof.adjoin_image_adjoin_eq, image_empty, adjoin_empty] at hu
    obtain ⟨c, e⟩ := mem_bot.1 hu
    exact a (e ▸ isAlgebraic_algebraMap c : IsAlgebraic F (j u))
omit [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Field L] in
variable (F) in
theorem up (toTensor2 : UniformBounds2.BaseChangeProperties2) [IsAlgClosed F] (f : UniformBounds2.FinitelyGeneratedExtension k K) : ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L) (j : K →ₐ[k] L),
    (∀ (ι : Type) (y : ι → K), AlgebraicIndependent k y → AlgebraicIndependent F (j ∘ y)) ∧
    ∀ (ι : Type) [Finite ι] (z : ι → K) (P : MvPolynomial ι F), aeval (j ∘ z) P = 0 ↔ ∀ x : ι → F, defectIdeal k z ≤ defectIdeal k x → eval x P = 0 := by
  obtain ⟨L, _, _, _, _, j, fr⟩ := toTensor2.2 k K f F
  have li := (toTensor2.1 k F L K j f (fun a h => mem_bot.2 (constantLift h)) fr).2.1
  refine ⟨L, _, _, _, ‹_›, j, fun ι y h => algebraicIndependent_iff.2 fun P e => MvPolynomial.funext fun x => ?_, fun ι _ z P => ⟨fun e x h => eval_eq_zero_of_defect_ideal_le j li h e, fun h => ?_⟩⟩
  · rw [map_zero]
    exact eval_eq_zero_of_defect_ideal_le j li (fun Q m => by rw [algebraicIndependent_iff.1 h Q m]; exact zero_mem _) e
  have p : (defectIdeal F (j ∘ z)).IsPrime := RingHom.ker_isPrime _
  have l : (defectIdeal k z).map (MvPolynomial.map (algebraMap k F)) ≤ defectIdeal F (j ∘ z) := Ideal.map_le_iff_le_comap.2 fun Q m => (ev_map_algHom j z Q).trans (by rw [mem_hom_iff_intertwines.1 m, map_zero])
  refine p.radical_le_iff.2 l ((vanishingIdeal_zeroLocus_eq_radical (K := F) _).le fun x m => h x fun Q n => ?_)
  exact (aeval_map_algebraMap F x Q).symm.trans (m _ (Ideal.mem_map_of_mem _ n))
end fields
open ArithmeticBackground (Qbar)
open ImportedFramework
open BoundConditions (IsExceptionalNumber)
variable {K σ μ : Type} [Field K] [Algebra Qbar K] {g : ℕ}
theorem exists_root_of_pow_eq (right_base_of_compatible_forms : polynomialClosureProperties) (o : 1 ≤ g) {P : MvPolynomial (Option Empty) Qbar} (p : productCoeff g P) {κ : Empty → K} {a a' : K} (h : aeval (·.elim a κ) P = 0) (h' : aeval (·.elim a' κ) P ≠ 0) :
    ∃ c, IsExceptionalNumber (U 1 g) c ∧ algebraMap Qbar K c = a := by
  have e : ∀ b : K, (fun o : Option Empty => o.elim b κ) = fun _ => b := fun b => funext fun o => by
    cases o with
    | none => rfl
    | some x => exact x.elim
  rw [e] at h h'
  have v : ∀ b : K, Polynomial.aeval b (aeval (fun _ => Polynomial.X) P : Polynomial Qbar) = aeval (fun _ => b) P := fun b => by
    rw [comp_aeval_apply]
    simp only [Polynomial.aeval_X]
  obtain ⟨c, rfl⟩ := constantLift (k := Qbar) (a := a) ⟨_, fun z => h' (by rw [← v, z, map_zero]), (v a).trans h⟩
  have i : (fun _ : Option Empty => ()).Injective := fun _ _ _ => Subsingleton.elim _ _
  refine ⟨c, (right_base_of_compatible_forms Qbar Unit Empty g (by simpa using o)).2.2.2.2.2.1 _ ⟨rename (fun _ => ()) P, fun z => h' ?_, p.reindex2 o i, (algebraMap Qbar K).injective ?_⟩, rfl⟩
  · rw [rename_injective _ i (z.trans (map_zero _).symm), map_zero]
  · rw [aeval_rename, map_zero, ← h]
    exact comp_aeval_apply _ (Algebra.ofId Qbar K) P
theorem lift {a : MvPolynomial σ K} (d : a.totalDegree ≤ g) (h : ∀ α, ∃ c, IsExceptionalNumber g c ∧ algebraMap Qbar K c = a.coeff α) : ∃ b, productCoeff g b ∧ MvPolynomial.map (algebraMap Qbar K) b = a := by
  classical
  choose c n e using h
  have i := (algebraMap Qbar K).injective
  have : MvPolynomial.map (algebraMap Qbar K) (∑ α ∈ a.support, monomial α (c α)) = a := by
    simp only [map_sum, map_monomial, e]
    exact a.as_sum.symm
  refine ⟨_, ⟨?_, fun α => ?_⟩, this⟩
  · rw [totalDegree, ← support_map_of_injective _ i, this]
    exact d
  · rw [i ((coeff_map _ _ α).symm.trans ((congrArg (·.coeff α) this).trans (e α).symm))]
    exact n α
theorem fin (hExtension31 : equivalenceExtension) (hTupleBounds2 : tupleAndIdealClosureBounds) [Fintype σ] [Fintype μ] (cd : card σ + card (σ ⊕ μ) ≤ g) (o : 2 ≤ g) {I : Ideal (MvPolynomial σ Qbar)} (hI : KernelConsequences g I) {z : σ → K}
    (mp : defectIdeal Qbar z ∈ I.minimalPrimes) {a : Option μ → MvPolynomial σ Qbar} (ha : ∀ l, productCoeff g (a l)) (a0 : aeval z (a none) ≠ 0) {w : μ → K}
    (hw : ∀ i, aeval z (a none) * w i = aeval z (a (some i))) {Q : MvPolynomial μ Qbar} (q0 : Q ∉ defectIdeal Qbar w) (hQ : productCoeff g Q) (F : IntermediateField ℚ Qbar)
    (hF : ∀ l α, (a l).coeff α ∈ F) (h : ∀ y : μ → Qbar, (∀ i, y i ∈ F) → defectIdeal Qbar w ≤ defectIdeal Qbar y → eval y Q = 0) :
    ∃ P ∉ defectIdeal Qbar z, productCoeff (U 71 g) P ∧ ∀ y : σ → Qbar, (∀ i, y i ∈ F) → I ≤ defectIdeal Qbar y → eval y P = 0 := by
  have c0 := Fintype.card_sum (α := σ) (β := μ)
  have l1 := le_U 25 g
  have hLeUSixty := le_U 60 g
  have hLeUSixtyNine := le_U 69 g
  have hMinPrimeKernel := (hTupleBounds2 K σ μ g (by omega)).2.1 I hI
  have scaleChain : BoundedDefectTuple (U 60 g) (Sum.elim z w) := ((hTupleBounds2 K σ (σ ⊕ μ) (U 25 g) (by omega)).1 z _ ⟨by omega, hMinPrimeKernel _ mp⟩ fun l => by
    cases l with
    | inl i => exact boundedRational_coord z (by omega) i
    | inr i => exact ⟨_, _, (ha _).mono l1, (ha _).mono l1, a0, hw i⟩).mono (uniform_comp_le le_rfl)
  obtain ⟨P, p0, hP, hPSpec⟩ := ((hTupleBounds2 K σ μ (U 69 g) (by omega)).2.2.1 _ mp.1.1).1
  refine ⟨P, p0, hP.mono (uniform_comp_le le_rfl), fun y m l => by_contra fun n => ?_⟩
  have gp : ∀ A, productCoeff (U 69 g) A → aeval y A = 0 → A ∈ defectIdeal Qbar z := fun A s e => by_contra fun c => by
    obtain ⟨B, rfl⟩ := hPSpec A c s
    exact n ((map_mul (aeval y) A B).trans (by rw [e, zero_mul]))
  have : (defectIdeal Qbar y).IsPrime := RingHom.ker_isPrime _
  obtain ⟨q, hQMinimal, lq⟩ := Ideal.exists_minimalPrimes_le l
  have s : Condition (U 69 g) z y := (FrameworkConditions.self z).scaleChain ⟨(mp.2 hQMinimal.1 ((hMinPrimeKernel q hQMinimal).le fun A u v => gp A (v.mono uniform_mono) (lq u))).trans lq, gp⟩
  obtain ⟨w', s'⟩ := (hExtension31 Qbar σ μ (U 60 g) (by omega) inferInstance).1 K z y w (s.lower_left_trace_eq_zero (uniform_comp_le le_rfl))
  have le : defectIdeal Qbar (Sum.elim z w) ≤ defectIdeal Qbar (Sum.elim y w') := scaleChain.2.le fun A u v => (s' A v).1 u
  have hEvalNoneNeZero : aeval y (a none) ≠ 0 := fun e => a0 ((s _ ((ha _).mono hLeUSixtyNine)).2 e)
  have hEvalMemF : ∀ l, aeval y (a l) ∈ F := fun l => eval₂_mem (fun α _ => hF l α) m
  have hWMemF : ∀ i, w' i ∈ F := fun i => by
    have := @le (rename Sum.inl (a none) * X (Sum.inr i) - rename Sum.inl (a (some i))) (by
      rw [mem_hom_iff_intertwines, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X]
      exact sub_eq_zero.2 (hw i))
    rw [mem_hom_iff_intertwines, map_sub, map_mul, aeval_rename, aeval_rename, aeval_X, sub_eq_zero, mul_comm] at this
    exact (eq_div_of_mul_eq hEvalNoneNeZero this : w' i = _) ▸ div_mem (hEvalMemF _) (hEvalMemF _)
  have := (s' _ ((hQ.mono hLeUSixty).reindex2 (by omega) Sum.inr_injective)).2 (by rw [aeval_rename]; exact h w' hWMemF (defect_ideal_le_comp le Sum.inr))
  rw [aeval_rename] at this
  exact q0 this
open UniformPoints2.W in
theorem pow_bound_le_counting_bound (u : ∀ i g, U i g ≤ ackIterate 7 ((20 + 1) * i) g) {C₁ C₂ C₃ : ℕ → ℕ} (b₁ : ∀ s, C₁ s ≤ ackIterate 8 (100 ^ 1) s) (b₂ : ∀ s, C₂ s ≤ ackIterate 7 (100 ^ 4) s) (b₃ : ∀ s, C₃ s ≤ ackIterate 19 (100 ^ 2) s) :
    ∃ g₀ g₂ g₄ : ℕ → ℕ, ∀ s, 3 * (s + C₁ s * s) + C₁ s + 4 ≤ g₀ s ∧ U 1 (C₂ (U 25 (g₀ s)) + U 25 (g₀ s)) ≤ g₂ s ∧ C₃ (U 35 (g₂ s)) + U 35 (g₂ s) ≤ g₄ s ∧
      U 71 (g₄ s) ≤ ackIterate 19 (100 ^ 3) s := by
  refine ⟨_, _, _, fun s => ⟨le_rfl, le_rfl, le_rfl, ?_⟩⟩
  have a : Control 19 100 s (C₁ s) := (Control.map_mem2 (j := 0) (b₁ s) .pairSub).mono
  have a0 : Control 19 105 s (3 * (s + C₁ s * s) + C₁ s + 4) := .succ_of_scale_by_q (.add (.mul .discriminant_estimates_le_bound (.add .pairSub (.mul a .pairSub))) a.mono)
  generalize 3 * (s + C₁ s * s) + C₁ s + 4 = g₀ at a0
  have a1 : Control 19 1000 s (U 25 g₀) := (Control.map_mem2 (u 25 g₀) a0).mono
  generalize U 25 g₀ = g₁ at a1
  have n : Control 19 2 s (100 ^ 4) := .pow .discriminant_estimates_le_bound .discriminant_estimates_le_bound
  have a2 : Control 19 1002 s (C₂ g₁) := Control.ultrafilterProd (k := 18) ((b₂ g₁).trans (ack_iterate_mono (by omega) le_rfl le_rfl)) a1 n.mono
  have a3 : Control 19 2000 s (U 35 (U 1 (C₂ g₁ + g₁))) := (Control.map_mem2 (u 35 _) (Control.map_mem2 (u 1 _) (a2.add a1.mono))).mono
  generalize U 35 (U 1 (C₂ g₁ + g₁)) = g₃ at a3
  have hLinearApproach : Control 19 12000 s (C₃ g₃) := (Control.map_mem2 (b₃ g₃) a3).mono
  exact (Control.map_mem2 (u 71 _) (hLinearApproach.add a3.mono)).mono
end UniformPoints2.DefectIdealSpecialization.Y
