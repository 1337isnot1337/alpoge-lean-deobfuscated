/- Reading edition
Matches valuation rings lying over a prime element via embeddings of finite intermediate
fields, splits polynomials in the first variable, and transfers lying over conditions to
the relative algebraic closure.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
import P.Siegel.D.DifferentialOperatorValuationEstimates

set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.pairedRowProduct
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Filter Topology

theorem exists_embedding_matching_valuations {K L R : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [IsAlgClosed L] [Algebra.IsAlgebraic K L] {j : R →+* L} {π : R} (hF : FrobeniusProjectiveFiltration.IsSpanQuotient K j)
    (hπ : Prime π) (hn : ∀ n : ℕ, n ≠ 0 → ¬ π ∣ n) {O O' : ValuationSubring L} (rangeSubfield2 : IntermediateField K L)
    [FiniteDimensional K rangeSubfield2] (hO : FrobeniusProjectiveFiltration.Over j π O) (hOver7 : FrobeniusProjectiveFiltration.Over j π O') :
    ∃ ι : rangeSubfield2 →ₐ[K] L, ∀ a : rangeSubfield2, (a : L) ∈ O' ↔ ι a ∈ O := by
  classical
  obtain ⟨q, hq⟩ := hF.mem π
  have d := hO.additional_joint_input_proof hF hπ hn hq
  have d' := hOver7.additional_joint_input_proof hF hπ hn hq
  by_contra hn
  have : ∀ ι : rangeSubfield2 →ₐ[K] L, ∃ s : rangeSubfield2, (∀ σ : rangeSubfield2 →ₐ[K] L, O.valuation (σ s) ≤ 1) ∧ O.valuation (ι s) < 1 ∧
      1 ≤ O'.valuation (s : L) := fun ι => by
    have : ∃ a : rangeSubfield2, O'.valuation (a : L) ≤ 1 ∧ ¬ O.valuation (ι a) ≤ 1 := by
      by_contra h
      have h1 : ∀ a : rangeSubfield2, O'.valuation (a : L) ≤ 1 → O.valuation (ι a) ≤ 1 := fun a l => by_contra fun l' => h ⟨a, l, l'⟩
      refine hn ⟨ι, fun a => ?_⟩
      rw [← O.valuation_le_one_iff, ← O'.valuation_le_one_iff]
      exact ⟨h1 a, (d.comap2 ι).valuation_le_one_transfer (d'.comap2 rangeSubfield2.val) h1⟩
    obtain ⟨a, h1, h2⟩ := this
    obtain ⟨m, hm⟩ := exists_nat_shift_unit_valuation (K := K) d.nat a
    refine ⟨_, fun σ => (em _).elim (fun l => ((hm σ).1 l).le) fun l => ((hm σ).2 l).le, (hm ι).2 h2, ?_⟩
    have h0 : (a : L) - m ≠ 0 := fun e => h2 (by
      have : a = m := Subtype.ext (by simpa using sub_eq_zero.1 e)
      rw [this, map_natCast]; exact valuation_natCast_le_one20 _ m)
    have e : (((a - m)⁻¹ : rangeSubfield2) : L) = ((a : L) - m)⁻¹ := by simp
    rw [e, map_inv₀]
    exact (one_le_inv₀ (zero_lt_iff.2 (O'.valuation.ne_zero_iff.2 h0))).2 (O'.valuation.map_sub_le h1 (valuation_natCast_le_one20 _ m))
  choose s s1 s2 mulVec_eq_zero_of_det_ne_zero using this
  let x : rangeSubfield2 := ∏ i, s i
  set N := (minpoly K (x : L)).natDegree
  have h1 : (x : L) ^ N / algebraMap K L q ∈ O' := mem_of_minpoly_coeffs_mem (K := K) O' fun i =>
    hO.target_matches hF hπ hOver7 (minpoly_coeff_mem2 O.toSubring (fun g => by
      have l : O.valuation (FrobeniusProjectiveFiltration.project2 rangeSubfield2 g x) < 1 := by
        simp only [x, map_prod]; exact prod_lt_one_of_factor_lt_one (fun k _ => s1 k _) (Finset.mem_univ _) (s2 _)
      have hD := d.twice_pow_le (a := g x) (Algebra.IsIntegral.isIntegral _) l (N := N) (by rw [minpoly.algEquiv_eq])
      refine (O.valuation_le_one_iff _).1 ?_
      rw [map_div₀, map_pow, g.commutes, map_div₀, map_pow]
      exact div_le_one_of_le₀ hD zero_le) i)
  have h2 : 1 ≤ O'.valuation (x : L) := by
    simp only [x, IntermediateField.coe_prod, map_prod]; exact Finset.one_le_prod' fun i _ => mulVec_eq_zero_of_det_ne_zero i
  rw [← O'.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ d'.scaled_adjoint_product_nonneg] at h1
  exact absurd (((one_le_pow₀ h2).trans h1).trans_lt d'.lt) (lt_irrefl _)

theorem split_first_variable {R : Type} [CommRing R] {n : ℕ} (x : MvPolynomial (Fin (n + 1)) R) :
    ∃ q r, x = X 0 * q + rename Fin.succ r := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p p' hp hp' =>
    obtain ⟨q, r, rfl⟩ := hp
    obtain ⟨q', r', rfl⟩ := hp'
    exact ⟨q + q', r + r', by rw [map_add]; ring⟩
  | mul_X p i hp =>
    obtain ⟨q, r, rfl⟩ := hp
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ⟨X 0 * q + rename Fin.succ r, 0, by rw [map_zero]; ring⟩
    · exact ⟨q * X i.succ, r * X i, by rw [map_mul, rename_X]; ring⟩
theorem eq_zero_of_X_zero_dvd_rename {R : Type} [CommRing R] {n : ℕ} {c : MvPolynomial (Fin n) R}
    (h : (X 0 : MvPolynomial (Fin (n + 1)) R) ∣ rename Fin.succ c) : c = 0 := by
  have := map_dvd (aeval (R := R) (Fin.cons 0 X : Fin (n + 1) → MvPolynomial (Fin n) R)) h
  rw [aeval_rename] at this
  simpa [Function.comp_def] using this

variable {n : ℕ} {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L}
abbrev levelStepCount (L : Type) [Field L] [CharZero L] := algebraicClosure ℚ L
def hFirstCond (T : Fin (n + 1) → L) : MvPolynomial (Fin (n + 1)) (levelStepCount L) →+* L :=
  (aeval T : MvPolynomial (Fin (n + 1)) (levelStepCount L) →ₐ[levelStepCount L] L).toRingHom
abbrev AdjointPairs (T : Fin (n + 1) → L) : IntermediateField (levelStepCount L) L := IntermediateField.adjoin (levelStepCount L) (Set.range T)

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem over_algClosure_of_over (hT : AlgebraicIndependent ℚ T) {O : ValuationSubring L} (h : FrobeniusProjectiveFiltration.Over (intPolyEval T) (X 0) O) :
    FrobeniusProjectiveFiltration.Over (hFirstCond T) (X 0) O := by
  have hq : ∀ q : ℚ, (q : L) ∈ O := fun q =>
    mem_of_unit_mul_mem4 ((discrete_of_over_var hT h).nat q.den q.den_ne_zero) (by
      rw [← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast]; exact intCast_mem _ _)
  have hk : ∀ a : levelStepCount L, (a : L) ∈ O := fun a => by
    obtain ⟨p, hp, e⟩ := (mem_algebraicClosure_iff.1 a.2).isIntegral
    exact mem_of_monic_root3 O (hp.map (algebraMap ℚ L)) (fun k => by rw [Polynomial.coeff_map]; exact hq _)
      (by rwa [Polynomial.eval_map])
  have polyExtEval : ∀ i, hFirstCond T (X i) = T i := fun i => by simp [hFirstCond]
  have hm : ∀ x, hFirstCond T x ∈ O := fun x => by
    induction x using MvPolynomial.induction_on with
    | C a => simpa [hFirstCond] using hk a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul, polyExtEval]; exact mul_mem hp (by simpa using (h (X i)).1)
  have h0 : ∀ q, O.valuation (hFirstCond T (X 0 * q)) < 1 := fun q => by
    have : O.valuation (T 0) < 1 := by simpa using (h (X 0)).2.2 dvd_rfl
    rw [map_mul, map_mul, polyExtEval]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hm q))).trans_lt this
  refine fun x => ⟨hm x, fun l => ?_, by rintro ⟨q, rfl⟩; exact h0 q⟩
  obtain ⟨q, r, rfl⟩ := split_first_variable x
  have l' : O.valuation (hFirstCond T (rename Fin.succ r)) < 1 := by
    have := O.valuation.map_sub_lt l (h0 q)
    rwa [map_add, add_sub_cancel_left] at this
  suffices r = 0 by simp [this]
  by_contra hr
  let ψ : MvPolynomial (Fin n) (levelStepCount L) →+* O :=
    ((hFirstCond T).comp (rename Fin.succ).toRingHom).codRestrict O fun _ => hm _
  have : Algebra.IsAlgebraic ℤ (levelStepCount L) := (IsFractionRing.comap_isAlgebraic_iff (K := ℚ)).2 inferInstance
  have := Ideal.under_ne_bot_of_algebraic_mem (R := MvPolynomial (Fin n) ℤ)
    (I := (IsLocalRing.maximalIdeal O).comap ψ) hr ((O.valuation_lt_one_iff _).2 l') (Algebra.IsAlgebraic.isAlgebraic r)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot this
  refine c0 (eq_zero_of_X_zero_dvd_rename ((h _).2.1 ?_))
  have e : hFirstCond T (rename Fin.succ (MvPolynomial.map (algebraMap ℤ (levelStepCount L)) c)) = intPolyEval T (rename Fin.succ c) := by
    rw [← map_rename]; exact aeval_map_algebraMap (levelStepCount L) T _
  rw [← e]
  exact (O.valuation_lt_one_iff _).1 hc

theorem good_extension_algClosure (hT : AlgebraicIndependent ℚ T) : FrobeniusProjectiveFiltration.IsSpanQuotient (AdjointPairs T) (hFirstCond T) := by
  have hj : Function.Injective (hFirstCond T) := hT.algebraicClosure
  refine ⟨hj, fun x => ⟨⟨hFirstCond T x, (IntermediateField.mem_adjoin_range_iff _ _ _).2
    ⟨x, 1, by rw [map_one, div_one]; rfl⟩⟩, rfl⟩, fun b => ?_⟩
  obtain ⟨x, y, e⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 b.2
  by_cases hy : y = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    change (b : L) * _ = _
    simp [e, hy]
  · refine ⟨x, y, hy, ?_⟩
    change (b : L) * aeval T y = aeval T x
    rw [e]
    exact div_mul_cancel₀ _ fun e' => hy (hj (Eq.trans e' (map_zero (hFirstCond T)).symm))
theorem mem_adjoinAlgClosure_of_mem_base {b : L} (h : b ∈ baseKernel T) : b ∈ AdjointPairs T :=
  (IntermediateField.adjoin_le_iff (T := (AdjointPairs T).toSubfield.toIntermediateField fun q => SubfieldClass.ratCast_mem _ q)).2
    (fun _ hx => IntermediateField.subset_adjoin (levelStepCount L) (Set.range T) hx) h
theorem isAlgebraic_algEquiv (σ : L ≃ₐ[baseKernel T] L) {a : L} (h : IsAlgebraic ℚ a) : IsAlgebraic ℚ (σ a) :=
  h.algHom (σ.restrictScalars ℚ).toAlgHom
theorem over_map_automorphism {O : ValuationSubring L} (h : FrobeniusProjectiveFiltration.Over (intPolyEval T) (X 0) O) (σ : L ≃ₐ[baseKernel T] L) :
    FrobeniusProjectiveFiltration.Over (intPolyEval T) (X 0) (bracket2 O σ) := fun x => by
  have e : σ (intPolyEval T x) = intPolyEval T x := σ.commutes ⟨_, aeval_mem _ (var_mem_adjoin T) x⟩
  have m : ∀ y, y ∈ bracket2 O σ ↔ σ y ∈ O := fun _ => Iff.rfl
  refine ⟨(m _).2 (e.symm ▸ (h x).1), Iff.trans ?_ (h x).2⟩
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, m, map_inv₀, e]

theorem change_support_weight_bound [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) (E : IntermediateField (baseKernel T) L)
    [FiniteDimensional (baseKernel T) E] {O : ValuationSubring L} (hO : FrobeniusProjectiveFiltration.Over (intPolyEval T) (X 0) O) (σ : L ≃ₐ[baseKernel T] L) :
    ∃ d : L ≃ₐ[baseKernel T] L, (∀ a, IsAlgebraic ℚ a → d a = σ a) ∧ ∀ (ι : E →ₐ[baseKernel T] L) a, d (ι a) ∈ O ↔ ι a ∈ O := by
  have := hT.isAlgebraic_field
  have : Algebra.IsAlgebraic (AdjointPairs T) L := ⟨fun x => by
    obtain ⟨p, hp, e⟩ := (Algebra.IsIntegral.isIntegral (R := baseKernel T) x)
    let f : baseKernel T →+* AdjointPairs T := (algebraMap (baseKernel T) L).codRestrict (AdjointPairs T) fun b => mem_adjoinAlgClosure_of_mem_base b.2
    exact IsIntegral.isAlgebraic ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact e⟩⟩
  let b := Module.finBasis (baseKernel T) E
  let S : Set L := Set.range fun p : (E →ₐ[baseKernel T] L) × Fin (Module.finrank (baseKernel T) E) => p.1 (b p.2)
  have : FiniteDimensional (AdjointPairs T) (IntermediateField.adjoin (AdjointPairs T) S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have mem : ∀ (ι : E →ₐ[baseKernel T] L) a, ι a ∈ IntermediateField.adjoin (AdjointPairs T) S := fun ι a => by
    rw [← b.sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ι.commutes]
    exact mul_mem ((IntermediateField.adjoin (AdjointPairs T) S).algebraMap_mem ⟨_, mem_adjoinAlgClosure_of_mem_base (b.repr a i).2⟩)
      (IntermediateField.subset_adjoin _ _ ⟨(ι, i), rfl⟩)
  obtain ⟨ι₁, h₁⟩ := exists_embedding_matching_valuations (good_extension_algClosure hT.1) X_prime (fun m hm d => by
    have := map_dvd constantCoeff d
    simp at this; exact hm this) (IntermediateField.adjoin (AdjointPairs T) S) (over_algClosure_of_over hT.1 (over_map_automorphism hO σ)) (over_algClosure_of_over hT.1 hO)
  obtain ⟨g₀, hg⟩ := exists_algEquiv_extending _ ι₁
  let σ₀ : L ≃ₐ[baseKernel T] L := AlgEquiv.ofRingEquiv (f := g₀.toRingEquiv) fun x => g₀.commutes ⟨x, mem_adjoinAlgClosure_of_mem_base x.2⟩
  refine ⟨σ₀.trans σ, fun a ha => congrArg σ (g₀.commutes
    ⟨a, (AdjointPairs T).algebraMap_mem ⟨a, mem_algebraicClosure_iff.2 ha⟩⟩), fun ι a => ?_⟩
  have := h₁ ⟨_, mem ι a⟩
  rw [← hg] at this
  exact this.symm

theorem rescaleUnit : EmbeddingValuationEquidistribution := by
  intro n L _ _ _ T hT E _ O I₀ hO hI
  classical
  have := hT.isAlgebraic_field
  let r : (E →ₐ[baseKernel T] L) → (E →ₐ[baseKernel T] L) → Prop := fun ι ι' => ∃ σ σ' : L ≃ₐ[baseKernel T] L,
    (∀ a, IsAlgebraic ℚ a → σ a = σ' a) ∧ ι = upper_companion E σ ∧ ι' = upper_companion E σ'
  have hSymm : ∀ ι ι', r ι ι' → r ι' ι := fun _ _ ⟨σ, σ', a, b, c⟩ => ⟨σ', σ, fun x h => (a x h).symm, c, b⟩
  have orbit : ∀ ι, r ι ι ∧ ∃ f : (E →ₐ[baseKernel T] L) → (E →ₐ[baseKernel T] L), Function.Injective f ∧
      (∀ ι₀ a, f ι₀ a ∈ O ↔ ι₀ a ∈ O) ∧ ∀ ι', r ι ι' ↔ ∃ ι₀ ∈ I₀, f ι₀ = ι' := fun ι => by
    obtain ⟨σ₁, h₁⟩ := exists_algEquiv_extending E ι
    have e₁ : ι = upper_companion E σ₁ := AlgHom.ext fun a => (h₁ a).symm
    obtain ⟨d, hD1, hD2⟩ := change_support_weight_bound hT E hO σ₁
    refine ⟨⟨σ₁, σ₁, fun _ _ => rfl, e₁, e₁⟩, fun ι₀ => d.toAlgHom.comp ι₀,
      fun a b h => AlgHom.ext fun x => d.injective (AlgHom.congr_fun h x), hD2, fun ι' => ⟨?_, ?_⟩⟩
    · rintro ⟨σ, σ', h, e, rfl⟩
      refine ⟨_, (hI _).2 ⟨((σ₁.trans σ.symm).trans σ').trans d.symm, fun a ha => ?_, rfl⟩, AlgHom.ext fun a => ?_⟩
      · change d.symm (σ' (σ.symm (σ₁ a))) = a
        rw [← h _ (isAlgebraic_algEquiv _ (isAlgebraic_algEquiv _ ha)), σ.apply_symm_apply, ← hD1 a ha, d.symm_apply_apply]
      · change d (d.symm (σ' (σ.symm (σ₁ a)))) = σ' a
        have : ι a = σ a := AlgHom.congr_fun e a
        rw [d.apply_symm_apply, h₁, this, σ.symm_apply_apply]
    · rintro ⟨ι₀, h₀, rfl⟩
      obtain ⟨τ, hτ, rfl⟩ := (hI _).1 h₀
      exact ⟨σ₁, τ.trans d, fun a ha => by rw [AlgEquiv.trans_apply, hτ a ha, hD1 a ha], e₁, rfl⟩
  refine ⟨fun ι => ?_, fun B hB => ?_⟩
  · obtain ⟨h, f, -, hInj32, hf⟩ := orbit ι
    obtain ⟨ι₀, h₀, rfl⟩ := (hf ι).1 h
    exact ⟨ι₀, h₀, hInj32 ι₀⟩
  · rw [← AlgHom.card (baseKernel T) E L, mul_comm _ (Fintype.card _), ← Finset.card_univ]
    refine Finset.card_mul_eq_card_mul r (fun ι _ => ?_) fun ι _ => ?_
    · obtain ⟨-, f, bounds_pull, -, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective I₀ bounds_pull]
      congr 1; ext ι'; simp [hf]
    · obtain ⟨-, f, bounds_pull, hInj32, hf⟩ := orbit ι
      rw [← Finset.card_image_of_injective (B ∩ I₀) bounds_pull]
      congr 1; ext ι'
      simp only [Finset.mem_bipartiteBelow, Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨h, h'⟩
        obtain ⟨ι₀, h₀, rfl⟩ := (hf ι').1 (hSymm _ _ h')
        exact ⟨ι₀, ⟨hB _ h _ (hInj32 ι₀), h₀⟩, rfl⟩
      · rintro ⟨ι₀, ⟨h, h₀⟩, rfl⟩
        exact ⟨hB _ h _ fun a => (hInj32 ι₀ a).symm, hSymm _ _ ((hf _).2 ⟨ι₀, h₀, rfl⟩)⟩

end Siegel2.uniformHeightOrSubspace.pairedRowProduct
