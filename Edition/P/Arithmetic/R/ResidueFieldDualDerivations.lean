/- Reading edition
Shows that derivations preserving a discrete valuation ring and killing the uniformizer
descend to the residue field, yielding a model with dual derivations and transcendence
degree there.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace residue_field_dual_derivations

open ArithmeticCore.V.SchemeSetting2

theorem span_d_transcendence_basis_eq_top {L κ ι : Type} [Field L] [Field κ] [Algebra L κ] [CharZero κ]
    {x : ι → κ} (hx : IsTranscendenceBasis L x) :
    Submodule.span κ (Set.range fun i => KaehlerDifferential.D L κ (x i)) = ⊤ := by
  set F := IntermediateField.adjoin L (Set.range x)
  have : Algebra.IsAlgebraic F κ := hx.isAlgebraic_field
  have : Algebra.IsSeparable F κ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyUnramified F κ := Algebra.FormallyUnramified.of_isSeparable F κ
  set S := Submodule.span κ (Set.range fun i => KaehlerDifferential.D L κ (x i))
  have hF : ∀ f : κ, f ∈ F → KaehlerDifferential.D L κ f ∈ S := by
    intro f hf
    induction hf using IntermediateField.adjoin_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
    | algebraMap r => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | inv a _ ha => rw [Derivation.leibniz_inv]; exact S.smul_mem _ ha
    | mul a b _ _ ha hb =>
      rw [Derivation.leibniz]; exact add_mem (S.smul_mem _ hb) (S.smul_mem _ ha)
  rw [eq_top_iff]
  rintro ω -
  have hk : ω ∈ LinearMap.ker (KaehlerDifferential.map L F κ κ) := by
    rw [LinearMap.mem_ker]; exact Subsingleton.elim _ _
  rw [← KaehlerDifferential.range_mapBaseChange] at hk
  obtain ⟨t, rfl⟩ := hk
  induction t using TensorProduct.inductionOn with
  | tmul b m =>
    rw [KaehlerDifferential.mapBaseChange_tmul]
    apply S.smul_mem
    have hm : m ∈ Submodule.span F (Set.range (KaehlerDifferential.D L F)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    induction hm using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := hy
      rw [KaehlerDifferential.map_D]; exact hF _ f.2
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c y _ h =>
      rw [map_smul, ← algebraMap_smul κ c]; exact S.smul_mem _ h
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

end residue_field_dual_derivations

namespace residue_field_dual_derivations

open ArithmeticCore.V.SchemeSetting2

theorem lift_differential_sum_eq_coeff {L κ : Type} [Field L] [Field κ] [Algebra L κ] {n : ℕ}
    (D' : Fin n → Derivation L κ κ) (s : Fin n → κ)
    (hD : ∀ a b, D' a (s b) = if a = b then 1 else 0)
    (g : Fin n → κ) (b : Fin n) :
    (D' b).liftKaehlerDifferential (∑ a, g a • KaehlerDifferential.D L κ (s a)) = g b := by
  simp [map_sum, Derivation.liftKaehlerDifferential_comp_D, hD]

theorem trdeg_and_dual_of_dual_coordinates {L κ : Type} [Field L] [Field κ] [Algebra L κ] [CharZero κ] {n : ℕ}
    (D' : Fin n → Derivation L κ κ) (s : Fin n → κ)
    (hD : ∀ a b, D' a (s b) = if a = b then 1 else 0)
    (hNotIndep5 : ∀ y : Fin (n + 1) → κ, ¬ AlgebraicIndependent L y) :
    HasTrdeg2 L κ n ∧ IsDualDifferentialBasis D' s := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' L κ
  have hSpanEq2 := span_d_transcendence_basis_eq_top hx
  have hli : LinearIndependent κ fun a => KaehlerDifferential.D L κ (s a) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have := lift_differential_sum_eq_coeff D' s hD g b
    rw [hg, map_zero] at this
    exact this.symm
  have hfin : Finite ι := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    let e : Fin (n + 1) ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
    exact hNotIndep5 _ (hx.1.comp _ e.injective)
  have := Fintype.ofFinite ι
  have hcard : Fintype.card ι ≤ n := by
    by_contra h
    push Not at h
    have hinj : Function.Injective ((Fintype.equivFin ι).symm ∘ Fin.castLE h) :=
      (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective h)
    exact hNotIndep5 _ (hx.1.comp _ hinj)
  have hfr : Module.finrank κ Ω[κ⁄L] ≤ Fintype.card ι := by
    have := finrank_range_le_card (R := κ) (b := fun i => KaehlerDifferential.D L κ (x i))
    rwa [Set.finrank, hSpanEq2, finrank_top] at this
  have : Module.Finite κ Ω[κ⁄L] := by
    rw [Module.finite_def, ← hSpanEq2]
    exact Submodule.fg_span (Set.finite_range _)
  have hn := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hn
  have hValPiLt := hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin]; omega)
  refine ⟨⟨x ∘ (Fintype.equivFinOfCardEq (by omega : Fintype.card ι = n)).symm,
    hx.comp_equiv _⟩, hD, fun w => ?_⟩
  have hw : KaehlerDifferential.D L κ w ∈
      Submodule.span κ (Set.range fun a => KaehlerDifferential.D L κ (s a)) := by
    rw [hValPiLt]; trivial
  obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun κ |>.mp hw
  have hcb : ∀ b, c b = D' b w := by
    intro b
    have := lift_differential_sum_eq_coeff D' s hD c b
    rw [hc, Derivation.liftKaehlerDifferential_comp_D] at this
    exact this.symm
  rw [← hc]
  simp only [hcb]

end residue_field_dual_derivations

namespace residue_field_dual_derivations

open IsLocalRing

section WedgeDerivativeIntegralityOfClosedness

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)

def lift (x : IsLocalRing.ResidueField O) : O := Function.surjInv residue_surjective x

theorem residue_lift (x : IsLocalRing.ResidueField O) : residue O (lift O x) = x :=
  Function.surjInv_eq residue_surjective x

theorem residue_eq_zero_iff_valuation_lt_one9 (w : O) : residue O w = 0 ↔ O.valuation (w : K) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem valuation_derivation_lt_one (derivK : Derivation L K K) (hO : ∀ w ∈ O, derivK w ∈ O) {π : K}
    (hπ : IsUniformizer3 O π) (h0 : derivK π = 0) (w : K) (hWitness : O.valuation w < 1) :
    O.valuation (derivK w) < 1 := by
  have hPiNeZero2 : O.valuation π < 1 := (hπ.2 π).2 le_rfl
  have hResidueMem : O.valuation π ≠ 0 := by simpa using hπ.1
  have hu : w / π ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ ((hπ.2 w).1 hWitness) zero_le
  have hw' : w = π * (w / π) := by field_simp [hπ.1]
  rw [hw', Derivation.leibniz, h0, smul_zero, add_zero, smul_eq_mul, map_mul]
  exact lt_of_le_of_lt
    (mul_le_of_le_one_right' ((ValuationSubring.valuation_le_one_iff _ _).2 (hO _ hu))) hPiNeZero2

variable (derivK : Derivation L K K) (hO : ∀ w ∈ O, derivK w ∈ O)
  (hm : ∀ w ∈ O, O.valuation w < 1 → O.valuation (derivK w) < 1)

include hm in
theorem residue_derivation_well_defined {w w' : O} (h : residue O w = residue O w') :
    residue O ⟨derivK w, hO _ w.2⟩ = residue O ⟨derivK w', hO _ w'.2⟩ := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff_valuation_lt_one9] at h ⊢
  have := hm _ (w - w').2 h
  simpa [map_sub] using this

def residueDerivationFun (x : IsLocalRing.ResidueField O) : IsLocalRing.ResidueField O :=
  residue O ⟨derivK (lift O x), hO _ (lift O x).2⟩

include hm in
theorem residue_derivation_fun_residue (w : O) : residueDerivationFun O derivK hO (residue O w) = residue O ⟨derivK w, hO _ w.2⟩ :=
  residue_derivation_well_defined O derivK hO hm (residue_lift O _)

variable [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

def residueFieldDerivation : Derivation L (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) where
  toFun := residueDerivationFun O derivK hO
  map_add' x y := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    rw [← map_add, residue_derivation_fun_residue O derivK hO hm, residue_derivation_fun_residue O derivK hO hm,
      residue_derivation_fun_residue O derivK hO hm, ← map_add]
    congr 1; ext; simp
  map_smul' c x := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    rw [Algebra.smul_def, halg, ← map_mul, residue_derivation_fun_residue O derivK hO hm,
      residue_derivation_fun_residue O derivK hO hm, RingHom.id_apply, Algebra.smul_def, halg, ← map_mul]
    congr 1; ext
    simp [Derivation.leibniz, Derivation.map_algebraMap]
  map_one_eq_zero' := by
    change residueDerivationFun O derivK hO 1 = 0
    rw [← map_one (residue O), residue_derivation_fun_residue O derivK hO hm]
    have h1 : (⟨derivK ((1 : O) : K), hO _ (1 : O).2⟩ : O) = 0 := Subtype.ext (by simp)
    rw [h1, map_zero]
  leibniz' x y := by
    obtain ⟨a, rfl⟩ := residue_surjective x
    obtain ⟨b, rfl⟩ := residue_surjective y
    change residueDerivationFun O derivK hO _ = _ • residueDerivationFun O derivK hO _ + _ • residueDerivationFun O derivK hO _
    rw [← map_mul, residue_derivation_fun_residue O derivK hO hm, residue_derivation_fun_residue O derivK hO hm,
      residue_derivation_fun_residue O derivK hO hm, smul_eq_mul, smul_eq_mul, ← map_mul, ← map_mul, ← map_add]
    congr 1; ext
    simp [Derivation.leibniz]

theorem residue_derivation_apply (w : O) :
    residueFieldDerivation O derivK hO hm hL halg (residue O w) = residue O ⟨derivK w, hO _ w.2⟩ :=
  residue_derivation_fun_residue O derivK hO hm w

end WedgeDerivativeIntegralityOfClosedness

end residue_field_dual_derivations

namespace residue_field_dual_derivations

open IsLocalRing ArithmeticCore.V.SchemeSetting2

section Model

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
  [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

include halg in
theorem residue_field_has_model (X : ImportedModel L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chart2 b))
    (hOEq4 : (O : Set K) = X.localRing2 b q) : Nonempty (ImportedModel L (IsLocalRing.ResidueField O)) := by
  classical
  have hsub : ∀ a ∈ X.chart2 b, a ∈ O := fun a ha => by
    rw [← SetLike.mem_coe, hOEq4]; exact mem_local_ring_of_mem_chart q ha
  let c : Fin (X.M + 1) → IsLocalRing.ResidueField O := fun j =>
    residue O ⟨X.x j / X.x b, hsub _ (coord_ratio_mem_chart X b j)⟩
  let x' : Fin (X.M + 1 + 1) → IsLocalRing.ResidueField O :=
    Fin.cons 1 fun j => if c j = 0 then 1 else c j
  set E := IntermediateField.adjoin L (Set.range x')
  have hc : ∀ j, c j ∈ E := by
    intro j
    by_cases h : c j = 0
    · rw [h]; exact zero_mem E
    · have : x' j.succ = c j := by simp [x', h]
      rw [← this]; exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
  have hSMem : ∀ a (ha : a ∈ X.chart2 b), residue O ⟨a, hsub a ha⟩ ∈ E := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      exact hc j
    | algebraMap r =>
      have := halg r
      rw [← this]; exact IntermediateField.algebraMap_mem E r
    | add y w hy hw h1 h2 =>
      have : (⟨y + w, hsub _ (add_mem hy hw)⟩ : O) = ⟨y, hsub _ hy⟩ + ⟨w, hsub _ hw⟩ := rfl
      rw [this, map_add]; exact add_mem h1 h2
    | mul y w hy hw h1 h2 =>
      have : (⟨y * w, hsub _ (mul_mem hy hw)⟩ : O) = ⟨y, hsub _ hy⟩ * ⟨w, hsub _ hw⟩ := rfl
      rw [this, map_mul]; exact mul_mem h1 h2
  refine ⟨{ M := X.M + 1, x := x', x_zero := rfl, x_ne := ?_, coordinatesGenerateField := ?_ }⟩
  · intro j
    refine Fin.cases one_ne_zero (fun j => ?_) j
    by_cases h : c j = 0 <;> simp [x', h]
  · rw [eq_top_iff]
    intro y _
    obtain ⟨w, rfl⟩ := residue_surjective y
    have hw : (w : K) ∈ X.localRing2 b q := by rw [← hOEq4]; exact w.2
    obtain ⟨s, hs, hResidueNeZero⟩ := hw
    have hs0 : (s : K) ≠ 0 := ne_zero_of_notMem hs
    have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hOEq4]; exact inv_mem_local_ring_of_not_mem_prime hs
    have hunit : residue O ⟨s, hsub _ s.2⟩ * residue O ⟨(s : K)⁻¹, hsi⟩ = 1 := by
      rw [← map_mul, ← map_one (residue O)]
      congr 1; ext; simp [hs0]
    have hResidueEq : residue O ⟨s, hsub _ s.2⟩ ≠ 0 := left_ne_zero_of_mul_eq_one hunit
    have hUnif : residue O w = residue O ⟨(s : K) * w, hsub _ hResidueNeZero⟩ / residue O ⟨s, hsub _ s.2⟩ := by
      rw [eq_div_iff hResidueEq, mul_comm, ← map_mul]
      rfl
    rw [hUnif]
    exact div_mem (hSMem _ hResidueNeZero) (hSMem _ s.2)

end Model

end residue_field_dual_derivations

namespace residue_field_dual_derivations

open IsLocalRing ArithmeticCore.V.SchemeSetting2

section Eval

variable {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
  [Algebra L (IsLocalRing.ResidueField O)] (hL : ∀ a : L, algebraMap L K a ∈ O)
  (halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residue O ⟨algebraMap L K a, hL a⟩)

omit [Algebra L (IsLocalRing.ResidueField O)] in
include hL in
theorem aeval_mem_valuation_subring19 {m : ℕ} (y : Fin m → O) (Q : MvPolynomial (Fin m) L) :
    MvPolynomial.aeval (fun j => (y j : K)) Q ∈ O := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact hL a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (y j).2

include halg in
theorem residue_aeval2 {m : ℕ} (y : Fin m → O) (Q : MvPolynomial (Fin m) L) :
    residue O ⟨MvPolynomial.aeval (fun j => (y j : K)) Q, aeval_mem_valuation_subring19 O hL y Q⟩ =
      MvPolynomial.aeval (fun j => residue O (y j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (MvPolynomial.C a), aeval_mem_valuation_subring19 O hL y _⟩ : O) =
        ⟨algebraMap L K a, hL a⟩ := Subtype.ext (MvPolynomial.aeval_C _ _)
    rw [this, ← halg, MvPolynomial.aeval_C]
  | add p q hp hq =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (p + q), aeval_mem_valuation_subring19 O hL y _⟩ : O) =
        ⟨_, aeval_mem_valuation_subring19 O hL y p⟩ + ⟨_, aeval_mem_valuation_subring19 O hL y q⟩ := Subtype.ext (map_add _ _ _)
    rw [this, map_add, hp, hq, map_add]
  | mul_X p j hp =>
    have : (⟨MvPolynomial.aeval (fun j => (y j : K)) (p * MvPolynomial.X j), aeval_mem_valuation_subring19 O hL y _⟩ :
        O) = ⟨_, aeval_mem_valuation_subring19 O hL y p⟩ * y j := Subtype.ext (by simp)
    rw [this, map_mul, hp, map_mul, MvPolynomial.aeval_X]

end Eval

end residue_field_dual_derivations

theorem residue_field_dual_derivations : residueDualDerivationStep := by
  intro discrete dependent L K _ _ _ _ X n O D z i hD hIndep hprime hDualBasis hunif
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := (discrete L K X O hprime).1
  let alg : Algebra L (IsLocalRing.ResidueField O) :=
    ((IsLocalRing.residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a =
      IsLocalRing.residue O ⟨algebraMap L K a, hL a⟩ := fun _ => rfl
  have : CharZero (IsLocalRing.ResidueField O) :=
    charZero_of_injective_algebraMap (algebraMap L (IsLocalRing.ResidueField O)).injective
  have h0 : ∀ a : Fin n, D (i.succAbove a) (z i) = 0 := fun a => by
    rw [hDualBasis.1]; simp [Fin.succAbove_ne]
  have hm : ∀ a : Fin n, ∀ w ∈ O, O.valuation w < 1 → O.valuation (D (i.succAbove a) w) < 1 :=
    fun a w _ hWitness => residue_field_dual_derivations.valuation_derivation_lt_one O _ (hD _) hunif (h0 a) w hWitness
  let D' : Fin n → Derivation L (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O) :=
    fun a => residue_field_dual_derivations.residueFieldDerivation O (D (i.succAbove a)) (hD _) (hm a) hL halg
  have hD' : ∀ a (w : O), D' a (IsLocalRing.residue O w) =
      IsLocalRing.residue O ⟨D (i.succAbove a) w, hD _ _ w.2⟩ := fun a w =>
    residue_field_dual_derivations.residue_derivation_apply O _ (hD _) (hm a) hL halg w
  have hDualSpec : ∀ a b, D' a (IsLocalRing.residue O (z (i.succAbove b))) = if a = b then 1 else 0 := by
    intro a b
    rw [hD']
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [← map_one (IsLocalRing.residue O)]
      congr 1; ext; simp [hDualBasis.1]
    · simp only [hab, ↓reduceIte]
      rw [← map_zero (IsLocalRing.residue O)]
      congr 1; ext
      simp [hDualBasis.1, (Fin.succAbove_right_injective (p := i)).ne hab]
  have hNotIndep5 : ∀ y : Fin (n + 1) → IsLocalRing.ResidueField O, ¬ AlgebraicIndependent L y := by
    intro y hy
    obtain ⟨P, j, hP, hP'⟩ := dependent L K (n + 1) O
      (fun j => (residue_field_dual_derivations.lift O (y j) : K))
      hIndep hprime.1 hL (fun j => (residue_field_dual_derivations.lift O (y j)).2)
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hP'
    have hDegreeLe2 := residue_field_dual_derivations.residue_aeval2 O hL halg
      (fun j => residue_field_dual_derivations.lift O (y j)) P
    have hz : IsLocalRing.residue O ⟨_, residue_field_dual_derivations.aeval_mem_valuation_subring19 O hL
        (fun j => residue_field_dual_derivations.lift O (y j)) P⟩ = 0 :=
      (residue_field_dual_derivations.residue_eq_zero_iff_valuation_lt_one9 O _).2 hP
    simp only [residue_field_dual_derivations.residue_lift] at hDegreeLe2
    rw [hz] at hDegreeLe2
    exact hP0 (hy (by rw [map_zero]; exact hDegreeLe2.symm))
  obtain ⟨hDepthPos, tensorBasis⟩ := residue_field_dual_derivations.trdeg_and_dual_of_dual_coordinates D'
    (fun a => IsLocalRing.residue O (z (i.succAbove a))) hDualSpec hNotIndep5
  obtain ⟨b, q, hOEq4⟩ := hprime.2
  exact ⟨IsLocalRing.ResidueField O, inferInstance, alg, IsLocalRing.residue O, D',
    IsLocalRing.residue_surjective, residue_field_dual_derivations.residue_eq_zero_iff_valuation_lt_one9 O, fun _ _ => rfl,
    residue_field_dual_derivations.residue_field_has_model O hL halg X b q hOEq4, hDepthPos, tensorBasis, hD'⟩

end ArithmeticCore.imports
