/- Reading edition
Shows s⁶ − 1 is a uniformizer at suitable valuation rings and that scaled pluriforms in ds
are regular there and at infinity, combining these to bound an order invariant by two.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace sextic_pluriform_bound

open Polynomial

variable {L E : Type} [Field L] [Field E] [Algebra L E]

theorem aeval_mem_valuation_subring18 (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) {s : E}
    (hs : s ∈ D) (f : L[X]) : aeval s f ∈ D := by
  induction f using Polynomial.induction_on with
  | C a => simpa using hL a
  | add p q hp hq => simpa using D.add_mem _ _ hp hq
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    exact D.mul_mem _ _ h hs

theorem isUniformizer_sextic [CharZero L] (s : E) (hs : Transcendental L s)
    (hE : ∀ x : E, ∃ r q : L[X], x = aeval s r / aeval s q)
    (D : ValuationSubring E) (hL : ∀ a : L, algebraMap L E a ∈ D) (hsMem21 : s ∈ D)
    (hT : D.valuation (s ^ 6 - 1) < 1) : IsUniformizer3 D (s ^ 6 - 1) := by
  have hTranscendental8 : ∀ f : L[X], f ≠ 0 → aeval s f ≠ 0 := fun f hf h0 => hs ⟨f, hf, h0⟩
  have hle : ∀ f : L[X], D.valuation (aeval s f) ≤ 1 :=
    fun f => (D.valuation_le_one_iff _).2 (aeval_mem_valuation_subring18 D hL hsMem21 f)
  set T : L[X] := X ^ 6 - C 1 with hTDef
  have hTs : aeval s T = s ^ 6 - 1 := by simp [hTDef]
  have hTNe7 : T ≠ 0 := fun h => hTranscendental8 _ (X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1)
    (by rw [← hTDef, h, map_zero])
  rw [← hTs] at hT ⊢
  obtain ⟨P, hirr, hPDvd, hP⟩ : ∃ P : L[X], Irreducible P ∧ P ∣ T ∧ D.valuation (aeval s P) < 1 := by
    refine WfDvdMonoid.induction_on_irreducible (motive := fun a : L[X] => a ≠ 0 →
      D.valuation (aeval s a) < 1 → ∃ P : L[X], Irreducible P ∧ P ∣ a ∧
        D.valuation (aeval s P) < 1) T (fun h => absurd rfl h) ?_ ?_ hTNe7 hT
    · intro u hu _ hlt
      obtain ⟨w, hw⟩ := hu.exists_right_inv
      have h1 : D.valuation (aeval s u) * D.valuation (aeval s w) = 1 := by
        rw [← map_mul, ← map_mul, hw, map_one, map_one]
      exfalso
      have := mul_le_of_le_one_right (zero_le (a := D.valuation (aeval s u))) (hle w)
      rw [h1] at this
      exact absurd (lt_of_le_of_lt this hlt) (lt_irrefl _)
    · intro a i ha hi ih _ hlt
      by_cases hiv : D.valuation (aeval s i) < 1
      · exact ⟨i, hi, dvd_mul_right i a, hiv⟩
      · have h1 : D.valuation (aeval s i) = 1 := le_antisymm (hle i) (not_lt.1 hiv)
        rw [map_mul, map_mul, h1, one_mul] at hlt
        obtain ⟨P, hP1, hP2, hPLt⟩ := ih ha hlt
        exact ⟨P, hP1, dvd_mul_of_dvd_right hP2 i, hPLt⟩
  have hDvd : ∀ f : L[X], D.valuation (aeval s f) < 1 → P ∣ f := by
    intro f hf
    by_contra hnd
    obtain ⟨a, b, hab⟩ := (hirr.coprime_iff_not_dvd).2 hnd
    have h1 : D.valuation (aeval s (a * P + b * f)) < 1 := by
      rw [map_add]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle a)) hP
      · rw [map_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hle b)) hf
    rw [hab, map_one, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨Q, hQ⟩ := hPDvd
  have hsq : Squarefree T :=
    (separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
  have hValOne : D.valuation (aeval s Q) = 1 := by
    refine le_antisymm (hle Q) (not_lt.1 fun hlt => hirr.not_isUnit (hsq P ?_))
    obtain ⟨R, hR⟩ := hDvd Q hlt
    exact ⟨R, by rw [hQ, hR, mul_assoc]⟩
  set γ := D.valuation (aeval s P) with hγ
  have hValEvalT : D.valuation (aeval s T) = γ := by rw [hQ, map_mul, map_mul, hValOne, mul_one]
  have hGammaPos : 0 < γ := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (hTranscendental8 P hirr.ne_zero))
  have hfac : ∀ f : L[X], f ≠ 0 → ∃ k : ℕ, D.valuation (aeval s f) = γ ^ k := by
    intro f hf
    obtain ⟨k, f', hnd, rfl⟩ := WfDvdMonoid.max_power_factor hf hirr
    refine ⟨k, ?_⟩
    have h1 : D.valuation (aeval s f') = 1 :=
      le_antisymm (hle f') (not_lt.1 fun hlt => hnd (hDvd f' hlt))
    rw [map_mul, map_mul, h1, mul_one, map_pow, map_pow]
  refine ⟨hTranscendental8 T hTNe7, fun x => ⟨fun hx => ?_, fun hx => lt_of_le_of_lt hx hT⟩⟩
  rw [hValEvalT]
  by_cases hx0 : x = 0
  · rw [hx0, map_zero]
    exact zero_le
  obtain ⟨r, q, hrq⟩ := hE x
  have hq : q ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, div_zero])
  have hr : r ≠ 0 := by
    rintro rfl
    exact hx0 (by rw [hrq, map_zero, zero_div])
  have hmul : x * aeval s q = aeval s r := by rw [hrq, div_mul_cancel₀ _ (hTranscendental8 q hq)]
  obtain ⟨tensor, hkBound⟩ := hfac r hr
  obtain ⟨castKilling, hkEq⟩ := hfac q hq
  have hValEq46 : D.valuation x * γ ^ castKilling = γ ^ tensor := by rw [← hkEq, ← hkBound, ← map_mul, hmul]
  have hGammaLt : γ < 1 := hP
  have hpos : 0 < γ ^ castKilling := pow_pos hGammaPos castKilling
  have hk : castKilling + 1 ≤ tensor := by
    by_contra hlt
    have h1 : γ ^ castKilling ≤ γ ^ tensor :=
      (pow_le_pow_iff_right_of_lt_one₀ hGammaPos hGammaLt).2 (by omega)
    have h2 : γ ^ tensor < 1 * γ ^ castKilling := by
      rw [← hValEq46]
      exact (mul_lt_mul_iff_left₀ hpos).2 hx
    rw [one_mul] at h2
    exact absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)
  have h3 : γ ^ tensor ≤ γ ^ (castKilling + 1) := (pow_le_pow_iff_right_of_lt_one₀ hGammaPos hGammaLt).2 hk
  rw [← hValEq46, pow_succ, mul_comm (γ ^ castKilling) γ] at h3
  exact (mul_le_mul_iff_left₀ hpos).1 h3


theorem is_regular_on_smul_tensor_square {D : ValuationSubring E} {c z : E} (hc : c ∈ D) (hz : z ∈ D) :
    IsRegularOn2 L 1 2 (D : Set E)
      (c • (PiTensorProduct.tprod E fun _ : Fin 2 => wedgeD2 L 1 ![z] : PluriForm2 L E 1 2)) :=
  ⟨1, fun _ => c, fun _ _ => ![z], fun _ => hc, fun _ _ j => by fin_cases j; exact hz, by simp⟩

theorem inv_sextic_mul_pow_four {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ ^ 2 * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp

theorem mul_inv_sextic_mul_pow_four {t : E} (ht : t ≠ 0) (hT : t ^ 6 - 1 ≠ 0) :
    t * (t ^ 6 - 1)⁻¹ * t ^ 4 = t⁻¹ * (1 - t⁻¹ ^ 6)⁻¹ := by
  have h : 1 - t⁻¹ ^ 6 = (t ^ 6 - 1) * t⁻¹ ^ 6 := by field_simp
  rw [h]
  field_simp


variable (L) in
def differentialTensorSquare (s : E) : PluriForm2 L E 1 2 := PiTensorProduct.tprod E fun _ : Fin 2 => wedgeD2 L 1 ![s]

def coeff (s : E) : Fin 2 → E := ![(s ^ 6 - 1)⁻¹, s * (s ^ 6 - 1)⁻¹]

theorem regular_scaled_form {D : ValuationSubring E} {s : E} (hs : s ∈ D) (hTNe7 : s ^ 6 - 1 ≠ 0)
    (i : Fin 2) : IsRegularOn2 L 1 2 (D : Set E) ((s ^ 6 - 1) ^ 1 • (coeff s i • differentialTensorSquare L s)) := by
  have hmem : (s ^ 6 - 1) ^ 1 * coeff s i ∈ D := by
    fin_cases i
    · simp [coeff, mul_inv_cancel₀ hTNe7]
    · have : (s ^ 6 - 1) * (s * (s ^ 6 - 1)⁻¹) = s := by field_simp
      simpa [coeff, this] using hs
  rw [smul_smul]
  exact is_regular_on_smul_tensor_square hmem hs

theorem regular_form_of_inv_mem {D : ValuationSubring E} {s π : E} (hs : s ∈ D) (hInvTLe : (s ^ 6 - 1)⁻¹ ∈ D)
    (i : Fin 2) : IsRegularOn2 L 1 2 (D : Set E) (π ^ 0 • (coeff s i • differentialTensorSquare L s)) := by
  have hmem : π ^ 0 * coeff s i ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · simpa [coeff] using hInvTLe
    · simpa [coeff] using mul_mem hs hInvTLe
  rw [smul_smul]
  exact is_regular_on_smul_tensor_square hmem hs

theorem tripleForm_inv (s : E) : differentialTensorSquare L s = s ^ 4 • differentialTensorSquare L s⁻¹ := by
  have hd : KaehlerDifferential.D L E s = (-s ^ 2) • KaehlerDifferential.D L E s⁻¹ := by
    have := Derivation.leibniz_inv (KaehlerDifferential.D L E) s⁻¹
    simpa only [inv_inv] using this
  have hSymm : wedgeD2 L 1 ![s] = (-s ^ 2) • wedgeD2 L 1 ![s⁻¹] := by
    have hf : (fun i : Fin 1 => KaehlerDifferential.D L E (![s] i)) =
        fun i => (fun _ => -s ^ 2) i • KaehlerDifferential.D L E (![s⁻¹] i) := by
      funext i
      fin_cases i
      exact hd
    unfold wedgeD2
    rw [hf, AlternatingMap.map_smul_univ]
    simp
  unfold differentialTensorSquare
  rw [hSymm, MultilinearMap.map_smul_univ (PiTensorProduct.tprod E) (fun _ => -s ^ 2)
    (fun _ : Fin 2 => wedgeD2 L 1 ![s⁻¹])]
  congr 1
  simp
  ring

theorem regular_form_at_infinity {D : ValuationSubring E} {s π : E} (hs0 : s ≠ 0) (hTNe7 : s ^ 6 - 1 ≠ 0)
    (hs : s⁻¹ ∈ D) (hs1 : D.valuation s⁻¹ < 1) (i : Fin 2) :
    IsRegularOn2 L 1 2 (D : Set E) (π ^ 0 • (coeff s i • differentialTensorSquare L s)) := by
  have h1s : (1 - s⁻¹ ^ 6)⁻¹ ∈ D := by
    refine (D.valuation_le_one_iff _).1 ?_
    rw [map_inv₀, Valuation.map_one_sub_of_lt _ (by
      rw [map_pow]; exact pow_lt_one₀ zero_le hs1 (by norm_num)), inv_one]
  have hmem : π ^ 0 * coeff s i * s ^ 4 ∈ D := by
    rw [pow_zero, one_mul]
    fin_cases i
    · have h := inv_sextic_mul_pow_four hs0 hTNe7
      simp only [coeff, Fin.zero_eta, Matrix.cons_val_zero] at h ⊢
      rw [h]
      exact mul_mem (pow_mem hs 2) h1s
    · have h := mul_inv_sextic_mul_pow_four hs0 hTNe7
      simp only [coeff, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h ⊢
      rw [h]
      exact mul_mem hs h1s
  rw [tripleForm_inv, smul_smul, smul_smul]
  exact is_regular_on_smul_tensor_square hmem hs

theorem two_le_multiplicity_of_sextic_ramification {K : Type} [Field K] [Algebra L K] (hLocal58 : ModelDivisorHasUniformizerAndConstants) {t : K}
    (hyp : ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) →
      O.valuation (t ^ 6 - 1) < 1 →
        ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2)
    {F : IntermediateField L K} (X : ImportedModel L K) (D : ValuationSubring F) {t' : F}
    (hMapTPrime : algebraMap F K t' = t) (hU : IsUniformizer3 D (t' ^ 6 - 1)) :
    2 ≤ ramifiedWeight X 1 F D := by
  refine le_iInf fun O => le_iInf fun e => le_iInf fun hO2 => ?_
  obtain ⟨hO, hcomap, π', u, hπ', hu, he⟩ := hO2
  have hDiscr2 := (hLocal58 L K X O hO).1
  have hT := hU.valuation_lt_one
  have hValEq : D.valuation (t' ^ 6 - 1) = D.valuation u := hU.eq hu
  rw [← hcomap] at hValEq hT
  have hTK : algebraMap F K (t' ^ 6 - 1) = t ^ 6 - 1 := by
    rw [map_sub, map_pow, map_one, hMapTPrime]
  have h1 := (comap_valuation_le_iff7 (algebraMap F K) O _ _).1 hValEq.le
  have h2 := (comap_valuation_le_iff7 (algebraMap F K) O _ _).1 hValEq.ge
  rw [hTK] at h1 h2
  have hValLt : O.valuation (t ^ 6 - 1) < 1 := by
    have := (comap_valuation_lt_one_iff5 (algebraMap F K) O _).1 hT
    rwa [hTK] at this
  obtain ⟨ξ, hξ, hXiLt⟩ := hyp O hDiscr2 hValLt
  have hValXiLe : O.valuation ξ ≤ O.valuation π' := (hπ'.2 ξ).1 hξ
  have hpos : 0 < O.valuation π' := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hπ'.1)
  have hValEq46 : O.valuation (u : K) = O.valuation (t ^ 6 - 1) := le_antisymm h2 h1
  have hle : O.valuation π' ^ e ≤ O.valuation π' ^ 2 := by
    rw [← he, hValEq46]
    exact hXiLt.trans (pow_le_pow_left₀ zero_le hValXiLe 2)
  have hTwoLeE : 2 ≤ e := (pow_le_pow_iff_right_of_lt_one₀ hpos hπ'.valuation_lt_one).1 hle
  simp only [Pi.one_apply, mul_one]
  exact_mod_cast hTwoLeE

end sextic_pluriform_bound

theorem sextic_pluriform_bound : SexticCriterionStep := by
  intro hDiscr hLocal58 L K _ _ _ _ t ht hyp
  set E := IntermediateField.adjoin L {t} with hEEq
  obtain ⟨t', hTCoe⟩ : ∃ t' : E, (t' : K) = t :=
    ⟨⟨t, IntermediateField.mem_adjoin_simple_self L t⟩, rfl⟩
  have hMapTPrime : algebraMap E K t' = t := hTCoe
  have ht' : Transcendental L t' := by
    rw [← hMapTPrime] at ht
    exact (transcendental_algebraMap_iff (algebraMap E K).injective).1 ht
  have hTNe : t' ≠ 0 := ht'.ne_zero
  have hTNe7 : t' ^ 6 - 1 ≠ 0 := fun h => ht' ⟨Polynomial.X ^ 6 - Polynomial.C 1,
    Polynomial.X_pow_sub_C_ne_zero (by norm_num : 0 < 6) 1, by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, map_one]; exact h⟩
  have hE : ∀ x : E, ∃ r q : Polynomial L,
      x = Polynomial.aeval t' r / Polynomial.aeval t' q := by
    intro x
    obtain ⟨r, q, h⟩ := (IntermediateField.mem_adjoin_simple_iff L (x : K)).1 x.2
    refine ⟨r, q, (algebraMap E K).injective ?_⟩
    rw [map_div₀, ← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_algebraMap_apply, hMapTPrime]
    exact h
  have hind : AlgebraicIndependent L ![t'] := algebraicIndependent_unique_type_iff.2 ht'
  have hAevalMem : ∀ (S : Subalgebra L E), t' ∈ S → ∀ f : Polynomial L, Polynomial.aeval t' f ∈ S :=
    fun S hS f => Algebra.adjoin_le (Set.singleton_subset_iff.2 hS)
      (Polynomial.aeval_mem_adjoin_singleton L t')
  have htop : IntermediateField.adjoin L (Set.range ![(1 : E), t']) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨r, q, rfl⟩ := hE y
    have hmem : t' ∈ IntermediateField.adjoin L (Set.range ![(1 : E), t']) :=
      IntermediateField.subset_adjoin L _ ⟨1, rfl⟩
    exact div_mem (hAevalMem _ hmem r) (hAevalMem _ hmem q)
  have hBasis : IsTranscendenceBasis L ![t'] := by
    refine (AlgebraicIndependent.isTranscendenceBasis_iff_isAlgebraic hind).2 ⟨fun y => ?_⟩
    obtain ⟨r, q, rfl⟩ := hE y
    have h : ∀ f : Polynomial L,
        IsAlgebraic (Algebra.adjoin L (Set.range ![t'])) (Polynomial.aeval t' f) := fun f =>
      isAlgebraic_algebraMap (⟨_, hAevalMem _ (show t' ∈ Algebra.adjoin L (Set.range ![t']) from
        Algebra.subset_adjoin ⟨0, rfl⟩) f⟩ :
        Algebra.adjoin L (Set.range ![t']))
    rw [div_eq_mul_inv]
    exact (h r).mul (h q).inv
  obtain ⟨h1, -, h3⟩ := hDiscr L E 1
  obtain ⟨placeDividesInt, hSpecial⟩ := h1 ![t'] hind
  obtain ⟨ev, hTranscendental8⟩ := h3 2 placeDividesInt
  have hEvOne : ev (sextic_pluriform_bound.differentialTensorSquare L t') = 1 := by
    have h := hTranscendental8 fun _ => ![t']
    refine h.trans ?_
    have hD0 : placeDividesInt 0 t' = 1 := by simpa using hSpecial 0 0
    simp [jacobianDet7, hD0]
  refine ⟨⟨⟨1, ![1, t'], rfl, by intro b; fin_cases b <;> simp [hTNe], htop⟩⟩, 1, one_pos,
    ⟨![t'], hBasis⟩, fun X Y _ _ _ =>
      ⟨2, fun i => sextic_pluriform_bound.coeff t' i • sextic_pluriform_bound.differentialTensorSquare L t',
      ⟨?_, ![t'], hind, ?_⟩, ?_⟩⟩
  · intro h
    have := congrArg ev h
    rw [map_smul, hEvOne, map_zero, smul_eq_mul, mul_one] at this
    exact inv_ne_zero hTNe7 (by simpa [sextic_pluriform_bound.coeff] using this)
  · intro i
    have hc1 : sextic_pluriform_bound.coeff t' (Fin.succ 0) = ![t'] 0 * sextic_pluriform_bound.coeff t' 0 := by
      simp [sextic_pluriform_bound.coeff]
    rw [Fin.fin_one_eq_zero i]
    beta_reduce
    rw [smul_smul, hc1]
  intro i D hD
  beta_reduce
  obtain ⟨hMu, π, hπ⟩ := hLocal58 L E Y D hD
  have hμ1 : 1 ≤ ramifiedWeight X 1 E D := one_le_ramifiedWeight (fun _ => le_rfl) E D
  have hRatioLe8 : ((0 : ℕ) : ENNReal) + ((2 : ℕ) : ENNReal) / ramifiedWeight X 1 E D ≤
      ((2 : ℕ) : ENNReal) := by
    have : (2 : ENNReal) / ramifiedWeight X 1 E D ≤ 2 :=
      ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' hμ1)
    simpa using this
  by_cases hNotMem69 : t' ∈ D
  · have hSubMem : t' ^ 6 - 1 ∈ D := sub_mem (pow_mem hNotMem69 6) (one_mem D)
    by_cases hT : D.valuation (t' ^ 6 - 1) < 1
    · have hU := sextic_pluriform_bound.isUniformizer_sextic t' ht' hE D hMu hNotMem69 hT
      have hBound := sextic_pluriform_bound.two_le_multiplicity_of_sextic_ramification hLocal58 hyp X D hMapTPrime hU
      refine ⟨t' ^ 6 - 1, 1, hU, ?_, sextic_pluriform_bound.regular_scaled_form hNotMem69 hTNe7 i⟩
      have : (2 : ENNReal) / ramifiedWeight X 1 E D ≤ 1 :=
        ENNReal.div_le_of_le_mul (a := 2) (b := 1) (c := ramifiedWeight X 1 E D)
          (by rw [one_mul]; exact hBound)
      have h2 : (1 : ENNReal) + 2 / ramifiedWeight X 1 E D ≤ 2 :=
        calc (1 : ENNReal) + 2 / ramifiedWeight X 1 E D ≤ 1 + 1 := add_le_add le_rfl this
          _ = 2 := one_add_one_eq_two
      simpa using h2
    · have hInvTLe : (t' ^ 6 - 1)⁻¹ ∈ D := by
        refine (D.valuation_le_one_iff _).1 ?_
        rw [map_inv₀, le_antisymm ((D.valuation_le_one_iff _).2 hSubMem) (not_lt.1 hT), inv_one]
      exact ⟨π, 0, hπ.1, hRatioLe8, sextic_pluriform_bound.regular_form_of_inv_mem hNotMem69 hInvTLe i⟩
  · have hs : t'⁻¹ ∈ D := (D.mem_or_inv_mem t').resolve_left hNotMem69
    have hs1 : D.valuation t'⁻¹ < 1 :=
      (Valuation.one_lt_val_iff _ hTNe).1 (not_le.1 fun h => hNotMem69 ((D.valuation_le_one_iff _).1 h))
    exact ⟨π, 0, hπ.1, hRatioLe8, sextic_pluriform_bound.regular_form_at_infinity hTNe hTNe7 hs hs1 i⟩

end ArithmeticCore.PluriformRegularity
