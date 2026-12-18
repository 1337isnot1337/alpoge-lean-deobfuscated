/- Reading edition
Descends projective models and homogeneous relations to a subfield by applying linear
functionals coefficientwise, then combines transcendence bounds and descended ratios to
prove the main descent statement.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace descent_to_subfield

open MvPolynomial

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra L K] [Algebra F L] [Algebra F K]
  [IsScalarTower F L K]

def sub2 (X : ImportedModel L K) (F : Type) [Field F] [Algebra F K] : IntermediateField F K :=
  IntermediateField.adjoin F (Set.range X.x)

def subfieldModel (X : ImportedModel L K) : ImportedModel F (sub2 X F) where
  M := X.M
  x i := ⟨X.x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  x_zero := Subtype.ext X.x_zero
  x_ne b h := X.x_ne b (congrArg Subtype.val h)
  coordinatesGenerateField := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem mem_closure_iff_mem_sub (X : ImportedModel L K) (a : K) : a ∈ coordinateSubfield X F ↔ a ∈ sub2 X F := by
  rw [coordinateSubfield, sub2, ← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield,
    IsScalarTower.algebraMap_eq F L K]
  rfl

theorem coe_aeval_eq_aeval_map {ι : Type} (E : IntermediateField F K) (z : ι → E) (P : MvPolynomial ι F) :
    ((aeval z P : E) : K) = aeval (fun i => (z i : K)) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show (E.val.comp (aeval z)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

theorem algebra_map_aeval_eq_aeval_map {ι : Type} (y : ι → F) (P : MvPolynomial ι F) :
    algebraMap F L (aeval y P) = aeval (algebraMap F L ∘ y) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show ((Algebra.ofId F L).comp (aeval y)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

def mapLinearCoeffs {ι : Type} (φ : L →ₗ[F] F) : MvPolynomial ι L →+ MvPolynomial ι F where
  toFun P := AddMonoidAlgebra.map φ.toAddMonoidHom P
  map_zero' := by ext m; exact map_zero φ
  map_add' P Q := by ext m; exact map_add φ _ _

theorem coeff_descend {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (d : ι →₀ ℕ) :
    (mapLinearCoeffs φ P).coeff d = φ (P.coeff d) := rfl

theorem descend_monomial {ι : Type} (φ : L →ₗ[F] F) (d : ι →₀ ℕ) (c : L) :
    mapLinearCoeffs φ (monomial d c) = monomial d (φ c) := by
  classical
  ext m
  rw [coeff_descend, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem descend_mul_map {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (h : MvPolynomial ι F) :
    mapLinearCoeffs φ (P * map (algebraMap F L) h) = mapLinearCoeffs φ P * h := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction h using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [map_monomial, monomial_mul_monomial, descend_monomial, descend_monomial, monomial_mul_monomial,
        mul_comm c,
        ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, mul_add]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]

theorem aeval_map_linear_coeffs {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (y : ι → F) :
    aeval y (mapLinearCoeffs φ P) = φ (aeval (algebraMap F L ∘ y) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [descend_monomial, aeval_monomial, aeval_monomial]
    have h : (d.prod fun i k => (algebraMap F L ∘ y) i ^ k) =
        algebraMap F L (d.prod fun i k => y i ^ k) := by
      rw [map_finsuppProd]; simp
    rw [h]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm c, ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem is_homogeneous_map_linear_coeffs {ι : Type} (φ : L →ₗ[F] F) {P : MvPolynomial ι L} {e : ℕ}
    (h : P.IsHomogeneous e) : (mapLinearCoeffs φ P).IsHomogeneous e :=
  fun {d} hd => h fun h0 => hd (by rw [coeff_descend, h0, map_zero])

theorem exists_functional_ne_zero {v : L} (hWitness : v ≠ 0) : ∃ φ : L →ₗ[F] F, φ v ≠ 0 := by
  by_contra h
  push Not at h
  exact hWitness ((Module.forall_dual_apply_eq_zero_iff F v).1 h)

theorem trdeg_le_subfield_model_trdeg (X : ImportedModel L K) {n n' : ℕ} (hn : HasTrdeg2 L K n) (hn' : HasTrdeg2 F (sub2 X F) n') :
    n ≤ n' := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨s', hs'⟩ := hn'
  have : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range X.x)) K := by
    constructor
    intro z
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.coordinatesGenerateField ▸ trivial
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    by_cases h0 : t = 0
    · rw [h0, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨t, ht⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => h0 ?_, ?_⟩
      · have h1 := congrArg (Polynomial.coeff · 1) h
        simp at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change t * (r / t) - r = 0
        rw [mul_div_cancel₀ _ h0, sub_self]
  obtain ⟨t, htSub, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range X.x)
  have h1 : Cardinal.mk t = n := by
    rw [ht.cardinalMk_eq_trdeg, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hind : AlgebraicIndependent F
      (fun u : t => (⟨u, IntermediateField.subset_adjoin F _ (htSub u.2)⟩ : sub2 X F)) := by
    apply AlgebraicIndependent.of_comp (sub2 X F).val
    exact ht.1.restrictScalars (algebraMap F L).injective
  have h2 := hind.cardinalMk_le_trdeg
  rw [← hs'.cardinalMk_eq_trdeg, Cardinal.mk_fin, h1] at h2
  exact_mod_cast h2

theorem isPoint_restrict (X : ImportedModel L K) (y : Fin (X.M + 1) → F)
    (hy : IsProjectivePoint X (algebraMap F L ∘ y)) : IsProjectivePoint (subfieldModel X (F := F)) y := by
  refine ⟨fun h => hy.1 ?_, fun G e hG h0 => ?_⟩
  · funext i
    change algebraMap F L (y i) = 0
    rw [show y i = 0 from congrFun h i, map_zero]
  · apply (algebraMap F L).injective
    rw [map_zero]
    refine (algebra_map_aeval_eq_aeval_map (L := L) (ι := Fin (X.M + 1)) y G).trans ?_
    apply hy.2 _ e (hG.map _)
    have h1 := congrArg Subtype.val h0
    rw [coe_aeval_eq_aeval_map (L := L)] at h1
    exact h1

theorem descend_mul_linear {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (k : ι) (c : F) :
    mapLinearCoeffs φ (P * (X k - C (algebraMap F L c))) = mapLinearCoeffs φ P * (X k - C c) := by
  rw [show (X k - C (algebraMap F L c) : MvPolynomial ι L) = map (algebraMap F L) (X k - C c) by
    simp, descend_mul_map]

theorem restrict_property (X : ImportedModel L K) (y : Fin (X.M + 1) → F) {n n' : ℕ} (hle : n ≤ n')
    (hD : ∀ b (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval (fun a => X.x a / X.x b) G = 0 →
          aeval (fun a => X.x a / X.x b) (map (algebraMap F L) G') = 0)
    (hs : IsRegularPointPresentation X n (algebraMap F L ∘ y)) : IsRegularPointPresentation (subfieldModel X (F := F)) n' y := by
  obtain ⟨b, σ, hb, h⟩ := hs
  refine ⟨b, fun j => if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b, fun h0 => hb ?_,
    fun (i : Fin (X.M + 1)) => ?_⟩
  · change algebraMap F L (y b) = 0
    rw [h0, map_zero]
  obtain ⟨s, r, hs0, hrel⟩ := h i
  simp only [Function.comp_apply, ← map_div₀] at hs0 hrel
  have hEvalNeZero : aeval (algebraMap F L ∘ fun a => y a / y b) s ≠ 0 := by
    exact hs0
  obtain ⟨φ, hφ⟩ := exists_functional_ne_zero (F := F) hEvalNeZero
  refine ⟨mapLinearCoeffs φ s, fun j => if hj : (j : ℕ) < n then mapLinearCoeffs φ (r ⟨j, hj⟩) else 0, ?_, ?_⟩
  · exact (aeval_map_linear_coeffs (ι := Fin (X.M + 1)) φ s (fun a => y a / y b)).trans_ne hφ
  · have key := hD b φ _ _ (fun d => coeff_descend φ _ d) hrel
    have hP : mapLinearCoeffs φ (s * (MvPolynomial.X i - C (algebraMap F L (y i / y b))) -
        ∑ x, r x * (MvPolynomial.X (σ x) - C (algebraMap F L (y (σ x) / y b)))) =
        mapLinearCoeffs φ s * (MvPolynomial.X i - C (y i / y b)) - ∑ j : Fin n',
          (if hj : (j : ℕ) < n then mapLinearCoeffs φ (r ⟨j, hj⟩) else 0) *
            (MvPolynomial.X (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) -
              C (y (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) / y b)) := by
      rw [map_sub, map_sum, descend_mul_linear]
      simp only [descend_mul_linear]
      congr 1
      refine Fintype.sum_of_injective (Fin.castLE hle) (Fin.castLE_injective hle) _ _ ?_ ?_
      · intro j hj
        have hj' : ¬ (j : ℕ) < n := fun h' => hj ⟨⟨j, h'⟩, Fin.ext rfl⟩
        simp [hj']
      · intro j
        simp
    rw [hP] at key
    apply Subtype.val_injective
    rw [coe_aeval_eq_aeval_map (L := L), ZeroMemClass.coe_zero]
    exact key

theorem exists_descended_ratio (X : ImportedModel L K) (y : Fin (X.M + 1) → F)
    (hy : IsProjectivePoint X (algebraMap F L ∘ y))
    (hD : ∀ (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval X.x G = 0 → aeval X.x (map (algebraMap F L) G') = 0)
    (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ) (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (hHNe12 : aeval (algebraMap F L ∘ y) H ≠ 0) (hmem : aeval X.x G / aeval X.x H ∈ sub2 X F) :
    ∃ G' H' : MvPolynomial (Fin (X.M + 1)) F, G'.IsHomogeneous e ∧ H'.IsHomogeneous e ∧
      aeval y H' ≠ 0 ∧
      aeval X.x G / aeval X.x H =
        aeval X.x (map (algebraMap F L) G') / aeval X.x (map (algebraMap F L) H') ∧
      aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H =
        algebraMap F L (aeval y G' / aeval y H') := by
  have hHEvalNeZero : aeval X.x H ≠ 0 := fun h => hHNe12 (hy.2 H e hH h)
  set a := aeval X.x G / aeval X.x H with ha
  obtain ⟨g, h, hh, hgh⟩ : ∃ g h : MvPolynomial (Fin (X.M + 1)) F,
      aeval X.x (map (algebraMap F L) h) ≠ 0 ∧
        a * aeval X.x (map (algebraMap F L) h) = aeval X.x (map (algebraMap F L) g) := by
    obtain ⟨r, hr, t, ht, haDiv⟩ := IntermediateField.mem_adjoin_iff_div.1 hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨g, rfl⟩ := hr
    obtain ⟨h, rfl⟩ := ht
    by_cases h0 : aeval X.x h = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [haDiv]
      simp [h0]
    · refine ⟨g, h, by rwa [aeval_map_algebraMap], ?_⟩
      rw [aeval_map_algebraMap, aeval_map_algebraMap, haDiv]
      exact div_mul_cancel₀ _ h0
  obtain ⟨φ, hφ⟩ := exists_functional_ne_zero (F := F) hHNe12
  have hEvalDescend : aeval y (mapLinearCoeffs φ H) = φ (aeval (algebraMap F L ∘ y) H) := aeval_map_linear_coeffs φ H y
  have hEvalMapNeZero : aeval (algebraMap F L ∘ y) (map (algebraMap F L) (mapLinearCoeffs φ H)) ≠ 0 := by
    rw [← algebra_map_aeval_eq_aeval_map, hEvalDescend]
    exact fun h0 => hφ ((algebraMap F L).injective (by rw [h0, map_zero]))
  have hEvalXNeZero : aeval X.x (map (algebraMap F L) (mapLinearCoeffs φ H)) ≠ 0 :=
    fun h0 => hEvalMapNeZero (hy.2 _ e ((is_homogeneous_map_linear_coeffs φ hH).map _) h0)
  have hrel : aeval X.x (G * map (algebraMap F L) h - H * map (algebraMap F L) g) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hgh, ha]
    have hGH : aeval X.x G / aeval X.x H * aeval X.x H = aeval X.x G := div_mul_cancel₀ _ hHEvalNeZero
    linear_combination (-(aeval X.x (map (algebraMap F L) h))) * hGH
  have hDescent := hD φ _ (mapLinearCoeffs φ (G * map (algebraMap F L) h - H * map (algebraMap F L) g))
    (fun d => coeff_descend φ _ d) hrel
  simp only [map_sub, map_mul, descend_mul_map] at hDescent
  have haEq : a = aeval X.x (map (algebraMap F L) (mapLinearCoeffs φ G)) /
      aeval X.x (map (algebraMap F L) (mapLinearCoeffs φ H)) := by
    rw [eq_div_iff hEvalXNeZero]
    apply mul_right_cancel₀ hh
    linear_combination (aeval X.x (map (algebraMap F L) (mapLinearCoeffs φ H))) * hgh - hDescent
  refine ⟨mapLinearCoeffs φ G, mapLinearCoeffs φ H, is_homogeneous_map_linear_coeffs φ hG, is_homogeneous_map_linear_coeffs φ hH, hEvalDescend ▸ hφ, haEq, ?_⟩
  have hGEval : aeval X.x G = a * aeval X.x H := by rw [ha, div_mul_cancel₀ _ hHEvalNeZero]
  have hMapEval : aeval X.x (map (algebraMap F L) (mapLinearCoeffs φ G)) =
      a * aeval X.x (map (algebraMap F L) (mapLinearCoeffs φ H)) := by rw [haEq, div_mul_cancel₀ _ hEvalXNeZero]
  have hWitness := hy.2 (G * map (algebraMap F L) (mapLinearCoeffs φ H) - H * map (algebraMap F L) (mapLinearCoeffs φ G)) (e + e)
    ((hG.mul ((is_homogeneous_map_linear_coeffs φ hH).map _)).sub (hH.mul ((is_homogeneous_map_linear_coeffs φ hG).map _))) (by
      rw [map_sub, map_mul, map_mul, hGEval, hMapEval]
      ring)
  rw [map_sub, map_mul, map_mul] at hWitness
  rw [map_div₀, algebra_map_aeval_eq_aeval_map, algebra_map_aeval_eq_aeval_map, div_eq_div_iff hHNe12 hEvalMapNeZero]
  linear_combination hWitness

end descent_to_subfield

theorem descent_to_subfield : PlacesOverPointsStep := by
  intro trdeg simple regularity3 definition L K _ _ _ _ X hX
  classical
  choose A hA using definition L K
  refine ⟨A _ X.x ∪ Finset.univ.biUnion (fun b => A _ (fun i => X.x i / X.x b)), ?_⟩
  intro F _ _ hF y hy
  let _ : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero F := RingHom.charZero (algebraMap F L)
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨n', hn'⟩ := trdeg F (descent_to_subfield.sub2 X F) ⟨descent_to_subfield.subfieldModel X⟩
  have hle := descent_to_subfield.trdeg_le_subfield_model_trdeg X hn hn'
  have hs := descent_to_subfield.restrict_property X y hle
    (fun b => hA _ (fun i => X.x i / X.x b) F (fun a ha => hF a
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ha⟩))))
    (simple L K X n _ hn hX hy)
  obtain ⟨A', φ', hRegData, hRegSpec⟩ := regularity3 F (descent_to_subfield.sub2 X F)
    (descent_to_subfield.subfieldModel X) n' y hn' (descent_to_subfield.isPoint_restrict X y hy) hs
  let f : descent_to_subfield.sub2 X F →+* K := algebraMap (descent_to_subfield.sub2 X F) K
  let e := A'.equivMapOfInjective f f.injective
  have key : ∀ (a' : descent_to_subfield.sub2 X F) (h : a' ∈ A') (c : K) (hc : c = f a')
      (h2 : c ∈ A'.map f), (φ'.comp e.symm.toRingHom) ⟨c, h2⟩ = φ' ⟨a', h⟩ := by
    intro a' h c hc h2
    subst hc
    have h3 : e.symm ⟨f a', h2⟩ = ⟨a', h⟩ := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    change φ' (e.symm ⟨f a', h2⟩) = _
    rw [h3]
  refine ⟨A'.map f, φ'.comp e.symm.toRingHom, ?_, ?_⟩
  · intro a ha
    rw [descent_to_subfield.mem_closure_iff_mem_sub] at ha
    rcases hRegData ⟨a, ha⟩ with h | ⟨h, h0⟩
    · exact Or.inl (Subring.mem_map.2 ⟨_, h, rfl⟩)
    · have hinv : a⁻¹ = f (⟨a, ha⟩⁻¹) := by
        rw [map_inv₀]
        rfl
      refine Or.inr ⟨hinv ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
      rw [key _ h _ hinv]
      exact h0
  · intro G H e' hG hH hHNe12 hmem
    rw [descent_to_subfield.mem_closure_iff_mem_sub] at hmem
    obtain ⟨G', H', hG', hHSpec, hEvalDescend, hx, hyv⟩ := descent_to_subfield.exists_descended_ratio X y hy
      (hA _ X.x F (fun a ha => hF a (Finset.mem_union_left _ ha))) G H e' hG hH hHNe12 hmem
    obtain ⟨h, hWitness⟩ := hRegSpec G' H' e' hG' hHSpec hEvalDescend
    have hf : MvPolynomial.aeval X.x G / MvPolynomial.aeval X.x H =
        f (MvPolynomial.aeval (descent_to_subfield.subfieldModel X).x G' /
          MvPolynomial.aeval (descent_to_subfield.subfieldModel X).x H') := by
      have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) F,
          f (MvPolynomial.aeval (descent_to_subfield.subfieldModel X).x P) =
            MvPolynomial.aeval X.x (MvPolynomial.map (algebraMap F L) P) :=
        fun P => descent_to_subfield.coe_aeval_eq_aeval_map (L := L) _ _ P
      rw [map_div₀, hcoe, hcoe, hx]
    refine ⟨hf ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
    rw [key _ h _ hf, hWitness]
    exact hyv.symm

end ArithmeticCore.PluriformRegularity
