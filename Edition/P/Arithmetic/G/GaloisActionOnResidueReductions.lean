/- Reading edition
Shows valuation-preserving automorphisms fixing the constants move integral elements and
Gauss-bounded polynomials by less than one, fix Gauss norms, commute with evaluation, and
assembles these into a Galois reduction theorem.
-/

import P.Arithmetic.F.FiniteSumAndChartLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {b : Valuation Ω ℝ≥0}

theorem auto_sub_lt_one_of_le_one (hb : IsResidueSetting L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {c : Ω} (hc : b c ≤ 1) : b (γ c - c) < 1 := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  have h1 : γ c - c = γ (c - algebraMap L Ω l) - (c - algebraMap L Ω l) := by
    rw [map_sub, hL]; ring
  rw [h1]
  exact b.map_sub_lt (by rwa [← hγ]) hl

theorem gauss_valuation_map_eq (hK : GaussNormAxioms L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a)) (p : Polynomial Ω) :
    gaussNorm2 b (p.map γ) = gaussNorm2 b p := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := hK.exists_gauss_norm_eq_weighted_coeff (p.map γ)
    rw [hk, coeff_map, ← hγ]
    exact hK.coeff p k
  · obtain ⟨k, hk⟩ := hK.exists_gauss_norm_eq_weighted_coeff p
    rw [hk, hγ, ← coeff_map]
    exact hK.coeff _ k

theorem gauss_map_sub_lt_one (hb : IsResidueSetting L b) (hK : GaussNormAxioms L b) (γ : Ω →+* Ω) (hγ : ∀ a, b a = b (γ a))
    (hL : ∀ l : L, γ (algebraMap L Ω l) = algebraMap L Ω l) {p : Polynomial Ω} (hp : gaussNorm2 b p ≤ 1) :
    gaussNorm2 b (p.map γ - p) < 1 := by
  obtain ⟨k, hk⟩ := hK.exists_gauss_norm_eq_weighted_coeff (p.map γ - p)
  rw [hk, coeff_sub, coeff_map]
  exact auto_sub_lt_one_of_le_one hb γ hγ hL ((hK.coeff p k).trans hp)

end Local

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem rho_aeval_eq_aeval_map (C : WeightedCopyFamily L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (p : Polynomial Ω) :
    C.ρ γ (aeval C.X.x p) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | monomial n a => simp [aeval_monomial, C.hFixed66, C.fix]

theorem alg_equiv_fixes_constants (C : WeightedCopyFamily L F t) (γ : Ω ≃ₐ[C.N.1] Ω) (l : L) :
    γ (algebraMap L Ω l) = algebraMap L Ω l := by
  have hy : algebraMap L Ω l ∈ L⟮t⟯ := IntermediateField.algebraMap_mem _ l
  have hz : algebraMap L Ω l ∈ C.N.1 := C.N.1.algebraMap_mem (⟨algebraMap L Ω l, hy⟩ : L⟮t⟯)
  exact γ.commutes (⟨algebraMap L Ω l, hz⟩ : C.N.1)

theorem cofinite_reduction_forall_fin
    (hAndClosed : ∀ p q : NormalizedPlace L t → Prop, AlmostEverywhereOnPlaces p → AlmostEverywhereOnPlaces q → AlmostEverywhereOnPlaces fun b => p b ∧ q b) :
    ∀ (n : ℕ) (p : Fin n → NormalizedPlace L t → Prop), (∀ j, AlmostEverywhereOnPlaces (p j)) → AlmostEverywhereOnPlaces fun b => ∀ j, p j b
  | 0, _, _ => ⟨1, one_ne_zero, fun _ _ j => j.elim0⟩
  | n + 1, p, h => by
    obtain ⟨a, ha, H⟩ := hAndClosed _ _ (h 0) (cofinite_reduction_forall_fin hAndClosed n (fun j => p j.succ) fun j => h j.succ)
    exact ⟨a, ha, fun b hb => Fin.forall_fin_succ.2 (H b hb)⟩


theorem rho_sub_lt_one_of_ratio {b : Valuation Ω ℝ≥0} (hb : IsResidueSetting L b) (hK : GaussNormAxioms L b) (C : WeightedCopyFamily L F t)
    (γ : Ω ≃ₐ[C.N.1] Ω) (hγ : ∀ a, b a = b (γ a)) {w : Valuation F ℝ≥0}
    (hw : ∀ p, w (aeval C.X.x p) = gaussNorm2 b p) {c : F} {p q : Polynomial Ω} (hq : gaussNorm2 b q = 1) (hp : gaussNorm2 b p ≤ 1)
    (hRel39 : c * aeval C.X.x q = aeval C.X.x p) : w (C.ρ γ c - c) < 1 := by
  have hL : ∀ l : L, (γ : Ω →+* Ω) (algebraMap L Ω l) = algebraMap L Ω l := alg_equiv_fixes_constants C γ
  have hγ' : ∀ a, b a = b ((γ : Ω →+* Ω) a) := hγ
  have hρ : C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω)) = aeval C.X.x (p.map (γ : Ω →+* Ω)) := by
    rw [← rho_aeval_eq_aeval_map, ← rho_aeval_eq_aeval_map, ← map_mul, hRel39]
  have hq' : w (aeval C.X.x (q.map (γ : Ω →+* Ω))) = 1 := by
    rw [hw, gauss_valuation_map_eq hK _ hγ', hq]
  have hValLe : w (C.ρ γ c) ≤ 1 := by
    have h1 := congrArg w hρ
    rw [map_mul, hq', mul_one, hw, gauss_valuation_map_eq hK _ hγ'] at h1
    rw [h1]
    exact hp
  have hDiffEq : (C.ρ γ c - c) * aeval C.X.x q =
      aeval C.X.x (p.map (γ : Ω →+* Ω) - p) - C.ρ γ c * aeval C.X.x (q.map (γ : Ω →+* Ω) - q) := by
    simp only [map_sub]
    linear_combination hρ - hRel39
  have hlt : w ((C.ρ γ c - c) * aeval C.X.x q) < 1 := by
    rw [hDiffEq]
    apply w.map_sub_lt
    · rw [hw]
      exact gauss_map_sub_lt_one hb hK _ hγ' hL hp
    · rw [map_mul, hw]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hValLe)
        (gauss_map_sub_lt_one hb hK _ hγ' hL hq.le)
  rwa [map_mul, hw, hq, mul_one] at hlt

theorem galois_action_reduction : CofiniteResidueStep := by
  intro hC hA hPL hG hGEstimate hCAux hSAux hCoeff hAI hAF L Ω F _ _ _ _ _ _ t ht C
  have hML := hA.mean L Ω t ht
  have hnc : ∀ c : Ω, C.X.x ≠ algebraMap Ω F c := by
    intro c h
    have h1 := C.X.hD
    rw [h, Derivation.map_algebraMap] at h1
    exact zero_ne_one h1
  have hfd : FiniteDimensional Ω⟮C.X.x⟯ F := (hC.poleDegree Ω F C.X.x hnc).1
  have : CharZero Ω := IsCurveFunctionField.charZero3 (k := Ω) (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Ω F).injective
  have : CharZero Ω⟮C.X.x⟯ := inferInstance
  have hTrans : Transcendental Ω C.X.x := transcendental_of_ne_const2 hnc
  let e := Module.finBasis Ω⟮C.X.x⟯ F
  let d := (Algebra.traceForm Ω⟮C.X.x⟯ F).dualBasis (traceForm_nondegenerate Ω⟮C.X.x⟯ F) e
  choose fields2 hNPos3 using fun i => C.cont (d i)
  obtain ⟨a0, ha0, H⟩ := cofinite_reduction_forall_fin hML.both _
    (fun i b => (∀ γ : Ω ≃ₐ[C.N.1] Ω, b.IsPullbackBy γ b → ∀ a ∈ (fields2 i).1, γ a = a) ∧
      (∀ w, IsGaussValuation2 b.1 w C.X.x → w (d i) ≤ 1) ∧ (∀ w, IsGaussValuation2 b.1 w C.X.x → w (e i) ≤ 1))
    fun i => hML.both _ _ (hAF L Ω t ht C.N (fields2 i))
      (hML.both _ _ (hAI L Ω F t ht _ _ hnc) (hAI L Ω F t ht _ _ hnc))
  refine ⟨a0, ha0, fun b hb γ hγ f hf w hw => ?_⟩
  have H' := H b hb
  have hSAuxAt : IsResidueSetting L b.1 := hSAux L Ω t ht b
  have hK : GaussNormAxioms L b.1 := hPL L Ω b.1 hSAuxAt
  obtain ⟨n, v, -, hvSpec⟩ := hGEstimate L Ω F b.1 hSAuxAt C.X.x hTrans hfd
  obtain ⟨j, rfl⟩ := (hvSpec w).1 hw
  have hvProp : ∀ j', IsGaussValuation2 b.1 (v j') C.X.x := fun j' => (hvSpec (v j')).2 ⟨j', rfl⟩
  have hc : ∀ i, v j (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) ≤ 1 := fun i =>
    (hCAux L Ω F b.1 hSAuxAt C.X.x (Fin (n + 1)) v hvSpec (f * e i)
      (fun j' => by rw [map_mul]; exact mul_le_one' (hf _ (hvProp j')) ((H' i).2.2 _ (hvProp j'))) j).1
  have hTraceExpand : f = ∑ i, (Algebra.trace Ω⟮C.X.x⟯ F (f * e i) : F) * d i := by
    conv_lhs => rw [← d.sum_repr f]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Algebra.smul_def]
    rfl
  have hGEval := hG L Ω F b.1 hSAuxAt (v j) C.X.x hw
  rw [hTraceExpand, map_sum, ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, hNPos3 i γ ((H' i).1 γ hγ), ← sub_mul, map_mul]
  obtain ⟨p, q, hq, hpq⟩ := hGEval.2.2 Unit fun _ => Algebra.trace Ω⟮C.X.x⟯ F (f * e i)
  have hp : gaussNorm2 b.1 (p ()) ≤ 1 := (hpq ()).1 ▸ hc i
  exact (mul_le_of_le_one_right (by positivity) ((H' i).2.1 _ hw)).trans_lt
    (rho_sub_lt_one_of_ratio hSAuxAt hK C γ hγ hGEval.1 hq hp (hpq ()).2)

end ArithmeticCore.ValuedFunctionFields.GluingAndGenusBound
