/- Reading edition
Evaluates atomic constraint expressions as coannihilators and combines weight estimates to
place products from the first and second stages inside them, bounding the resulting
dimension gain.
-/

module
public import P.CoordinateModels.S.SevenSlotConstraintInterpretation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {m : ℕ} {N : ℝ} (c : EstimateParameters)

section
omit [CharP K p]
variable {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : CoordPolynomial K dep}

private theorem mem_weightBelow_of_atMost_lt (h : Q ∈ weightAtMost p dep K ω γ) (hγ : γ < γ') : Q ∈ weightBelow p dep K ω γ' :=
  mem_weight_lt_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans_lt hγ
private theorem mem_weightBelow_of_le (h : Q ∈ weightBelow p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ weightBelow p dep K ω γ' :=
  mem_weight_lt_iff.2 fun a ha => (mem_weight_lt_iff.1 h a ha).trans_le hγ
end

omit [CharP K p] in
private theorem coannihilator_eval_translate_atom (z : CoordinateModels.CoordinateFamily ℤ) (T : Finset (Fin 7)) (θ : ℝ) :
    boundedCoannihilator p _ K N ((LatticeExpression.atom (Constraint.t z T θ)).eval (intConstraintSpace p K m N)) =
      translatedWeightAbove _ K (integerWittPoint p K z) (indicatorWeight2 T) (θ * N) ⊓ truncatedSpace p _ K N := bounded_coannihilator_annihilator _

omit [CharP K p] in
private theorem coannihilator_eval_weight_atom (ω : Fin 7 → NNReal) (γ : ℝ) :
    boundedCoannihilator p _ K N ((LatticeExpression.atom (Constraint.c ω γ)).eval (intConstraintSpace p K m N)) =
      weightBelow p _ K (fun l => (ω l : ℝ)) (γ * N) ⊓ truncatedSpace p _ K N := bounded_coannihilator_annihilator _

private theorem eval_sup_inf {α L : Type} [Lattice L] (f : α → L) (x y : LatticeExpression α) :
    (x ⊔ y).eval f = x.eval f ⊔ y.eval f ∧ (x ⊓ y).eval f = x.eval f ⊓ y.eval f := ⟨rfl, rfl⟩

theorem coannihilator_eval_tail_constraint {γ : ℝ} :
    boundedCoannihilator p _ K N ((EstimateParameters.o γ).eval (intConstraintSpace p K m N)) = weightAbove p _ K (indicatorWeight2 {6}) (γ * N) ⊓ truncatedSpace p _ K N := by
  rw [EstimateParameters.o, coannihilator_eval_translate_atom, integerWittPoint_zero, vanishing_space_zero]

theorem signatureVanishing_le_coannihilator (v : Fin 3) (e : ℕ) :
    signatureVanishingSpace p K m v e (5 * c.θ * N) ⊓ truncatedSpace p _ K N ≤ boundedCoannihilator p _ K N ((c.a v e).eval (intConstraintSpace p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [signatureVanishingSpace, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [EstimateParameters.a, mem_coannihilator_join_iff]
  refine ⟨by rw [coannihilator_eval_translate_atom]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [coannihilator_eval_translate_atom]; exact ⟨h1 z, h2⟩

theorem pairVanishing_le_coannihilator (v : Fin 3) :
    pairSignatureVanishingSpace p K m v (3 * (c.θ * N)) ⊓ truncatedSpace p _ K N ≤ boundedCoannihilator p _ K N ((c.d v).eval (intConstraintSpace p K m N)) := by
  rintro Q ⟨h1, h2⟩
  simp only [pairSignatureVanishingSpace, SetLike.mem_coe, Submodule.mem_iInf] at h1
  rw [EstimateParameters.d, mem_coannihilator_join_iff]
  refine ⟨by rw [coannihilator_eval_translate_atom, mul_assoc]; exact ⟨h1 0, h2⟩, fun x hx => ?_⟩
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
  rw [coannihilator_eval_translate_atom, mul_assoc]; exact ⟨h1 z, h2⟩

theorem firstStage_mul_mem_coannihilator {l T s ρ : ℝ} (hθ : 0 ≤ c.θ * N) (ha : c.alpha ≤ 1) (hb : c.exponent9 ≤ 1)
    (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.alpha + c.exponent9) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + ρ < N)
    {P : CoordPolynomial K (constantDepth 2 (m + 1))} (hP : P ∈ hasSizeBound p K m (c.r₀ ^ 2) l T s) {R : CoordPolynomial K (sevenSlotDepth (m + 1))}
    (h1 : R ∈ weightAtMost p _ K 1 ρ) (h2 : R ∈ weightBelow p _ K (indicatorWeight2 {4, 5, 6}) (c.θ * N))
    (h3 : R ∈ weightAtMost p _ K (indicatorWeight2 {0, 1}) (4 * (c.θ * N))) :
    copyIndex p K m P * R ∈ boundedCoannihilator p _ K N (c.k₁.eval (intConstraintSpace p K m N)) := by
  have hP1 := (mem_auxiliary_space_iff.1 hP).1
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have hMemTrunc : copyIndex p K m P * R ∈ truncatedSpace p _ K N := mem_weightBelow_of_atMost_lt (mul_mem_weightAtMost (copy_index_mem_weight_le (ω := 1)
    (by convert auxiliary_space_le_weight_le hP using 2; ext i; fin_cases i <;> rfl)) h1) (by nlinarith)
  have hW : copyIndex p K m P ∈ weightAtMost p _ K (fun l => (c.w₁ l : ℝ)) ((c.alpha + c.exponent9) * (T * (l + s))) := by
    refine copy_index_mem_weight_le (mem_weightAtMost_iff.2 fun a ha => ?_)
    have h0 := mem_weightAtMost_iff.1 (hP1 0) a ha; have hWeightOne := mem_weightAtMost_iff.1 (hP1 1) a ha
    rw [indexWeight_pair_linear]
    simp only [EstimateParameters.w₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [NNReal.coe_nonneg c.alpha, NNReal.coe_nonneg c.exponent9]
  have hRWeightBound : R ∈ weightAtMost p _ K (fun l => (c.w₁ l : ℝ)) (4 * (c.θ * N)) := mem_weightAtMost_iff.2 fun a ha =>
    (indexWeight_mono (fun l => by fin_cases l <;> simp [EstimateParameters.w₁, indicatorWeight2] <;> assumption_mod_cast) a).trans
      (mem_weightAtMost_iff.1 h3 a ha)
  rw [EstimateParameters.k₁, mem_coannihilator_join_iff, (eval_sup_inf _ _ _).1, bounded_coannihilator_sup]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [EstimateParameters.h, coannihilator_eval_weight_atom, tailWeights_eq_indicator]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_add] using (mul_mem_weight_lt_of_le_lt (copy_index_mem_weight_le (ω := indicatorWeight2 {4, 5, 6})
      (γ := 0) (mem_weightAtMost_iff.2 fun a _ => by rw [indexWeight_pair_linear]; simp [indicatorWeight2])) h2), hMemTrunc⟩
  · rw [coannihilator_eval_weight_atom]; exact ⟨mem_weightBelow_of_atMost_lt (mul_mem_weightAtMost hW hRWeightBound) hγ, hMemTrunc⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  rw [Finset.mem_toList, EstimateParameters.types, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
  obtain ⟨⟨-, he1, hExponentLeSq⟩, -⟩ := hq
  have he : (q.2 : ℝ) ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) := by exact_mod_cast hExponentLeSq
  rw [(eval_sup_inf _ _ _).2, bounded_coannihilator_inf]
  exact SetLike.le_def.1 (sup_le_sup (signatureVanishing_le_coannihilator c q.1 q.2) coannihilator_eval_tail_constraint.ge) (copy_mul_mem_vanishing_sup_weight_gt he1
    ((mem_auxiliary_space_iff.1 hP).2 q.1 q.2 he1 hExponentLeSq) (auxiliary_space_le_weight_le hP) h1 (by linarith) (hg q.2 he1 hExponentLeSq)
    (by nlinarith [mul_le_mul_of_nonneg_right he (by linarith : (0 : ℝ) ≤ 2 * (T * (l + s)))]))

theorem secondStage_mul_mem_coannihilator {l T s : ℝ} {h : MvPolynomial (Fin 2) K} {δ G G' : ℕ}
    (h0 : h ≠ 0) (hh : h.IsHomogeneous δ)
    (hδ : δ ≤ G') (hG : δ + G ≤ 2 * G') (hc : wittFrobeniusSubstitution p _ K h ∈ auxiliaryProductSpace p K m (c.r₀ ^ 2) l T s δ)
    (hθ : 0 ≤ c.θ * N) (ha : c.alpha ≤ 3 / 5) (hb : c.exponent9 ≤ 3 / 5) (hT : 0 ≤ T * (l + s))
    (hg : ∀ e : ℕ, 1 ≤ e → e ≤ c.r₀ ^ 2 →
      (c.g e + 4 * c.θ) * N + 5 * c.θ * N + (e + m + 1) * (5 * c.θ * N) + 1 ≤
      T * ((e - 1) * l - s * e))
    (hγ : (c.alpha + c.exponent9) * (T * (l + s)) + 4 * (c.θ * N) < c.γ₁ * N)
    (hN : ((c.r₀ ^ 2 : ℕ) + 1) * (2 * (T * (l + s))) + (2 * G' + c.θ * N) < N)
    (hg₂ : (c.g₂ + 2 * c.θ) * N + 3 * (c.θ * N) < G) (hGammaBound10 : 3 / 5 * (2 * G') + c.θ * N ≤ c.γ₂ * N)
    {Q : CoordPolynomial K (sevenSlotDepth (m + 1))} (hQ : Q ∈ weightBelow p _ K 1 (c.θ * N)) :
    liftedProductPower p K m G' * Q ∈ boundedCoannihilator p _ K N (c.k₂.eval (intConstraintSpace p K m N)) := by
  have hr : 0 ≤ ((c.r₀ ^ 2 : ℕ) : ℝ) * (T * (l + s)) := mul_nonneg (Nat.cast_nonneg _) hT
  have ha' : (c.alpha : ℝ) ≤ 3 / 5 := by exact_mod_cast ha
  have hb' : (c.exponent9 : ℝ) ≤ 3 / 5 := by exact_mod_cast hb
  have hQ' : ∀ ω : Fin 7 → ℝ, (∀ l, ω l ≤ 1) → Q ∈ weightBelow p _ K ω (c.θ * N) := fun ω hω =>
    mem_weight_lt_iff.2 fun a ha => (indexWeight_mono hω a).trans_lt (mem_weight_lt_iff.1 hQ a ha)
  have hMemTrunc : liftedProductPower p K m G' * Q ∈ truncatedSpace p _ K N :=
    mem_weightBelow_of_le (mul_mem_weight_lt_of_le_lt (first_stage_value_mem_weight_at_most (ω := 1) (τ := 1) G' le_rfl le_rfl) hQ) (by nlinarith)
  rw [EstimateParameters.k₂, mem_coannihilator_join_iff, (eval_sup_inf _ _ _).1, bounded_coannihilator_sup]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · rw [EstimateParameters.h, coannihilator_eval_weight_atom, tailWeights_eq_indicator]; exact Submodule.mem_inf.2 ⟨by
      simpa only [zero_mul, zero_add] using (mul_mem_weight_lt_of_le_lt (first_stage_value_mem_weight_at_most
      (ω := indicatorWeight2 {4, 5, 6}) (τ := 0) G' (by simp [indicatorWeight2]) (by simp [indicatorWeight2]))
      (hQ' _ fun l => by simp only [indicatorWeight2]; split_ifs <;> norm_num)), hMemTrunc⟩
  · rw [coannihilator_eval_weight_atom]; refine ⟨mem_weightBelow_of_le (mul_mem_weight_lt_of_le_lt (first_stage_value_mem_weight_at_most (τ := 3 / 5) G' (by simpa [EstimateParameters.w₂] using ha')
      (by simpa [EstimateParameters.w₂] using hb')) (hQ' _ fun l => ?_)) hGammaBound10, hMemTrunc⟩
    fin_cases l <;> simp [EstimateParameters.w₂] <;> linarith
  obtain ⟨v, hVMem, rfl⟩ := List.mem_map.1 hx
  have hVNeZero : v ≠ 0 := by rintro rfl; simp at hVMem
  rw [(eval_sup_inf _ _ _).2, (eval_sup_inf _ _ _).2, bounded_coannihilator_inf, bounded_coannihilator_inf]
  exact SetLike.le_def.1 (sup_le_sup (sup_le_sup le_rfl (pairVanishing_le_coannihilator c v)) coannihilator_eval_tail_constraint.ge)
    (first_stage_value_mul_mem_sup (μ := 2 * (T * (l + s))) (g := (c.g₂ + 2 * c.θ) * N) hVNeZero h0 hh hδ hG hθ
      (by linarith) auxiliary_space_le_weight_le hc (fun P hP R h1 h2 h3 => firstStage_mul_mem_coannihilator c hθ
        (by exact_mod_cast ha'.trans (by norm_num)) (by exact_mod_cast hb'.trans (by norm_num))
        hT hg hγ hN hP h1 h2 h3) hg₂ (by nlinarith) hQ)

omit [CharP K p] in
theorem finrank_weightBelow_le_dimensionGain2 {b : Submodule K (TruncatedDual p (sevenSlotDepth (m + 1)) K N)} {F : CoordPolynomial K (sevenSlotDepth (m + 1))}
    {y : CoordinateFamily p (Fin 7) K} {θ : ℝ}
    (hF : ev K _ y F ≠ 0) (hb : ∀ Q ∈ weightBelow p _ K 1 θ, F * Q ∈ boundedCoannihilator p _ K N b) :
    (Module.finrank K (weightBelow p (sevenSlotDepth (m + 1)) K 1 θ) : ℝ) ≤
      dimensionGain (truncatedAnnihilator p _ K N (translatedWeightAbove _ K y (indicatorWeight2 Finset.univ) θ)) b := by
  have hF0 : F ≠ 0 := fun h => hF (by rw [h, map_zero])
  have hinj : Function.Injective (LinearMap.mulLeft K F) := fun x y h => mul_left_cancel₀ hF0 h
  simp only [dimensionGain]
  rw [le_sub_iff_add_le, (Submodule.equivMapOfInjective _ hinj (weightBelow p _ K 1 θ)).finrank_eq]
  norm_cast
  refine finrank_add_le_sup_of_disjoint (fun _ ⟨Q, hQ, e⟩ => e ▸ hb Q hQ) (Submodule.disjoint_def.2 ?_)
  rintro _ ⟨Q, hQ, rfl⟩ h
  rw [bounded_coannihilator_annihilator] at h
  have e1 : indicatorWeight2 (Finset.univ : Finset (Fin 7)) = 1 := funext fun l => by simp [indicatorWeight2]
  have h2 := mem_vanishing_of_mul_of_ev_ne_zero hF (by rw [← e1]; exact h.1)
  have h4 : translateWitt _ K y Q = 0 :=
    MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => lt_asymm
      (mem_weight_lt_iff.1 (translate_mem_weight_lt (fun _ => zero_le_one) y hQ) a ha)
      (mem_weight_gt_iff.1 (id h2 : _ ∈ weightAbove p _ K 1 θ) a ha))
  have h5 := congrArg (translateWitt _ K (-y)) h4
  rw [← translate_witt_add, neg_add_cancel, translate_witt_zero, AlgHom.id_apply, map_zero] at h5
  simp [h5]

end AuxiliaryTheory.CoordinateModels.WittPolynomials
