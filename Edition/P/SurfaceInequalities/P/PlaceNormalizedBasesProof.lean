/- Reading edition
Chooses nearest branch points via argmin, rescales evaluation values to a number field,
and identifies the evaluation determinant with an absolute value, yielding normalized
section bases at every place.
-/

import P.SurfaceInequalities.V.VolumeArgumentStepInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 TangentFrame Polynomial
open SmoothCurveData (embeddingMass IsBaseChange2 IsBoundedPlanePresentation coefficientHeightSum3)
open scoped Classical

namespace place_normalization_step_holds

def argminIndex {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : Fin s :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose

theorem argminIndex_le {s : ℕ} (g : Fin s → ℝ) (i₀ l : Fin s) : g (argminIndex g i₀) ≤ g l :=
  (Finset.univ.exists_min_image g ⟨i₀, Finset.mem_univ _⟩).choose_spec.2 l (Finset.mem_univ _)

theorem iInf_eq_argminIndex {s : ℕ} (g : Fin s → ℝ) (i₀ : Fin s) : ⨅ l, g l = g (argminIndex g i₀) := by
  have : Nonempty (Fin s) := ⟨i₀⟩
  exact le_antisymm (ciInf_le (Set.finite_range g).bddBelow _) (le_ciInf fun l => argminIndex_le g i₀ l)

def pre (E : Type) [Field E] [Algebra E Qbar] (a : Qbar) : E :=
  if h : IsInBaseField E a then h.choose else 0

theorem up_pre_eq {E : Type} [Field E] [Algebra E Qbar] {a : Qbar} (h : IsInBaseField E a) :
    up (pre E a) = a := by
  unfold pre; rw [dif_pos h]; exact h.choose_spec

theorem algebraMap_pre_eq {E : Type} [Field E] [Algebra E Qbar] {a : Qbar} (h : IsInBaseField E a) :
    algebraMap E Qbar (pre E a) = a :=
  up_pre_eq h

section

variable {K : Type} [Field K] [Algebra Qbar K] [IsCurveFunctionField Qbar K]

theorem bounded_mul67 (hC : FunctionFieldInputs) (P : Place5 Qbar K) {n : ℤ} (c : Qbar) {a : K} (h : P.OrderAtLeast3 n a) :
    P.OrderAtLeast3 n (algebraMap Qbar K c * a) := by
  by_cases hc : c = 0
  · left; simp [hc]
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have hc' : algebraMap Qbar K c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [hC.existence3 Qbar K P _ _ hc' ha, hC.valZero Qbar K P c hc, zero_add]
  exact h

theorem val_eq_measure (hC : FunctionFieldInputs) (P : Place5 Qbar K) {a : K} {c : Qbar}
    (h : P.OrderAtLeast3 1 (a - algebraMap Qbar K c)) : P.val a = c := by
  have hex : ∃ c : Qbar, P.OrderAtLeast3 1 (a - algebraMap Qbar K c) := ⟨c, h⟩
  have h' := hex.choose_spec
  have hWitness : P.val a = hex.choose := by unfold Place5.val; rw [dif_pos hex]
  rw [hWitness]
  by_contra hNonzero
  have hd : P.OrderAtLeast3 1 (algebraMap Qbar K (hex.choose - c)) := by
    have := hC.dualSpan Qbar K P 1 _ _ h (bounded_mul67 hC P (-1) h')
    convert this using 1
    simp only [map_sub, map_neg, map_one]
    ring
  have hne' : hex.choose - c ≠ 0 := sub_ne_zero.mpr hNonzero
  rcases hd with hd | hd
  · exact hne' ((map_eq_zero _).mp hd)
  · rw [hC.valZero Qbar K P _ hne'] at hd
    omega

theorem val_sum_smul (hC : FunctionFieldInputs) (P : Place5 Qbar K) {r : ℕ} (c : Fin r → Qbar) (f : Fin r → K)
    (hf : ∀ j, P.OrderAtLeast3 0 (f j)) : P.val (∑ j, c j • f j) = ∑ j, c j * P.val (f j) := by
  apply val_eq_measure hC P
  have e : ∑ j, c j • f j - algebraMap Qbar K (∑ j, c j * P.val (f j)) =
      ∑ j, algebraMap Qbar K (c j) * (f j - algebraMap Qbar K (P.val (f j))) := by
    simp only [map_sum, map_mul, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib]
  rw [e]
  exact Finset.sum_induction _ (P.OrderAtLeast3 1) (fun x y hx hy => hC.dualSpan Qbar K P 1 x y hx hy)
    (Or.inl rfl) fun j _ => bounded_mul67 hC P (c j) (hC.valMul Qbar K P (f j) (hf j))

end

section

variable {K E : Type} [Field K] [Algebra Qbar K] [Field E] [Algebra E Qbar] (v : E → ℝ)
  (X : Frame Qbar K) {s N : ℕ} (b : Fin s → Qbar) (w : ℕ) {r : ℕ} (f : Fin r → K)

def controlled_approx_of_same_point (Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}) : Fin s :=
  argminIndex (fun l => v (pre E (Q.1.val X.x) - pre E (b l))) Q.2.2.choose

def scaledPlaceValue (i : Fin r) (Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}) : E :=
  pre E (Q.1.val (f i)) * (pre E (Q.1.val X.x) - pre E (b (controlled_approx_of_same_point v X b Q))) ^ w

theorem det_scaled_eval_eq (Q : Fin r → {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}) :
    (Matrix.of fun i j => scaledPlaceValue v X b w f i (Q j)).det =
      (∏ j, (pre E ((Q j).1.val X.x) - pre E (b (controlled_approx_of_same_point v X b (Q j)))) ^ w) *
        (Matrix.of fun i j => pre E ((Q j).1.val (f i))).det := by
  rw [← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [scaledPlaceValue, mul_comm]

theorem inf_dist_eq_dist_nearest (v' : AbsoluteValue Qbar ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, IsInBaseField E (b l)) (Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q})
    (hx : IsInBaseField E (Q.1.val X.x)) :
    ⨅ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b (controlled_approx_of_same_point v X b Q))) := by
  have hg : ∀ l, v' (Q.1.val X.x - b l) = v (pre E (Q.1.val X.x) - pre E (b l)) := fun l => by
    rw [← hv']
    congr 1
    simp only [up, map_sub]
    exact (congrArg₂ (· - ·) (up_pre_eq hx) (up_pre_eq (hb l))).symm
  simp only [hg]
  exact iInf_eq_argminIndex _ _

theorem evaluationDet_eq_abs_det (v : AbsoluteValue E ℝ) (v' : AbsoluteValue Qbar ℝ) (hv' : ∀ a, v' (up a) = v a)
    (hb : ∀ l, IsInBaseField E (b l)) (hx : ∀ Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}, IsInBaseField E (Q.1.val X.x))
    (hfv : ∀ Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}, ∀ i, IsInBaseField E (Q.1.val (f i)))
    (Q : Fin r → {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}) :
    weightedEvaluationDet v' X b w f (fun j => (Q j).1) = v (Matrix.of fun i j => scaledPlaceValue v X b w f i (Q j)).det := by
  have hM : (Matrix.of fun i j => (Q j).1.val (f i)) =
      (algebraMap E Qbar).mapMatrix (Matrix.of fun i j => pre E ((Q j).1.val (f i))) := by
    ext i j
    simp [up_pre_eq (hfv _ _)]
  unfold weightedEvaluationDet
  rw [det_scaled_eval_eq, map_mul, map_prod, hM, ← RingHom.map_det, hv', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, inf_dist_eq_dist_nearest v X b v' hv' hb (Q j) (hx (Q j))]

end

end place_normalization_step_holds

theorem place_normalization_step_holds : PlaceNormalizationStep := by
  intro hC hDetermined hG hCAux N₀ N w K _ _ _ X s b hB hbSpec hN hw r f hli hf
  obtain ⟨hfin, hsep⟩ := hG N₀ N w K X s b hB hbSpec hN hw
  obtain ⟨Q₀, hQ0Mem, hQ0Sep⟩ := hsep r f hli hf
  have : Finite {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q} := hfin.to_subtype
  refine ⟨hfin.toFinset.biUnion
    (fun Q => insert (Q.val X.x) (Finset.univ.image fun i => Q.val (f i)))
    ∪ Finset.univ.image b, ?_⟩
  intro E _ _ _ hEAux
  have hb : ∀ l, IsInBaseField E (b l) := fun l =>
    hEAux _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))
  have hx : ∀ Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}, IsInBaseField E (Q.1.val X.x) := fun Q =>
    hEAux _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨Q.1, hfin.mem_toFinset.mpr Q.2, Finset.mem_insert_self _ _⟩))
  have hfv : ∀ Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}, ∀ i, IsInBaseField E (Q.1.val (f i)) := fun Q i =>
    hEAux _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨Q.1, hfin.mem_toFinset.mpr Q.2,
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩))
  let Q₁ : Fin r → {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q} := fun j => ⟨Q₀ j, (hQ0Mem j).1⟩
  have hDetNe : (Matrix.of fun i j => place_normalization_step_holds.pre E ((Q₁ j).1.val (f i))).det ≠ 0 := by
    intro h
    apply hQ0Sep
    have e : (Matrix.of fun i j => (Q₀ j).val (f i)) =
        (algebraMap E Qbar).mapMatrix
          (Matrix.of fun i j => place_normalization_step_holds.pre E ((Q₁ j).1.val (f i))) := by
      ext i j
      exact (place_normalization_step_holds.algebraMap_pre_eq (hfv (Q₁ j) i)).symm
    rw [e, ← RingHom.map_det, h, map_zero]
  have hc : ∀ j l, place_normalization_step_holds.pre E ((Q₁ j).1.val X.x) - place_normalization_step_holds.pre E (b l) ≠ 0 := by
    intro j l h
    apply (hQ0Mem j).2
    refine ⟨l, ?_⟩
    have e := congrArg (algebraMap E Qbar) h
    rw [map_sub, place_normalization_step_holds.algebraMap_pre_eq (hx _), place_normalization_step_holds.algebraMap_pre_eq (hb l), map_zero, sub_eq_zero] at e
    exact e.symm
  have hvol : ∀ v' : AbsoluteValue Qbar ℝ, evaluationDetSup v' X b N w f =
      ⨆ Q : Fin r → {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}, weightedEvaluationDet v' X b w f (fun j => (Q j).1) := by
    intro v'
    rw [← (Equiv.subtypePiEquivPi (p := fun _ Q => EnumeratesPlacesWithValues X b N Q)).iSup_comp]
    rfl
  refine ⟨fun T => ?fin, fun v => ?inf⟩
  case inf =>
    have hNonzero : (Matrix.of fun i j => place_normalization_step_holds.scaledPlaceValue v X b w f i (Q₁ j)).det ≠ 0 := by
      rw [place_normalization_step_holds.det_scaled_eval_eq]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hc j _)) hDetNe
    obtain ⟨γ, hGammaMem, hGammaSpec⟩ :=
      hCAux E {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q} v r (place_normalization_step_holds.scaledPlaceValue v X b w f) ⟨Q₁, hNonzero⟩
    refine ⟨γ, fun v' hv' => ⟨?_, fun i => ?_⟩⟩
    · rw [hvol]
      simp only [place_normalization_step_holds.evaluationDet_eq_abs_det X b w f v v' hv' hb hx hfv]
      exact hGammaMem
    · intro Q hQ
      by_cases hQb : Q.val X.x ∈ Set.range b
      · obtain ⟨l₀, hl₀⟩ := hQb
        have h0 : ⨅ l, v' (Q.val X.x - b l) = 0 := by
          have : Nonempty (Fin s) := ⟨l₀⟩
          refine le_antisymm ?_ (le_ciInf fun l => v'.nonneg _)
          refine (ciInf_le (Set.finite_range _).bddBelow l₀).trans ?_
          rw [hl₀, sub_self, map_zero]
        rw [h0, zero_pow hw.ne', mul_zero]
        exact zero_le_one
      · have hIntegral : ∀ j, Q.OrderAtLeast3 0 (f j) := fun j =>
          (hDetermined K X s b hB w (f j) (hf j) Q hQ.1 hQb).1
        rw [place_normalization_step_holds.val_sum_smul hC Q _ f hIntegral, place_normalization_step_holds.inf_dist_eq_dist_nearest v X b v' hv' hb ⟨Q, hQ⟩ (hx ⟨Q, hQ⟩)]
        have e1 : ∑ j, γ i j * place_normalization_step_holds.scaledPlaceValue v X b w f j ⟨Q, hQ⟩ =
            (∑ j, γ i j * place_normalization_step_holds.pre E (Q.val (f j))) *
              (place_normalization_step_holds.pre E (Q.val X.x) -
                place_normalization_step_holds.pre E (b (place_normalization_step_holds.controlled_approx_of_same_point v X b ⟨Q, hQ⟩))) ^ w := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [place_normalization_step_holds.scaledPlaceValue]
          ring
        have e2 : v' (∑ j, up (γ i j) * Q.val (f j)) =
            v (∑ j, γ i j * place_normalization_step_holds.pre E (Q.val (f j))) := by
          rw [← hv']
          congr 1
          simp only [up, map_sum, map_mul, place_normalization_step_holds.algebraMap_pre_eq (hfv ⟨Q, hQ⟩ _)]
        rw [e2, ← map_pow, ← map_mul, ← e1]
        exact hGammaSpec i ⟨Q, hQ⟩
  case fin =>
    have key : ∀ e : E, {v : FinitePlace E | e ≠ 0 ∧ v e ≠ 1}.Finite := by
      intro e
      by_cases he : e = 0
      · simp [he]
      · have hs : (Function.mulSupport fun v : FinitePlace E => v e).Finite :=
          FinitePlace.hasFiniteMulSupport he
        exact hs.subset fun v hWitness => hWitness.2
    have hUnionEq : ((⋃ Q : Fin r → {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q},
        {v : FinitePlace E | (Matrix.of fun i j => place_normalization_step_holds.pre E ((Q j).1.val (f i))).det ≠ 0 ∧
          v (Matrix.of fun i j => place_normalization_step_holds.pre E ((Q j).1.val (f i))).det ≠ 1}) ∪
        ⋃ (Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}) (l : Fin s),
          {v : FinitePlace E | place_normalization_step_holds.pre E (Q.1.val X.x) - place_normalization_step_holds.pre E (b l) ≠ 0 ∧
            v (place_normalization_step_holds.pre E (Q.1.val X.x) - place_normalization_step_holds.pre E (b l)) ≠ 1}).Finite :=
      (Set.finite_iUnion fun Q => key _).union
        (Set.finite_iUnion fun Q => Set.finite_iUnion fun l => key _)
    refine hUnionEq.subset fun v hWitness => ?_
    by_contra hnot
    apply hWitness
    have h1 : ∀ Q : Fin r → {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q},
        (Matrix.of fun i j => place_normalization_step_holds.pre E ((Q j).1.val (f i))).det ≠ 0 →
          v.1 (Matrix.of fun i j => place_normalization_step_holds.pre E ((Q j).1.val (f i))).det = 1 := fun Q h => by
      by_contra h'
      exact hnot (Or.inl (Set.mem_iUnion.mpr ⟨Q, h, h'⟩))
    have h2 : ∀ (Q : {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}) (l : Fin s),
        place_normalization_step_holds.pre E (Q.1.val X.x) - place_normalization_step_holds.pre E (b l) ≠ 0 →
          v.1 (place_normalization_step_holds.pre E (Q.1.val X.x) - place_normalization_step_holds.pre E (b l)) = 1 := fun Q l h => by
      by_contra h'
      exact hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨Q, l, h, h'⟩))
    have hle : ∀ e : E, (e ≠ 0 → v.1 e = 1) → v.1 e ≤ 1 := fun e he => by
      by_cases h : e = 0
      · simp [h]
      · exact (he h).le
    rw [hvol]
    simp only [place_normalization_step_holds.evaluationDet_eq_abs_det X b w f v.1 (T.fin v) (T.finPow v) hb hx hfv,
      place_normalization_step_holds.det_scaled_eval_eq, map_mul, map_prod, map_pow]
    have : Nonempty (Fin r → {Q : Place5 Qbar K // EnumeratesPlacesWithValues X b N Q}) := ⟨Q₁⟩
    apply le_antisymm
    · refine ciSup_le fun Q => ?_
      exact mul_le_one₀ (Finset.prod_le_one₀ (fun j _ => pow_nonneg (v.1.nonneg _) _)
        fun j _ => pow_le_one₀ (v.1.nonneg _) (hle _ (h2 _ _))) (v.1.nonneg _) (hle _ (h1 Q))
    · refine le_ciSup_of_le (Set.finite_range _).bddAbove Q₁ ?_
      rw [h1 Q₁ hDetNe, Finset.prod_eq_one fun j _ => by rw [h2 _ _ (hc j _), one_pow], mul_one]

end ArithmeticCore.BogomolovMiyaokaYauTheory.HodgeIndexProperty
