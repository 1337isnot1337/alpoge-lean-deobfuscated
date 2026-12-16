/- Reading edition
Defines admissible weight bounds and the supremum lift of a functional to an extended
index type. Proves the lift is monotone, normalized, respects the bounds and extends the
original functional.
-/

module

public import Q.SpecialSubvarieties.M.MarginalsAndGeodesicSquareInequalities

@[expose] public section

open Finset TensorRestrictions Place2

namespace AuxiliaryTheory.FirstMomentExtension

set_option linter.unusedSectionVars false

variable {K V J : Type} [Field K] [Fintype V] [DecidableEq V] [Inhabited V] [Fintype J]
  [DecidableEq J]

structure AdmissibleBounds (φ : FiniteTensor K V → ℝ) (𝒲 : Set (FiniteTensor K (V ⊕ J) × ℝ)) : Prop where
  one : (1, 1) ∈ 𝒲
  mul : ∀ w ∈ 𝒲, ∀ w' ∈ 𝒲, (w.1 * w'.1, w.2 * w'.2) ∈ 𝒲
  pos : ∀ w ∈ 𝒲, 0 < w.2
  le : ∀ w ∈ 𝒲, ∀ f, φ (ofFunction (contractRight f w.1.f)) ≤ w.2

noncomputable def lift (φ : FiniteTensor K V → ℝ) (𝒲 : Set (FiniteTensor K (V ⊕ J) × ℝ)) (U : FiniteTensor K (V ⊕ J)) : ℝ :=
  sSup {r | ∃ w ∈ 𝒲, ∃ f, r = φ (ofFunction (contractRight f (tensor2 U.f w.1.f))) / w.2}

variable {φ : FiniteTensor K V → ℝ} {𝒲 : Set (FiniteTensor K (V ⊕ J) × ℝ)}

private lemma one_f_eq_one (y : V ⊕ J → Unit) : (1 : FiniteTensor K (V ⊕ J)).f y = 1 := rfl

private lemma mul_f_eq_tensor (S T : FiniteTensor K (V ⊕ J)) : (S * T).f = tensor2 S.f T.f := rfl

theorem AdmissibleBounds.small (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) (U : FiniteTensor K (V ⊕ J)) (hU : U ≼ 1) {w}
    (hm : w ∈ 𝒲) (f) : φ (ofFunction (contractRight f (tensor2 U.f w.1.f))) ≤ w.2 :=
  let ⟨f', hf⟩ := exists_related_marginal ((hU.mul (TensorRestricts.refl2 w.1.f)).trans
    (TensorRestricts.sub' (fun _ z => z.2) fun x => one_mul _)) f
  (h.upper_companion hf).trans (hw.le w hm f')

theorem AdmissibleBounds.marginal_le_lift_mul (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) (U : FiniteTensor K (V ⊕ J)) {w} (hm : w ∈ 𝒲) (f) :
    φ (ofFunction (contractRight f (tensor2 U.f w.1.f))) ≤ lift φ 𝒲 U * w.2 :=
  (div_le_iff₀ (hw.pos w hm)).1 <| le_csSup ⟨_, by
    classical
    rintro _ ⟨w, hm, f, rfl⟩
    exact (div_le_iff₀ (hw.pos w hm)).2 <| h.val_sum_le_log_card
      (fun y => contractRight f (tensor2 (fun x => if x = y then U.f y else 0) w.1.f))
      (fun x => by simp only [contractRight, tensor2]; rw [sum_comm]; simp [ite_mul, mul_ite])
      fun y => hw.small h (ofFunction fun x => if x = y then U.f y else 0)
        (point_mass_restricts_of_ne_zero U.f y (1 : FiniteTensor K (V ⊕ J)).f (fun _ => ()) one_ne_zero) hm f⟩ ⟨w, hm, f, rfl⟩

private lemma valuation_le_lift_mul_bound (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) {X : Type} [Fintype X] {S : (V ⊕ J → X) → K} (U) {w}
    (hm : w ∈ 𝒲) (hS : TensorRestricts S (tensor2 U.f w.1.f)) (f : J → X → K) : φ (ofFunction (contractRight f S)) ≤ lift φ 𝒲 U * w.2 :=
  let ⟨f', hf⟩ := exists_related_marginal hS f; (h.upper_companion hf).trans (hw.marginal_le_lift_mul h U hm f')

theorem AdmissibleBounds.lift_le_of_contraction_bound (hw : AdmissibleBounds φ 𝒲) (U : FiniteTensor K (V ⊕ J)) {b : ℝ}
    (H : ∀ w ∈ 𝒲, ∀ f, φ (ofFunction (contractRight f (tensor2 U.f w.1.f))) ≤ b * w.2) : lift φ 𝒲 U ≤ b :=
  csSup_le ⟨_, (1, 1), hw.one, 0, rfl⟩ <| by
    rintro _ ⟨w, hm, f, rfl⟩; exact (div_le_iff₀ (hw.pos w hm)).2 (H w hm f)

theorem AdmissibleBounds.edgeSigmaTensor (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) : AsympRestriction (lift φ 𝒲) :=
  ⟨fun S T hST => hw.lift_le_of_contraction_bound S fun w hm => valuation_le_lift_mul_bound hw h T hm (hST.mul (TensorRestricts.refl2 _)),
    fun X _ F G => hw.lift_le_of_contraction_bound _ fun w hm f => ((h.upper_companion (TensorRestricts.sub' (fun _ x => x) fun x => by
      simp [contractRight, tensor2, add_mul, mul_add, sum_add_distrib])).trans ((h.add ..).trans
      (add_le_add (hw.marginal_le_lift_mul h (ofFunction F) hm f) (hw.marginal_le_lift_mul h (ofFunction G) hm f)))).trans_eq
      (add_mul ..).symm,
    fun X _ => le_antisymm (hw.lift_le_of_contraction_bound _ fun w hm f => by
      simp [show contractRight f (tensor2 0 w.1.f) = 0 from funext fun _ => by simp [contractRight, tensor2], h.zero])
      (by simpa using (h.toAsympRestriction.nonneg2 _).trans
            (hw.marginal_le_lift_mul h (ofFunction (0 : (V ⊕ J → X) → K)) hw.one 0))⟩

theorem AdmissibleBounds.lift_one (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) : lift φ 𝒲 1 = 1 := by
  refine le_antisymm (hw.lift_le_of_contraction_bound 1 fun w hm f => (hw.small h 1 (TensorRestricts.refl2 _) hm f).trans_eq
    (one_mul _).symm) ?_
  simpa using (h.one_le_height _ (fun _ => ((), ())) (by
    simp [contractRight, tensor2, one_f_eq_one, show Fintype.card (1 : FiniteTensor K (V ⊕ J)).X = 1 from rfl])).trans
    (hw.marginal_le_lift_mul h 1 hw.one fun _ _ => 1)

theorem AdmissibleBounds.lift_weighted_mul_le (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) {w} (hm : w ∈ 𝒲) (U : FiniteTensor K (V ⊕ J)) :
    lift φ 𝒲 (w.1 * U) ≤ w.2 * lift φ 𝒲 (1 * U) :=
  hw.lift_le_of_contraction_bound _ fun w' hm' f => (valuation_le_lift_mul_bound hw h (1 * U) (hw.mul w hm w' hm')
    (TensorRestricts.sub' (fun _ z => (((), z.1.2), z.1.1, z.2)) fun x => by simp only [tensor2, mul_f_eq_tensor, one_f_eq_one]; ring)
    f).trans_eq (by dsimp only; ring)

theorem AdmissibleBounds.lift_ignoreExtra_mul_le (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) (T : FiniteTensor K V) (U : FiniteTensor K (V ⊕ J)) :
    lift φ 𝒲 (ofFunction (ignoreExtra J T.f) * U) ≤ φ T * lift φ 𝒲 (1 * U) :=
  hw.lift_le_of_contraction_bound _ fun w hm f => by
    obtain ⟨f', hf⟩ := exists_related_marginal (S := tensor2 (ofFunction (ignoreExtra J T.f) * U).f w.1.f)
      (T := tensor2 (ignoreExtra J T.f) (tensor2 (1 * U).f w.1.f))
      (TensorRestricts.sub' (fun _ z => (z.1.1, ((), z.1.2), z.2)) fun x => by
        simp only [tensor2, mul_f_eq_tensor, one_f_eq_one, ignoreExtra]; ring) f
    rw [marginal_prod_ignoreExtra] at hf
    exact (h.upper_companion hf).trans_eq (h.mul' ..) |>.trans
      ((mul_le_mul_of_nonneg_left (hw.marginal_le_lift_mul h (1 * U) hm _)
      (h.toAsympRestriction.nonneg2 T)).trans_eq (mul_assoc ..).symm)

theorem AdmissibleBounds.le_lift_ignoreExtra_mul (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) (T : FiniteTensor K V) (U : FiniteTensor K (V ⊕ J)) :
    φ T * lift φ 𝒲 (1 * U) ≤ lift φ 𝒲 (ofFunction (ignoreExtra J T.f) * U) := by
  classical
  rcases (h.toAsympRestriction.nonneg2 T).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; exact (hw.edgeSigmaTensor h).nonneg2 _
  obtain ⟨t, -⟩ := Function.ne_iff.1 fun e : T.f = 0 =>
    h0.ne' (show φ (ofFunction T.f) = 0 by rw [e]; exact h.zero _)
  rw [mul_comm, ← le_div_iff₀ h0]
  refine hw.lift_le_of_contraction_bound _ fun w hm f => ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' h0, ← h.mul' T.f]
  let F : J → T.X × _ → K := fun j s => if s.1 = t default then f j s.2 else 0
  rw [show tensor2 T.f (contractRight f (tensor2 (1 * U).f w.1.f)) = contractRight F (tensor2 (ignoreExtra J T.f) (tensor2 (1 * U).f w.1.f)) by
    rw [marginal_prod_ignoreExtra]; congr 2; ext j u; simp [F]]
  exact valuation_le_lift_mul_bound hw h _ hm (TensorRestricts.sub' (fun _ z => ((z.1, z.2.1.2), z.2.2)) fun x => by
    simp only [tensor2, mul_f_eq_tensor, one_f_eq_one, ignoreExtra]; ring) F

theorem AdmissibleBounds.exists_separating_functional (hw : AdmissibleBounds φ 𝒲) (h : SubFamily φ) : ∃ φ' : FiniteTensor K (V ⊕ J) → ℝ, SubFamily φ' ∧
    (∀ w ∈ 𝒲, φ' w.1 ≤ w.2) ∧ ∀ T : FiniteTensor K V, φ' (ofFunction (ignoreExtra J T.f)) = φ T := by
  obtain ⟨φ', h', hR⟩ := (hw.edgeSigmaTensor h).toFamily2 (hw.lift_one h)
    ((Set.range fun w : 𝒲 => (1, w.1.1, w.1.2, 1)) ∪
      Set.range (fun T => (φ T, 1, 1, ofFunction (ignoreExtra J T.f))) ∪
      Set.range fun T => (1, ofFunction (ignoreExtra J T.f), φ T, 1)) (by
      rintro _ ((⟨⟨w, hm⟩, rfl⟩ | ⟨T, rfl⟩) | ⟨T, rfl⟩) U
      · simpa using hw.lift_weighted_mul_le h hm U
      · simpa using hw.le_lift_ignoreExtra_mul h T U
      · simpa using hw.lift_ignoreExtra_mul_le h T U)
  exact ⟨φ', h', fun w hm => by simpa [h'.one] using hR _ (.inl (.inl ⟨⟨w, hm⟩, rfl⟩)), fun T =>
    le_antisymm (by simpa [h'.one] using hR _ (.inr ⟨T, rfl⟩))
      (by simpa [h'.one] using hR _ (.inl (.inr ⟨T, rfl⟩)))⟩

theorem ignoreExtra_marginal_restricts {X : Type} [Fintype X] (f : J → X → K) (W : (V ⊕ J → X) → K) :
    TensorRestricts (ignoreExtra J (contractRight f W)) W := by
  classical
  refine ⟨fun u x y => Sum.elim (fun _ => if y = x then 1 else 0) (fun j => f j y) u, fun z => ?_⟩
  rw [← (Equiv.sumArrowEquivProdArrow V J X).symm.sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun v => z (.inl v))]
  · simp [Fintype.prod_sum_type, ignoreExtra, contractRight]; rfl
  · intro a ha
    obtain ⟨v, hvNe⟩ := Function.ne_iff.1 ha
    exact sum_eq_zero fun t _ => by
      rw [Fintype.prod_sum_type, prod_eq_zero (mem_univ v) (by simp [hvNe]), zero_mul, zero_mul]

end AuxiliaryTheory.FirstMomentExtension
