/- Reading edition
Defines statements for growth of good generator families and for refining approximate
bases. Proves them from inputs using nonarchimedean sum bounds and stability of coordinate
matching under small unipotent basis changes.
-/

import P.SurfaceInequalities.A.AdmissibleRescalingSpreadBounds
import P.SurfaceInequalities.P.PowerScaledValuationReduction

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame

open Module ValuedFunctionFields NumberField Coordinates4 Polynomial Val
open scoped NNReal Classical

def GoodGeneratorGrowthClaim : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s N g ν : ℕ) (b : Fin s → Qbar)
  (l : FinitePlace F) (W : Finset ℕ) (G : ∀ w, Fin (dim g w) → K), SectionPairData C X b N → genus2 Qbar K = g → 2 ≤ g →
  (∀ w ∈ W, 2 ≤ w) → l N.factorial = 1 → IsGoodGeneratorFamily C X g l ν G → ∀ v β, IsCompatible6 v l → ⇑v = valuationReal β → Good β X b W G ν

def ApproximateBasisRefinementClaim : Prop := ForallCurveData fun F K _ _ _ _ _ _ C => ∀ (X : Frame Qbar K) (s g ν : ℕ) (b : Fin s → Qbar)
  (l : FinitePlace F) (W : Finset ℕ) (e G : ∀ w, Fin (dim g w) → K) (v₀ : AbsoluteValue Qbar ℝ) (t κ : ℝ),
  GoodReductionData X b → genus2 Qbar K = g → 2 ≤ g → (∀ w ∈ W, 2 ≤ w) → 2 ∈ W → (∀ w ∈ W, ∀ j, C.IsDefinedOver F (e w j)) →
  (∀ w ∈ W, ∀ j, C.IsDefinedOver F (G w j)) → (∀ v β, IsCompatible6 v l → ⇑v = valuationReal β → Good β X b W G ν) → IsNonarchimedean v₀ → 0 < t →
  (∀ a : F, v₀ (up a) = l a ^ t) → (∀ w ∈ W, LocalCondition2 v₀ X b w (e w) (t * κ)) →
  ∃ c₀ : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ w i j, l (c₀ w i j) ≤ Real.exp κ) ∧
    ∀ (c : ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (ρ : F), l ρ < 1 →
      (∀ w ∈ W, ∀ i j, l (c w i j - c₀ w i j) * Real.exp κ ≤ l ρ) → (∀ w ∈ W, (c w).det ≠ 0) ∧
        (∀ v β, IsCompatible6 v l → ⇑v = valuationReal β → Good β X b W (changeBasisFamily e c) ν) ∧ ∀ v, IsCompatible6 v l → ∀ w ∈ W,
          ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) Qbar,
            (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, changeBasisFamily e c w i = G w i + ∑ j, A i j • G w j

section

variable {K : Type} [Field K] [Algebra Qbar K] {v : AbsoluteValue Qbar ℝ} (hWitness : IsNonarchimedean v) {N : ℕ}
  {e e' : Fin N → K} {t t' : ℕ → ℝ} {X : Frame Qbar K} {s : ℕ} {b : Fin s → Qbar}

include hWitness

theorem abs_sum_le_of_forall_le2 {ι : Type} (s : Finset ι) (a : ι → Qbar) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ s, v (a i) ≤ t) :
    v (∑ i ∈ s, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (hWitness a b).trans (max_le ha hb)) (by simpa) h

theorem bounded_coords_add_sum_smul {r : ℕ} (c : Fin r → Qbar) {ψ : K} {φ : Fin r → K} (h₀ : BogomolovMiyaokaYauTheory.CoordinateConditions v e N t ψ)
    (h : ∀ i, BogomolovMiyaokaYauTheory.CoordinateConditions v e N t' (φ i)) (hc : ∀ i j, v (c i) * t' j ≤ t j) : BogomolovMiyaokaYauTheory.CoordinateConditions v e N t (ψ + ∑ i, c i • φ i) := by
  choose a h1 h2 using h
  obtain ⟨a₀, rfl, h3⟩ := h₀
  refine ⟨fun j => a₀ j + ∑ i, c i * a i j, ?_, fun j hj => (hWitness _ _).trans (max_le (h3 j hj)
    (abs_sum_le_of_forall_le2 hWitness _ _ ((v.nonneg _).trans (h3 j hj)) fun i _ => ?_))⟩
  · simp only [h1, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
  · rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (h2 i j hj) (v.nonneg _)).trans (hc i j)

theorem matchesCoords_of_small_basis_change {w ν : ℕ} (li : LinearIndependent Qbar e) (n1 : LocalCondition2 v X b w e 0) (hApproxE : LocalCondition2 v X b w e' 0)
    {A : Matrix (Fin N) (Fin N) Qbar} (he : ∀ i, e' i = e i + ∑ j, A i j • e j) (ht : ∀ j, t j ≤ 1)
    (hA : ∀ i j, v (A i j) ≤ t j) (htLe5 : ∀ j < ν, t j ≤ t' j) {φ : K} (h : BogomolovMiyaokaYauTheory.CoordinateConditions v e N t φ) : BogomolovMiyaokaYauTheory.CoordinateConditions v e' ν t' φ := by
  obtain ⟨c, rfl, hc⟩ := h
  obtain ⟨c', h'⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1
    (show ∑ j, c j • e j ∈ Submodule.span Qbar (.range e') by
      rw [hApproxE.1, ← n1.1]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have int : ∀ i, v (c' i) ≤ 1 := fun i => by
    have a1 := (hApproxE.2 c').1
    have a2 := (n1.2 c).2
    rw [Real.exp_zero, one_mul] at a1 a2
    rw [h'] at a1
    exact (le_ciSup (Finite.bddAbove_range fun i => v (c' i)) i).trans (a1.trans (a2.trans
      (Real.iSup_le (fun j => (hc j j.2).trans (ht j)) zero_le_one)))
  have eq : ∀ j, c' j + ∑ i, c' i * A i j = c j := Fintype.linearIndependent_iffₛ.1 li _ _ (by
    rw [← h']
    simp only [he, smul_add, add_smul, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm])
  refine ⟨c', h'.symm, fun j hj => le_trans ?_ (htLe5 j hj)⟩
  rw [eq_sub_of_add_eq (eq j), sub_eq_add_neg]
  refine (hWitness _ _).trans (max_le (hc j j.2) ?_)
  rw [v.map_neg]
  refine abs_sum_le_of_forall_le2 hWitness _ _ ((v.nonneg _).trans (hc j j.2)) fun i _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (int i)).trans (hA i j)

theorem uniform_spread_gain_of_admissible {g n₀ n₁ ν T : ℕ} {G G' : ∀ w, Fin (dim g w) → K} {q : Qbar} {m : ℕ → ℕ} (hq : v q ≤ 1)
    (hm : ∀ j, m j ≤ T + 1) (li : LinearIndependent Qbar (G (2 * n₀ + n₁ + 1)))
    (n1 : LocalCondition2 v X b (2 * n₀ + n₁ + 1) (G (2 * n₀ + n₁ + 1)) 0)
    (hApproxE : LocalCondition2 v X b (2 * n₀ + n₁ + 1) (G' (2 * n₀ + n₁ + 1)) 0)
    (hA : ∀ w ∈ auxiliaryWeights n₀ n₁, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) Qbar,
      (∀ i j, v (A i j) ≤ v q ^ (T + 1)) ∧ ∀ i, G' w i = G w i + ∑ j, A i j • G w j)
    (h : WronskianProductCoordinateBounds v X n₀ n₁ G q ν m) : ValuationSeparation2 v X n₀ n₁ G' q ν m 0 := by
  have q0 := v.nonneg q
  have hPowLeOne : ∀ k, v q ^ k ≤ 1 := fun k => pow_le_one₀ q0 hq
  have hPowSuccLe : v q ^ (T + 1) ≤ v q := by simpa using pow_le_pow_of_le_one q0 hq (Nat.le_add_left 1 T)
  have lin : ∀ w ∈ auxiliaryWeights n₀ n₁, ∀ (t t' : ℕ → ℝ) (f : K →ₗ[Qbar] K) i, (∀ j, 0 ≤ t' j ∧ v q ^ (T + 1) * t' j ≤ t j) →
      BogomolovMiyaokaYauTheory.CoordinateConditions v (G (2 * n₀ + n₁ + 1)) _ t (f (G w i)) → (∀ j, BogomolovMiyaokaYauTheory.CoordinateConditions v (G (2 * n₀ + n₁ + 1)) _ t' (f (G w j))) →
        BogomolovMiyaokaYauTheory.CoordinateConditions v (G (2 * n₀ + n₁ + 1)) (dim g (2 * n₀ + n₁ + 1)) t (f (G' w i)) := fun w hw t t' f i ht h1 h2 => by
    obtain ⟨A, a1, a2⟩ := hA w hw
    simp only [a2, map_add, map_sum, map_smul]
    exact bounded_coords_add_sum_smul hWitness _ h1 h2 fun k j => (mul_le_mul_of_nonneg_right (a1 i k) (ht j).1).trans (ht j).2
  have hMainBound := fun w hw (t : ℕ → ℝ) (ht : ∀ j, 0 ≤ t j) f i h =>
    lin w hw t t f i (fun j => ⟨ht j, mul_le_of_le_one_left (ht j) (hPowLeOne _)⟩) (h i) h
  obtain ⟨A, a1, a2⟩ := hA (2 * n₀ + n₁ + 1) (by simp [auxiliaryWeights])
  refine ⟨fun i i' l => ?_, fun i l hi => ?_⟩
  · have t0 : ∀ j, 0 ≤ if j < ν then v q ^ m j else 1 := fun j => by split_ifs <;> positivity
    refine matchesCoords_of_small_basis_change hWitness li n1 hApproxE a2 (t := fun j => if j < ν then v q ^ m j else 1)
      (fun j => by split_ifs <;> simp [hPowLeOne]) (fun i j => (a1 i j).trans ?_) (fun j hj => by simp [hj]) ?_
    · split_ifs
      exacts [pow_le_pow_of_le_one q0 hq (hm j), hPowLeOne _]
    refine hMainBound n₁ (by simp [auxiliaryWeights]) _ t0 (.mulLeft Qbar _) l fun l => ?_
    refine hMainBound n₀ (by simp [auxiliaryWeights]) _ t0 (.mulRight Qbar (G n₁ l) ∘ₗ
      (.mulLeft Qbar (G' n₀ i) ∘ₗ X.D - .mulRight Qbar (X.D (G' n₀ i)))) i' fun i' => ?_
    exact hMainBound n₀ (by simp [auxiliaryWeights]) _ t0 (.mulRight Qbar (G n₁ l) ∘ₗ
      (.mulRight Qbar (X.D (G n₀ i')) - .mulLeft Qbar (G n₀ i') ∘ₗ X.D)) i fun i => h.wr i i' l
  · have t1 : ∀ (p : Prop) [Decidable p], v q ≤ (if p then v q else 1) ∧ (if p then v q else 1) ≤ 1 := fun p _ => by
      split_ifs <;> simp [hq]
    refine matchesCoords_of_small_basis_change hWitness li n1 hApproxE a2 (t := fun j => if ν ≤ i ∧ j < ν then v q else 1) (fun j => (t1 _).2)
      (fun i j => (a1 i j).trans (hPowSuccLe.trans (t1 _).1)) (fun j hj => by simp [hi, hj]) ?_
    refine hMainBound _ (by simp [auxiliaryWeights]) _ (fun j => q0.trans (t1 _).1) (.mulLeft Qbar _) l fun l => ?_
    exact lin 2 (by simp [auxiliaryWeights]) _ (fun _ => 1) (.mulRight Qbar (G _ l)) i
      (fun j => ⟨zero_le_one, (mul_one _).trans_le (hPowSuccLe.trans (t1 _).1)⟩) (h.sq i l)
      fun i => (h.sq i l).imp fun c h => ⟨h.1, fun j hj => (h.2 j hj).trans (t1 _).2⟩

end

theorem good_generator_growth_of_inputs (hPL : PlaceProperties) (hWeight28 : MainInputs2) (hScaling5 : LocalValuationScaling) (hInput60 : FiniteRadiiOfRestrictedValuationRings) (hW : WronskianCondition) (hO : ControlledApproxCriterion) :
    GoodGeneratorGrowthClaim := by
  intro F K _ _ _ _ _ _ n C X s N g ν b l W G hP hgen hg hgBound hgAux ⟨T, h1, h2⟩ v β hA hWitness
  obtain ⟨P⟩ := hPL.exists_primes_under_ker_containing_and_avoiding F
  have hDegLeN : indexWeight X ≤ N := by have := hP.le; omega
  have hvEq : ∀ x, v x = (β x : ℝ) := fun x => congrFun hWitness x
  have hFactorialVal : v (N.factorial : Qbar) = 1 := hA.natCast_eq_one_of_place_eq_one hgAux
  have hBetaFactorial : β (N.factorial : Qbar) = 1 := by
    have := hFactorialVal; rw [hvEq] at this; exact_mod_cast this
  have hvp : v (P.p l : Qbar) < 1 := hA.natCast_lt_one_of_place_lt_one (P.lt l)
  have hBetaPLt : β (P.p l : Qbar) < 1 := by
    have := hvp; rw [hvEq] at this; exact_mod_cast this
  have hp0 : P.p l ≠ 0 := (P.prime l).ne_zero
  obtain ⟨hCA, hCB⟩ := h2 v (fun a => hA.apply_le_one a)
  have hCoverBound : ∀ c, ∀ ρ > 0, ∀ μ, IsGaussValuationAt β X.x c ρ μ → ∃ θ : K, θ ≠ 0 ∧ (μ θ : ℝ) * ρ ≤ 1 ∧
      (∀ w ≥ 2, ∀ j, μ (G w j / θ ^ w) ≤ 1) ∧ ({φ ∈ μ.valuationSubring | C.IsDefinedOver F φ} ∉ T →
        (∀ w ≥ 2, ∀ j, ∃ a, μ (G w j / θ ^ w - algebraMap Qbar K a) < 1) ∧
        ∀ j : Fin (dim g 2), ν ≤ j → (μ (G 2 j) : ℝ) * ρ ^ 2 < 1) := by
    intro c ρ hρ μ hD
    obtain ⟨hL, -, hS⟩ := hScaling5 K X s b hP.branch v β N hWitness hDegLeN c ρ hρ μ hD
    obtain ⟨θ, hThetaNe9, hMuBound, hThetaLeG, hConseq⟩ := hCB _ hL
    have hE := μ.isEquiv_valuation_valuationSubring
    refine ⟨θ, hThetaNe9, ?_, fun w hw j => hThetaLeG w hw j, fun hT => ?_⟩
    · have := (hS 1 θ).1 hMuBound
      rwa [hFactorialVal, one_pow, one_mul, pow_one] at this
    · obtain ⟨h3, h4⟩ := hConseq hT
      refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
      · obtain ⟨a, ha⟩ := h3 w hw j
        exact ⟨a, hE.lt_one_iff_lt_one.2 ((ValuationSubring.mem_nonunits_iff _).1 ha)⟩
      · have := (hS 2 (G 2 j)).2 (h4 j hj)
        rwa [hFactorialVal, one_pow, one_mul] at this
  refine ⟨fun w hw => ?_, fun w hw j c ρ hρ μ hD => ?_, fun i => ?_⟩
  · have hwMulLe := hgBound w hw
    rw [← hWitness]
    refine hO K X s b hP.branch v β N w _ (P.p l) (G w) hWitness hDegLeN hFactorialVal hp0 hvp (by omega)
      (((hWeight28 K X).1 g w hgen hg hwMulLe).2 _ (h1 w hwMulLe).1) (h1 w hwMulLe).1 (fun j c ρ hρ μ hD => ?_) (hCA w hwMulLe)
    obtain ⟨θ, hThetaNe9, hThetaVal2, hThetaLeG, -⟩ := hCoverBound c ρ hρ μ hD
    exact GrowthBasisReduction.low hThetaNe9 hρ hThetaVal2 (hThetaLeG w hwMulLe j)
  · obtain ⟨θ, hThetaNe9, hThetaVal2, hThetaLeG, -⟩ := hCoverBound c ρ hρ μ hD
    exact GrowthBasisReduction.low hThetaNe9 hρ hThetaVal2 (hThetaLeG w (hgBound w hw) j)
  · have hR := hInput60 F K n C X s N b β (P.p l) T i hP hp0 hBetaPLt
    refine ⟨hR.toFinset, fun ρ hρ hRMem μ hD => ?_⟩
    have hT : {φ ∈ μ.valuationSubring | C.IsDefinedOver F φ} ∉ T := fun h => hRMem (hR.mem_toFinset.2 ⟨hρ, μ, hD, h⟩)
    obtain ⟨θ, hThetaNe9, hThetaVal2, hThetaLeG, hConseq⟩ := hCoverBound (b i) ρ hρ μ hD
    obtain ⟨h3, h4⟩ := hConseq hT
    refine ⟨fun w hw j j' => ?_, h4⟩
    have hwMulLe := hgBound w hw
    obtain ⟨a, ha⟩ := h3 w hwMulLe j
    obtain ⟨a', ha'⟩ := h3 w hwMulLe j'
    exact hW K X s b hP.branch β N w hDegLeN hBetaFactorial (b i) ρ hρ μ hD θ (G w j) (G w j') a a' hThetaNe9 hThetaVal2
      (hThetaLeG w hwMulLe j) (hThetaLeG w hwMulLe j') ha ha'

theorem basis_refinement_of_inputs (T : Val.BoxEstimates) (hR : RationalityFacts) (hF : MainInputs2) (hM : GrowthStableUnderPerturbation) : ApproximateBasisRefinementClaim := by
  intro F K _ _ _ _ _ _ n C X s g ν b l W e G v₀ t κ hP hg h2 hW hWAux he heAux G2 hWitness ht htAux hn
  have a₀ : IsCompatible6 v₀ l := ⟨hWitness, t, ht, htAux⟩
  obtain ⟨β₀, hβ₀⟩ := T.init3 Qbar v₀ (abs_nat_cast_le_one hWitness)
  have li := fun w hw => ((hF K X).1 g w hg h2 (hW w hw)).2
  have co : ∀ w ∈ W, ∀ (f f' : Fin (dim g w) → K) (δ δ' : ℝ), δ + δ' = t * κ → LocalCondition2 v₀ X b w f δ →
      LocalCondition2 v₀ X b w f' δ' → (∀ j, C.IsDefinedOver F (f j)) → (∀ j, C.IsDefinedOver F (f' j)) →
      ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
        ∀ i, f' i = ∑ j, up (c i j) • f j := by
    intro w hw f f' δ δ' hδ n1 hApproxE r1 r2
    have : ∀ i, ∃ c : Fin (dim g w) → F, (∀ j, l (c j) ≤ Real.exp κ) ∧ f' i = ∑ j, up (c j) • f j := fun i => by
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Qbar).1
        (show f' i ∈ Submodule.span Qbar (.range f) by rw [n1.1, ← hApproxE.1]; exact Submodule.subset_span ⟨i, rfl⟩)
      choose c hc using (hR F K n C).2.1 _ f a (li w hw f n1.1) r1 (ha ▸ r2 i)
      refine ⟨c, fun j => ?_, by simp only [hc, ha]⟩
      have hSupLe7 := (le_ciSup (Finite.bddAbove_range fun j => v₀ (a j)) j).trans (n1.2 a).1
      have hLe58 := (hApproxE.2 (Pi.single i 1)).2
      rw [show ∑ j, (Pi.single i 1 : _ → Qbar) j • f' j = f' i by simp [Pi.single_apply]] at hLe58
      rw [ha] at hSupLe7
      rw [← Real.rpow_le_rpow_iff (apply_nonneg _ _) (Real.exp_pos _).le ht, ← htAux, hc, ← Real.exp_mul, mul_comm, ← hδ,
        Real.exp_add]
      exact hSupLe7.trans (mul_le_mul_of_nonneg_left (hLe58.trans (mul_le_of_le_one_right (Real.exp_pos _).le
        (iSup_single_le_one v₀ i))) (Real.exp_pos _).le)
    choose c h1 h2 using this
    exact ⟨c, h1, h2⟩
  have hBaseVals : ∀ w ∈ W, LocalCondition2 v₀ X b w (G w) 0 := fun w hw => hβ₀ ▸ (G2 v₀ β₀ a₀ hβ₀).controlled_approx_of_same_point w hw
  have : ∀ w, ∃ c : Matrix (Fin (dim g w)) (Fin (dim g w)) F, (∀ i j, l (c i j) ≤ Real.exp κ) ∧
      (w ∈ W → ∀ i, G w i = ∑ j, up (c i j) • e w j) := fun w => by
    by_cases hw : w ∈ W
    · exact (co w hw _ _ _ 0 (add_zero _) (hn w hw) (hBaseVals w hw) (he w hw) (heAux w hw)).imp fun c h => ⟨h.1, fun _ => h.2⟩
    · exact ⟨0, fun i j => by simpa using (Real.exp_pos _).le, fun h => absurd h hw⟩
  choose c₀ h₀ h₁ using this
  refine ⟨c₀, h₀, fun c ρ hρ hc => ?_⟩
  have mat : ∀ v, IsCompatible6 v l → ∀ w ∈ W, ∃ A : Matrix (Fin (dim g w)) (Fin (dim g w)) Qbar,
      (∀ i j, v (A i j) ≤ v (up ρ)) ∧ ∀ i, changeBasisFamily e c w i = G w i + ∑ j, A i j • G w j := fun v hWitness w hw => by
    obtain ⟨c', hSupLe7, hLe58⟩ := co w hw _ _ 0 _ (zero_add _) (hBaseVals w hw) (hn w hw) (heAux w hw) (he w hw)
    refine ⟨fun i k => ∑ j, up ((c w i j - c₀ w i j) * c' j k), fun i k => abs_sum_le_of_forall_le2 hWitness.1 _ _ (v.nonneg _) fun j _ => ?_,
      fun i => ?_⟩
    · rw [hWitness.apply_up_le_iff, map_mul]
      exact (mul_le_mul_of_nonneg_left (hSupLe7 j k) (apply_nonneg _ _)).trans (hc w hw i j)
    · simp only [Finset.sum_smul, map_mul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, ← hLe58]
      rw [h₁ w hw i, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← add_smul, ← map_add, add_sub_cancel]
  have good : ∀ v β, IsCompatible6 v l → ⇑v = valuationReal β → Good β X b W (changeBasisFamily e c) ν := fun v β hWitness hβ =>
    hM K X s b hP β W g ν G _ hWAux (G2 v β hWitness hβ) fun w hw => (mat v hWitness w hw).imp fun A h => ⟨fun i j => by
      have := (h.1 i j).trans_lt ((hWitness.apply_up_lt_one_iff ρ).2 hρ)
      rw [hβ] at this
      exact_mod_cast this, h.2⟩
  refine ⟨fun w hw h => ?_, good, mat⟩
  obtain ⟨a, a0, a1⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  refine a0 (funext fun i => (map_eq_zero (algebraMap F Qbar)).1 (Fintype.linearIndependent_iff.1
    (li w hw _ ((good v₀ β₀ a₀ hβ₀).controlled_approx_of_same_point w hw).1) (fun i => up (a i)) ?_ i))
  simp only [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, show ∑ i, a i * c w i j = 0 from congrFun a1 j, map_zero, zero_smul]

end ArithmeticCore.BogomolovMiyaokaYauTheory.TangentFrame
