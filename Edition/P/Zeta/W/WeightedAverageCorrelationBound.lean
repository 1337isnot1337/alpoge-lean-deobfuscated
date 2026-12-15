/- Reading edition
Lifts deterministic shift-selection bounds for prime-shift correlations to weighted
averages over finite index sets, bounding the correlation of the weighted sum by
group-averaged mass products, weighted errors, and a damped-mass remainder.
-/

module

public import P.Zeta.T.TargetBlockApproximationDefinitions
public import P.Zeta.I.IntegrabilityAndMassLinearity
public import P.Zeta.P.ProductDistributionExpectations

@[expose] public section

namespace ZetaTheory.TargetApprox

open MeasureTheory ZetaTheory.TargetApprox.MassLinearity ZetaTheory.TargetApprox.ProductExpectation

variable {G : Type*} [Group G] [Fintype G]

theorem primeShiftCorrelation_weighted_avg_le {κ : Type*} [Fintype κ] (sh : G → ℕ → ℝ) (K0 : ℕ)
    (T η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (component2 : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ)
    (w : κ → ℕ → ℝ) (a : κ → ℝ) (err : κ → ℕ → ℝ) (R : ℝ)
    (hw0 : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s ∈ S i, w i s ≤ 1)
    (hPhiNonneg : ∀ τ b n k, 0 ≤ φ τ b n k)
    (hsupp : ∀ i, ∀ s ∈ S i, ∀ u, shiftedStepFunction η (φ (component2 i) ⌊(s : ℝ) * η⌋₊ (num i)) s u ≠ 0 →
      a i ≤ u ∧ u < a i + 1 / 2)
    (hQ : ∀ (J : Finset κ) (st : κ → ℕ), (∀ i ∈ J, st i ∈ S i) →
      primeShiftCorrelation sh K0 T (stepSum η φ (fun i : J => component2 i) (fun i : J => num i)
          (fun i : J => st i)) ≤
        dampedMass T (stepSum η φ (fun i : J => component2 i) (fun i : J => num i) (fun i : J => st i)) *
            mass2 T (stepSum η φ (fun i : J => component2 i) (fun i : J => num i)
              (fun i : J => st i)) / Fintype.card G +
          ∑ i ∈ J, err i (st i) +
          R * (1 + dampedMass T (stepSum η φ (fun i : J => component2 i) (fun i : J => num i)
            (fun i : J => st i)))) :
    primeShiftCorrelation sh K0 T (stepExpansion η φ component2 num S w) ≤
      dampedMass T (stepExpansion η φ component2 num S w) * mass2 T (stepExpansion η φ component2 num S w) /
          Fintype.card G +
        ∑ i, ∑ s ∈ S i, w i s * (err i s +
          dampedMass T (stepAtom η φ (component2 i) (num i) s) *
            mass2 T (stepAtom η φ (component2 i) (num i) s) / Fintype.card G) +
        R * (1 + dampedMass T (stepExpansion η φ component2 num S w)) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : κ → Finset (Option ℕ), ∀ i, t i = Finset.insertNone (S i) :=
    ⟨fun i => Finset.insertNone (S i), fun _ => rfl⟩
  obtain ⟨p, hpn, hps⟩ : ∃ p : κ → Option ℕ → ℝ, (∀ i, p i none = 1 - ∑ s ∈ S i, w i s) ∧
      ∀ i s, p i (some s) = w i s :=
    ⟨fun i o => Option.elim o (1 - ∑ s ∈ S i, w i s) (w i), fun _ => rfl, fun _ _ => rfl⟩
  have hp1 : ∀ i, ∑ o ∈ t i, p i o = 1 := fun i => by
    rw [ht i, Finset.sum_insertNone, hpn]
    simp only [hps]
    ring
  have hp0 : ∀ i, ∀ o ∈ t i, 0 ≤ p i o := by
    intro i o _
    cases o with
    | none => rw [hpn]; linarith [hw1 i]
    | some s => rw [hps]; exact hw0 i s
  have hP0 : ∀ c ∈ Fintype.piFinset t, 0 ≤ ∏ k, p k (c k) := fun c hc =>
    Finset.prod_nonneg fun k _ => hp0 k (c k) (Fintype.mem_piFinset.mp hc k)
  obtain ⟨X, hXNone, hXs⟩ : ∃ X : κ → Option ℕ → G → ℝ → ℝ, (∀ i τ u, X i none τ u = 0) ∧
      ∀ i s τ u, X i (some s) τ u = stepAtom η φ (component2 i) (num i) s τ u :=
    ⟨fun i o => Option.elim o 0 (fun s => stepAtom η φ (component2 i) (num i) s),
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hXm : ∀ i o τ, Measurable (X i o τ) := by
    intro i o τ
    cases o with
    | none =>
      rw [show X i none τ = fun _ => 0 from funext (hXNone i τ)]
      exact measurable_const
    | some s =>
      rw [show X i (some s) τ = stepAtom η φ (component2 i) (num i) s τ from funext (hXs i s τ)]
      exact measurable_singleStep _ _ _ _ _ _
  have hXBounded : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |X i o τ u| ≤ C := by
    intro i o τ
    cases o with
    | none => exact ⟨0, fun u _ => by rw [hXNone, abs_zero]⟩
    | some s =>
      obtain ⟨C, hC⟩ := bounded_above_singleStep η φ (component2 i) (num i) s τ |T|
      exact ⟨C, fun u hu => by rw [hXs]; exact hC u hu⟩
  have hXNonneg : ∀ i o τ u, 0 ≤ X i o τ u := by
    intro i o τ u
    cases o with
    | none => simp [hXNone]
    | some s =>
      rw [hXs]
      unfold stepAtom
      split_ifs
      · exact first_variable_coeff_nonneg2 (fun k => hPhiNonneg _ _ _ k) _ _
      · exact le_rfl
  have hBounded4 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |p i o * X i o τ u| ≤ C := fun i o τ => by
    obtain ⟨D, hD⟩ := hXBounded i o τ
    exact ⟨|p i o| * D, fun u hu => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD u hu) (abs_nonneg _)⟩
  have hSumBounded : ∀ i τ, ∃ C : ℝ, ∀ u ≤ |T|, |∑ o ∈ t i, p i o * X i o τ u| ≤ C := fun i τ =>
    bounded_sum_on_iic (t i) (fun o u => p i o * X i o τ u) |T| fun o _ => hBounded4 i o τ
  have hSumMeas : ∀ i τ, Measurable (fun u => ∑ o ∈ t i, p i o * X i o τ u) := fun i τ =>
    Finset.measurable_sum _ fun o _ => (hXm i o τ).const_mul _
  have hSupp : ∀ i s τ v, stepAtom η φ (component2 i) (num i) s τ v ≠ 0 →
      component2 i = τ ∧ shiftedStepFunction η (φ (component2 i) ⌊(s : ℝ) * η⌋₊ (num i)) s v ≠ 0 := by
    intro i s τ v h
    by_cases hτ : component2 i = τ
    · subst hτ
      simpa [stepAtom] using h
    · simp [stepAtom, hτ] at h
  have hSep : ∀ i, ∀ o ∈ t i, ∀ o' ∈ t i, ∀ d : ℝ, 1 / 2 < d → ∀ τ σ u,
      X i o τ (u - d) * X i o' σ u = 0 := by
    intro i o ho o' ho' d hd τ σ u
    cases o with
    | none => rw [hXNone, zero_mul]
    | some s =>
      cases o' with
      | none => rw [hXNone, mul_zero]
      | some s' =>
        rw [ht i] at ho ho'
        have hs : s ∈ S i := Finset.some_mem_insertNone.mp ho
        have hs' : s' ∈ S i := Finset.some_mem_insertNone.mp ho'
        rw [hXs, hXs]
        by_contra hNonzero
        have h1 := (hSupp i s τ (u - d) (left_ne_zero_of_mul hNonzero)).2
        have h2 := (hSupp i s' σ u (right_ne_zero_of_mul hNonzero)).2
        have hb1 := (hsupp i s hs (u - d) h1).1
        have hb2 := (hsupp i s' hs' u h2).2
        linarith
  have hHalfLt : ∀ q : ℕ, q.Prime → ∀ j : ℕ, 1 ≤ j → 1 / 2 < (j : ℝ) * Real.log q := by
    intro q hq j hj
    have h2 : Real.log 2 ≤ Real.log q :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq.two_le)
    have h3 := Real.log_two_gt_d9
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  obtain ⟨F, hF⟩ : ∃ F : (κ → Option ℕ) → G → ℝ → ℝ, ∀ c τ u, F c τ u = ∑ i, X i (c i) τ u :=
    ⟨fun c τ u => ∑ i, X i (c i) τ u, fun _ _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : G → ℝ → ℝ, ∀ τ u, M τ u = ∑ i, ∑ o ∈ t i, p i o * X i o τ u :=
    ⟨fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u, fun _ _ => rfl⟩
  have hMeas : ∀ c τ, Measurable (F c τ) := fun c τ => by
    rw [show F c τ = fun u => ∑ i, X i (c i) τ u from funext (hF c τ)]
    exact Finset.measurable_sum _ fun i _ => hXm i (c i) τ
  have hBounded : ∀ c τ, ∃ C : ℝ, ∀ u ≤ |T|, |F c τ u| ≤ C := fun c τ => by
    obtain ⟨C, hC⟩ := bounded_sum_on_iic Finset.univ (fun i u => X i (c i) τ u) |T| fun i _ => hXBounded i (c i) τ
    exact ⟨C, fun u hu => by rw [hF]; exact hC u hu⟩
  have hMEq2 : stepExpansion η φ component2 num S w = M := by
    funext τ u
    rw [hM]
    unfold stepExpansion
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp only [hXNone, hXs, hps, mul_zero, zero_add]
    by_cases h : component2 i = τ
    · subst h
      simp [stepAtom]
    · simp [stepAtom, h]
  have hEach : ∀ c ∈ Fintype.piFinset t, primeShiftCorrelation sh K0 T (F c) ≤
      dampedMass T (F c) * mass2 T (F c) / Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) +
        R * (1 + dampedMass T (F c)) := by
    intro c hc
    have hmem : ∀ i, c i ∈ Finset.insertNone (S i) := fun i => by
      rw [← ht i]; exact Fintype.mem_piFinset.mp hc i
    have hMem : ∀ i ∈ Finset.univ.filter (fun i => (c i).isSome), (c i).getD 0 ∈ S i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hi
      have h := hmem i
      rw [hs] at h ⊢
      exact Finset.some_mem_insertNone.mp h
    have h := hQ (Finset.univ.filter (fun i => (c i).isSome)) (fun i => (c i).getD 0) hMem
    have hcol : stepSum η φ (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => component2 i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => num i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => (c i).getD 0) = F c := by
      funext τ u
      rw [hF]
      unfold stepSum
      rw [Finset.sum_filter, Finset.sum_coe_sort (Finset.univ.filter (fun i => (c i).isSome))
        (fun i => if component2 i = τ then
          shiftedStepFunction η (φ τ ⌊(((c i).getD 0 : ℕ) : ℝ) * η⌋₊ (num i)) ((c i).getD 0) u else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hci : c i with _ | s
      · simp [hXNone]
      · simp [hXs, stepAtom]
    have hErrSum : ∑ i ∈ Finset.univ.filter (fun i => (c i).isSome), err i ((c i).getD 0) =
        ∑ i, Option.elim (c i) 0 (err i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases c i with _ | s <;> simp
    rw [hcol, hErrSum] at h
    exact h
  have hSumEq : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * primeShiftCorrelation sh K0 T (F c) =
      primeShiftCorrelation sh K0 T M := by
    unfold primeShiftCorrelation
    conv_lhs => rw [sum_weight_mul_sum_comm]
    refine Finset.sum_congr rfl fun q hq => ?_
    conv_lhs => rw [sum_weight_mul_sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hd : 1 / 2 < (j : ℝ) * Real.log q :=
      hHalfLt q (Finset.mem_filter.mp hq).2.1 j (Finset.mem_Icc.mp hj).1
    have hNonneg : 0 ≤ (j : ℝ) * Real.log q := by linarith
    conv_lhs => rw [sum_weight_mul_const_mul]
    congr 1
    conv_lhs => rw [sum_weight_mul_sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    conv_lhs => rw [sum_weight_mul_const_mul]
    congr 1
    conv_lhs => rw [sum_weight_mul_sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl fun c _ => (intervalIntegral.integral_const_mul (∏ k, p k (c k)) _).symm,
      ← intervalIntegral.integral_finsetSum fun c _ => by
        obtain ⟨C, hC⟩ := hBounded c τ
        obtain ⟨D, hD⟩ := hBounded c (g ^ j * τ)
        exact (intervalIntegrable_shift_mul_exp (hMeas c τ) (hMeas c _) hNonneg hC hD).const_mul _]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hShiftSum : ∑ i, (∑ o ∈ t i, p i o * X i o τ (u - j * Real.log q)) *
        (∑ o ∈ t i, p i o * X i o (g ^ j * τ) u) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun o ho => Finset.sum_eq_zero fun o' ho' => ?_
      have h0 := hSep i o ho o' ho' _ hd τ (g ^ j * τ) u
      calc p i o * X i o τ (u - j * Real.log q) * (p i o' * X i o' (g ^ j * τ) u)
          = p i o * p i o' * (X i o τ (u - j * Real.log q) * X i o' (g ^ j * τ) u) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hz2 : ∑ i, ∑ o ∈ t i, p i o * (X i o τ (u - j * Real.log q) * X i o (g ^ j * τ) u) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun o ho => by
        rw [hSep i o ho o ho _ hd τ (g ^ j * τ) u, mul_zero]
    calc ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) *
          (F c τ (u - j * Real.log q) * F c (g ^ j * τ) u * Real.exp (-u))
        = (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) *
            ((∑ i, X i (c i) τ (u - j * Real.log q)) * ∑ l, X l (c l) (g ^ j * τ) u)) *
              Real.exp (-u) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hF, hF]
          ring
      _ = M τ (u - j * Real.log q) * M (g ^ j * τ) u * Real.exp (-u) := by
          rw [sum_piFinset_sum_mul_sum t p hp1 (fun i o => X i o τ (u - j * Real.log q))
            (fun i o => X i o (g ^ j * τ) u), hShiftSum, hz2, hM, hM]
          ring
  have hFirstMoment : ∀ c, dampedMass T (F c) = ∑ i, dampedMass T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact damped_mass_sum _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => hXBounded i (c i) τ)
  have hMass : ∀ c, mass2 T (F c) = ∑ i, mass2 T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact mass_sum2 _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => hXBounded i (c i) τ)
  have hMEq : M = fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u := funext fun τ => funext (hM τ)
  have hEnergySum : dampedMass T M = ∑ i, ∑ o ∈ t i, p i o * dampedMass T (X i o) := by
    rw [hMEq, damped_mass_sum Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => hSumMeas i τ) (fun i _ τ => hSumBounded i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [damped_mass_sum (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => hBounded4 i o τ)]
    exact Finset.sum_congr rfl fun o _ => dampedMass_const_mul T (p i o) (X i o)
  have hMassSum : mass2 T M = ∑ i, ∑ o ∈ t i, p i o * mass2 T (X i o) := by
    rw [hMEq, mass_sum2 Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => hSumMeas i τ) (fun i _ τ => hSumBounded i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mass_sum2 (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => hBounded4 i o τ)]
    exact Finset.sum_congr rfl fun o _ => mass_const_mul T (p i o) (X i o)
  have hProbSum : ∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k) = 1 := sum_pi_finset_prod_eq_one t p hp1
  have hWeightedSum : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * dampedMass T (F c) = dampedMass T M := by
    simp_rw [hFirstMoment]
    rw [sum_piFinset_sum t p hp1 (fun i o => dampedMass T (X i o)), hEnergySum]
  have hProdSum : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (dampedMass T (F c) * mass2 T (F c)) =
      dampedMass T M * mass2 T M -
        ∑ i, (∑ o ∈ t i, p i o * dampedMass T (X i o)) * (∑ o ∈ t i, p i o * mass2 T (X i o)) +
        ∑ i, ∑ o ∈ t i, p i o * (dampedMass T (X i o) * mass2 T (X i o)) := by
    simp_rw [hFirstMoment, hMass]
    rw [sum_piFinset_sum_mul_sum t p hp1 (fun i o => dampedMass T (X i o)) (fun i o => mass2 T (X i o)),
      hEnergySum, hMassSum]
  have hErrSum2 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i) =
      ∑ i, ∑ s ∈ S i, w i s * err i s := by
    rw [sum_piFinset_sum t p hp1 (fun i o => Option.elim o 0 (err i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp [hps]
  have hAB : ∀ i, 0 ≤ (∑ o ∈ t i, p i o * dampedMass T (X i o)) * (∑ o ∈ t i, p i o * mass2 T (X i o)) := by
    intro i
    rcases le_total 0 T with hT | hT
    · exact mul_nonneg
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((dampedMass_mass_sign_properties T (X i o) (hXNonneg i o)).2.1 hT).1)
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((dampedMass_mass_sign_properties T (X i o) (hXNonneg i o)).2.1 hT).2)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((dampedMass_mass_sign_properties T (X i o) (hXNonneg i o)).2.2 hT).1)
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((dampedMass_mass_sign_properties T (X i o) (hXNonneg i o)).2.2 hT).2)
  have hW : ∑ i, ∑ o ∈ t i, p i o * (dampedMass T (X i o) * mass2 T (X i o)) =
      ∑ i, ∑ s ∈ S i, w i s * (dampedMass T (stepAtom η φ (component2 i) (num i) s) *
        mass2 T (stepAtom η φ (component2 i) (num i) s)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : X i none = fun _ _ => 0 := funext fun τ => funext (hXNone i τ)
    have hs : ∀ s, X i (some s) = stepAtom η φ (component2 i) (num i) s := fun s =>
      funext fun τ => funext (hXs i s τ)
    rw [ht i, Finset.sum_insertNone, hn]
    simp [hs, hps, dampedMass]
  have hN : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have hTotal : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * primeShiftCorrelation sh K0 T (F c) ≤
      ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (dampedMass T (F c) * mass2 T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + dampedMass T (F c))) :=
    Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (hEach c hc) (hP0 c hc)
  have hsplit : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (dampedMass T (F c) * mass2 T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + dampedMass T (F c))) =
      (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (dampedMass T (F c) * mass2 T (F c))) /
          Fintype.card G +
        (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i)) +
        R * (∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k)) +
        R * (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * dampedMass T (F c)) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have hErrBound : ∑ i, ∑ s ∈ S i, w i s * (err i s +
        dampedMass T (stepAtom η φ (component2 i) (num i) s) *
          mass2 T (stepAtom η φ (component2 i) (num i) s) / Fintype.card G) =
      ∑ i, ∑ s ∈ S i, w i s * err i s +
        (∑ i, ∑ s ∈ S i, w i s * (dampedMass T (stepAtom η φ (component2 i) (num i) s) *
          mass2 T (stepAtom η φ (component2 i) (num i) s))) / Fintype.card G := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have hNonneg2 : 0 ≤ (∑ i, (∑ o ∈ t i, p i o * dampedMass T (X i o)) *
      (∑ o ∈ t i, p i o * mass2 T (X i o))) / Fintype.card G :=
    div_nonneg (Finset.sum_nonneg fun i _ => hAB i) hN
  rw [hMEq2, hErrBound, ← hSumEq]
  refine hTotal.trans (le_of_eq_of_le hsplit ?_)
  have e : ∀ x y z n e r m : ℝ, (x - y + z) / n + e + r * 1 + r * m =
      x / n + (e + z / n) + r * (1 + m) - y / n := by
    intros; ring
  rw [hProbSum, hWeightedSum, hProdSum, hErrSum2, hW, e]
  linarith

end ZetaTheory.TargetApprox
