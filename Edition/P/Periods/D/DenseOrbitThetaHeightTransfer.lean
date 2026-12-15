/- Reading edition
Transfers dense orbit height estimates to theta constants and assembles conditional bounds
with bounded discriminant, computable uniform constants or unrestricted discriminant.
-/

import P.Periods.T.TangentHeightBoundAssembly
import P.Periods.T.ThetaFormsOverBoundedGaloisExtensions
import P.Periods.E.ExplicitThetaTangentHeightComparison

namespace PeriodLatticeRealization

open AbelianVarietyGalois Height Module NumberField

def denseOrbitThetaHeightConstant (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N n : ℕ) : ℕ :=
  let d := traceModelDegreeBound g k N n
  let c := tangentHeightConstant e C g k N (thetaLogHeightComparisonBound g N) d * (n + 1)
  (c + (1 + c) * heightIterationBound g N d (1 + c * 2 + 4 ^ g * d) ^ 2 + 1) * d

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N n c c' : ℕ} {p : ℤ → Prop}

theorem ThetaHeightFromOrbitGrowth.mono (h : ThetaHeightFromOrbitGrowth g k N n c p) (hc : c ≤ c') : ThetaHeightFromOrbitGrowth g k N n c' p :=
  fun K _ A σ m X P z η a b d f q => by
    obtain ⟨L, f₁, f₂, i, y, r, deg, le⟩ := h K A σ m X P z η a b d f q
    have : 0 < c * η := by linarith [logHeight_nonneg y]
    exact ⟨L, f₁, f₂, i, y, r, deg.trans hc, le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc)
      (pos_of_mul_pos_right this c.cast_nonneg).le)⟩

theorem theta_bound_of_dense_orbit_estimate (level : AdmissibleUniformizationLevel g N) (h : ∀ (K : ComplexSubfield) [NumberField K] (L : Type) [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (o : DenseThetaOrbit g N L) η, finrank ℚ L ≤ traceModelDegreeBound g k N n →
      p (discr K) → o.HasThetaHeightBound η → (∀ e C c, HeightFunctions.EliminationBound e C → ThetaTangentHeightBound g N c → logHeight (o.y 0) ≤
        tangentHeightConstant e C g k N c (traceModelDegreeBound g k N n) * (η + 1 + Real.log |(discr K : ℝ)|)) →
      1 + logHeight (o.y 0) ≤ c * η) : ThetaHeightFromOrbitGrowth g k N n ((c + 1) * traceModelDegreeBound g k N n) p := by
  intro K _ A σ m X P z η hK hp dense hz hLevel
  have N₀ : N ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) level.2.1).ne'
  have even : Even N := even_iff_two_dvd.2 (.trans (by decide) level.2.2)
  obtain ⟨L, f₁, f₂, _, _, Y, deg, hDegSpec, -, rfl⟩ := X.exists_bounded_galois_realization N₀ (.trans (by decide) level.2.2) hK dense hz
  obtain ⟨o, D, e₁, e₂, -, hGrowthBound10, value, hValue⟩ := Y.exists_theta_orbit_and_conjugates N₀ even
  replace hGrowthBound10 := hGrowthBound10 η hLevel
  have hEtaNonneg : 0 ≤ η := nonneg_of_mul_nonneg_right hGrowthBound10.nonneg2 (Nat.cast_pos.2 finrank_pos)
  refine ⟨L, f₁, f₂, o.i, o.y 0, by rw [← hDegSpec, ← e₁, ← o.zero_smul_eq_thetaNull]; exact o.hMatchesClass 0,
    deg.trans (Nat.le_mul_of_pos_left _ c.succ_pos), (h K L o _ deg hp hGrowthBound10 fun e C c auxiliaryValue2 hBound =>
      o.logHeight_le_of_theta_height_bound auxiliaryValue2 hBound N₀ even Y.ne_zero deg e₁ e₂ D value hValue hGrowthBound10).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  gcongr
  · exact c.le_succ
  · exact (Nat.le_mul_of_pos_left _ finrank_pos).trans ((finrank_mul_finrank ℚ K L).trans_le deg)

theorem theta_bound_of_weighted_tangent (auxiliaryValue2 : HeightFunctions.EliminationBound e C) (level : AdmissibleUniformizationLevel g N) (k n : ℕ) :
    ThetaHeightFromOrbitGrowth g k N n (denseOrbitThetaHeightConstant e C g k N n) (·.natAbs ≤ n) :=
  theta_bound_of_dense_orbit_estimate level fun K _ L _ _ _ _ o η deg hp hGrowthBound10 h => hGrowthBound10.one_add_logHeight_le level.1
    (lt_of_lt_of_le (by unfold reductionConstant; positivity) level.2.1).ne'
    (even_iff_two_dvd.2 (.trans (by decide) level.2.2)) deg
    ((h e C _ auxiliaryValue2 (theta_tangent_height_bound level.2.1 (.trans (by decide) level.2.2))).trans (by
      have : Real.log |(discr K : ℝ)| ≤ n := (Real.log_le_self (abs_nonneg _)).trans (by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.2 hp)
      rw [Nat.cast_mul, mul_assoc, Nat.cast_succ]
      gcongr
      nlinarith [mul_nonneg n.cast_nonneg hGrowthBound10.nonneg2]))

open HeightConstants in
private theorem computable_theta_log_comparison : Computable₂ thetaLogHeightComparisonBound := by
  have h₁ : Computable factorialPowerBound := by
    unfold factorialPowerBound
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => combinedDimensionLevelBound (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (hWitness : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold combinedDimensionLevelBound
    generalize factorialPowerBound = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => combinedSystemBound (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold combinedSystemBound
    fun_prop
  exact computable_log_height_comparison.comp (h₃ _ _ (h₂ _ _ .fst .snd) .fst)

attribute [local irreducible] Computable in
theorem computable_dense_orbit_constant (he : Computable e) (hC : Computable₂ C) {α : Type} [Primcodable α] {g k N t : α → ℕ}
    (hg : Computable g) (hk : Computable k) (hN : Computable N) (ht : Computable t) :
    Computable fun x => denseOrbitThetaHeightConstant e C (g x) (k x) (N x) (t x) := by
  have name {f : α → ℕ} (h : Computable f) : ∃ u : α → ℕ, Computable u ∧ ∀ x, f x = u x := ⟨f, h, fun _ => rfl⟩
  obtain ⟨d, hd, hdBound⟩ := name (f := fun x => traceModelDegreeBound (g x) (k x) (N x) (t x))
    (by unfold traceModelDegreeBound; fun_prop)
  obtain ⟨n, hn, en⟩ := name (f := fun x => fixedClassDimensionBound (g x) (k x) (N x) (d x))
    (by unfold fixedClassDimensionBound relationDegree2; fun_prop)
  obtain ⟨s, hs, hsBound⟩ := name (f := fun x => dimensionGrowthFactor (n x)) (by unfold dimensionGrowthFactor; fun_prop)
  obtain ⟨b, hb, hbBound⟩ := name (f := fun x => iteratedDegreeCutoff e (n x) (s x * d x + 1))
    ((Bound3.computable_bound6 he).comp (by fun_prop))
  obtain ⟨u, hu, huBound⟩ := name (f := fun x => ∑ t ∈ Finset.range (d x + 1), ∑ m ∈ Finset.range (b x), C m t)
    (show Computable fun x => ((List.range (d x + 1)).map fun t => ((List.range (b x)).map (C · t)).sum).sum from
      Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (by fun_prop) (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (Computable2.tailComplementSum.computable_list_range4 (hb.comp .fst))
        (hC.comp .snd (Computable.snd.comp .fst))))))
  obtain ⟨w, hw, hwBound⟩ := name (computable_theta_log_comparison.comp hg hN)
  obtain ⟨m, hm, em⟩ := name (f := fun x => thetaSectionDimBound (g x) (2 * k x) ((b x + n x * n x) * (d x * N x ^ 2)))
    (by unfold thetaSectionDimBound; fun_prop)
  obtain ⟨c, hc, hcBound⟩ := name (f := fun x => tangentHeightConstant e C (g x) (k x) (N x) (w x) (d x) * (t x + 1)) (by
    simp only [tangentHeightConstant, heightAssemblyConstant, quadraticFactorialBound, separationFactorialArgument, en, hsBound, hbBound, huBound, em]
    fun_prop)
  obtain ⟨z, hz, hzBound⟩ := name (Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (computable_height_coefficient_lists.comp
    (g := fun x => 3 ^ (1 + c x * 2 + 4 ^ g x * d x + d x)) (by fun_prop)) (h := fun _ => List.length)
      (Computable.list_length.comp .snd)))
  simp only [denseOrbitThetaHeightConstant, heightIterationBound, thetaSectionDimBound, hdBound, hwBound, hcBound, hzBound]
  fun_prop

theorem conditional_theta_height_bounds : ConditionalThetaHeightTransfers := by
  refine ⟨fun ⟨_, _, h⟩ g k N n level => ⟨_, theta_bound_of_weighted_tangent h level k n⟩, fun ⟨e, C, he, hC, h⟩ => ?_,
    fun h g k N d level => ?_⟩
  · have sum {α : Type} [Primcodable α] {f : α × ℕ → ℕ} {t : α → ℕ} (hf : Computable f) (ht : Computable t) :
        Computable fun x => ((List.range (t x + 1)).map fun i => f (x, i)).sum :=
      Computable2.tailComplementSum.list_nat_sum (Computable2.tailComplementSum.map (by fun_prop) hf)
    refine ⟨_, sum (sum (sum (computable_dense_orbit_constant he hC (g := (·.1.1.2)) (k := (·.1.2)) (t := (·.1.1.1))
      (by fun_prop) (by fun_prop) .snd (by fun_prop)) (Computable.fst.comp .fst)) .fst) .id,
      fun g k N n le level => (theta_bound_of_weighted_tangent h level k n).mono ?_⟩
    refine le_trans ?_ (le_sum_map_range _ (show g ≤ n by omega))
    refine le_trans ?_ (le_sum_map_range _ (show k ≤ n by omega))
    exact le_sum_map_range (denseOrbitThetaHeightConstant e C g k · n) (show N ≤ n by omega)
  · obtain ⟨c, hc⟩ := (conditional_theta_length_bounds g N _ level.1 level.2.1 (.trans (by decide) level.2.2)).1 h
    exact ⟨_, theta_bound_of_dense_orbit_estimate level fun _ _ L _ _ _ _ o η deg _ hGrowthBound10 _ => hc L o η deg trivial hGrowthBound10⟩

end PeriodLatticeRealization
