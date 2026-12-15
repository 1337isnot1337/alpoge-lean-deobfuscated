/- Reading edition
Defines explicit natural-number constants and combines a weighted tangent height estimate
with a Galois-twisted model to bound the logarithmic height of the starting point of a
theta value orbit.
-/

import P.Periods.T.ThetaSectionRelationsAndOrbitHeights
import P.Periods.N.NumberFieldTangentHeightGap
import P.Periods.R.RelativeThetaTraceHeightEstimates
import P.Periods.S.SeparatedThetaFixedClassBounds

namespace PeriodLatticeRealization

open Transcendence.K Height Module NumberField

def heightAssemblyConstant (g d n c s m : ℕ) : ℕ := d * (dimensionGrowthFactor n * (m ^ 2 + (4 ^ g * d + d * (d * quadraticFactorialBound d) + d)) +
  s + (dimensionGrowthFactor n * d + 1) * (d * (c + (g + 1) * (3 * d * quadraticFactorialBound d) + (g + 1))))

def tangentHeightConstant (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g k N c d : ℕ) : ℕ :=
  let n := fixedClassDimensionBound g k N d
  heightAssemblyConstant g d n c (∑ t ∈ Finset.range (d + 1), ∑ m ∈ Finset.range (iteratedDegreeCutoff e n (dimensionGrowthFactor n * d + 1)), C m t)
    (thetaSectionDimBound g (2 * k) (separationFactorialArgument e N d n))

private theorem le_of_linear_combination_bound {S d u v w x m h η l : ℝ} (hS : 0 ≤ S) (hd : 0 ≤ d) (hu : 0 ≤ u) (hWitness : 0 ≤ v) (hw : 0 ≤ w)
    (hx : 0 ≤ x) (hm : 0 ≤ m) (hη : 0 ≤ η) (hl : 0 ≤ l)
    (key : (S * d + 1) * (h - d * (u + x * l)) ≤ S * (η * m + d * h + (v + d * l) + d) + w * (1 + l)) :
    h ≤ (S * (m + (v + d)) + w + (S * d + 1) * (d * (u + x))) * (η + 1 + l) := by
  have r : 0 ≤ (S * d + 1) * d := by positivity
  have : 0 ≤ S * (m * (1 + l) + v * (η + l) + d * η) + w * η + (S * d + 1) * d * (u * (η + l) + x * (η + 1)) := by
    positivity
  linarith

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c d : ℕ} {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

theorem DenseThetaOrbit.logHeight_le_of_theta_height_bound (auxiliaryValue2 : HeightFunctions.EliminationBound e C) (theta_height_bound : ThetaTangentHeightBound g N c) (N₀ : N ≠ 0)
    (even : Even N) (k₀ : k ≠ 0) (deg : finrank ℚ L ≤ d) (o : DenseThetaOrbit g N L) {Ω i} (hPos22 : o.Ω = Ω) (hi : o.i = i)
    (D : GaloisThetaFamily K L Ω (2 * k) N) {a : V (Fin g)}
    (hp : ∀ (j : ℕ) (s : L ≃ₐ[K] L), LatticeDescription i (s ∘ o.y j) fun b => D.form s b (j • a))
    (dense : ∀ (κ : Type) (δ : κ → L) (Q : MvPolynomial _ ℂ) n, Q.IsHomogeneous n →
      (∀ j : ℕ, Q.eval (D.trace i δ · (j • a)) = 0) → ∀ x, Q.eval (D.trace i δ · x) = 0) {η : ℝ}
    (hGood22 : o.HasThetaHeightBound η) :
    logHeight (o.y 0) ≤ tangentHeightConstant e C g k N c d * (η + 1 + Real.log |(discr K : ℝ)|) := by
  classical
  subst hPos22 hi
  obtain ⟨n, hn⟩ : ∃ n, n = fixedClassDimensionBound g k N d := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = thetaSectionDimBound g (2 * k) (separationFactorialArgument e N d n) := ⟨_, rfl⟩
  have d₀ : 0 < finrank K L := finrank_pos
  have hTower := finrank_mul_finrank ℚ K L
  have d₁ : finrank K L ≤ d := (Nat.le_mul_of_pos_left _ finrank_pos).trans (hTower.trans_le deg)
  have d₂ : finrank ℚ K ≤ d := (Nat.le_mul_of_pos_right _ d₀).trans (hTower.trans_le deg)
  obtain ⟨δ, ω, frame⟩ := exists_bounded_trace_dual_family L
  have hF : quadraticFactorialBound (finrank ℚ L) ≤ quadraticFactorialBound d := by
    unfold quadraticFactorialBound
    gcongr
  have ne (j : ℕ) (s) : ∃ l, D.form s l (j • a) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := o.hMatchesClass j
    obtain ⟨κ', hKappaSpec, h'⟩ := hp j s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero o.siegelProof even N₀ (j • o.a))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero hKappaSpec fun z => hl ((congrFun h l).trans
      (mul_eq_zero_of_right κ (by simpa using z))))⟩
  choose J hIndexJ using ne 0
  have hE := D.isSection_conjugate_prod 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 := fun z => Finset.prod_ne_zero_iff.2 (fun s _ => hIndexJ s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_is_section o.i δ
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[K] L) → LayeredIndex (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_layeredIndex, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, fixedClassDimensionBound, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) d₁)).trans le_self_add
  set h := logHeight (o.y 0) / finrank K L
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h₁ : logHeight (o.y 0) ≤ d * h := by
    rw [← div_mul_cancel₀ (logHeight (o.y 0)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
    gcongr
  have hNonneg52 := hGood22.nonneg2
  have l₀ : 0 ≤ Real.log |(discr K : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hl : Real.log |(discr K : ℝ)| = l at l₀
  have key := height_gap_mul_le_number_field auxiliaryValue2 (o.i.comp (algebraMap K L)) (n := n) (r := dimensionGrowthFactor n * d + 1)
    (p := fun (x : {x | ∀ s, ∃ b, D.form s b x ≠ 0}) l => D.trace o.i δ l x) (fun x => firstJetMatrix (D.trace o.i δ) x)
    (IsWeightedAutomorphic.theta_simultaneous_nonvanishing o.siegelProof theta hE E₀ hS) (fun j Q hQ z x => homogeneous_relation_deriv_sum_zero (fun l => (theta l).holomorphic) hQ
      (IsWeightedAutomorphic.eval_eq_zero_of_eq_zero_on_support o.siegelProof theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.trace_jet_minors_ne_zero o.siegelProof frame N₀ even x.2)
    (fun f => (IsWeightedAutomorphic.exists_homogeneous_relation2 o.siegelProof theta (by positivity) (even_two_mul k) (by positivity) f).imp
      fun _ q => ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, fixedClassDimensionBound]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold relationDegree2
      gcongr) (hn ▸ le_add_self) (t := fun j : Fin m => ⟨j.1 • a, ne j⟩) (fun j => D.trace_matches_class_value δ (hp j))
    (fun j hj Q hQ z x => dense _ δ Q j hQ (fun i => by
      rcases eq_or_ne j 0 with rfl | j₀
      · have e (x) : Q.eval x = Q.eval 0 := by simpa using (eval_smul_of_isHomogeneous hQ 0 x).symm
        exact (e _).trans ((e _).symm.trans (z ⟨0, hm ▸ Nat.succ_pos _⟩))
      have le : j * (finrank K L * N ^ 2) ≤ separationFactorialArgument e N d n := Nat.mul_le_mul hj (Nat.mul_le_mul_right _ d₁)
      exact (IsWeightedAutomorphic.isSection_eval_homogeneous2 theta hQ).vanish_all_multiples_of_initial o.siegelProof (even_two_mul k) (by positivity)
        (by positivity) (fun i hi => z ⟨i, hm ▸ Nat.lt_succ_of_lt (hi.trans_le (by gcongr))⟩) i) x)
    (η := h - d * ((c + (g + 1) * (3 * d * quadraticFactorialBound d) : ℕ) + (g + 1 : ℕ) * l))
    (μ := η * (m ^ 2 : ℕ) + d * h + ((4 ^ g * d + d * (d * quadraticFactorialBound d) : ℕ) + d * l)) (by positivity)
    (fun j => by
      have h₂ := hl ▸ frame.log_height_trace_product_coord_le (K := K) (o.y j)
      have h₃ : (finrank ℚ K : ℝ) * (l + (finrank ℚ L * quadraticFactorialBound (finrank ℚ L) : ℕ)) ≤
          d * (l + (d * quadraticFactorialBound d : ℕ)) := by gcongr
      have h₄ := hGood22.logHeight_le_quadratic_orbit_bound N₀ even deg j
      push_cast at h₂ h₃ ⊢
      linarith)
    fun j π hπ => by
      refine le_trans ?_ (hl ▸ D.trace_tangent_height_lower_bound o.siegelProof frame N₀ even theta_height_bound (o.zero_smul_eq_thetaNull ▸ o.hMatchesClass 0) (hp j) hπ)
      rw [Nat.cast_succ g]
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  rw [hl, Nat.cast_succ, Nat.cast_mul] at key
  rw [tangentHeightConstant, ← hn, ← hm, heightAssemblyConstant, Nat.cast_mul d, mul_assoc]
  have sum := Nat.cast_le (α := ℝ).2 (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (f := fun t => ∑ m ∈ Finset.range (iteratedDegreeCutoff e n (dimensionGrowthFactor n * d + 1)), C m t)
    (Finset.mem_range.2 (Nat.lt_succ_of_le d₂)))
  have := le_of_linear_combination_bound (Nat.cast_nonneg _) d.cast_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hNonneg52 l₀ (key.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add_right (Nat.cast_le.2 d₂) _) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_right sum (by positivity))))
  refine h₁.trans (mul_le_mul_of_nonneg_left (this.trans_eq ?_) d.cast_nonneg)
  push_cast
  ring

omit [NumberField K] [IsGalois K L] in
theorem DenseThetaOrbit.HasThetaHeightBound.one_add_logHeight_le {o : DenseThetaOrbit g N L} {η : ℝ} (k : o.HasThetaHeightBound η) (g₀ : g ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (hd : finrank ℚ L ≤ d) (zero : logHeight (o.y 0) ≤ c * (η + 1)) :
    1 + logHeight (o.y 0) ≤ (c + (1 + c) * heightIterationBound g N d (1 + c * 2 + 4 ^ g * d) ^ 2 : ℕ) * η := by
  obtain ⟨j, hj, high⟩ := o.exists_bounded_index_height_gt g₀ N₀ hN hd (1 + c * 2 + 4 ^ g * d)
  generalize heightIterationBound g N d _ = m at hj
  have hNonneg52 := k.nonneg2
  have one : 1 ≤ η * m ^ 2 := not_lt.1 fun lt => by
    have m₁ : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 (by omega))
    have η₁ : (c : ℝ) * η ≤ c * 1 := by gcongr; nlinarith
    have := k.logHeight_le_quadratic_orbit_bound N₀ hN hd ⟨j, hj⟩
    push_cast at high
    linarith
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left one (show (0 : ℝ) ≤ 1 + c by positivity)]

end PeriodLatticeRealization
