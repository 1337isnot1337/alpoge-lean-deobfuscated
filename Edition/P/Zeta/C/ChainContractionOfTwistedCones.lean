/- Reading edition
Bounds by 6(r+1)S^(−13) the distance between the contracted twisted cone point and the
plain cone point, for residues reduced from a large modulus with bounded joint entropy.
-/

module

public import P.Zeta.I.IteratedContractionDistance
public import P.Zeta.T.TriangularContractionChainBound
public import P.Zeta.R.ReconstructedPrefixPartitionDistance
public import P.Zeta.S.StabilizerFixedConeApproximation
public import P.Zeta.R.ReindexedResidueNondegeneracy
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence
public import P.PrimeCoordinates.G.GeneralPositionDigitPartitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.GridApproximation.ResidueReconstruction

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {Dg : WeightedSupportSystem W}

theorem dist_contractChain_twisted_cone_le (scheme2 : Scheme2 Dg) {n r : ℕ} [NeZero (p ^ n)] {ν Θ Λ D : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] [Fintype Λ] [DecidableEq Λ] [Fintype D] [DecidableEq D] {S : ℝ}
    (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁] (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × Λ) : ℝ) ≤ S) (X : Fin (r + 1) × ν → SampleDomain → D → ZMod q₁)
    {T : SampleDomain → Θ} (hU : Uniform2 (pair2 (fun o x => X x o) T)) (hH : H (pair2 (fun o x => X x o) T) ≤ S ^ 2)
    (B : Fin (r + 1) → SignedDigitExpansion)
    (hB : ∀ l, (B l).Is (pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).isLocalOffBlock fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
    (F₀ : Fin (r + 1) × ν → SampleDomain → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → SampleDomain → D → Fin (q₁ / p ^ n))
    (hNondegFQT : Uniform2 (pair2 (pair2 (fun o x => F₀ x o) fun o x => Q x o) T))
    (hX : ∀ x j, prob (fun o => (((X x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ ((p ^ n : ℕ) : ℝ) / q₁)
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (A : (Fin (r + 1) × ν) × Λ → ℕ → ℝ → ℝ≥0)
    (hA : ∀ i, ZeroEstimates.IsDecreasingProfile n (A i)) (ϱ : ℝ≥0) (hToNNRealLe : (ϱ : ℝ) ≤ S) (hGammaLe10 : ∀ i, ∀ μ ∈ admissibleWindow p, A i 0 μ ≤ ϱ)
    (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (digits2 digitsPrime : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → digits2 x = digitsPrime x) → φ i t Y digits2 = φ i t Y' digitsPrime) :
    dist (contractChain W B ϱ (ZeroEstimates.Cone.coneSum2 scheme2 n A fun o i =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1 o) i.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o))
      (ZeroEstimates.Cone.coneSum2 scheme2 n A fun o i => R (F₀ i.1 o) i.2) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hFirstBound := log_card_le_sq_of_entropy_le X hU hH
  have hPrimePowLeQ2 : ((p ^ n : ℕ) : ℝ) ≤ q₁ := by
    have h80 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ hS1
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    push_cast
    nlinarith
  have hpq : p ^ n ≤ q₁ := by exact_mod_cast hPrimePowLeQ2
  have hpos : 0 < q₁ / p ^ n := Nat.div_pos hpq (Nat.pos_of_ne_zero (NeZero.ne _))
  have hpr := prob_exists_reconstruction_error_le hS hq₁ X hU hH F₀ Q hNondegFQT hX
  have hSecondBound := log_card_reindexed_residues_le hpq X hU hH R
  have hNegPowLe2 : S ^ (-78 : ℝ) ≤ S ^ (-77 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  set lowDigits : Fin (r + 1) × ν → SampleDomain → D → ZMod (p ^ n) := fun x o j => (((X x o j).val : ℕ) : ZMod (p ^ n))
    with hFixed
  set highDigits : Fin (r + 1) × ν → SampleDomain → D → Fin (q₁ / p ^ n) :=
    fun x o j => ⟨(X x o j).val / p ^ n % (q₁ / p ^ n), Nat.mod_lt _ hpos⟩ with hQx
  have hDecompUnique : ∀ o, (∀ x j, X x o j = joinResidueQuotient (p ^ n) q₁ (F₀ x o j) (Q x o j)) → ∀ x, lowDigits x o = F₀ x o ∧ highDigits x o = Q x o := by
    intro o h x
    have hlt : ∀ j, (F₀ x o j).val + p ^ n * (Q x o j : ℕ) < q₁ := by
      intro j
      have h1 : (F₀ x o j).val < p ^ n := ZMod.val_lt _
      have h2 : (Q x o j : ℕ) + 1 ≤ q₁ / p ^ n := (Q x o j).isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have hValDecomp : ∀ j, (X x o j).val = (F₀ x o j).val + p ^ n * (Q x o j : ℕ) := by
      intro j
      rw [h x j, joinResidueQuotient, ZMod.val_natCast_of_lt (hlt j)]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · show (((X x o j).val : ℕ) : ZMod (p ^ n)) = F₀ x o j
      rw [hValDecomp j, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · apply Fin.ext
      simp only [hQx, hValDecomp j]
      have hp : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
      rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (ZMod.val_lt _), zero_add,
        Nat.mod_eq_of_lt (Q x o j).isLt]
  have key := ResidueReconstruction.dist_contract_triangular_cone_le (W := W) scheme2 (rk := fun i : (Fin (r + 1) × ν) × Λ => i.1.1)
    hA hGammaLe10 B (fun l => pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) hB
    (fun l => pair2 T (pair2 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))
    (fun _ => S ^ (-14 : ℝ)) (fun _ => S ^ (-13 : ℝ))
    (fun l => prefix_partition_dist_le hS hq₁ X hU hFirstBound F₀ Q hNondegFQT hpr l)
    (V := fun o => (T o, fun x j => Q x o j)) (E := fun o i => R (F₀ i.1 o) i.2)
    (nondegenerate_reindexed_with_quotients F₀ Q hNondegFQT R)
    (fun l o o' h => by
      funext x
      have h2 := congrFun (congrArg (fun z => z.2.1) h) ⟨x.1.1, x.2⟩
      simp only at h2
      simp only [h2])
    (fun l => nondegenerate_tail_with_prefix_data F₀ Q hNondegFQT R l) u (fun i hPair Y => φ i hPair.1 Y hPair.2)
    (fun x t Y Y' h => hφ x t.1 Y Y' t.2 t.2 h fun _ _ => rfl)
    (fun l x hx o o' h => by
      have hT : T o = T o' := congrArg Prod.fst h
      have hF : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, F₀ y o = F₀ y o' := fun y =>
        congrFun (congrArg (fun z => z.2.1) h) y
      have hQ : ∀ y : {y : Fin (r + 1) × ν // y.1 < l}, Q y o = Q y o' := fun y =>
        congrFun (congrArg (fun z => z.2.2) h) y
      simp only
      rw [hT]
      apply hφ
      · intro j hj
        simp only [hF ⟨j.1, lt_of_lt_of_le hj hx⟩]
      · intro y hy
        exact hQ ⟨y, lt_of_lt_of_le hy hx⟩)
    (fun l => by
      obtain ⟨y₀, hfix, hd⟩ := exists_fixed_point_near_cone_sum (W := W) scheme2 (σ := {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l})
        (fun α => hA α) (fun α => hGammaLe10 α) hS hToNNRealLe (nondegenerate_triangular_prefix F₀ Q hNondegFQT R u φ hφ l)
        (V := pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
          (u i : ZMod (p ^ n)) * R (lowDigits i.1.1 o) i.1.2 +
            φ i (T o) (fun j => if j.1.1 < l then R (lowDigits j.1 o) j.2 else 0)
              fun x => if x.1 < l then highDigits x o else fun _ => ⟨0, hpos⟩)
        (hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
        (by
          intro o o' h
          have hT : T o = T o' := congrArg Prod.fst h
          have hX' : ∀ y : Fin (r + 1) × ν, y.1 < l → X y o = X y o' := fun y hy =>
            congrFun (congrArg Prod.snd h) ⟨y, hy⟩
          have e1 : ∀ y : Fin (r + 1) × ν, y.1 < l → lowDigits y o = lowDigits y o' := fun y hy => by
            simp only [hFixed, hX' y hy]
          have e2 : ∀ y : Fin (r + 1) × ν, y.1 < l → highDigits y o = highDigits y o' := fun y hy => by
            simp only [hQx, hX' y hy]
          have hY : (fun j : (Fin (r + 1) × ν) × Λ => if j.1.1 < l then R (lowDigits j.1 o) j.2 else 0) =
              fun j => if j.1.1 < l then R (lowDigits j.1 o') j.2 else 0 := by
            funext j
            split_ifs with hj
            · rw [e1 j.1 hj]
            · rfl
          have hQ' : (fun x : Fin (r + 1) × ν => if x.1 < l then highDigits x o else fun _ => (⟨0, hpos⟩ : Fin (q₁ / p ^ n))) =
              fun x => if x.1 < l then highDigits x o' else fun _ => ⟨0, hpos⟩ := by
            funext x
            split_ifs with hx
            · rw [e2 x hx]
            · rfl
          funext i
          simp only [hT, e1 i.1.1 i.2, hY, hQ'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans hSecondBound)
        (le_trans (TowerApproximation.prob_mono fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          have hr := fun x => hDecompUnique o hc x
          simp only [(hr i.1.1).1]
          congr 1
          apply hφ
          · intro j hj
            simp only [if_pos (lt_trans hj i.2), (hr j.1).1]
          · intro x hx
            simp only [if_pos (lt_trans hx i.2), (hr x).2]) (hpr.trans hNegPowLe2))
      exact ⟨y₀, DigitPartitions.on_of_fixed (hB l) hfix, hd⟩)
    (fun l => by
      obtain ⟨z₀, hfix, hd⟩ := exists_fixed_point_near_cone_sum (W := W) scheme2 (σ := {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1})
        (fun α => hA α) (fun α => hGammaLe10 α) hS hToNNRealLe (Uniform2.toPaired (nondegenerate_tail_with_prefix_data F₀ Q hNondegFQT R l))
        (V := fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o)
        (f := fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (lowDigits i.1.1 o) i.1.2)
        (hU.1.comp fun z (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => z.1 x.1)
        (by
          intro o o' h
          funext i
          have hX' := congrFun h ⟨i.1.1, i.2⟩
          simp only at hX'
          simp only [hFixed, hX'])
        ((Real.log_le_log (by exact_mod_cast Fintype.card_pos)
          (by
            rw [Fintype.card_fun, Fintype.card_fun]
            exact_mod_cast Nat.pow_le_pow_right Fintype.card_pos (Fintype.card_subtype_le _))).trans hSecondBound)
        (le_trans (TowerApproximation.prob_mono fun o ho => by
          by_contra hc
          push_neg at hc
          apply ho
          funext i
          simp only [(hDecompUnique o hc i.1.1).1]) (hpr.trans hNegPowLe2))
      exact ⟨z₀, Invariant2.agreeOff hfix (hoff l), hd⟩)
  refine key.trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hRhoScale : (ϱ : ℝ) * S ^ (-14 : ℝ) ≤ S ^ (-13 : ℝ) := by
    have : S ^ (-13 : ℝ) = S * S ^ (-14 : ℝ) := by
      rw [show (-13 : ℝ) = 1 + (-14) by norm_num, Real.rpow_add hS0, Real.rpow_one]
    rw [this]
    exact mul_le_mul_of_nonneg_right hToNNRealLe (by positivity)
  push_cast
  nlinarith [Real.rpow_nonneg hS0.le (-13 : ℝ)]

end ZetaTheory.GridApproximation
