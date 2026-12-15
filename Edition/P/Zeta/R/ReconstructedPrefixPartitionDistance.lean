/- Reading edition
Combines a simultaneous residue reconstruction estimate with size and nondegeneracy
hypotheses to bound the distance between original and reconstructed prefix partitions by
S⁻¹⁴.
-/

module

public import P.Zeta.R.ResidueReconstructionError
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.PrimeCoordinates.P.ProbabilityDeterminationAndIndependence

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.ResidueReconstruction

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁]

theorem prefix_partition_dist_le {W : ResidueClosureModel p} {S : ℝ} (hS : 100 ≤ S) (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (X : Fin (r + 1) × ν → SampleDomain → D → ZMod q₁) {T : SampleDomain → Θ} (hU : Uniform2 (pair2 (fun o x => X x o) T))
    (hLogBound28 : Real.log (Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ)) ≤ S ^ 2)
    (F₀ : Fin (r + 1) × ν → SampleDomain → D → ZMod (p ^ n)) (Q : Fin (r + 1) × ν → SampleDomain → D → Fin (q₁ / p ^ n))
    (hNondegFQT : Uniform2 (pair2 (pair2 (fun o x => F₀ x o) fun o x => Q x o) T))
    (hpr : prob (fun o => ∃ x j, X x o j ≠ joinResidueQuotient (p ^ n) q₁ (F₀ x o j) (Q x o j)) ≤ S ^ (-78 : ℝ))
    (l : Fin (r + 1)) :
    dist (partitionValue W (pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
      (partitionValue W (pair2 T (pair2 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
        fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))) ≤ S ^ (-14 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hp0 : 0 < p ^ n := Nat.pos_of_ne_zero (NeZero.ne _)
  have hPairInj : ∀ f f' : ZMod (p ^ n), ∀ q q' : Fin (q₁ / p ^ n),
      joinResidueQuotient (p ^ n) q₁ f q = joinResidueQuotient (p ^ n) q₁ f' q' → f = f' ∧ q = q' := by
    intro f f' q q' h
    have hlt : ∀ (g : ZMod (p ^ n)) (s : Fin (q₁ / p ^ n)), g.val + p ^ n * (s : ℕ) < q₁ := by
      intro g s
      have h1 : g.val < p ^ n := ZMod.val_lt _
      have h2 : (s : ℕ) + 1 ≤ q₁ / p ^ n := s.isLt
      have h3 : p ^ n * (q₁ / p ^ n) ≤ q₁ := Nat.mul_div_le q₁ (p ^ n)
      nlinarith
    have hValEq := congrArg ZMod.val h
    simp only [joinResidueQuotient, ZMod.val_natCast_of_lt (hlt _ _)] at hValEq
    have hm := congrArg (· % p ^ n) hValEq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
    have hf : f = f' := ZMod.val_injective _ hm
    refine ⟨hf, Fin.ext ?_⟩
    rw [hm] at hValEq
    have := Nat.add_left_cancel hValEq
    exact Nat.eq_of_mul_eq_mul_left hp0 this
  set encodeMap : SampleDomain → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁) :=
    pair2 T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o with hZProperty
  set encodeMap2 : SampleDomain → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁) :=
    fun o => (T o, fun x j => joinResidueQuotient (p ^ n) q₁ (F₀ x o j) (Q x o j)) with hZProp2
  have hKerEq : Setoid.ker (pair2 T (pair2 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o)) = Setoid.ker encodeMap2 := by
    ext a c
    change (T a, ((fun x : {x : Fin (r + 1) × ν // x.1 < l} => F₀ x a), fun x : {x : Fin (r + 1) × ν // x.1 < l} => Q x a)) =
      (T c, ((fun x : {x : Fin (r + 1) × ν // x.1 < l} => F₀ x c), fun x : {x : Fin (r + 1) × ν // x.1 < l} => Q x c)) ↔
        encodeMap2 a = encodeMap2 c
    constructor
    · intro e
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, hThirdEq⟩ := e
      simp only [hZProp2, e1, Prod.mk.injEq, true_and]
      funext x j
      rw [congrFun (congrFun e2 x) j, congrFun (congrFun hThirdEq x) j]
    · intro e
      simp only [hZProp2, Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      have hh : ∀ (x : {x : Fin (r + 1) × ν // x.1 < l}) (j : D), F₀ x a j = F₀ x c j ∧ Q x a j = Q x c j := fun x j =>
        hPairInj _ _ _ _ (congrFun (congrFun e2 x) j)
      simp only [Prod.mk.injEq, e1, true_and]
      exact ⟨funext fun x => funext fun j => (hh x j).1, funext fun x => funext fun j => (hh x j).2⟩
  have hPartition : partitionValue W (pair2 T (pair2 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
      fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o)) = partitionValue W encodeMap2 := by
    unfold partitionValue
    rw [hKerEq]
  rw [hPartition]
  have hLocU : Loc encodeMap := hU.1.comp fun z => (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1)
  have hLocProj : Loc encodeMap2 := hNondegFQT.1.comp fun z =>
    (z.2, fun (x : {x : Fin (r + 1) × ν // x.1 < l}) j => joinResidueQuotient (p ^ n) q₁ (z.1.1 x.1 j) (z.1.2 x.1 j))
  have hr : ∀ Y : SampleDomain → Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁),
      (Set.range Y).ncard ≤ Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) :=
    fun Y => (Set.ncard_le_card _).trans Nat.card_eq_fintype_card.le
  have hTauNonneg : (0 : ℝ) ≤ S ^ (-78 : ℝ) := by positivity
  have hτ1 : S ^ (-78 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS1 (by norm_num)
  have hτ : prob (fun o => encodeMap o ≠ encodeMap2 o) ≤ S ^ (-78 : ℝ) := by
    refine le_trans (TowerApproximation.prob_mono fun o ho => ?_) hpr
    by_contra hc
    push_neg at hc
    apply ho
    simp only [hZProperty, hZProp2, pair2]
    congr 1
    funext x j
    exact hc x j
  refine le_trans (ZeroEstimates.dist_partitionElement_le_of_prob_ne _ hLocU hLocProj (hr _) (hr _) hTauNonneg hτ1 hτ) ?_
  have hLogCardLe : Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ) ≤ S ^ 2 := by
    have hcle : Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) ≤
        Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ) := by
      rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ (by
        simp only [Fintype.card_fun]
        exact Nat.pow_le_pow_right (pow_pos (Fintype.card_pos (α := ZMod q₁)) _) (Fintype.card_subtype_le fun x : Fin (r + 1) × ν => x.1 < l))
    rcases Nat.eq_zero_or_pos (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁))) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      positivity
    · exact (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hcle)).trans hLogBound28
  have hLogCardNonneg : 0 ≤ Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ) :=
    Real.log_natCast_nonneg _
  set a : ℝ := S ^ (-14 : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have haLe5 : a ≤ 1 / 16 := by
    have h1 : a ≤ S ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    have : S⁻¹ ≤ 1 / 16 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hRpowEq : S ^ (-42 : ℝ) = a ^ 3 := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
    norm_num
  have hPowLe : (S ^ (-78 : ℝ)) ^ ((3 : ℝ) / 4) ≤ a ^ 3 := by
    rw [← hRpowEq, ← Real.rpow_mul hS0.le]
    exact Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
  have hProdLe : S ^ (-78 : ℝ) * Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ)
      ≤ a ^ 3 := by
    have hPowMul : S ^ (-78 : ℝ) * S ^ 2 = S ^ (-76 : ℝ) := by
      rw [← Real.rpow_natCast S 2, ← Real.rpow_add hS0]
      norm_num
    calc _ ≤ S ^ (-78 : ℝ) * S ^ 2 := mul_le_mul_of_nonneg_left hLogCardLe hTauNonneg
      _ = S ^ (-76 : ℝ) := hPowMul
      _ ≤ S ^ (-42 : ℝ) := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num)
      _ = a ^ 3 := hRpowEq
  unfold ZeroEstimates.hKBound6
  have hsq : √(3 * (S ^ (-78 : ℝ)) ^ ((3 : ℝ) / 4) + S ^ (-78 : ℝ) *
      Real.log (Fintype.card (Θ × ({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod q₁)) : ℕ)) ≤ a / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  push_cast at hsq ⊢
  linarith

end ZetaTheory.GridApproximation.ResidueReconstruction
