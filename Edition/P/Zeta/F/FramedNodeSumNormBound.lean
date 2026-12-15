/- Reading edition
Proves that the norm from zero is subadditive for box sums in CAT(0) cones. It bounds
entropy by count times log modulus and combines these into a norm bound for the framed
node sum.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions
public import P.Zeta.N.NodeShellAndFramedSumBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag.FramedNodeSumNormBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions
open AuxiliaryTheory.CoordinateModels CompleteCATZeroSpace ZetaTheory.NodeShellEquivariance

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

private theorem norm_box_le_add2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h := normOf_box_sq x y
  have hi := (abs_le.1 (abs_inner_le_norm_mul_norm x y)).2
  have h2 : norm2 (x ⊞₂ y) ^ 2 ≤ (norm2 x + norm2 y) ^ 2 := by
    rw [h]; nlinarith [normOf_nonneg x, normOf_nonneg y]
  exact (pow_le_pow_iff_left₀ (normOf_nonneg _) (by positivity [normOf_nonneg x, normOf_nonneg y]) two_ne_zero).1 h2

private theorem norm_finsetBoxSum_le2 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type} (s : Finset σ)
    (u : σ → X) : norm2 (coneSum s u) ≤ ∑ i ∈ s, norm2 (u i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (norm_box_le_add2 _ _).trans (add_le_add le_rfl ih)

private theorem entropy_le_card_mul_log {A : SampleDomain → ∀ α, ZMod (Q α)} (hA : Uniform2 A) {z : ℝ} (hz : ∀ α, Real.log (Q α) ≤ z) :
    H A ≤ Fintype.card (Φ × Fin (r + 1)) * z := by
  rw [Uniform2.H hA, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α)))]
  calc ∑ α, Real.log (Q α) ≤ ∑ _α : Φ × Fin (r + 1), z := Finset.sum_le_sum fun α _ => hz α
    _ = Fintype.card (Φ × Fin (r + 1)) * z := by simp

theorem framedNodeSum_norm_le {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (hWitness : ∀ u : ℤ, v = some u → |u| ≤ 2)
    (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ)) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, IsDecreasingProfile sc.n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (hQ' : ∀ α, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' α)
    (hLogBound28 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (A : SampleDomain → ∀ α, ZMod (Q α)) (hNondegPair10 : Uniform2 (pair2 X A))
    (P : Nat.Primes) (hPMem5 : P ∈ sc.ω.S)
    (E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : Uniform2 E)
    (hMismatchLe3 : ∀ α, prob (fun o => E o α ≠ project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T) :
    norm2 (framedNodeSum (w := w) P sc.n (scaledTable ρ₀ g) E v) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      norm2 (prefixLiftSum (w := w) P ρ₀ A) ≤ sc.T ^ (1 / 200 : ℝ) ∧
      -(PrimePowerApproximation.lowDigitSum sc 3 * norm2 (prefixLiftSum (w := w) P ρ₀ A)) ≤
        pairing2 (framedNodeSum (w := w) P sc.n (scaledTable ρ₀ g) E v) (prefixLiftSum (w := w) P ρ₀ A) := by
  have h7 : 7 ≤ (P : ℕ) := sc.ω.primeGe P hPMem5
  set t := framedNodeSum (w := w) P sc.n (scaledTable ρ₀ g) E v with ht
  set p := prefixLiftSum (w := w) P ρ₀ A with hp
  set ϱ : ℝ≥0 := (r : ℝ≥0) + ρ₀ with hVarrhoDef
  set u := sc.T ^ (1 / 1000 : ℝ) with huDef
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hTNonneg : (0 : ℝ) ≤ sc.T := zero_le_one.trans hOneLeT
  have hu1 : 1 ≤ u := Real.one_le_rpow hOneLeT (by norm_num)
  have hu0 : 0 ≤ u := by linarith
  have hu3 : u ^ 3 ≤ sc.T ^ (1 / 200 : ℝ) := by
    rw [huDef, ← Real.rpow_natCast, ← Real.rpow_mul hTNonneg]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hu2 : u ^ 2 ≤ sc.T ^ (1 / 200 : ℝ) := le_trans (pow_le_pow_right₀ hu1 (by norm_num)) hu3
  have hUMulULeT : u * u ≤ sc.T := by
    rw [huDef, ← Real.rpow_add (zero_lt_one.trans_le hOneLeT)]
    calc sc.T ^ (1 / 1000 + 1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hRhoLeU : (ϱ : ℝ) ≤ u := by rw [hVarrhoDef]; push_cast; exact hρ
  have hcard : (Fintype.card (Φ × Fin (r + 1)) : ℝ) = Fintype.card Φ * ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hΦ : (Fintype.card Φ : ℝ) ≤ u := by
    refine le_trans ?_ hnm
    rw [hcard]
    have h0 : (0 : ℝ) ≤ Fintype.card Φ := by positivity
    nlinarith
  have hA : Uniform2 A := Locality.nondegenerate_snd_of_pair hNondegPair10
  have hX : Loc X := hNondegPair10.1.comp Prod.fst
  have hIndepAX : Indep A X := (Uniform2.linear_independent_of_cover hNondegPair10).symm
  have ha : ∀ φ, IsDecreasingTable sc.n (scaledTable ρ₀ g φ) := fun φ i => (hst (φ, i)).smul _
  have hAtZeroLeRho : ∀ φ i, ∀ μ ∈ admissibleWindow (P : ℕ), scaledTable ρ₀ g φ i 0 μ ≤ ϱ := by
    intro φ i μ _
    show (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ϱ
    have h1 : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ (r : ℝ≥0) := by exact_mod_cast Nat.sub_le r i
    calc (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) * g (φ, i) 0 μ ≤ ((r : ℝ≥0) + ρ₀) * 1 :=
          mul_le_mul (add_le_add h1 le_rfl) (hg _ _ _) (by positivity) (by positivity)
      _ = ϱ := mul_one _
  have hHALeUMulU : H A ≤ u * u :=
    (entropy_le_card_mul_log hA hLogBound28).trans (mul_le_mul_of_nonneg_right hnm hu0)
  have hPartitionNormLeU : ∀ {Γ : Type} (Z : SampleDomain → Γ), Loc Z → determinedBy Z A → norm2 (partitionValue (w.core P).W' Z) ≤ u := by
    intro Γ Z hDataZ hZA
    rw [← Real.sqrt_sq (normOf_nonneg _), normFromZero_partitionElement_sq hDataZ]
    calc √(H Z) ≤ √(u * u) := Real.sqrt_le_sqrt ((entropy_le_of_measurable hA.1 hZA).trans hHALeUMulU)
      _ = u := Real.sqrt_mul_self hu0
  have hpn : norm2 p ≤ u ^ 2 := by
    rw [hp]
    unfold prefixLiftSum
    refine (norm_box_le_add2 _ _).trans ?_
    rw [normOf_smul]
    have h1 : norm2 (coneSum (Finset.range r) fun i => partitionValue (w.core P).W' fun o => prefixRestrict i (A o)) ≤ r * u := by
      refine (norm_finsetBoxSum_le2 _ _).trans ?_
      calc ∑ i ∈ Finset.range r, norm2 (partitionValue (w.core P).W' fun o => prefixRestrict i (A o))
          ≤ ∑ _i ∈ Finset.range r, u :=
            Finset.sum_le_sum fun i _ => hPartitionNormLeU _ (hA.1.comp (prefixRestrict i)) (fun o o' h => congrArg (prefixRestrict i) h)
        _ = r * u := by simp
    have h2 := hPartitionNormLeU A hA.1 (fun o o' h => h)
    calc norm2 (coneSum (Finset.range r) fun i => partitionValue (w.core P).W' fun o => prefixRestrict i (A o)) +
          ρ₀ * norm2 (partitionValue (w.core P).W' A) ≤ r * u + ρ₀ * u := by gcongr
      _ = ((r : ℝ) + ρ₀) * u := by ring
      _ ≤ u * u := by gcongr
      _ = u ^ 2 := by ring
  have hNLogPLeU : (sc.n : ℝ) * Real.log P ≤ u := by
    have hPBound := (sc.bounded2 P hPMem5).2
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.prop.pos
    calc (sc.n : ℝ) * Real.log P ≤ sc.n * Real.log sc.Y := by gcongr
      _ ≤ u := hScaled8.2.1
  have hsq : √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by
    have hx1 : 1 ≤ ((r : ℝ) + 1) * u := by nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    calc √((Fintype.card (Fin (r + 1)) : ℝ) * sc.n * Real.log P)
        ≤ √((((r : ℝ) + 1) * u) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [Fintype.card_fin, mul_assoc]
          push_cast
          calc ((r : ℝ) + 1) * (sc.n * Real.log P) ≤ ((r : ℝ) + 1) * u := by gcongr
            _ ≤ (((r : ℝ) + 1) * u) ^ 2 := by nlinarith
      _ = ((r : ℝ) + 1) * u := Real.sqrt_sq (by positivity)
  have hPhiNormBound : ∀ φ, norm2 (nodeShellPoint (w.sys P h7) sc.n (scaledTable ρ₀ g φ) (fun o l => E o (φ, l)) v) ≤
      ϱ * (((r : ℝ) + 1) * u) := by
    intro φ
    have hDataZ := nondegenerate_slice P sc.n hE φ
    cases v with
    | none =>
      refine (ZeroEstimates.Cone.norm_cone_sum_le (w.sys P h7) (fun i => ha φ (Fin.rev i))
        (fun i μ hμ => hAtZeroLeRho φ (Fin.rev i) μ hμ) hDataZ).trans ?_
      gcongr
    | some z =>
      refine (ZeroEstimates.Cone.norm_cone_sum_le (w.sys P h7) (ha φ) (hAtZeroLeRho φ) (nondegenerate_binomialMatrix_map P sc.n hDataZ z)).trans ?_
      gcongr
  have hNormTLeUCube : norm2 t ≤ u ^ 3 := by
    rw [ht]
    unfold framedNodeSum
    simp only [h7, ↓reduceDIte]
    refine (norm_finsetBoxSum_le2 _ _).trans ?_
    refine (Finset.sum_le_sum fun φ _ => hPhiNormBound φ).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc (Fintype.card Φ : ℝ) * (ϱ * (((r : ℝ) + 1) * u)) = (Fintype.card Φ * ((r : ℝ) + 1)) * ϱ * u := by ring
      _ ≤ u * u * u := by
          gcongr
          rw [← hcard]; exact hnm
      _ = u ^ 3 := by ring
  set η : ℝ := Fintype.card Φ * (4 * ϱ * (2 * sc.e)) with hη
  have hStabilizerDistLe : ∀ g' : RenamingGroup, rename2 g' X = X → dist (g' • t) t ≤ η := by
    intro g' hg'
    rw [ht, smul_framedNodeSum P sc.n h7 _ ha v hE g', dist_comm]
    refine (dist_framedNodeSum_le P sc.n h7 _ ha hAtZeroLeRho v hE (hE.rename2 g')).trans ?_
    have hs := sqrt_entropy_sub_rename_le hScaled8 P hPMem5 hnm X hX E hE hMismatchLe3 g' hg'
    rw [hη]
    gcongr
  obtain ⟨q, hqX, hqt⟩ := exists_fixed_by_stabilizer_dist_le X hStabilizerDistLe
  have hqp : 0 ≤ pairing2 q p := by
    rw [hp]
    unfold prefixLiftSum
    refine le_trans ?_ (inner_box_left_of_compatible q _ _)
    have h1 : ∀ i, pairing2 q (partitionValue (w.core P).W' fun o => prefixRestrict i (A o)) = 0 := fun i =>
      (gram_pair_of_indep_fixed (hIndepAX.symm.mono (fun o o' h => h) (fun o o' h => congrArg (prefixRestrict i) h)) hqX).2
    have h2 : pairing2 q (partitionValue (w.core P).W' A) = 0 := (gram_pair_of_indep_fixed hIndepAX.symm hqX).2
    have h3 := sum_inner_le_inner_finset_box_sum q (Finset.range r) fun i => partitionValue (w.core P).W' fun o => prefixRestrict i (A o)
    simp only [h1, Finset.sum_const_zero] at h3
    rw [inner_smul_right2, h2, mul_zero]
    linarith
  have hEtaLeLowDigitSum : η ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
    have he := sc.tPowInvPos
    have hCardMulRhoLeT : (Fintype.card Φ : ℝ) * ϱ ≤ sc.T :=
      (mul_le_mul hΦ hRhoLeU (by positivity) hu0).trans hUMulULeT
    have h1 := ZetaTheory.PrimePowerApproximation.ScaleConstantBounds.thousand_T_e_le_level_one hScaled8
    have h13 : PrimePowerApproximation.lowDigitSum sc 1 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
      unfold PrimePowerApproximation.lowDigitSum
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    have hEtaEq : η = 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e := by rw [hη]; ring
    rw [hEtaEq]
    have hCardRhoErrorBound : 8 * ((Fintype.card Φ : ℝ) * ϱ) * sc.e ≤ 8 * (sc.T * sc.e) := by
      rw [mul_assoc]; gcongr
    have hTMulENonneg : 0 ≤ sc.T * sc.e := by positivity
    have hTMulELeDigitSum : 1000 * (sc.T * sc.e) ≤ PrimePowerApproximation.lowDigitSum sc 1 := by rw [← mul_assoc]; exact h1
    linarith
  have hdist : dist t q ≤ PrimePowerApproximation.lowDigitSum sc 3 := by rw [dist_comm]; exact hqt.trans hEtaLeLowDigitSum
  refine ⟨hNormTLeUCube.trans hu3, hpn.trans hu2, ?_⟩
  have hd := (abs_le.1 (abs_inner_sub_le_norm_mul_dist p t q)).1
  rw [inner_comm p q] at hd
  rw [inner_comm t p]
  have hpn0 := normOf_nonneg p
  nlinarith

end ZetaTheory.GradedFlag.FramedNodeSumNormBound
