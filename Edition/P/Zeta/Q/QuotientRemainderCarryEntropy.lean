/- Reading edition
Splits modular coordinates into quotients and remainders and controls the effect of
carries on partition Gram pairings using binary entropy.
-/

module

public import P.ZeroEstimates.D.DyadicBandProfilesAndScaleParameters
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.CarryEntropy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def quotientRemainderEquiv (N s : ℕ) [NeZero N] [NeZero s] : ZMod (N * s) ≃ ZMod s × ZMod N where
  toFun x := (((x.val / N : ℕ) : ZMod s), ((x.val % N : ℕ) : ZMod N))
  invFun p := ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s))
  left_inv x := by
    have hN : 0 < N := NeZero.pos N
    have hx : x.val < N * s := ZMod.val_lt x
    show ((N * ((x.val / N : ℕ) : ZMod s).val + ((x.val % N : ℕ) : ZMod N).val : ℕ) : ZMod (N * s)) = x
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hx), ZMod.val_natCast_of_lt (Nat.mod_lt _ hN),
      Nat.div_add_mod, ZMod.natCast_zmod_val]
  right_inv p := by
    have hN : 0 < N := NeZero.pos N
    have h1 : p.1.val < s := ZMod.val_lt p.1
    have h2 : p.2.val < N := ZMod.val_lt p.2
    have hlt : N * p.1.val + p.2.val < N * s :=
      calc N * p.1.val + p.2.val < N * p.1.val + N := Nat.add_lt_add_left h2 _
        _ = N * (p.1.val + 1) := by ring
        _ ≤ N * s := Nat.mul_le_mul_left _ h1
    have hCastValEq : ((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val = N * p.1.val + p.2.val :=
      ZMod.val_natCast_of_lt hlt
    have hd : (N * p.1.val + p.2.val) / N = p.1.val := by
      rw [Nat.mul_add_div hN, Nat.div_eq_of_lt h2, add_zero]
    have hm : (N * p.1.val + p.2.val) % N = p.2.val := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
    show (((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val / N : ℕ) : ZMod s),
      ((((N * p.1.val + p.2.val : ℕ) : ZMod (N * s)).val % N : ℕ) : ZMod N)) = p
    rw [hCastValEq, hd, hm, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

theorem quotient_remainder_fst_val (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (quotientRemainderEquiv N s x).1.val = x.val / N :=
  ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt x))

theorem quotient_remainder_snd_val (N s : ℕ) [NeZero N] [NeZero s] (x : ZMod (N * s)) :
    (quotientRemainderEquiv N s x).2.val = x.val % N :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N))

def splitPowerCoordinates (N s Q Q₂ : ℕ) [NeZero N] [NeZero s] :
    (ZMod Q × ZMod (N * s)) × ZMod Q₂ ≃ (ZMod Q × ZMod s) × (ZMod Q₂ × ZMod N) where
  toFun p := ((p.1.1, (quotientRemainderEquiv N s p.1.2).1), (p.2, (quotientRemainderEquiv N s p.1.2).2))
  invFun q := ((q.1.1, (quotientRemainderEquiv N s).symm (q.1.2, q.2.2)), q.2.1)
  left_inv p := by simp
  right_inv q := by simp

theorem mod_add_sub_eq_of_carry {R : Type} [CommRing R] (Q b a r : ℕ) (hb : b < Q) (hx : a + r < Q) :
    ((((b + (a + r)) % Q : ℕ)) : R) - (r : R) +
        (bif decide (b + a < Q ∧ Q ≤ b + a + r) then (Q : R) else 0) =
      ((b + a : ℕ) : R) - bif decide (Q ≤ b + a) then (Q : R) else 0 := by
  by_cases h1 : Q ≤ b + a
  · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have h3 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
    rw [h2, decide_eq_false h3, decide_eq_true h1, cond_false, cond_true, Nat.cast_sub (by omega)]
    push_cast; ring
  · by_cases h3 : Q ≤ b + a + r
    · have h2 : (b + (a + r)) % Q = b + (a + r) - Q := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have h4 : b + a < Q ∧ Q ≤ b + a + r := ⟨by omega, h3⟩
      rw [h2, decide_eq_true h4, decide_eq_false h1, cond_false, cond_true, Nat.cast_sub (by omega)]
      push_cast; ring
    · have h4 : ¬ (b + a < Q ∧ Q ≤ b + a + r) := by omega
      rw [Nat.mod_eq_of_lt (by omega), decide_eq_false h4, decide_eq_false h1, cond_false]
      push_cast; ring

theorem prob_carry_le_div (N : ℕ) [NeZero N] {Q s : ℕ} [NeZero Q] [NeZero s] {B : SampleDomain → ZMod Q}
    {X : SampleDomain → ZMod (N * s)} (h : Uniform2 (pair2 B X)) :
    prob (fun ω => (B ω).val + N * ((X ω).val / N) < Q ∧ Q ≤ (B ω).val + (X ω).val) ≤ (N : ℝ) / Q := by
  classical
  refine (Locality.prob_uniform_pred h (fun z : ZMod Q × ZMod (N * s) =>
    z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val)).trans_le ?_
  rw [FiniteEntropy.prob, Fintype.card_prod, ZMod.card, ZMod.card]
  have hN : 0 < N := NeZero.pos N
  have hcard : ∀ inst : DecidablePred (fun z : ZMod Q × ZMod (N * s) =>
      z.1.val + N * (z.2.val / N) < Q ∧ Q ≤ z.1.val + z.2.val),
      (@Finset.filter _ _ inst Finset.univ).card ≤ (N * s) * N := by
    intro inst
    calc _ ≤ ((Finset.univ : Finset (ZMod (N * s))) ×ˢ Finset.range N).card := by
          refine Finset.card_le_card_of_injOn (fun z => (z.2, z.1.val + z.2.val - Q)) ?_ ?_
          · intro z hz
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz
            have hd := Nat.div_add_mod z.2.val N
            have hr := Nat.mod_lt z.2.val hN
            simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_range, Set.mem_prod, Set.mem_univ,
              Set.mem_Iio, true_and]
            omega
          · intro z hz z' hz' hImagesEq
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hz hz'
            simp only [Prod.mk.injEq] at hImagesEq
            obtain ⟨h2, h1⟩ := hImagesEq
            rw [h2] at h1 hz
            have : z.1.val = z'.1.val := by omega
            exact Prod.ext (ZMod.val_injective _ this) h2
      _ = (N * s) * N := by simp [Finset.card_product]
  have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
  have hpos : (0 : ℝ) < ((Q * (N * s) : ℕ) : ℝ) := by
    have : 0 < Q * (N * s) := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_div_iff₀ hpos hQ]
  calc _ ≤ ((N * s * N : ℕ) : ℝ) * Q := by gcongr; exact hcard _
    _ = _ := by push_cast; ring

theorem entropy_bool_eq_binEntropy {e : SampleDomain → Bool} (he : Loc e) : H e = Real.binEntropy (prob fun ω => e ω = true) := by
  have hs := Locality.sum_projections_eq_self he (s := Finset.univ) (fun _ => Finset.mem_univ _)
  rw [Fintype.sum_bool] at hs
  rw [H, finsum_eq_sum_of_fintype, Fintype.sum_bool, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    ← hs, add_sub_cancel_left]

theorem partition_pair_add_function_eq {K : Type} [Field K] (W : EquivariantModel K) {Γ Δ : Type} [AddGroup Δ] (P : SampleDomain → Γ)
    (B₂ : SampleDomain → Δ) (g : Γ → Δ) : partitionValue W (pair2 P B₂) = partitionValue W (pair2 P fun o => B₂ o + g (P o)) := by
  refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => ?_)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω + g (P ω) = B₂ ω' + g (P ω') := congrArg Prod.snd h
    rw [h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  · have h1 : P ω = P ω' := congrArg Prod.fst h
    have h2 : B₂ ω = B₂ ω' := congrArg Prod.snd h
    exact Prod.ext h1 (show B₂ ω + g (P ω) = B₂ ω' + g (P ω') by rw [h1, h2])

theorem dist_partition_pair_add_le {K : Type} [Field K] (W : EquivariantModel K) {Γ Δ Θ : Type} [AddGroup Δ]
    {P : SampleDomain → Γ} {M M' : SampleDomain → Δ} {e : SampleDomain → Θ} (hP : Loc P) (hM : Loc M) (he : Loc e) (c : Θ → Δ)
    (h : ∀ o, M' o = M o + c (e o)) :
    dist (partitionValue W (pair2 P M')) (partitionValue W (pair2 P M)) ≤ 2 * √(H e) := by
  have hM' : Loc M' := (hM.pair2 he).of_determined fun ω ω' h' => by
    have h1 : M ω = M ω' := congrArg Prod.fst h'
    have h2 : e ω = e ω' := congrArg Prod.snd h'
    rw [h ω, h ω', h1, h2]
  have hA : Loc (pair2 P M') := hP.pair2 hM'
  have hA' : Loc (pair2 P M) := hP.pair2 hM
  have f1 : determinedBy (pair2 (pair2 P M') (pair2 P M)) (pair2 (pair2 P M) e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M ω = M ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h ω, h ω', h1, h2, h3]
  have f2 : determinedBy (pair2 (pair2 P M') (pair2 P M)) (pair2 (pair2 P M') e) := fun ω ω' h' => by
    have h1 : P ω = P ω' := congrArg (fun z => z.1.1) h'
    have h2 : M' ω = M' ω' := congrArg (fun z => z.1.2) h'
    have h3 : e ω = e ω' := congrArg Prod.snd h'
    have h4 : M ω = M ω' := by
      rw [eq_sub_of_add_eq (h ω).symm, eq_sub_of_add_eq (h ω').symm, h2, h3]
    show ((P ω, M' ω), (P ω, M ω)) = ((P ω', M' ω'), (P ω', M ω'))
    rw [h1, h2, h4]
  have e1 : H (pair2 (pair2 P M') (pair2 P M)) - H (pair2 P M) ≤ H e := by
    have := entropy_le_of_measurable (hA'.pair2 he) f1
    have := joint_entropy_le_add hA' he
    linarith
  have e2 : H (pair2 (pair2 P M') (pair2 P M)) - H (pair2 P M') ≤ H e := by
    have := entropy_le_of_measurable (hA.pair2 he) f2
    have := joint_entropy_le_add hA he
    linarith
  calc dist (partitionValue W (pair2 P M')) (partitionValue W (pair2 P M))
      ≤ √(H (pair2 (pair2 P M') (pair2 P M)) - H (pair2 P M)) +
          √(H (pair2 (pair2 P M') (pair2 P M)) - H (pair2 P M')) := dist_partition_element_le hA hA'
    _ ≤ √(H e) + √(H e) := add_le_add (Real.sqrt_le_sqrt e1) (Real.sqrt_le_sqrt e2)
    _ = 2 * √(H e) := by ring

theorem exists_remainder_partner_gram_bound (w : ZeroEstimates.Setup2) {q₀ m s Q Q₂ : ℕ} [NeZero q₀] [NeZero s] [NeZero Q] [NeZero Q₂]
    (hqLeBaseQ : q₀ ^ m * s ≤ Q) (h2 : 2 * q₀ ^ m ≤ Q)
    {B : SampleDomain → ZMod Q} {X : SampleDomain → ZMod (q₀ ^ m * s)} {B₂ : SampleDomain → ZMod Q₂}
    (hu : Uniform2 (pair2 (pair2 B X) B₂)) (U : SampleDomain → ZMod s) (hU : ∀ o, (U o).val = (X o).val / q₀ ^ m)
    (X₀ : SampleDomain → ZMod (q₀ ^ m)) (hXZero2 : ∀ o, (X₀ o).val = (X o).val % q₀ ^ m) :
    ∃ M : SampleDomain → ZMod Q₂, Uniform2 (pair2 M X₀) ∧
      (∀ o, B₂ o + ((shift2 B (lift2 X) o).val : ZMod Q₂) = M o + ((X₀ o).val : ZMod Q₂)) ∧
      ∀ y : w.A.M.F, Invariant2 (fun o => B₂ o + ((shift2 B (lift2 X) o).val : ZMod Q₂)) y →
        pairing2 y (partitionValue w.A.toEquivariantModel (pair2 (pair2 B U) B₂)) ≤
          pairing2 y (partitionValue w.A.toEquivariantModel M) + 2 * norm2 y * Real.sqrt (Real.binEntropy ((q₀ ^ m : ℕ) / (Q : ℝ))) := by
  classical
  obtain ⟨hBX, hB₂, hi⟩ := nondegenerate_pair_iff.mp hu
  set L : SampleDomain → ZMod Q₂ := fun o => B₂ o + ((shift2 B (lift2 X) o).val : ZMod Q₂) with hLDef
  have hL : Uniform2 L ∧ Indep L (pair2 B X) :=
    Indep.shearMatrix hB₂ hi.symm fun z : ZMod Q × ZMod (q₀ ^ m * s) =>
      Equiv.addRight (((z.1 + (((z.2.val : ℤ)) : ZMod Q)).val : ZMod Q₂))
  have hUX : ∀ o, quotientRemainderEquiv (q₀ ^ m) s (X o) = (U o, X₀ o) := fun o =>
    Prod.ext (ZMod.val_injective _ ((quotient_remainder_fst_val _ _ _).trans (hU o).symm))
      (ZMod.val_injective _ ((quotient_remainder_snd_val _ _ _).trans (hXZero2 o).symm))
  have hsplit : Uniform2 (pair2 (pair2 B U) (pair2 L X₀)) := by
    have h := Locality.nondegenerate_comp_equiv (nondegenerate_pair_iff.mpr ⟨hBX, hL.1, hL.2.symm⟩)
      (splitPowerCoordinates (q₀ ^ m) s Q Q₂)
    have he : (fun ω => splitPowerCoordinates (q₀ ^ m) s Q Q₂ (pair2 (pair2 B X) L ω)) = pair2 (pair2 B U) (pair2 L X₀) := by
      funext o
      show ((B o, (quotientRemainderEquiv (q₀ ^ m) s (X o)).1), (L o, (quotientRemainderEquiv (q₀ ^ m) s (X o)).2)) = _
      rw [hUX o]
    rw [he] at h
    exact h
  obtain ⟨hBUPairNondeg, hLXPairNondeg, hind⟩ := nondegenerate_pair_iff.mp hsplit
  obtain ⟨hLNondeg, hXZeroNondeg, hProductBound⟩ := nondegenerate_pair_iff.mp hLXPairNondeg
  set M : SampleDomain → ZMod Q₂ := fun o => L o - ((X₀ o).val : ZMod Q₂) with hMDef
  have hMNondegIndep : Uniform2 M ∧ Indep M X₀ :=
    Indep.shearMatrix hLNondeg hProductBound fun r : ZMod (q₀ ^ m) => Equiv.subRight ((r.val : ℕ) : ZMod Q₂)
  have hMFromPair : determinedBy M (pair2 L X₀) :=
    Locality.determined_comp (pair2 L X₀) fun z => z.1 - ((z.2.val : ℕ) : ZMod Q₂)
  refine ⟨M, nondegenerate_pair_iff.mpr ⟨hMNondegIndep.1, hXZeroNondeg, hMNondegIndep.2⟩, fun o => (sub_add_cancel (L o) _).symm, ?_⟩
  intro y hy
  set g : ZMod Q × ZMod s → ZMod Q₂ := fun p =>
    ((p.1.val + q₀ ^ m * p.2.val : ℕ) : ZMod Q₂) -
      bif decide (Q ≤ p.1.val + q₀ ^ m * p.2.val) then (Q : ZMod Q₂) else 0 with hgDef
  set c : Bool → ZMod Q₂ := fun b => bif b then (Q : ZMod Q₂) else 0 with hcEq
  set e : SampleDomain → Bool := fun o => decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
    Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) with heDef
  have hx : ∀ o, q₀ ^ m * (U o).val + (X₀ o).val = (X o).val := fun o => by
    rw [hU o, hXZero2 o]; exact Nat.div_add_mod _ _
  have hShiftEqMAdd : ∀ o, (fun o => B₂ o + g (pair2 B U o)) o = M o + c (e o) := by
    intro o
    have hXValLtQ : (X o).val < Q := lt_of_lt_of_le (ZMod.val_lt _) hqLeBaseQ
    have hs : (shift2 B (lift2 X) o).val = ((B o).val + (q₀ ^ m * (U o).val + (X₀ o).val)) % Q := by
      rw [hx o]
      show (B o + (((X o).val : ℤ) : ZMod Q)).val = _
      rw [Int.cast_natCast, ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hXValLtQ]
    have key := mod_add_sub_eq_of_carry (R := ZMod Q₂) Q (B o).val (q₀ ^ m * (U o).val) (X₀ o).val (ZMod.val_lt _)
      (by rw [hx o]; exact hXValLtQ)
    show B₂ o + ((((B o).val + q₀ ^ m * (U o).val : ℕ) : ZMod Q₂) -
        bif decide (Q ≤ (B o).val + q₀ ^ m * (U o).val) then (Q : ZMod Q₂) else 0) =
      B₂ o + (((shift2 B (lift2 X) o).val : ℕ) : ZMod Q₂) - ((X₀ o).val : ZMod Q₂) +
        bif decide ((B o).val + q₀ ^ m * (U o).val < Q ∧
          Q ≤ (B o).val + q₀ ^ m * (U o).val + (X₀ o).val) then (Q : ZMod Q₂) else 0
    rw [hs]
    linear_combination (-1 : ZMod Q₂) * key
  have hLoc8 : Loc e := (hBUPairNondeg.1.pair2 hXZeroNondeg.1).of_determined (Locality.determined_comp (pair2 (pair2 B U) X₀)
    fun z => decide (z.1.1.val + q₀ ^ m * z.1.2.val < Q ∧ Q ≤ z.1.1.val + q₀ ^ m * z.1.2.val + z.2.val))
  have hdist := dist_partition_pair_add_le w.A.toEquivariantModel (M' := fun o => B₂ o + g (pair2 B U o)) hBUPairNondeg.1 hMNondegIndep.1.1
    hLoc8 c hShiftEqMAdd
  have hpr : prob (fun ω => e ω = true) ≤ ((q₀ ^ m : ℕ) : ℝ) / Q := by
    refine le_of_eq_of_le ?_ (prob_carry_le_div (q₀ ^ m) hBX)
    refine Locality.prob_congr fun ω => ?_
    simp only [heDef, decide_eq_true_eq]
    rw [← hU ω, ← hx ω]
    constructor <;> intro h <;> omega
  have hqPowDivQLeHalf : ((q₀ ^ m : ℕ) : ℝ) / Q ≤ 2⁻¹ := by
    have hQ : (0 : ℝ) < Q := by exact_mod_cast NeZero.pos Q
    rw [div_le_iff₀ hQ]
    have : ((2 * q₀ ^ m : ℕ) : ℝ) ≤ Q := by exact_mod_cast h2
    push_cast at this ⊢
    linarith
  have hp0 : 0 ≤ prob (fun ω => e ω = true) := Locality.prob_nonneg _
  have hH : H e ≤ Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q) := by
    rw [entropy_bool_eq_binEntropy hLoc8]
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, hpr.trans hqPowDivQLeHalf⟩ ⟨hp0.trans hpr, hqPowDivQLeHalf⟩ hpr
  have hBUPairIndepM : Indep (pair2 B U) M := hind.mono (Locality.factors_through_self _) hMFromPair
  have hGramPairEqGramM : pairing2 y (partitionValue w.A.toEquivariantModel (pair2 (pair2 B U) M)) = pairing2 y (partitionValue w.A.toEquivariantModel M) := by
    rw [(partitionElement_pair_of_indep (W := w.A.toEquivariantModel) hBUPairIndepM).1, inner_comm,
      DigitPartitionGeometry.gram_box_of_indep hind (polar_partitionElement hBUPairNondeg.1) (partitionElement_fixedByStabilizer hBUPairNondeg.1) ((partitionElement_fixedByStabilizer hMNondegIndep.1.1).mono hMFromPair)
        (hy.mono (Locality.fst_factors_through_pair L X₀)), inner_comm]
  have habs := abs_inner_sub_le_norm_mul_dist y (partitionValue w.A.toEquivariantModel (pair2 (pair2 B U) fun o => B₂ o + g (pair2 B U o)))
    (partitionValue w.A.toEquivariantModel (pair2 (pair2 B U) M))
  have hsq : √(H e) ≤ √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) := Real.sqrt_le_sqrt hH
  have hn := normOf_nonneg y
  have h3 : norm2 y * dist (partitionValue w.A.toEquivariantModel (pair2 (pair2 B U) fun o => B₂ o + g (pair2 B U o)))
      (partitionValue w.A.toEquivariantModel (pair2 (pair2 B U) M)) ≤
      2 * norm2 y * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q)) :=
    calc _ ≤ norm2 y * (2 * √(Real.binEntropy (((q₀ ^ m : ℕ) : ℝ) / Q))) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) hn
      _ = _ := by ring
  rw [partition_pair_add_function_eq w.A.toEquivariantModel (pair2 B U) B₂ g]
  have h1 := (abs_le.mp habs).2
  linarith

end ZetaTheory.SelectedCoordinatePairs.CarryEntropy
