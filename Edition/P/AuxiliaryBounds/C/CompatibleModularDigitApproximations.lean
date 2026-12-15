/- Reading edition
Constructs an independent modular digit approximating two related residues and bounds the
distance between corresponding weighted filtrations after adding their common quotient
partition.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData
public import P.AuxiliaryBounds.P.PathApproximationReductionBounds
public import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
public import P.AuxiliaryBounds.C.ConeShiftAndReductionErrors
public import P.AuxiliaryBounds.R.RationalPathApproximationBounds
public import P.AuxiliaryBounds.R.RationalApproximationOfBoxSums

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

variable (w : Setup2) {sc : InfiniteDepthScaling}

theorem nondegenerate_pair_of_equiv {q qc v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') {L : SampleDomain → ZMod q} (hL : Uniform2 L)
    {c : SampleDomain → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) {Rx : SampleDomain → Fin v'}
    (hRxEqQuotient : ∀ ω, (Rx ω : ℕ) = (L ω).val / qc) : Uniform2 (fun ω => (c ω, Rx ω)) := by
  classical
  subst hq
  have hValDivQcLt : ∀ x : ZMod (qc * v'), x.val / qc < v' := fun x => Nat.div_lt_of_lt_mul (ZMod.val_lt x)
  let f : ZMod (qc * v') → ZMod qc × Fin v' := fun x => ((x.val : ZMod qc), ⟨x.val / qc, hValDivQcLt x⟩)
  have hf : Function.Injective f := by
    intro x y hxy
    simp only [f, Prod.mk.injEq, Fin.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have hValModEq : x.val % qc = y.val % qc := by
      have := congrArg ZMod.val h1
      rwa [ZMod.val_natCast, ZMod.val_natCast] at this
    apply ZMod.val_injective
    calc x.val = qc * (x.val / qc) + x.val % qc := (Nat.div_add_mod _ _).symm
      _ = qc * (y.val / qc) + y.val % qc := by rw [hValModEq, h2]
      _ = y.val := Nat.div_add_mod _ _
  have hcard : Fintype.card (ZMod (qc * v')) = Fintype.card (ZMod qc × Fin v') := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.card_fin]
  have heq : (fun ω => (c ω, Rx ω)) =
      fun ω => Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hcard⟩) (L ω) := by
    funext ω
    rw [Equiv.ofBijective_apply]
    refine Prod.ext (ZMod.val_injective qc ?_) (Fin.ext ?_)
    · show (c ω).val = ((L ω).val : ZMod qc).val
      rw [hc ω, ZMod.val_natCast]
    · exact hRxEqQuotient ω
  rw [heq]
  exact Locality.nondegenerate_comp_equiv hL _

theorem exists_indep_common_mod_approx {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    {L : SampleDomain → ZMod q} (hL : Uniform2 L) {c : SampleDomain → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc)
    {V : SampleDomain → Fin (u * v')} (hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω) (m : ℕ) [NeZero m] (hm : m ≤ Ω) :
    ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ Indep E V ∧
      IsApproximateReduction ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod m)) (lift2 L) ∧
      IsApproximateReduction ((m : ℝ) / Ω) (fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod m)) (lift2 c) := by
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  set X₀ : SampleDomain → ZMod Ω := fun ω => ((L ω).val : ZMod Ω) with hXZeroDef2
  have hValModOmega : ∀ ω, (X₀ ω).val = (L ω).val % Ω := fun ω => by simp only [hXZeroDef2, ZMod.val_natCast]
  obtain ⟨hFstNondeg, -, hind⟩ := nondegenerate_pair_iff.mp (nondegenerate_pair_of_equiv hq' hL (c := X₀) hValModOmega (Rx := V) hV)
  obtain ⟨E, Q, hELeQ, hQAux, hpr⟩ := exists_splitting_of_ker_le_range (q := Ω) (m := m) hm hFstNondeg hind
  have hENondegenerate3 : Uniform2 E := (nondegenerate_pair_iff.mp hELeQ).1
  have hIndepEV : Indep E V := hQAux.mono (fun ω ω' h => (Prod.mk.inj h).1) (fun _ _ h => h)
  have key : ∀ ω, lift2 X₀ ω = lift2 E ω + m * (Q ω : ℕ) → E ω = (((L ω).val % Ω : ℕ) : ZMod m) := by
    intro ω h
    have h' : (((L ω).val % Ω : ℕ) : ℤ) = ((E ω).val : ℤ) + m * (Q ω : ℕ) := by
      rw [← hValModOmega ω]
      exact h
    have h'' := congrArg (fun z : ℤ => (z : ZMod m)) h'
    simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] at h''
    exact h''.symm
  refine ⟨E, hENondegenerate3, hIndepEV, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact (Indep.shearMatrix hENondegenerate3 hIndepEV fun v => Equiv.addRight (((Ω * (v : ℕ) : ℕ) : ZMod m))).1
  · refine le_trans (probability_mono (B := fun ω => lift2 X₀ ω ≠ lift2 E ω + m * (Q ω : ℕ)) fun ω hNonzero heq => hNonzero ?_) hpr
    simp only [project2, lift2, Int.cast_natCast]
    rw [key ω heq, ← Nat.cast_add, hV ω, Nat.mod_add_div]
  · exact (Indep.shearMatrix hENondegenerate3 hIndepEV fun v => Equiv.addRight (((Ω * ((v : ℕ) % u) : ℕ) : ZMod m))).1
  · refine le_trans (probability_mono (B := fun ω => lift2 X₀ ω ≠ lift2 E ω + m * (Q ω : ℕ)) fun ω hNonzero heq => hNonzero ?_) hpr
    simp only [project2, lift2, Int.cast_natCast]
    rw [key ω heq, hc ω, hqc, Nat.mod_mul, Nat.cast_add, hV ω]

theorem Setup2.VanishingWeights.dist_box_add_quotient_le {q qc Ω u v' : ℕ} [NeZero q] [NeZero qc] (hq : q = qc * v') (hqc : qc = Ω * u)
    (hn : sc.n = 1) {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a) (weightsQc : w.VanishingWeights sc qc a) {L : SampleDomain → ZMod q} (hL : Uniform2 L)
    {c : SampleDomain → ZMod qc} (hc : ∀ ω, (c ω).val = (L ω).val % qc) (hPos22 : 10 * sc.Y ≤ sc.τ * Ω) {r : ℝ≥0} (hr : 1 ≤ r) :
    dist (weightsQc.Y c ⊞₂ r • partitionValue w.A.toEquivariantModel fun ω => (L ω).val / Ω)
      (J.Y L ⊞₂ r • partitionValue w.A.toEquivariantModel fun ω => (L ω).val / Ω) ≤ 50 * sc.e := by
  classical
  have hScaleBound := sc.hundred_le_T
  have hTBound := sc.threshold_le_half
  have he0 := sc.tPowInvPos
  have hScaleAux := sc.power_bound
  have hTauBound := sc.eps_pos
  have hEpsLe := sc.tLe
  have hΛ := sc.card_le2
  have hTPos : 0 < sc.T := by linarith
  have hETLeOne : sc.e * sc.T ≤ 1 := by rwa [le_div_iff₀ hTPos] at hScaleAux
  have he1 : sc.e ≤ 1 / 100 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 100)]
    nlinarith
  have hOneLeG : 1 ≤ sc.G := by linarith
  have hτ1 : sc.τ ≤ 1 := by
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith
    exact hEpsLe.trans (pow_le_one₀ (div_nonneg he0.le hTPos.le) h1)
  set X := sc.G / sc.e with hXDef11
  have hInvELeX : 1 / sc.e ≤ X := div_le_div_of_nonneg_right hOneLeG he0.le
  have hGX : sc.G ≤ X := by rw [hXDef11, le_div_iff₀ he0]; nlinarith
  have hTLeInvE : sc.T ≤ 1 / sc.e := by rw [le_div_iff₀ he0]; linarith
  have hTSqLeX : sc.T * sc.T ≤ X := by
    calc sc.T * sc.T ≤ sc.G * (1 / sc.e) := mul_le_mul hTBound hTLeInvE hTPos.le (by linarith)
      _ = X := by rw [hXDef11]; ring
  have hTenPowFourLeX : 10 ^ 4 ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by linarith
  have hTLeX : sc.T ≤ X := hTBound.trans hGX
  have hTenTOverELe : 10 * sc.T / sc.e ≤ 10 * X ^ 2 := by
    rw [div_eq_mul_one_div, mul_assoc]
    have : sc.T * (1 / sc.e) ≤ X * X := mul_le_mul hTLeX hInvELeX (by positivity) (by linarith)
    calc 10 * (sc.T * (1 / sc.e)) ≤ 10 * (X * X) := by linarith
      _ = 10 * X ^ 2 := by ring
  have hX2 : 1 ≤ X ^ 2 := one_le_pow₀ hX1
  have hXLeSq : X ≤ X ^ 2 := by
    calc X = X * 1 := by ring
      _ ≤ X * X := by gcongr
      _ = X ^ 2 := by ring
  have hq' : q = Ω * (u * v') := by rw [hq, hqc, mul_assoc]
  haveI : NeZero Ω := ⟨fun h => NeZero.ne qc (by rw [hqc, h, zero_mul])⟩
  have hValDivOmegaLt : ∀ ω, (L ω).val / Ω < u * v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq')
  set V : SampleDomain → Fin (u * v') := fun ω => ⟨(L ω).val / Ω, hValDivOmegaLt ω⟩ with hVDef
  have hV : ∀ ω, (V ω : ℕ) = (L ω).val / Ω := fun ω => rfl
  have hVLoc : Loc V := by
    obtain ⟨I, hI⟩ := hL.1
    refine ⟨I, ?_⟩
    intro x y h
    exact Fin.ext (show (L x).val / Ω = (L y).val / Ω by rw [hI h])
  have hVNondeg : Uniform2 V := by
    have hValModOmega : ∀ ω, (((L ω).val : ZMod Ω)).val = (L ω).val % Ω := fun ω => ZMod.val_natCast _ _
    exact (nondegenerate_pair_iff.mp (nondegenerate_pair_of_equiv hq' hL (c := fun ω => ((L ω).val : ZMod Ω)) hValModOmega (Rx := V) hV)).2.1
  have huv : 0 < u * v' := Nat.pos_of_ne_zero fun h => NeZero.ne q (by rw [hq', h, mul_zero])
  have hOneLeOmega : (1 : ℝ) ≤ Ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Ω)
  have hHVLeT : H V ≤ sc.T := by
    rw [Uniform2.H hVNondeg, Fintype.card_fin]
    calc Real.log ((u * v' : ℕ) : ℝ) ≤ Real.log q := by
          apply Real.log_le_log (by exact_mod_cast huv)
          rw [hq']
          push_cast
          exact le_mul_of_one_le_left (by positivity) hOneLeOmega
      _ ≤ sc.T := J.q_le
  have hValDivQcLt2 : ∀ ω, (L ω).val / qc < v' := fun ω =>
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt (L ω)) hq)
  have hcu : Uniform2 c :=
    (nondegenerate_pair_iff.mp (nondegenerate_pair_of_equiv hq hL hc (Rx := fun ω => ⟨(L ω).val / qc, hValDivQcLt2 ω⟩) fun _ => rfl)).1
  have hQuotientPartitionEq : partitionValue w.A.toEquivariantModel (fun ω => (L ω).val / Ω) = partitionValue w.A.toEquivariantModel V :=
    partitionElement_eq_of_refines (fun ω ω' h => by rw [← hV ω, ← hV ω', h]) (fun ω ω' h => Fin.ext h)
  rw [hQuotientPartitionEq]
  set F := partitionValue w.A.toEquivariantModel V with hFEq5
  refine le_trans (antitone_dist_box_smul F (weightsQc.Y c) (J.Y L) hr) ?_
  show dist (weightsQc.Y c ⊞₂ (1 : ℝ≥0) • F) (J.Y L ⊞₂ (1 : ℝ≥0) • F) ≤ 50 * sc.e
  rw [one_smul]
  have hN1 : 1 ≤ √sc.T := Real.one_le_sqrt.mpr (by linarith)
  have hF := pathApprox_partitionElement w hVLoc hN1 he0 (by linarith) (by rw [Real.sq_sqrt hTPos.le]; exact hHVLeT)
  rw [Real.sq_sqrt hTPos.le] at hF
  have hF0 : F.mean2 = 0 := (w.A.toEquivariantModel.degree_norm_embed (partitionPath_isAdapted hVLoc)).1
  set δ := sc.e / 10 with hDeltaDef
  have hDeltaPos : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by linarith
  have hOneLeTenTOverE : (1 : ℝ) ≤ 10 * sc.T / sc.e := by rw [le_div_iff₀ he0]; linarith
  obtain ⟨A', hAApprox, hAApproxAux⟩ := weightsQc.approx c hcu
  obtain ⟨B', hBApprox, hBApproxAux⟩ := J.approx L hL
  obtain ⟨v₁, hv₁, hvOneBound, -⟩ := exists_rat_approx_box_add w hAApprox hF0 hF hDeltaPos hδ1 hOneLeG hOneLeTenTOverE rfl rfl
  obtain ⟨v₂, hv₂, hvTwoBound, -⟩ := exists_rat_approx_box_add w hBApprox hF0 hF hDeltaPos hδ1 hOneLeG hOneLeTenTOverE rfl rfl
  have hx₁ : w.PathApproximation (weightsQc.Y c ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₁, hv₁, ?_⟩
    calc dist v₁ (weightsQc.Y c ⊞₂ F) ≤ dist v₁ (A' ⊞₂ F) + dist (A' ⊞₂ F) (weightsQc.Y c ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist A' (weightsQc.Y c) + dist F F) := add_le_add hvOneBound (dist_box_eq_of_compatible _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hx₂ : w.PathApproximation (J.Y L ⊞₂ F) (2 * (sc.G + 10 * sc.T / sc.e + 4))
      (sc.G + 2000 * (√sc.T + 1) + 2000 * (sc.G + 10 * sc.T / sc.e + 4) *
        Real.log (2 * (sc.G + 10 * sc.T / sc.e + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨v₂, hv₂, ?_⟩
    calc dist v₂ (J.Y L ⊞₂ F) ≤ dist v₂ (B' ⊞₂ F) + dist (B' ⊞₂ F) (J.Y L ⊞₂ F) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist B' (J.Y L) + dist F F) := add_le_add hvTwoBound (dist_box_eq_of_compatible _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  set S := 20 * X ^ 2 with hS4
  have hS0 : 0 < S := by positivity
  set K := sc.e ^ 2 / (800 * S) with hKEq
  have hK0 : 0 < K := by positivity
  have hSK : √(8 * S * K) = sc.e / 10 := by
    rw [hKEq, show 8 * S * (sc.e ^ 2 / (800 * S)) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hSA : sc.G + 2 * δ ≤ S := by linarith
  have hTenTOverEAddDeltaLeS : 10 * sc.T / sc.e + 2 * δ ≤ S := by linarith
  have hCNames : sc.ω.ForMostGoodPrimes sc.e _ := weightsQc.names c hcu
  have M2 : sc.ω.ForMostGoodPrimes sc.e _ := J.names L hL
  have hCApproxEstimate := w.forMost_reduce_boxAdd_error_le (weightsQc.approx c hcu) hF hDeltaPos hSA hTenTOverEAddDeltaLeS hK0 sc.ω
  have hLApproxEstimate := w.forMost_reduce_boxAdd_error_le (J.approx L hL) hF hDeltaPos hSA hTenTOverEAddDeltaLeS hK0 sc.ω
  have hfin := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hCNames M2) hCApproxEstimate) hLApproxEstimate
  replace hfin : sc.ω.ForMostGoodPrimes (sc.e + sc.e + (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ)) fun P => dist (w.A.restrictValue P (weightsQc.Y c ⊞₂ F)) (w.A.restrictValue P (J.Y L ⊞₂ F)) ≤
      10 * sc.e + 16 * δ + 2 * (sc.e / 10) := by
    refine hfin.mono sc.ω le_rfl fun P hPMem hP => ?_
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hP
    have hPLeY := (sc.bounded2 P hPMem).2
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have hCastPPowEqP : (((P : ℕ) ^ sc.n : ℕ) : ℝ) = P := by rw [hn, pow_one]
    have hOmegaPos2 : (0 : ℝ) < Ω := by linarith
    have hPPowOverOmegaLeTau : (((P : ℕ) ^ sc.n : ℕ) : ℝ) / Ω ≤ sc.τ := by
      rw [div_le_iff₀ hOmegaPos2, hCastPPowEqP]
      have : (0 : ℝ) ≤ P := by positivity
      linarith
    have hPPowLeOmega : (P : ℕ) ^ sc.n ≤ Ω := by
      have : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ Ω := by
        rw [hCastPPowEqP]
        have : (0 : ℝ) ≤ P := by positivity
        have : sc.τ * Ω ≤ Ω := mul_le_of_le_one_left hOmegaPos2.le hτ1
        linarith
      exact_mod_cast this
    obtain ⟨E, hENondegenerate3, hIndepEV, hEAux, hEConclusion⟩ := exists_indep_common_mod_approx hq hqc hL hc hV ((P : ℕ) ^ sc.n) hPPowLeOmega
    have d1 := h1 _ ⟨hEConclusion.1, hEConclusion.2.trans hPPowOverOmegaLeTau⟩
    have d2 := h2 _ ⟨hEAux.1, hEAux.2.trans hPPowOverOmegaLeTau⟩
    have hFPartitionEq : w.A.restrictValue P F = partitionValue (w.A.res P) V := reduce_partitionElement P hVLoc
    have hEEstimate := (w.cone_box_partition_shift_eq weightsQc.toBoundedStep weightsQc.le_one P hVLoc hENondegenerate3 hIndepEV
        fun v => ((Ω * ((v : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).trans
      (w.cone_box_partition_shift_eq J.toBoundedStep J.le_one P hVLoc hENondegenerate3 hIndepEV
        fun v => ((Ω * (v : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))).symm
    have t1 := (dist_box_eq_of_compatible (w.A.restrictValue P (weightsQc.Y c)) (partitionValue (w.A.res P) V)
      (w.cone2 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (partitionValue (w.A.res P) V))
    have hShiftedEEstimate := (dist_box_eq_of_compatible (w.cone2 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n)))
      (partitionValue (w.A.res P) V) (w.A.restrictValue P (J.Y L)) (partitionValue (w.A.res P) V))
    rw [dist_self] at t1 hShiftedEEstimate
    rw [dist_comm] at d2
    have tr := dist_triangle4 (w.A.restrictValue P (weightsQc.Y c) ⊞₂ partitionValue (w.A.res P) V)
      ((w.cone2 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ partitionValue (w.A.res P) V)
      ((w.cone2 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂ partitionValue (w.A.res P) V)
      (w.A.restrictValue P (J.Y L) ⊞₂ partitionValue (w.A.res P) V)
    have t2 : dist ((w.cone2 P sc.n a fun ω => E ω + ((Ω * ((V ω : ℕ) % u) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        partitionValue (w.A.res P) V) ((w.cone2 P sc.n a fun ω => E ω + ((Ω * (V ω : ℕ) : ℕ) : ZMod ((P : ℕ) ^ sc.n))) ⊞₂
        partitionValue (w.A.res P) V) = 0 := by rw [hEEstimate, dist_self]
    have hmid : dist (w.A.restrictValue P (weightsQc.Y c) ⊞₂ w.A.restrictValue P F) (w.A.restrictValue P (J.Y L) ⊞₂ w.A.restrictValue P F) ≤
        2 * sc.e := by
      rw [hFPartitionEq]
      linarith
    rw [hSK] at h3 h4
    rw [dist_comm] at h4
    have := dist_triangle4 (w.A.restrictValue P (weightsQc.Y c ⊞₂ F)) (w.A.restrictValue P (weightsQc.Y c) ⊞₂ w.A.restrictValue P F)
      (w.A.restrictValue P (J.Y L) ⊞₂ w.A.restrictValue P F) (w.A.restrictValue P (J.Y L ⊞₂ F))
    linarith
  have hsq : √sc.T ≤ sc.T := by
    calc √sc.T = √sc.T * 1 := by ring
      _ ≤ √sc.T * √sc.T := by gcongr
      _ = sc.T := Real.mul_self_sqrt hTPos.le
  have hSqrtTAddOneLeTwoX : √sc.T + 1 ≤ 2 * X := by linarith
  have h5 : X ≤ X ^ 5 := le_self_pow₀ hX1 (by norm_num)
  have hInvESqLeXSq : 1 / sc.e ^ 2 ≤ X ^ 2 := by
    rw [one_div, ← inv_pow, ← one_div]
    exact pow_le_pow_left₀ (by positivity) hInvELeX 2
  have hTwoSOverDeltaLe : 2 * S / δ ≤ 400 * X ^ 3 := by
    rw [hDeltaDef, div_div_eq_mul_div, show 2 * S * 10 / sc.e = 20 * S * (1 / sc.e) by ring]
    calc 20 * S * (1 / sc.e) ≤ 20 * S * X := by gcongr
      _ = 400 * X ^ 3 := by rw [hS4]; ring
  have hNumeratorLeXPow : sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ) ≤ 2 * 10 ^ 7 * X ^ 5 := by
    have : 2000 * S * (2 * S / δ) ≤ 16 * 10 ^ 6 * X ^ 5 := by
      calc 2000 * S * (2 * S / δ) ≤ 2000 * (20 * X ^ 2) * (400 * X ^ 3) := by rw [hS4]; gcongr
        _ = 16 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have hRatioLeTenth : (sc.G + 2000 * (√sc.T + 1) + 2000 * S * (2 * S / δ)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine ninth_power_ratio_le_one_tenth hTenPowFourLeX ?_ hΛ
    rw [hKEq, div_div_eq_mul_div]
    calc _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) / sc.e ^ 2 := by gcongr
      _ = 2 * 10 ^ 7 * X ^ 5 * (800 * S) * (1 / sc.e ^ 2) := by ring
      _ ≤ 2 * 10 ^ 7 * X ^ 5 * (800 * S) * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 10 * X ^ 9 := by rw [hS4]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  set S₁ := sc.G + 10 * sc.T / sc.e + 4 with hS₁
  have hSOneLe : S₁ ≤ 15 * X ^ 2 := by linarith
  have hFourLeSOne : 4 ≤ S₁ := by
    have : 0 ≤ 10 * sc.T / sc.e := by positivity
    linarith
  set S' := 40 * X ^ 2 with hSumPrimeDef
  have hSPrimePos : 0 < S' := by positivity
  set K' := sc.e ^ 2 / (800 * S') with hKPrimeDef
  have hKPrimePos : 0 < K' := by positivity
  have hSqrtProductEq : √(8 * S' * K') = sc.e / 10 := by
    rw [hKPrimeDef, show 8 * S' * (sc.e ^ 2 / (800 * S')) = (sc.e / 10) ^ 2 by field_simp; ring]
    exact Real.sqrt_sq (by positivity)
  have hTwoSOneAddDeltaLeSPrime : 2 * S₁ + 2 * δ ≤ S' := by linarith
  have hOneLeTwoSOneOverDelta : 1 ≤ 2 * S₁ / δ := by rw [le_div_iff₀ hDeltaPos]; linarith
  have hLogRatioLeRatio : Real.log (2 * S₁ / δ) ≤ 2 * S₁ / δ :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hLogRatioNonneg : 0 ≤ Real.log (2 * S₁ / δ) := Real.log_nonneg hOneLeTwoSOneOverDelta
  have hTwoSOneOverDeltaLe : 2 * S₁ / δ ≤ 300 * X ^ 3 := by
    rw [hDeltaDef, div_div_eq_mul_div, show 2 * S₁ * 10 / sc.e = 20 * S₁ * (1 / sc.e) by ring]
    calc 20 * S₁ * (1 / sc.e) ≤ 20 * (15 * X ^ 2) * X := by gcongr
      _ = 300 * X ^ 3 := by ring
  have hB₁ : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 10 ^ 7 * X ^ 5 := by
    have : 2000 * S₁ * Real.log (2 * S₁ / δ) ≤ 2000 * (15 * X ^ 2) * (300 * X ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hSOneLe (by norm_num)) (hLogRatioLeRatio.trans hTwoSOneOverDeltaLe) hLogRatioNonneg (by positivity)
    have hProductEqXPow : 2000 * (15 * X ^ 2) * (300 * X ^ 3) = 9 * 10 ^ 6 * X ^ 5 := by ring
    linarith
  have hTwoSPrimeOverDeltaLe : 2 * S' / δ ≤ 800 * X ^ 3 := by
    rw [hDeltaDef, div_div_eq_mul_div, show 2 * S' * 10 / sc.e = 20 * S' * (1 / sc.e) by ring]
    calc 20 * S' * (1 / sc.e) ≤ 20 * S' * X := by gcongr
      _ = 800 * X ^ 3 := by rw [hSumPrimeDef]; ring
  have hLogSumEstimate : (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
      (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ)) /
      (K' * sc.ω.Λ) ≤ 1 / 10 := by
    rw [← div_div]
    refine ninth_power_ratio_le_one_tenth hTenPowFourLeX ?_ hΛ
    have hnum : sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ) +
        (sc.G + 2000 * (√sc.T + 1) + 2000 * S₁ * Real.log (2 * S₁ / δ)) + 2000 * S' * (2 * S' / δ) ≤
        10 ^ 8 * X ^ 5 := by
      have : 2000 * S' * (2 * S' / δ) ≤ 64 * 10 ^ 6 * X ^ 5 := by
        calc 2000 * S' * (2 * S' / δ) ≤ 2000 * (40 * X ^ 2) * (800 * X ^ 3) := by rw [hSumPrimeDef]; gcongr
          _ = 64 * 10 ^ 6 * X ^ 5 := by ring
      linarith
    rw [hKPrimeDef, div_div_eq_mul_div]
    calc _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') / sc.e ^ 2 := by gcongr
      _ = 10 ^ 8 * X ^ 5 * (800 * S') * (1 / sc.e ^ 2) := by ring
      _ ≤ 10 ^ 8 * X ^ 5 * (800 * S') * X ^ 2 := by gcongr
      _ = 32 * 10 ^ 11 * X ^ 9 := by rw [hSumPrimeDef]; ring
      _ ≤ 10 ^ 13 * X ^ 9 := by gcongr; norm_num
  have hdist := w.dist_le_of_reductions_close hx₁ hx₂ hDeltaPos hTwoSOneAddDeltaLeSPrime hTwoSOneAddDeltaLeSPrime hKPrimePos sc.ω hfin (by linarith)
  rw [hSqrtProductEq] at hdist
  linarith

end ZeroEstimates
