/- Reading edition
Gives an explicit bound for the shift-and-lift distance, then deduces that a family on a
coarser modulus is action-comparable to a refined family with dominating weights within
the first low digit sum.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.L.LevelOneShiftComparison
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.B.BoxAssociativityGramBounds
public import P.Zeta.W.WindowReplacementEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.RefinementComparison

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WindowReplacement

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {a b : ℕ → ℝ → ℝ≥0}


private theorem shift_lift_dist_le_explicit (hab : ∀ m μ, a m μ ≤ b m μ) {Q q Q₂ : ℕ} [NeZero Q] [NeZero q]
    [NeZero Q₂] (cellFamily : w.VanishingWeights sc Q b) (J₂ : w.VanishingWeights sc Q₂ a) {ζ : CellStableFamily w sc q b}
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T / 2) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hT : isAdmissible2 sc) {Z : SampleDomain → ZMod Q₂} {X : SampleDomain → ZMod q} (hIndep : Uniform2 (pair2 Z X)) :
    dist (J₂.Y Z ⊞₂ ζ.Y X) (J₂.Y (shift2 Z (lift2 X)) ⊞₂ ζ.Y X) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
  classical
  obtain ⟨hFirstNondeg, hX, hFirstIndepX⟩ := nondegenerate_pair_iff.1 hIndep
  obtain ⟨B, hB, hBIndepZX⟩ := exists_nondegenerate_indep (ZMod Q) (Loc.pair2 hFirstNondeg.1 hX.1)
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hQTwoPos : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hBX : Indep B X := Indep.mono hBIndepZX (Locality.factors_through_self _) (Locality.snd_factors_through_pair Z X)
  have hZIndepBX : Indep Z (pair2 B X) := (Indep.box_assoc2 hBIndepZX hFirstIndepX).2
  have hBXNondeg : Uniform2 (pair2 B X) := nondegenerate_pair_iff.2 ⟨hB, hX, hBX⟩
  obtain ⟨hShearedBNondeg, -⟩ := Indep.shearMatrix hB hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set C : SampleDomain → ZMod Q := shift2 B (lift2 X) with hCDef
  have hCDetermined : determinedBy C (pair2 B X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [C, shift2, lift2, h1, h2]
  obtain ⟨hShearZNondeg, hShiftIndepBX⟩ := Indep.shearMatrix hFirstNondeg hZIndepBX fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.2.val : ℤ)) : ZMod Q₂)
  set shiftedZ : SampleDomain → ZMod Q₂ := shift2 Z (lift2 X) with hShiftDef
  have hShiftedZIndepBX : Indep shiftedZ (pair2 B X) := hShiftIndepBX
  have hShiftDetermined : determinedBy shiftedZ (pair2 Z X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [shiftedZ, shift2, lift2, h1, h2]
  obtain ⟨hShearedDNondeg, hShearedDIndepBX⟩ := Indep.shearMatrix hShearZNondeg hShiftedZIndepBX fun p : ZMod Q × ZMod q =>
    Equiv.subRight (((((p.1 + (((p.2.val : ℤ)) : ZMod Q)).val : ℤ)) : ZMod Q₂))
  set D : SampleDomain → ZMod Q₂ := fun ω => shiftedZ ω - (((C ω).val : ℤ) : ZMod Q₂) with hDDef2
  have hDIndepBX : Indep D (pair2 B X) := hShearedDIndepBX
  have hDNondeg : Uniform2 D := hShearedDNondeg
  have hDIndepC : Indep D C := Indep.mono hDIndepBX (Locality.factors_through_self _) hCDetermined
  have hDIndepB : Indep D B := Indep.mono hDIndepBX (Locality.factors_through_self _) (Locality.fst_factors_through_pair B X)
  have hDCNondeg : Uniform2 (pair2 D C) := nondegenerate_pair_iff.2 ⟨hDNondeg, hShearedBNondeg, hDIndepC⟩
  have hShiftDEqShiftedZ : shift2 D (lift2 C) = shiftedZ := by
    funext ω
    simp only [shift2, lift2, D]
    ring
  obtain ⟨hShearedENondeg, hShearedEIndepBX⟩ := Indep.shearMatrix hDNondeg hDIndepBX fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set liftVal : ZMod Q → ℤ := fun x => (x.val : ℤ) with hKappa3
  set E : SampleDomain → ZMod Q₂ := shift2 D (liftVal ∘ B) with hEEq2
  have hEIndepBX : Indep E (pair2 B X) := hShearedEIndepBX
  have hENondeg2 : Uniform2 E := hShearedENondeg
  set bTerm := partitionValue w.A.toEquivariantModel B with hPartitionAux
  have hBFirstMomentZero : bTerm.mean2 = 0 := ZetaTheory.TransferCertificate.partitionElement_firstMoment_zero B hB.1
  have hBFixedByBX : Invariant2 (pair2 B X) bTerm := ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.fst_factors_through_pair B X) (partitionElement_fixedByStabilizer hB.1)
  have hZetaFixedByBX : Invariant2 (pair2 B X) (ζ.Y X) := ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.snd_factors_through_pair B X) (ζ.fix X hX)
  have hCFixedByBX : Invariant2 (pair2 B X) (cellFamily.Y C) := ThreeTermComparison2.fixed_by_stabilizer_of_determined_by hCDetermined (cellFamily.fix C hShearedBNondeg)
  have mem_trivialOn_one : Invariant2 (pair2 Z X) (J₂.Y Z ⊞₂ ζ.Y X) :=
    EquivariantPartitions.fixed_box (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.fst_factors_through_pair Z X) (J₂.fix Z hFirstNondeg))
      (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.snd_factors_through_pair Z X) (ζ.fix X hX))
  have hSumFixedByZX : Invariant2 (pair2 Z X) (J₂.Y shiftedZ ⊞₂ ζ.Y X) :=
    EquivariantPartitions.fixed_box (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by hShiftDetermined (J₂.fix shiftedZ hShearZNondeg))
      (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.snd_factors_through_pair Z X) (ζ.fix X hX))
  have syzygy_matrix_inl_row_sum : (J₂.Y Z ⊞₂ ζ.Y X).mean2 = 0 := by rw [Filtration2.degree_box, J₂.mean Z hFirstNondeg, ζ.mean X hX]; ring
  have hShiftedZetaMomentZero : (J₂.Y shiftedZ ⊞₂ ζ.Y X).mean2 = 0 := by rw [Filtration2.degree_box, J₂.mean shiftedZ hShearZNondeg, ζ.mean X hX]; ring
  have c1 := dist_boxAdd_right_cancel (w := w) hBIndepZX.symm syzygy_matrix_inl_row_sum hShiftedZetaMomentZero mem_trivialOn_one hSumFixedByZX (partitionElement_fixedByStabilizer hB.1)
  rw [← c1]
  have r1 : (J₂.Y Z ⊞₂ ζ.Y X) ⊞₂ bTerm = J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ bTerm) :=
    box_assoc_of_indep_fixed_by_stabilizer hZIndepBX (J₂.mean Z hFirstNondeg) (J₂.fix Z hFirstNondeg) hZetaFixedByBX hBFixedByBX
  have r2 : (J₂.Y shiftedZ ⊞₂ ζ.Y X) ⊞₂ bTerm = J₂.Y shiftedZ ⊞₂ (ζ.Y X ⊞₂ bTerm) :=
    box_assoc_of_indep_fixed_by_stabilizer hShiftedZIndepBX (J₂.mean shiftedZ hShearZNondeg) (J₂.fix shiftedZ hShearZNondeg) hZetaFixedByBX hBFixedByBX
  rw [r1, r2]
  have hcell : dist (cellFamily.Y C ⊞₂ bTerm) (ζ.Y X ⊞₂ bTerm) ≤ 1 / sc.T := ζ.cell Q hQ hLogQBound4 cellFamily B X hBXNondeg
  have s1 : dist (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ bTerm)) (J₂.Y Z ⊞₂ (cellFamily.Y C ⊞₂ bTerm)) ≤ 1 / sc.T := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, zero_add, dist_comm]; exact hcell
  have s2 : dist (J₂.Y shiftedZ ⊞₂ (cellFamily.Y C ⊞₂ bTerm)) (J₂.Y shiftedZ ⊞₂ (ζ.Y X ⊞₂ bTerm)) ≤ 1 / sc.T := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, zero_add]; exact hcell
  have hQTPowFourLeQTwo : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    have : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have t1 : J₂.Y shiftedZ ⊞₂ (cellFamily.Y C ⊞₂ bTerm) = (J₂.Y shiftedZ ⊞₂ cellFamily.Y C) ⊞₂ bTerm :=
    (box_assoc_of_indep_fixed_by_stabilizer hShiftedZIndepBX (J₂.mean shiftedZ hShearZNondeg) (J₂.fix shiftedZ hShearZNondeg) hCFixedByBX hBFixedByBX).symm
  have hShiftLift2 := dist_replace_coordinate_le hT J₂ cellFamily hab hDCNondeg hQTPowFourLeQTwo
  rw [hShiftDEqShiftedZ] at hShiftLift2
  have t2 : dist ((J₂.Y shiftedZ ⊞₂ cellFamily.Y C) ⊞₂ bTerm) ((J₂.Y D ⊞₂ cellFamily.Y C) ⊞₂ bTerm) ≤ 24 * sc.e + 16 / sc.T := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact hShiftLift2
  have hSwapGateAndB : (J₂.Y D ⊞₂ cellFamily.Y C) ⊞₂ bTerm = (J₂.Y D ⊞₂ bTerm) ⊞₂ cellFamily.Y C := by
    rw [box_assoc_of_indep_fixed_by_stabilizer hDIndepBX (J₂.mean D hDNondeg) (J₂.fix D hDNondeg) hCFixedByBX hBFixedByBX, box_comm (cellFamily.Y C) bTerm,
      ← box_assoc_of_indep_fixed_by_stabilizer hDIndepBX (J₂.mean D hDNondeg) (J₂.fix D hDNondeg) hBFixedByBX hCFixedByBX]
  obtain ⟨hs1, hSqrtLe, hAuxBound⟩ := lower_tail_factor_le_two_div_pow hQ₂
  have hEntropyBLeG : H B ≤ sc.G := by
    have h1 := AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.entropy_le_log_card2 hB.1
    rw [ZMod.card] at h1
    linarith [sc.threshold_le_half]
  have hκ : ∀ c : ZMod Q, |((liftVal c : ℤ) : ℝ)| ≤ (Q : ℝ) / Q₂ * Q₂ := by
    intro c
    rw [div_mul_cancel₀ _ hQTwoPos.ne', hKappa3]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt c).le
  have hDBEstimate := ZeroEstimates.Setup2.VanishingWeights.dist_shift_box_le_with_entropy w J₂ hDNondeg hB.1 hDIndepB hEntropyBLeG liftVal hs1 hκ
  have hfp := profile_le_four_div_T hT hSqrtLe hAuxBound
  have hDEBoxDistBound : dist ((J₂.Y D ⊞₂ bTerm) ⊞₂ cellFamily.Y C) ((J₂.Y E ⊞₂ bTerm) ⊞₂ cellFamily.Y C) ≤ 50 * sc.e + 20 * (4 / sc.T) := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    refine hDBEstimate.trans ?_
    linarith
  have hRegroupEGateB : (J₂.Y E ⊞₂ bTerm) ⊞₂ cellFamily.Y C = J₂.Y E ⊞₂ (cellFamily.Y C ⊞₂ bTerm) := by
    rw [box_assoc_of_indep_fixed_by_stabilizer hEIndepBX (J₂.mean E hENondeg2) (J₂.fix E hENondeg2) hBFixedByBX hCFixedByBX, box_comm bTerm (cellFamily.Y C)]
  have hLiftAbsLe : ∀ ω, |((lift2 X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [lift2, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have hBIndepLiftX : Indep B (lift2 X) := Indep.mono hBX (Locality.factors_through_self _) (by
    intro ω ω' h; simp only [lift2, h])
  have hWraparoundBound := shift_wraparound_prob_le hB hBIndepLiftX hLiftAbsLe
  have hEEqZOfLiftAdd : ∀ ω, lift2 C ω = lift2 B ω + lift2 X ω → E ω = Z ω := by
    intro ω hω
    have hEq15 : (((C ω).val : ℤ) : ZMod Q₂) = (((B ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [lift2] using this
    simp only [E, D, shiftedZ, shift2, lift2, Function.comp, liftVal]
    rw [hEq15]
    ring
  have hLiftMismatchBound : prob (fun ω => lift2 E ω ≠ lift2 Z ω) ≤ (q : ℝ) / Q := by
    refine le_trans (AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.prob_mono fun ω h => ?_) hWraparoundBound
    intro hω
    apply h
    simp only [lift2] at hω ⊢
    rw [hEEqZOfLiftAdd ω hω]
  obtain ⟨hOneLeQ4, hQAuxBound, hq3⟩ := lower_tail_factor_le_two_div_pow hQ
  have hLiftComparison := ZeroEstimates.Setup2.VanishingWeights.dist_le_of_disagreement w J₂ J₂ hENondeg2 hFirstNondeg hOneLeQ4 hLiftMismatchBound
  have hfq := profile_le_four_div_T hT hQAuxBound hq3
  have hEZBoxDistBound : dist (J₂.Y E ⊞₂ (cellFamily.Y C ⊞₂ bTerm)) (J₂.Y Z ⊞₂ (cellFamily.Y C ⊞₂ bTerm)) ≤ 20 * sc.e + 20 * (4 / sc.T) := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine hLiftComparison.trans ?_
    linarith
  rw [t1] at s2
  rw [hSwapGateAndB] at t2
  rw [← hRegroupEGateB] at hEZBoxDistBound
  have d1 := dist_triangle (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ bTerm)) (J₂.Y Z ⊞₂ (cellFamily.Y C ⊞₂ bTerm)) (J₂.Y shiftedZ ⊞₂ (ζ.Y X ⊞₂ bTerm))
  have d2 := dist_triangle (J₂.Y Z ⊞₂ (cellFamily.Y C ⊞₂ bTerm)) ((J₂.Y E ⊞₂ bTerm) ⊞₂ cellFamily.Y C)
    (J₂.Y shiftedZ ⊞₂ (ζ.Y X ⊞₂ bTerm))
  have d3 := dist_triangle ((J₂.Y E ⊞₂ bTerm) ⊞₂ cellFamily.Y C) ((J₂.Y D ⊞₂ bTerm) ⊞₂ cellFamily.Y C)
    (J₂.Y shiftedZ ⊞₂ (ζ.Y X ⊞₂ bTerm))
  have hDistTriangle := dist_triangle ((J₂.Y D ⊞₂ bTerm) ⊞₂ cellFamily.Y C) ((J₂.Y shiftedZ ⊞₂ cellFamily.Y C) ⊞₂ bTerm)
    (J₂.Y shiftedZ ⊞₂ (ζ.Y X ⊞₂ bTerm))
  rw [dist_comm] at hEZBoxDistBound hDEBoxDistBound t2
  have imported_bound_spec := le_trans d1 (add_le_add s1 (le_trans d2 (add_le_add hEZBoxDistBound (le_trans d3 (add_le_add hDEBoxDistBound
    (le_trans hDistTriangle (add_le_add t2 s2)))))))
  refine imported_bound_spec.trans (le_of_eq ?_)
  ring

theorem le_coarse_of_fine_family (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.VanishingWeights sc Q a)
    (hBVanishing : w.VanishingWeights sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogQTwoLe : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (hZetaAux : w.VanishingWeights sc Q₂ a)
    {ζ : CellStableFamily w sc q b} (hζ : CellApproximationBounds ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : isAdmissible2 sc) :
    Le (addLiftedResidue Q q) J.toRationalApproximantFamily.toStructuralData ζ.toStructuralData (lowDigitSum sc 1) := by
  classical
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X hAXNondeg => ?_⟩
  have hShiftLift2 : (fun o => addLiftedResidue Q q (A o) (X o)) = shift2 A (lift2 X) := by
    funext o; simp [addLiftedResidue, shift2, lift2]
  show dist (J.Y A ⊞₂ ζ.Y X) (J.Y (fun o => addLiftedResidue Q q (A o) (X o)) ⊞₂ ζ.Y X) ≤ lowDigitSum sc 1
  rw [hShiftLift2]
  obtain ⟨hHundredLeT, -, hLogAux7⟩ := ThreeTermComparison2.scale_conditions_of_valid hT hLogQBound4
  obtain ⟨-, -, hTResult⟩ := ThreeTermComparison2.scale_conditions_of_valid hT hLogQTwoLe
  have hTPos : (0 : ℝ) < sc.T := by linarith
  obtain ⟨approxScale, hApproxEqJ, -⟩ := exists_regular_of_approximant hT hLogQBound4 J
  have hY : ∀ V, approxScale.Y V = J.Y V := fun V => congrFun (congrArg StructuralData.Y hApproxEqJ) V
  have hPairAXNondeg : Uniform2 (pair2 A X) := hAXNondeg
  obtain ⟨hA, hX, hAIndepX⟩ := nondegenerate_pair_iff.1 hPairAXNondeg
  obtain ⟨W₀, hW, hWIndepAX⟩ := exists_nondegenerate_indep (ZMod Q₂) (Loc.pair2 hA.1 hX.1)
  obtain ⟨hShearANondeg, hShearedAIndepX⟩ := Indep.shearMatrix hA hAIndepX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set A' : SampleDomain → ZMod Q := shift2 A (lift2 X) with hAPrimeDef
  have hAPrimeNondeg : Uniform2 A' := hShearANondeg
  have hAPrimeIndepX : Indep A' X := hShearedAIndepX
  have hAPrimeDetermined : determinedBy A' (pair2 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [A', shift2, lift2, h1, h2]
  have hAPrimeXDetermined : determinedBy (pair2 A' X) (pair2 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    show (A' ω, X ω) = (A' ω', X ω')
    simp only [A', shift2, lift2, h1, h2]
  have hWIndepAPrimeX : Indep W₀ (pair2 A' X) := Indep.mono hWIndepAX (Locality.factors_through_self _) hAPrimeXDetermined
  have hWAIndepX : Indep (pair2 W₀ A) X := (Indep.box_assoc2 hWIndepAX hAIndepX).1
  have hWAPrimeIndepX : Indep (pair2 W₀ A') X := (Indep.box_assoc2 hWIndepAPrimeX hAPrimeIndepX).1
  have hWIndepA : Indep W₀ A := Indep.mono hWIndepAX (Locality.factors_through_self _) (Locality.fst_factors_through_pair A X)
  have hWIndepAPrime : Indep W₀ A' := Indep.mono hWIndepAPrimeX (Locality.factors_through_self _) (Locality.fst_factors_through_pair A' X)
  have hWANondeg : Uniform2 (pair2 W₀ A) := nondegenerate_pair_iff.2 ⟨hW, hA, hWIndepA⟩
  have hWAPrimeNondeg : Uniform2 (pair2 W₀ A') := nondegenerate_pair_iff.2 ⟨hW, hAPrimeNondeg, hWIndepAPrime⟩
  set LatticeExpr := partitionValue w.A.toEquivariantModel W₀ with hPartition
  have hWFirstMomentZero : LatticeExpr.mean2 = 0 := ZetaTheory.TransferCertificate.partitionElement_firstMoment_zero W₀ hW.1
  have hWFixedByWA : Invariant2 (pair2 W₀ A) LatticeExpr := ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.fst_factors_through_pair W₀ A) (partitionElement_fixedByStabilizer hW.1)
  have hWFixedByWAPrime : Invariant2 (pair2 W₀ A') LatticeExpr := ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.fst_factors_through_pair W₀ A') (partitionElement_fixedByStabilizer hW.1)
  have fx : Invariant2 (pair2 A X) (J.Y A ⊞₂ ζ.Y X) :=
    EquivariantPartitions.fixed_box (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.fst_factors_through_pair A X) (J.fix A hA))
      (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.snd_factors_through_pair A X) (ζ.fix X hX))
  have fx' : Invariant2 (pair2 A X) (J.Y A' ⊞₂ ζ.Y X) :=
    EquivariantPartitions.fixed_box (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by hAPrimeDetermined (J.fix A' hAPrimeNondeg))
      (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.snd_factors_through_pair A X) (ζ.fix X hX))
  have hAZetaMomentZero : (J.Y A ⊞₂ ζ.Y X).mean2 = 0 := by rw [Filtration2.degree_box, J.mean A hA, ζ.mean X hX]; ring
  have hAPrimeZetaMomentZero : (J.Y A' ⊞₂ ζ.Y X).mean2 = 0 := by rw [Filtration2.degree_box, J.mean A' hAPrimeNondeg, ζ.mean X hX]; ring
  have c0 := dist_boxAdd_right_cancel (w := w) hWIndepAX.symm hAZetaMomentZero hAPrimeZetaMomentZero fx fx' (partitionElement_fixedByStabilizer hW.1)
  rw [← c0]
  have g1 : (J.Y A ⊞₂ ζ.Y X) ⊞₂ LatticeExpr = (J.Y A ⊞₂ LatticeExpr) ⊞₂ ζ.Y X :=
    boxAdd_right_comm_of_indep hWAIndepX (J.mean A hA) hWFirstMomentZero
      (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.snd_factors_through_pair W₀ A) (J.fix A hA)) hWFixedByWA (ζ.fix X hX)
  have g2 : (J.Y A' ⊞₂ ζ.Y X) ⊞₂ LatticeExpr = (J.Y A' ⊞₂ LatticeExpr) ⊞₂ ζ.Y X :=
    boxAdd_right_comm_of_indep hWAPrimeIndepX (J.mean A' hAPrimeNondeg) hWFirstMomentZero
      (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by (Locality.snd_factors_through_pair W₀ A') (J.fix A' hAPrimeNondeg)) hWFixedByWAPrime (ζ.fix X hX)
  rw [g1, g2]
  have hc1 := approxScale.cell Q₂ hQ₂ hTResult hZetaAux W₀ A hWANondeg
  have hAPrimeCell := approxScale.cell Q₂ hQ₂ hTResult hZetaAux W₀ A' hWAPrimeNondeg
  rw [hY] at hc1 hAPrimeCell
  obtain ⟨hShearedZNondeg, hShearedZIndepAX⟩ := Indep.shearMatrix hW hWIndepAX fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z : SampleDomain → ZMod Q₂ := shift2 W₀ (lift2 A) with hZDef3
  have hZNondeg2 : Uniform2 Z := hShearedZNondeg
  have hZIndepAX : Indep Z (pair2 A X) := hShearedZIndepAX
  have hIndep : Indep Z X := Indep.mono hZIndepAX (Locality.factors_through_self _) (Locality.snd_factors_through_pair A X)
  have hZXNondeg : Uniform2 (pair2 Z X) := nondegenerate_pair_iff.2 ⟨hZNondeg2, hX, hIndep⟩
  have hZDeterminedByWA : determinedBy Z (pair2 W₀ A) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z, shift2, lift2, h1, h2]
  obtain ⟨hShearedZPrimeNondeg, -⟩ := Indep.shearMatrix hW hWIndepAPrimeX fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z' : SampleDomain → ZMod Q₂ := shift2 W₀ (lift2 A') with hZPrimeDef
  have hZPrimeNondeg : Uniform2 Z' := hShearedZPrimeNondeg
  have hZPrimeDetermined : determinedBy Z' (pair2 W₀ A') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z', shift2, lift2, h1, h2]
  have hSwapZetaAtZ : (hZetaAux.Y Z ⊞₂ ζ.Y X) ⊞₂ LatticeExpr = (hZetaAux.Y Z ⊞₂ LatticeExpr) ⊞₂ ζ.Y X :=
    boxAdd_right_comm_of_indep hWAIndepX (hZetaAux.mean Z hZNondeg2) hWFirstMomentZero (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by hZDeterminedByWA (hZetaAux.fix Z hZNondeg2)) hWFixedByWA (ζ.fix X hX)
  have hSwapZetaAtZPrime : (hZetaAux.Y Z' ⊞₂ ζ.Y X) ⊞₂ LatticeExpr = (hZetaAux.Y Z' ⊞₂ LatticeExpr) ⊞₂ ζ.Y X :=
    boxAdd_right_comm_of_indep hWAPrimeIndepX (hZetaAux.mean Z' hZPrimeNondeg) hWFirstMomentZero (ThreeTermComparison2.fixed_by_stabilizer_of_determined_by hZPrimeDetermined (hZetaAux.fix Z' hZPrimeNondeg)) hWFixedByWAPrime
      (ζ.fix X hX)
  have hShiftEstimate := shift_lift_dist_le_explicit hab hBVanishing hZetaAux (ζ := ζ) hQ hLogAux7 hQ₂ hT hZXNondeg
  obtain ⟨hShearZNondeg, -⟩ := Indep.shearMatrix hZNondeg2 hIndep fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q₂)
  have hShiftedZNondeg : Uniform2 (shift2 Z (lift2 X)) := hShearZNondeg
  have hLiftAbsLe : ∀ ω, |((lift2 X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [lift2, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have hAIndepLiftX : Indep A (lift2 X) := Indep.mono hAIndepX (Locality.factors_through_self _) (by
    intro ω ω' h; simp only [lift2, h])
  have hWraparoundBound := shift_wraparound_prob_le hA hAIndepLiftX hLiftAbsLe
  have hZPrimeEqShiftOfLiftAdd : ∀ ω, lift2 A' ω = lift2 A ω + lift2 X ω → Z' ω = shift2 Z (lift2 X) ω := by
    intro ω hω
    have hEq15 : (((A' ω).val : ℤ) : ZMod Q₂) = (((A ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [lift2] using this
    simp only [Z', Z, shift2, lift2]
    rw [hEq15]
    ring
  have hShiftLiftMismatchBound : prob (fun ω => lift2 (shift2 Z (lift2 X)) ω ≠ lift2 Z' ω) ≤ (q : ℝ) / Q := by
    refine le_trans (AuxiliaryTheory.EffectiveMixedShimuraModelForm.UniformCoordinates.prob_mono fun ω h => ?_) hWraparoundBound
    intro hω
    apply h
    simp only [lift2] at hω ⊢
    rw [hZPrimeEqShiftOfLiftAdd ω hω]
  obtain ⟨hOneLeQ4, hQAuxBound, hq3⟩ := lower_tail_factor_le_two_div_pow hQ
  have hLiftComparison := ZeroEstimates.Setup2.VanishingWeights.dist_le_of_disagreement w hZetaAux hZetaAux hShiftedZNondeg hZPrimeNondeg hOneLeQ4 hShiftLiftMismatchBound
  have hfq := profile_le_four_div_T hT hQAuxBound hq3
  have e1 : dist ((J.Y A ⊞₂ LatticeExpr) ⊞₂ ζ.Y X) ((hZetaAux.Y Z ⊞₂ LatticeExpr) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]; exact hc1
  have e2 : dist ((hZetaAux.Y Z ⊞₂ LatticeExpr) ⊞₂ ζ.Y X) ((hZetaAux.Y (shift2 Z (lift2 X)) ⊞₂ ζ.Y X) ⊞₂ LatticeExpr) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
    rw [← hSwapZetaAtZ]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact hShiftEstimate
  have hShiftZPrimeDistBound : dist ((hZetaAux.Y (shift2 Z (lift2 X)) ⊞₂ ζ.Y X) ⊞₂ LatticeExpr) ((hZetaAux.Y Z' ⊞₂ LatticeExpr) ⊞₂ ζ.Y X) ≤
      20 * sc.e + 20 * (4 / sc.T) := by
    rw [← hSwapZetaAtZPrime]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine hLiftComparison.trans ?_
    linarith
  have hZPrimeAPrimeDistLeInvT : dist ((hZetaAux.Y Z' ⊞₂ LatticeExpr) ⊞₂ ζ.Y X) ((J.Y A' ⊞₂ LatticeExpr) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact hAPrimeCell
  have imported_bound_spec := le_trans (dist_triangle _ _ _) (add_le_add e1 (le_trans (dist_triangle _ _ _)
    (add_le_add e2 (le_trans (dist_triangle _ _ _) (add_le_add hShiftZPrimeDistBound hZPrimeAPrimeDistLeInvT)))))
  refine imported_bound_spec.trans ?_
  have hsum : 1 / sc.T + ((2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) +
      (20 * sc.e + 20 * (4 / sc.T))) + ((20 * sc.e + 20 * (4 / sc.T)) + 1 / sc.T)) =
      260 / sc.T + 114 * sc.e := by ring
  rw [hsum]
  have hScaledErrorLe : 114 * sc.e ≤ 114 / sc.T := by
    have := sc.power_bound
    calc 114 * sc.e ≤ 114 * (1 / sc.T) := by gcongr
      _ = 114 / sc.T := by ring
  have hErrorSumLe : 260 / sc.T + 114 / sc.T ≤ 1000 / sc.T := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hTPos.le
  have hfin := thousand_div_T_le_scale hT
  linarith

end ZetaTheory.PrimePowerApproximation.RefinementComparison
