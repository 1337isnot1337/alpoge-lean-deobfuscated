/- Reading edition
Constructs mixed radix coordinates with specified independence and determination
properties and bounds the probability that their integer lifts violate an additive
relation.
-/

module

public import P.Zeta.C.CellStableGradedFamily
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs.MixedRadixCoupling

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {q q' degreeVec M : ℕ} [NeZero q] [NeZero q'] [NeZero degreeVec] [NeZero M]

def combinedInput (X₁ : SampleDomain → ZMod q) (E : SampleDomain → ZMod degreeVec) (X' : SampleDomain → ZMod q') : SampleDomain → ZMod q :=
  fun o => X₁ o + ((E o).val : ZMod q) + ((degreeVec * (X' o).val : ℕ) : ZMod q)

def compensatedBase (r : SampleDomain → ZMod degreeVec) (B'' : SampleDomain → ZMod M) (X₁ : SampleDomain → ZMod q) (E : SampleDomain → ZMod degreeVec) : SampleDomain → ZMod (degreeVec * M) :=
  fun o => (((r o).val + degreeVec * (B'' o).val : ℕ) : ZMod (degreeVec * M)) - ((X₁ o).val : ZMod (degreeVec * M)) -
    ((E o).val : ZMod (degreeVec * M))

def packedShift (r : SampleDomain → ZMod degreeVec) (B'' : SampleDomain → ZMod M) (X' : SampleDomain → ZMod q') : SampleDomain → ZMod (degreeVec * M) :=
  fun o => (((r o).val + degreeVec * (shift2 B'' (lift2 X') o).val : ℕ) : ZMod (degreeVec * M))

theorem dualCore_lt_two_pow {a b : ℕ} (ha : a < degreeVec) (hb : b < M) : a + degreeVec * b < degreeVec * M := by
  have hb' : b + 1 ≤ M := hb
  have h1 : degreeVec * (b + 1) ≤ degreeVec * M := Nat.mul_le_mul (le_refl degreeVec) hb'
  rw [mul_add_one] at h1
  omega

def digitValue (t : ZMod degreeVec × ZMod M) : ZMod (degreeVec * M) := ((t.1.val + degreeVec * t.2.val : ℕ) : ZMod (degreeVec * M))

theorem packed_digits_val (t : ZMod degreeVec × ZMod M) : (digitValue t).val = t.1.val + degreeVec * t.2.val := by
  unfold digitValue
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (dualCore_lt_two_pow (ZMod.val_lt _) (ZMod.val_lt _))

theorem packed_digits_injective : Function.Injective (digitValue (degreeVec := degreeVec) (M := M)) := by
  intro s t h
  have h' := congrArg ZMod.val h
  rw [packed_digits_val, packed_digits_val] at h'
  have hm : (s.1.val + degreeVec * s.2.val) % degreeVec = (t.1.val + degreeVec * t.2.val) % degreeVec := by rw [h']
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
  rw [hm] at h'
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne degreeVec)) (Nat.add_left_cancel h')
  exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ h2)

def packedDigitsEquiv : ZMod degreeVec × ZMod M ≃ ZMod (degreeVec * M) :=
  Equiv.ofBijective digitValue ((Fintype.bijective_iff_injective_and_card _).2
    ⟨packed_digits_injective, by simp [ZMod.card]⟩)

theorem exists_disjoint_uniform_copy (X₁ : SampleDomain → ZMod q) (E : SampleDomain → ZMod degreeVec) (X' : SampleDomain → ZMod q')
    (hU : Uniform2 (fun o => (X₁ o, E o, X' o))) :
    ∃ (r : SampleDomain → ZMod degreeVec) (B'' : SampleDomain → ZMod M), Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o)) := by
  obtain ⟨R, hR, hi⟩ := exists_nondegenerate_indep (ZMod degreeVec × ZMod M) hU.1
  have h2 : Uniform2 (pair2 R (fun o => (X₁ o, E o, X' o))) := nondegenerate_pair_iff.2 ⟨hR, hU, hi⟩
  let e : (ZMod degreeVec × ZMod M) × (ZMod q × ZMod degreeVec × ZMod q') ≃
      ZMod degreeVec × ZMod M × ZMod q' × ZMod q × ZMod degreeVec :=
    { toFun := fun t => (t.1.1, t.1.2, t.2.2.2, t.2.1, t.2.2.1)
      invFun := fun s => ((s.1, s.2.1), (s.2.2.2.1, s.2.2.2.2, s.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨fun o => (R o).1, fun o => (R o).2, Locality.nondegenerate_comp_equiv h2 e⟩

variable {r : SampleDomain → ZMod degreeVec} {B'' : SampleDomain → ZMod M} {X₁ : SampleDomain → ZMod q} {E : SampleDomain → ZMod degreeVec} {X' : SampleDomain → ZMod q'}

theorem base_pair_nondegenerate_indep (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    Uniform2 (pair2 r B'') ∧ Indep (pair2 r B'') (pair2 X' (pair2 X₁ E)) := by
  let e1 : ZMod degreeVec × ZMod M × ZMod q' × ZMod q × ZMod degreeVec ≃
      (ZMod degreeVec × ZMod M) × (ZMod q' × (ZMod q × ZMod degreeVec)) :=
    { toFun := fun t => ((t.1, t.2.1), (t.2.2.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : Uniform2 (pair2 (pair2 r B'') (pair2 X' (pair2 X₁ E))) := Locality.nondegenerate_comp_equiv hU e1
  have hs := nondegenerate_pair_iff.1 h
  exact ⟨hs.1, hs.2.2⟩

theorem shifted_base_pair_nondegenerate_indep (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    Uniform2 (pair2 r (shift2 B'' (lift2 X'))) ∧ Indep (pair2 r (shift2 B'' (lift2 X'))) (pair2 X' (pair2 X₁ E)) := by
  obtain ⟨hu, hi⟩ := base_pair_nondegenerate_indep hU
  exact Indep.shearMatrix hu hi
    (fun z => (Equiv.refl (ZMod degreeVec)).prodCongr (Equiv.addRight (((z.1.val : ℤ) : ZMod M))))

theorem packed_shift_nondegenerate_indep (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    Uniform2 (packedShift r B'' X') ∧ Indep (packedShift r B'' X') (pair2 X' (pair2 X₁ E)) := by
  obtain ⟨hu, hi⟩ := shifted_base_pair_nondegenerate_indep hU
  have hf : determinedBy (packedShift r B'' X') (pair2 r (shift2 B'' (lift2 X'))) := by
    intro ω ω' h
    exact congrArg digitValue h
  exact ⟨Locality.nondegenerate_comp_equiv hu packedDigitsEquiv, hi.mono hf (Locality.factors_through_self _)⟩

theorem compensated_base_nondegenerate_indep (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    Uniform2 (compensatedBase r B'' X₁ E) ∧ Indep (compensatedBase r B'' X₁ E) (pair2 X' (pair2 X₁ E)) := by
  obtain ⟨hu, hi⟩ := base_pair_nondegenerate_indep hU
  have hf : determinedBy (fun o => digitValue (r o, B'' o)) (pair2 r B'') := fun ω ω' h => congrArg digitValue h
  have hDigitNondeg : Uniform2 (fun o => digitValue (r o, B'' o)) := Locality.nondegenerate_comp_equiv hu packedDigitsEquiv
  have hDigitIndep : Indep (fun o => digitValue (r o, B'' o)) (pair2 X' (pair2 X₁ E)) :=
    hi.mono hf (Locality.factors_through_self _)
  exact Indep.shearMatrix hDigitNondeg hDigitIndep (fun z => (Equiv.subRight ((z.2.1.val : ZMod (degreeVec * M)))).trans
    (Equiv.subRight ((z.2.2.val : ZMod (degreeVec * M)))))

theorem first_input_nondegenerate_indep (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : Uniform2 X₁ ∧ Indep X₁ (pair2 E X') := by
  let e2 : ZMod degreeVec × ZMod M × ZMod q' × ZMod q × ZMod degreeVec ≃
      (ZMod q × (ZMod degreeVec × ZMod q')) × (ZMod degreeVec × ZMod M) :=
    { toFun := fun t => ((t.2.2.2.1, (t.2.2.2.2, t.2.2.1)), (t.1, t.2.1))
      invFun := fun s => (s.2.1, s.2.2, s.1.2.2, s.1.1, s.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : Uniform2 (pair2 (pair2 X₁ (pair2 E X')) (pair2 r B'')) := Locality.nondegenerate_comp_equiv hU e2
  have hs := nondegenerate_pair_iff.1 (Locality.nondegenerate_fst_of_pair h)
  exact ⟨hs.1, hs.2.2⟩

theorem upper_base_nondegenerate_indep (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : Uniform2 B'' ∧ Indep B'' X' := by
  let productEquiv : ZMod degreeVec × ZMod M × ZMod q' × ZMod q × ZMod degreeVec ≃
      (ZMod M × ZMod q') × (ZMod degreeVec × (ZMod q × ZMod degreeVec)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : Uniform2 (pair2 (pair2 B'' X') (pair2 r (pair2 X₁ E))) := Locality.nondegenerate_comp_equiv hU productEquiv
  have hs := nondegenerate_pair_iff.1 (Locality.nondegenerate_fst_of_pair h)
  exact ⟨hs.1, hs.2.2⟩

theorem combined_input_determined_by_inputs : determinedBy (combinedInput X₁ E X') (pair2 X' (pair2 X₁ E)) := by
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [combinedInput, h1, h2, h3]

theorem combined_input_nondegenerate (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : Uniform2 (combinedInput X₁ E X') := by
  obtain ⟨hu, hi⟩ := first_input_nondegenerate_indep hU
  have hm : combinedInput X₁ E X' =
      fun ω => X₁ ω + (((E ω).val : ZMod q) + ((degreeVec * (X' ω).val : ℕ) : ZMod q)) :=
    funext fun ω => by simp only [combinedInput, add_assoc]
  rw [hm]
  exact (Indep.shearMatrix hu hi
    (fun z => Equiv.addRight (((z.1.val : ZMod q)) + ((degreeVec * z.2.val : ℕ) : ZMod q)))).1

theorem additionLawsExistIff (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    Uniform2 (fun o => (r o, B'' o, X' o, pair2 X₁ E o)) ∧
    Uniform2 (shift2 B'' (lift2 X')) ∧ Indep (shift2 B'' (lift2 X')) r ∧
    Uniform2 (packedShift r B'' X') ∧ Indep (packedShift r B'' X') (pair2 X₁ E) ∧
    Uniform2 (combinedInput X₁ E X') ∧ Indep (combinedInput X₁ E X') (compensatedBase r B'' X₁ E) ∧
    Indep (compensatedBase r B'' X₁ E) (pair2 X' (pair2 X₁ E)) ∧
    determinedBy (pair2 r (pair2 B'' (pair2 X₁ E))) (pair2 (compensatedBase r B'' X₁ E) (pair2 X₁ E)) := by
  have hV := shifted_base_pair_nondegenerate_indep hU
  have hVs := nondegenerate_pair_iff.1 hV.1
  have hW := packed_shift_nondegenerate_indep hU
  have hB := compensated_base_nondegenerate_indep hU
  refine ⟨hU, hVs.2.1, hVs.2.2.symm, hW.1,
    hW.2.mono (Locality.factors_through_self _) (Locality.snd_factors_through_pair _ _), combined_input_nondegenerate hU,
    hB.2.symm.mono combined_input_determined_by_inputs (Locality.factors_through_self _), hB.2, ?_⟩
  intro ω ω' h
  simp only [pair2, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [compensatedBase] at h1
  rw [h2, h3] at h1
  have hd : digitValue (r ω, B'' ω) = digitValue (r ω', B'' ω') := sub_left_inj.1 (sub_left_inj.1 h1)
  have hp := packed_digits_injective hd
  simp only [Prod.mk.injEq] at hp
  exact ⟨hp.1, hp.2, h2, h3⟩

theorem integer_lift_packed_shift (o : SampleDomain) : lift2 (packedShift r B'' X') o = ((r o).val : ℤ) + (degreeVec : ℤ) * lift2 (shift2 B'' (lift2 X')) o := by
  show ((digitValue (r o, shift2 B'' (lift2 X') o)).val : ℤ) =
    ((r o).val : ℤ) + (degreeVec : ℤ) * ((shift2 B'' (lift2 X') o).val : ℤ)
  rw [packed_digits_val]
  push_cast
  ring

theorem packed_shift_add_failure_le (hU : Uniform2 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    prob (fun o => lift2 (packedShift r B'' X') o ≠ ((compensatedBase r B'' X₁ E o).val : ℤ) + ((1 : ℕ) : ℤ) * lift2 (combinedInput X₁ E X') o) ≤
      2 * degreeVec * q' / q + q' / M + q / (degreeVec * M) := by
  obtain ⟨hB2, hBX⟩ := upper_base_nondegenerate_indep hU
  obtain ⟨hNondeg, hXCoordNondeg⟩ := first_input_nondegenerate_indep hU
  obtain ⟨hDigitNondeg, hDigitIndep⟩ := packed_shift_nondegenerate_indep hU
  have p1 := shift_wraparound_prob_le (X := B'') (V := lift2 X') hB2
    (hBX.mono (Locality.factors_through_self _) (fun ω ω' h => by simp only [lift2, h])) (m := (q' : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (X' ω)).le
      simp only [lift2, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hsx : shift2 X₁ (fun ω => ((E ω).val : ℤ) + (degreeVec : ℤ) * ((X' ω).val : ℤ)) = combinedInput X₁ E X' := by
    funext ω
    simp only [shift2, combinedInput]
    push_cast
    ring
  have p2 := shift_wraparound_prob_le (X := X₁) (V := fun ω => ((E ω).val : ℤ) + (degreeVec : ℤ) * ((X' ω).val : ℤ)) hNondeg
    (hXCoordNondeg.mono (Locality.factors_through_self _) (fun ω ω' h => by
      simp only [pair2, Prod.mk.injEq] at h
      simp only [h.1, h.2])) (m := (degreeVec : ℝ) * q')
    (fun ω => by
      have h := dualCore_lt_two_pow (M := q') (ZMod.val_lt (E ω)) (ZMod.val_lt (X' ω))
      have h' : ((E ω).val : ℝ) + (degreeVec : ℝ) * (X' ω).val ≤ (degreeVec : ℝ) * q' := by exact_mod_cast h.le
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact h')
  rw [hsx] at p2
  have hNegLiftAux := shift_wraparound_prob_le (X := packedShift r B'' X') (V := fun ω => -lift2 (combinedInput X₁ E X') ω) hDigitNondeg
    (hDigitIndep.mono (Locality.factors_through_self _) (fun ω ω' h => by simp only [lift2, combined_input_determined_by_inputs ω ω' h]))
    (m := (q : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (combinedInput X₁ E X' ω)).le
      simp only [lift2, Int.cast_neg, Int.cast_natCast, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hLiftFailureBound : prob (fun ω => lift2 (combinedInput X₁ E X') ω ≠ lift2 X₁ ω + (((E ω).val : ℤ) + (degreeVec : ℤ) * ((X' ω).val : ℤ)) ∨
      lift2 (shift2 (packedShift r B'' X') (fun ω => -lift2 (combinedInput X₁ E X') ω)) ω ≠
        lift2 (packedShift r B'' X') ω + -lift2 (combinedInput X₁ E X') ω) ≤ (degreeVec : ℝ) * q' / q + q / ((degreeVec * M : ℕ) : ℝ) :=
    (FiniteProbability.event_measure_le_add_of_imp_or
      (B := fun ω => lift2 (combinedInput X₁ E X') ω ≠ lift2 X₁ ω + (((E ω).val : ℤ) + (degreeVec : ℤ) * ((X' ω).val : ℤ)))
      (C := fun ω => lift2 (shift2 (packedShift r B'' X') (fun ω => -lift2 (combinedInput X₁ E X') ω)) ω ≠
        lift2 (packedShift r B'' X') ω + -lift2 (combinedInput X₁ E X') ω)
      (fun ω h2 h3 hh => hh.elim h2 h3)).trans (add_le_add p2 hNegLiftAux)
  refine (FiniteProbability.event_measure_le_add_of_imp_or (B := fun ω => lift2 (shift2 B'' (lift2 X')) ω ≠ lift2 B'' ω + lift2 X' ω)
    (C := fun ω => lift2 (combinedInput X₁ E X') ω ≠ lift2 X₁ ω + (((E ω).val : ℤ) + (degreeVec : ℤ) * ((X' ω).val : ℤ)) ∨
      lift2 (shift2 (packedShift r B'' X') (fun ω => -lift2 (combinedInput X₁ E X') ω)) ω ≠
        lift2 (packedShift r B'' X') ω + -lift2 (combinedInput X₁ E X') ω) ?_).trans ?_
  · intro ω n1 hSecondNegation
    push_neg at n1 hSecondNegation
    obtain ⟨hFirstLiftEq, hSecondLiftEq⟩ := hSecondNegation
    have hV : (shift2 B'' (lift2 X') ω).val = (B'' ω).val + (X' ω).val := by
      have h : ((shift2 B'' (lift2 X') ω).val : ℤ) = ((B'' ω).val : ℤ) + ((X' ω).val : ℤ) := n1
      exact_mod_cast h
    have hX : (combinedInput X₁ E X' ω).val = (X₁ ω).val + ((E ω).val + degreeVec * (X' ω).val) := by
      have h : ((combinedInput X₁ E X' ω).val : ℤ) =
          ((X₁ ω).val : ℤ) + (((E ω).val : ℤ) + (degreeVec : ℤ) * ((X' ω).val : ℤ)) := hFirstLiftEq
      exact_mod_cast h
    have key : shift2 (packedShift r B'' X') (fun ω => -lift2 (combinedInput X₁ E X') ω) ω = compensatedBase r B'' X₁ E ω := by
      show (((r ω).val + degreeVec * (shift2 B'' (lift2 X') ω).val : ℕ) : ZMod (degreeVec * M)) +
          ((-(((combinedInput X₁ E X' ω).val : ℕ) : ℤ) : ℤ) : ZMod (degreeVec * M)) = compensatedBase r B'' X₁ E ω
      rw [hV, hX]
      simp only [compensatedBase]
      push_cast
      ring
    have h3 : ((compensatedBase r B'' X₁ E ω).val : ℤ) = lift2 (packedShift r B'' X') ω + -lift2 (combinedInput X₁ E X') ω := by
      rw [← key]
      exact hSecondLiftEq
    intro hImp
    apply hImp
    rw [h3]
    push_cast
    ring
  · refine (add_le_add p1 hLiftFailureBound).trans ?_
    have hnn : 0 ≤ (degreeVec : ℝ) * q' / q := by positivity
    have e2 : 2 * (degreeVec : ℝ) * q' / q = (degreeVec : ℝ) * q' / q + (degreeVec : ℝ) * q' / q := by ring
    push_cast
    linarith [e2]

end ZetaTheory.SelectedCoordinatePairs.MixedRadixCoupling
