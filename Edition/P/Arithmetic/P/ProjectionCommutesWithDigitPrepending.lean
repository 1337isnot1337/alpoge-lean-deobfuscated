/- Reading edition
Uses preservation of nondegeneracy under bijections and reassociation of independent box
sums to commute scaled projection with digit prepending when l ≤ ρR.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.Auxiliary.M.MetricConeBoxAddition
import P.PrimeCoordinates.I.IndependentDigitPartitionDecomposition
import P.PrimeCoordinates.I.IndependenceAndGridBoundaryShifts

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

private theorem nondegenerate_of_inverse_maps {α β : Type} [Fintype α] [Fintype β] {V : SampleDomain → α} (h : Uniform2 V) (f : α → β) (g : β → α)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : Uniform2 fun ω => f (V ω) :=
  DigitPartitionGeometry.nondegenerate_comp_bijective h (Function.bijective_iff_has_inverse.2 ⟨g, hl, hr⟩)

private theorem independent_box_rotate {Γ Δ : Type} {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (h : Indep Z Z') {x y y' : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x) (hy : Invariant2 Z' y) (hy' : Invariant2 Z' y') :
    y' ⊞₂ (x ⊞₂ y) = x ⊞₂ (y ⊞₂ y') := by
  rw [box_comm y' (x ⊞₂ y), (dist_box_and_assoc_of_indep h hN hx hy hy').2]

theorem commute_pre_and_scaling : ProjectionPreCommutation := by
  intro p _ _ W _ j l R ρ q hl hq E hE
  obtain ⟨E', hEPrime, ind⟩ := exists_nondegenerate_indep (ZMod (p ^ (j + 1))) hE.1
  have u : Uniform2 (pair2 E E') := nondegenerate_pair_iff.2 ⟨hE, hEPrime, ind.symm⟩
  obtain ⟨κ, hκ⟩ := exists_down_add_carry (p := p) j
  have four : Uniform2 fun ω => ((slotCompression p 0 (E ω), slotCompression p 0 (E' ω)), (down3 p j (E ω), down3 p j (E' ω))) :=
    (DigitPartitionGeometry.nondegenerate_comp_bijective u ((digit_zero_down_bijective j).prodMap (digit_zero_down_bijective j))).comp
      (uniform_fibers_equiv (Equiv.prodProdProdComm _ _ _ _))
  let N : SampleDomain → ZMod p := slotCompression p 0 ∘ E
  let N' : SampleDomain → ZMod p := slotCompression p 0 ∘ E'
  let L : SampleDomain → ZMod (p ^ j) := down3 p j ∘ E
  let L' : SampleDomain → ZMod (p ^ j) := down3 p j ∘ E'
  let S : SampleDomain → ZMod (p ^ j) := fun ω => L ω + L' ω
  have hA : Uniform2 (pair2 N (pair2 N' (pair2 L' S))) := nondegenerate_of_inverse_maps four (fun x => (x.1.1, (x.1.2, (x.2.2, x.2.1 + x.2.2))))
    (fun y => ((y.1, y.2.1), (y.2.2.2 - y.2.2.1, y.2.2.1))) (fun x => by simp) (fun y => by simp)
  have hB : Uniform2 (pair2 N' (pair2 N (pair2 S L'))) := nondegenerate_of_inverse_maps four (fun x => (x.1.2, (x.1.1, (x.2.1 + x.2.2, x.2.2))))
    (fun y => ((y.2.1, y.1), (y.2.2.1 - y.2.2.2, y.2.2.2))) (fun x => by simp) (fun y => by simp)
  have hC : Uniform2 (pair2 N (pair2 N' (pair2 L L'))) := nondegenerate_of_inverse_maps four (fun x => (x.1.1, (x.1.2, x.2)))
    (fun y => ((y.1, y.2.1), y.2.2)) (fun x => by simp) (fun y => by simp)
  obtain ⟨localU, hA₁, iA⟩ := nondegenerate_pair_iff.1 hA
  obtain ⟨hFirst4, hA₂, hIndepPair⟩ := nondegenerate_pair_iff.1 hA₁
  obtain ⟨hNondegenerate2, uS, -⟩ := nondegenerate_pair_iff.1 hA₂
  obtain ⟨-, hB₁, hBIndepPair⟩ := nondegenerate_pair_iff.1 hB
  obtain ⟨-, -, iB'⟩ := nondegenerate_pair_iff.1 hB₁
  obtain ⟨-, hC₁, iC⟩ := nondegenerate_pair_iff.1 hC
  obtain ⟨-, hLinePairNondeg, hThird⟩ := nondegenerate_pair_iff.1 hC₁
  obtain ⟨hFirstMem, -, hPairBound⟩ := nondegenerate_pair_iff.1 (DigitPartitionGeometry.nondegenerate_pair_add_left u)
  have hEquivFwd : determinedBy (pair2 N' fun ω => E ω + E' ω) (pair2 N' (pair2 N S)) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    refine ⟨e.1, (digit_zero_down_bijective j).1 ?_⟩
    simp only [Prod.mk.injEq, digit_zero_add, hκ]
    rw [e.2.2, e.1, e.2.1]
    exact ⟨rfl, rfl⟩
  have hEquivBwd : determinedBy (pair2 N' (pair2 N S)) (pair2 N' fun ω => E ω + E' ω) := fun ω ω' e => by
    simp only [pair2, Prod.mk.injEq, N, N', S, L, L', Function.comp] at e ⊢
    have d := congrArg (slotCompression p 0) e.2
    have h := congrArg (down3 p j) e.2
    rw [digit_zero_add, digit_zero_add, e.1] at d
    have hCancel3 := add_right_cancel d
    rw [hκ, hκ, e.1, hCancel3] at h
    exact ⟨e.1, hCancel3, add_right_cancel h⟩

  have eqv : Eqv fun E => ρ • q E := fun g E hE => by
    show g • ρ • q E = ρ • q (rename2 g E)
    rw [smul_comm, hq.eqv g E hE]
  have hEqvSmul : Eqv fun E => ρ • pre R q E := fun g E hE => by
    obtain ⟨e, L₁, -⟩ := (nondegenerate_pair_iff (E := slotCompression p 0 ∘ E) (E' := down3 p j ∘ E)).1
      (DigitPartitionGeometry.nondegenerate_comp_bijective hE (digit_zero_down_bijective j))
    show g • ρ • pre R q E = ρ • pre R q (rename2 g E)
    rw [smul_comm, pre, pre, smul_box2, smul_comm g R, smul_partitionElement g e.1, hq.eqv g _ L₁]
    rfl
  obtain ⟨s, hs⟩ : ∃ s : ℝ≥0, s + l = ρ * R := ⟨ρ * R - l, tsub_add_cancel_of_le hl⟩
  set a := partitionValue W N'
  set Q := ρ • q L'
  set F' := l • partitionValue W fun ω => E ω + E' ω with hF'
  have hAtom : InFixedPolar a := polar_partitionElement hFirst4.1
  have fa : Invariant2 N' a := partitionElement_fixedByStabilizer hFirst4.1
  have nb : InFixedPolar (l • partitionValue W N) := (polar_partitionElement localU.1).smul l
  have fb : Invariant2 N (l • partitionValue W N) := (stabilizer_fixed_closed_subcone N).1.smul l _ (partitionElement_fixedByStabilizer localU.1)
  have toPoint2 : Invariant2 S (l • partitionValue W S) := (stabilizer_fixed_closed_subcone S).1.smul l _ (partitionElement_fixedByStabilizer uS.1)
  have hFixedSmul : Invariant2 L' Q := (stabilizer_fixed_closed_subcone L').1.smul ρ _ (hq.eqv.perm_apply_eq_of_fixes_torsion hNondegenerate2)
  have hSplit : InFixedPolar F' := (polar_partitionElement hFirstMem.1).smul l
  have fF2 : Invariant2 (fun ω => E ω + E' ω) F' := (stabilizer_fixed_closed_subcone _).1.smul l _ (partitionElement_fixedByStabilizer hFirstMem.1)
  have hOne : determinedBy N' E' := fun _ _ e => congrArg (slotCompression p 0) e
  have hCongrMap : determinedBy L' E' := fun _ _ e => congrArg (down3 p j) e
  have hSmulMem2 : ∀ c : ℝ≥0, Invariant2 N' (c • a) := fun c => (stabilizer_fixed_closed_subcone N').1.smul c _ fa
  have hFixQ : Invariant2 E' (Q ⊞₂ s • a) := (stabilizer_fixed_closed_subcone E').1.box _ (hFixedSmul.mono hCongrMap) _ ((hSmulMem2 s).mono hOne)
  have key : ρ • pre R q E' ⊞₂ F' = l • partitionValue W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • partitionValue W S)) := by
    have hIndepPair4 : Indep N' (pair2 N S) := hBIndepPair.mono (EquivariantIndependence.factors_through_self _) fun _ _ e => by
      simp only [pair2, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, e.2.1⟩
    have split : l • a ⊞₂ F' = l • a ⊞₂ (l • partitionValue W N ⊞₂ l • partitionValue W S) := by
      rw [hF', ← smul_box, ← smul_box, ← smul_box, ← (partitionElement_pair_of_indep (hPairBound.symm.mono hOne (EquivariantIndependence.factors_through_self _))).1,
        partitionElement_eq_of_refines hEquivFwd hEquivBwd, (partitionElement_pair_of_indep hIndepPair4).1, (partitionElement_pair_of_indep (iB'.mono (EquivariantIndependence.factors_through_self _) (EquivariantIndependence.fst_factors_through_pair _ _))).1]
    have o₁ : determinedBy S (pair2 N' (pair2 L' S)) := fun _ _ e => congrArg (fun x => x.2.2) e
    have o₂ : determinedBy N' (pair2 N' (pair2 L' S)) := fun _ _ e => congrArg (fun x => x.1) e
    have hThirdOpposite : determinedBy L' (pair2 N' (pair2 L' S)) := fun _ _ e => congrArg (fun x => x.2.1) e
    have hSmulBoxMem : Invariant2 (pair2 N' (pair2 L' S)) (l • partitionValue W S ⊞₂ l • a) := (stabilizer_fixed_closed_subcone _).1.box _ (toPoint2.mono o₁) _ ((hSmulMem2 l).mono o₂)
    have hFactorAux : Invariant2 (pair2 N' (pair2 L' S)) (Q ⊞₂ s • a) := (stabilizer_fixed_closed_subcone _).1.box _ (hFixedSmul.mono hThirdOpposite) _ ((hSmulMem2 s).mono o₂)
    have prod := (indep_product_formulas hIndepPair (hAtom.smul l) (hAtom.smul s) (by rw [smul_box_smul_same]; exact hAtom.smul _) (hSmulMem2 l) (hSmulMem2 s)
      (toPoint2.mono (EquivariantIndependence.snd_factors_through_pair _ _)) (hFixedSmul.mono (EquivariantIndependence.fst_factors_through_pair _ _))).2.2
    rw [pre, smul_box, smul_smul, box_comm _ Q, ← hs, ← MetricCone2.box_smul_box_smul_add,
      box_comm (Q ⊞₂ s • a ⊞₂ l • a) F', box_comm (Q ⊞₂ s • a) (l • a),
      ← independent_box_rotate hPairBound hSplit fF2 ((hSmulMem2 l).mono hOne) hFixQ, box_comm F' (l • a), split,
      independent_box_rotate iA nb fb (toPoint2.mono o₁) ((hSmulMem2 l).mono o₂), independent_box_rotate iA nb fb hSmulBoxMem hFactorAux, box_comm (l • partitionValue W S) (l • a),
      box_comm Q (s • a), prod, smul_box_smul_same, add_comm l s, box_comm (l • partitionValue W S) Q]

  have fU : Invariant2 (pair2 L L') (Q ⊞₂ l • partitionValue W S) := (stabilizer_fixed_closed_subcone _).1.box _ (hFixedSmul.mono (EquivariantIndependence.snd_factors_through_pair _ _)) _
    (toPoint2.mono fun _ _ e => by simp only [pair2, Prod.mk.injEq] at e; simp only [S, e.1, e.2])
  have hEquivEL : determinedBy E (pair2 N L) := fun _ _ e => (digit_zero_down_bijective j).1 e
  have hEquivLE : determinedBy (pair2 N L) E := fun _ _ e => by simp only [pair2, N, L, Function.comp, e]
  calc meet2 W l (fun E => ρ • pre R q E) E = stabilizerProj E (ρ • pre R q E' ⊞₂ F') := projected_shift_eq_of_pair hEqvSmul l u
    _ = stabilizerProj (pair2 N L) (l • partitionValue W N ⊞₂ ((ρ * R) • a ⊞₂ (Q ⊞₂ l • partitionValue W S))) := by rw [key, stabilizer_proj_eq_of_mutual_dep hEquivEL hEquivLE]
    _ = l • partitionValue W N ⊞₂ stabilizerProj L (Q ⊞₂ l • partitionValue W S) :=
      pair_proj_nested_box_of_indep iC hThird (EquivariantIndependence.fst_factors_through_pair _ _) nb fb (hAtom.smul _) (hSmulMem2 _) fU
    _ = pre l (meet2 W l fun E => ρ • q E) E := by rw [pre, projected_shift_eq_of_pair eqv l hLinePairNondeg]

end ArithmeticCore.E.PreliminaryApproximation
