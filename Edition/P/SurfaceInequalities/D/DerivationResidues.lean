/- Reading edition
Defines a derivation corrected by subtracting a multiple of the frame derivation, shows it
acts coefficientwise and preserves order bounds, and computes residues of scaled
derivatives at places.
-/

import P.AdditionalResults.D.DualInternalImportBarrel

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val.DerivationResidues

open ValuedFunctionFields
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

def correctedDerivation2 (X : Frame k K) (a : Derivation ℤ K K) (z : K) : Derivation ℤ K K :=
  a - (a z / X.D z) • X.D.restrictScalars ℤ

variable (L : FunctionFieldInputs)
include L

theorem laurent_coeff_zero (P : Place5 k K) {z : K} (hz : P.order3 z = 1) (j : ℤ) : P.laurentCoeff z j 0 = 0 := by
  have h := L.latticeSpec k K P z 0 0 j (j + 1) (fun _ => 0) hz (Or.inl rfl) (by omega)
    (by simp)
  exact h.2 j (by simp)

theorem coeff_correctedDerivation (X : Frame k K) (P : Place5 k K) {z : K} (hz : P.order3 z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : ExtendsDerivation d a) (f : K) (i : ℤ) :
    P.laurentCoeff z i (correctedDerivation2 X a z f) = d (P.laurentCoeff z i f) := by
  have hDz := X.derivation_ne_zero_of_order_one3 L.valZero L.valMul2 L.valInv P hz
  have hZero : correctedDerivation2 X a z z = 0 := by
    simp only [correctedDerivation2, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hDz, sub_self]
  have hlift : ∀ c : k, correctedDerivation2 X a z (algebraMap k K c) = algebraMap k K (d c) := by
    intro c
    simp only [correctedDerivation2, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, Derivation.map_algebraMap, mul_zero, sub_zero]
    exact hl c
  obtain ⟨-, h⟩ := L.latticeFrame k K P z (correctedDerivation2 X a z) d hz hlift
  rw [h f i, hZero]
  rw [Finset.sum_eq_zero fun j _ => by rw [laurent_coeff_zero L P hz, zero_mul, zero_mul], add_zero]

theorem correctedDerivation_preserves_order (X : Frame k K) (P : Place5 k K) {z : K} (hz : P.order3 z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : ExtendsDerivation d a) {n : ℤ} {f : K}
    (hf : P.OrderAtLeast3 n f) : P.OrderAtLeast3 n (correctedDerivation2 X a z f) := by
  by_cases h0 : correctedDerivation2 X a z f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hNonzero := (L.latticeWitness k K P z _ hz h0).2
  rw [coeff_correctedDerivation L X P hz d a hl] at hNonzero
  apply hNonzero
  rcases hf with hf | hf
  · rw [hf, laurent_coeff_zero L P hz, map_zero]
  · have hfNeZero2 : f ≠ 0 := by
      rintro rfl
      exact h0 (map_zero _)
    rw [(L.latticeWitness k K P z f hz hfNeZero2).1 _ (by omega), map_zero]

theorem residue_scaled_derivation_eq (X : Frame k K) (P : Place5 k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : ExtendsDerivation d a) (hx : a X.x = 0) {c : k} (ht : P.OrderAtLeast3 (X.K P + 1) (X.x - algebraMap k K c))
    {η : K} (hη : P.OrderAtLeast3 (-(2 * X.K P)) η) :
    X.residue4 P (η * a P.uniformizer5 / X.D P.uniformizer5) = -(d c * X.residue4 P η) := by
  have hz := P.order_uniformizer L.valNeZero
  set z := P.uniformizer5
  set q := a z / X.D z
  have hDerivEq7 : correctedDerivation2 X a z (X.x - algebraMap k K c) = -algebraMap k K (d c) - q := by
    simp only [correctedDerivation2, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, map_sub, Derivation.map_algebraMap, hx, hl c, X.hD, mul_one, q]
    ring
  have hg := correctedDerivation_preserves_order L X P hz d a hl ht
  rw [hDerivEq7] at hg
  have hTail35 : P.OrderAtLeast3 (-(X.K P)) (-(η * (-algebraMap k K (d c) - q))) :=
    P.bounded_neg7 L.existence3 (P.bounded_mono232 (by omega) (P.bounded_mul67 L.existence3 hη hg))
  have heq : η * a z / X.D z =
      -(η * (-algebraMap k K (d c) - q)) + algebraMap k K (-d c) * η := by
    simp only [q, map_neg]
    ring
  rw [heq, (L.basisData3 k K X P _ _ 0).1, L.basisSpec k K X P _ hTail35,
    (L.basisData3 k K X P η η (-d c)).2]
  ring

theorem residue_scaled_derivation_eq_zero (X : Frame k K) (P : Place5 k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : ExtendsDerivation d a) (hx : a X.x = 0) (hK : X.K P = -2) (hTail34 : P.OrderAtLeast3 (-1) X.x)
    {η : K} (hη : P.OrderAtLeast3 (-(2 * X.K P)) η) : X.residue4 P (η * a P.uniformizer5 / X.D P.uniformizer5) = 0 := by
  have hz := P.order_uniformizer L.valNeZero
  set z := P.uniformizer5
  set q := a z / X.D z
  have hDerivEq7 : correctedDerivation2 X a z X.x = -q := by
    simp only [correctedDerivation2, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, hx, X.hD, mul_one, zero_sub, q]
  have hg := correctedDerivation_preserves_order L X P hz d a hl hTail34
  rw [hDerivEq7] at hg
  have hq := P.bounded_neg7 L.existence3 hg
  rw [neg_neg] at hq
  have hTail35 : P.OrderAtLeast3 (-(X.K P)) (η * q) := P.bounded_mono232 (by omega) (P.bounded_mul67 L.existence3 hη hq)
  rw [mul_div_assoc]
  exact L.basisSpec k K X P _ hTail35

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val.DerivationResidues

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Val

open ValuedFunctionFields
open scoped Classical

theorem derivation_residue_holds : PairingDerivativeStep := by
  intro L hO k K _ _ _ _ X s b hb d a hl hx η hη
  obtain ⟨hStepError, -, -, hfin, hy⟩ := hO k K X s b hb
  have hTail11 : ∀ P : Place5 k K, P.OrderAtLeast3 (-(2 * X.K P)) η := by
    intro P
    have h := (L.spaceMono k K _ η).1 hη P
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
  have hxc : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c h =>
    hStepError (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have hPoint4 : ∀ P : Place5 k K, X.residue4 P (η * a P.uniformizer5 / X.D P.uniformizer5) =
      ∑ i, if P.OrderAtLeast3 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.residue4 P η) else 0 := by
    intro P
    by_cases h0 : P.OrderAtLeast3 0 X.x
    · have h1 : P.OrderAtLeast3 1 (X.x - algebraMap k K (P.val X.x)) := L.valMul k K P _ h0
      obtain ⟨-, -, hHeightPos3, hK4, hOther⟩ := (hy P).2 _ h1
      have ht : P.OrderAtLeast3 (X.K P + 1) (X.x - algebraMap k K (P.val X.x)) :=
        Or.inr (by rw [hHeightPos3]; omega)
      rw [DerivationResidues.residue_scaled_derivation_eq L X P d a hl hx ht (hTail11 P)]
      by_cases hc : P.val X.x ∈ Set.range b
      · obtain ⟨i0, hiBound3⟩ := hc
        rw [Finset.sum_eq_single i0]
        · simp only [hiBound3, h1, ↓reduceIte]
        · intro j _ hj
          refine ite_eq_right_iff.mpr fun hControl4 => ?_
          exfalso
          have hbj : b j ≠ P.val X.x := by
            rw [← hiBound3]
            exact fun h => hj (hb.inj h)
          have hAtZero := hOther (b j) hbj
          rcases hControl4 with h | h
          · exact hxc _ h
          · omega
        · simp
      · have hK0 := hK4 hc
        have hr : X.residue4 P η = 0 := L.basisSpec k K X P η (by simpa [hK0] using hTail11 P)
        rw [hr, mul_zero, neg_zero]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        simp
    · have hUpperEstimate := ((hy P).1 h0)
      have hx0 : P.order3 X.x = -1 := by simpa using hUpperEstimate.2 0
      rw [DerivationResidues.residue_scaled_derivation_eq_zero L X P d a hl hx hUpperEstimate.1 (Or.inr hx0.ge) (hTail11 P)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact ite_eq_right_iff.mpr fun h => absurd ((hy P).2 _ h).1 h0
  have hsupp : ∀ i, (Function.support fun P : Place5 k K =>
      if P.OrderAtLeast3 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.residue4 P η) else 0).Finite := by
    intro i
    refine (hfin (b i)).subset fun P hP => ?_
    by_contra h
    exact hP (ite_eq_right_iff.mpr fun h' => absurd h' h)
  unfold derivationResidueSum
  rw [finsum_congr hPoint4, finsum_sum_comm _ _ fun i _ => hsupp i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fiberResidueSum
  simp only [finsum_eq_if]
  rw [neg_mul_eq_neg_mul, mul_finsum]
  refine finsum_congr fun P => ?_
  split_ifs <;> ring

end ArithmeticCore.BogomolovMiyaokaYauTheory.Val
