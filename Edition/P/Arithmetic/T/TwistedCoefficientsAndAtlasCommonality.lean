/- Reading edition
Proves additivity of twisted derivation actions and coefficients, vanishing of low
coefficients under order bounds, and order estimates for dual basis corrections, then
assembles these into the common atlas statement.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace AtlasCommon

variable {k F : Type} [Field k] [Field F] [Algebra k F] (X : Frame k F)

theorem twistedDeriv_add (n : ℤ) (a : Derivation ℤ F F) (f g : F) : weightedLieDerivative X n a (f + g) = weightedLieDerivative X n a f + weightedLieDerivative X n a g := by
  unfold weightedLieDerivative
  rw [map_add]
  ring

theorem differential_coeff_add {n : ℤ} {z : F} {P : Place5 k F}
    (hAdditive5 : ∀ i f g, P.laurentCoeff z i (f + g) = P.laurentCoeff z i f + P.laurentCoeff z i g) (i : ℤ) (f g : F) :
    differentialCoeff X n z P i (f + g) = differentialCoeff X n z P i f + differentialCoeff X n z P i g := by
  unfold differentialCoeff
  rw [add_div, hAdditive5]

theorem laurent_coeff_sub {z : F} {P : Place5 k F}
    (hAdditive5 : ∀ i f g, P.laurentCoeff z i (f + g) = P.laurentCoeff z i f + P.laurentCoeff z i g) (i : ℤ) (f g : F) :
    P.laurentCoeff z i (f - g) = P.laurentCoeff z i f - P.laurentCoeff z i g := by
  have h := hAdditive5 i (f - g) g
  rw [sub_add_cancel] at h
  rw [h]
  ring

theorem coeff_eq_zero_of_orderGe {n : ℤ} {z : F} {P : Place5 k F} (hUpperTailIff : ∀ i f, P.OrderAtLeast3 i f ↔ ∀ l < i, P.laurentCoeff z l f = 0)
    (hShiftIff2 : ∀ (n i : ℤ) q, P.OrderAtLeast3 (i - n * X.K P) q ↔ P.OrderAtLeast3 i (q / X.D z ^ n)) {M : ℤ} {f : F}
    (hf : P.OrderAtLeast3 (-(n * X.K P) - M) f) {l : ℤ} (hl : l < -M) : differentialCoeff X n z P l f = 0 := by
  have h := (hShiftIff2 n (-M) f).1 (by rwa [show -M - n * X.K P = -(n * X.K P) - M by ring])
  exact (hUpperTailIff _ _).1 h l hl

theorem orderGe_sub_basis_monomial {n : ℤ} {z : F} {P : Place5 k F}
    (hAdditive5 : ∀ i f g, P.laurentCoeff z i (f + g) = P.laurentCoeff z i f + P.laurentCoeff z i g)
    (hshift : ∀ (i j : ℤ) f, P.laurentCoeff z i (z ^ j * f) = P.laurentCoeff z (i - j) f)
    (hconst : ∀ i c, P.laurentCoeff z i (algebraMap k F c) = if i = 0 then c else 0)
    (hUpperTailIff : ∀ i f, P.OrderAtLeast3 i f ↔ ∀ l < i, P.laurentCoeff z l f = 0)
    (hShiftIff2 : ∀ (n i : ℤ) q, P.OrderAtLeast3 (i - n * X.K P) q ↔ P.OrderAtLeast3 i (q / X.D z ^ n)) (hDz : X.D z ≠ 0)
    {e : ℕ → F} (he : ∀ i j, differentialCoeff X n z P (negativeSucc i) (e j) = if i = j then 1 else 0) (j : ℕ) :
    P.OrderAtLeast3 (-(n * X.K P)) (e j - z ^ negativeSucc j * X.D z ^ n) := by
  rw [show -(n * X.K P) = 0 - n * X.K P by ring, hShiftIff2, hUpperTailIff]
  intro l hl
  have hl' : l = negativeSucc (-l - 1).toNat := by unfold negativeSucc; omega
  have h1 : P.laurentCoeff z (l - negativeSucc j) 1 = if l - negativeSucc j = 0 then 1 else 0 := by simpa using hconst (l - negativeSucc j) 1
  have h2 : P.laurentCoeff z l (e j / X.D z ^ n) = if (-l - 1).toNat = j then 1 else 0 := by
    have h := he (-l - 1).toNat j
    unfold differentialCoeff at h
    rwa [← hl'] at h
  rw [sub_div, mul_div_assoc, div_self (zpow_ne_zero n hDz), laurent_coeff_sub hAdditive5, hshift, h1, h2]
  split_ifs with ha hb hb <;> first | (exfalso; unfold negativeSucc at *; omega) | simp

end AtlasCommon

open AtlasCommon in
theorem common_local_data_of_atlas : PoleDataExtensionOfInputs := by
  intro hL hC hO k F _ _ _ _ X d a D D' z z' N N' hlift hLiftAux hsub hN hz hz'
  have hnew : ∀ P ∈ D', P ∉ D → P.OrderAtLeast3 0 (a (z' P)) := by
    intro P hP hPProp
    have hp := P.order_uniformizer hL.valNeZero
    refine (((hO k F X d a hlift).2 P P.uniformizer5 hp).2.1 (hLiftAux.2 P hPProp) (z' P)).1 (Or.inr ?_)
    rw [hz' P hP]
    norm_num
  refine ⟨⟨fun P hP => ⟨hz' P hP, ?_⟩, fun P hP => hLiftAux.2 P fun h => hP (hsub h)⟩, ?_⟩
  · by_cases hPProp : P ∈ D
    · rw [hz P hPProp]
      exact P.bounded_mono232 (by omega) (hLiftAux.1 P hPProp).2
    · exact P.bounded_mono232 (by omega) (hnew P hP hPProp)
  intro n e e' r q τ he hpe hq hτ
  have hV : ∀ P ∈ D', ∀ f, P.OrderAtLeast3 (-(n * X.K P)) f → ∀ l < -((if P ∈ D then N else 0 : ℕ) : ℤ),
      differentialCoeff X n (z' P) P l (weightedLieDerivative X n a f) = 0 := by
    intro P hP f hf l hl
    obtain ⟨-, -, -, -, hUpperTailIff, -, -, -, hShiftIff2, -⟩ := hC k F X P (z' P) (hz' P hP)
    obtain ⟨h1, h2, -, -⟩ := (hO k F X d a hlift).2 P (z' P) (hz' P hP)
    by_cases hPProp : P ∈ D
    · simp only [hPProp, ↓reduceIte] at hl
      exact coeff_eq_zero_of_orderGe X hUpperTailIff hShiftIff2 ((h1 N (by rw [hz P hPProp]; exact (hLiftAux.1 P hPProp).2) _ f hf).2 n) hl
    · simp only [hPProp, ↓reduceIte, Nat.cast_zero] at hl
      exact coeff_eq_zero_of_orderGe X hUpperTailIff hShiftIff2 (M := 0) (by rw [sub_zero]; exact (h2 (hnew P hP hPProp) f).2 n hf) hl
  have hW : ∀ P ∈ D', ∀ j : ℕ, (if P ∈ D then N else 0) ≤ j →
      differentialCoeff X n (z' P) P (negativeSucc j) (weightedLieDerivative X n a (e' P j)) - P.laurentCoeff (z' P) 1 (a (z' P)) * ((negativeSucc j + n : ℤ) : k) = 0 := by
    intro P hP j hj
    obtain ⟨hAdditive5, -, hshift, hconst, hUpperTailIff, -, -, -, hShiftIff2, -⟩ := hC k F X P (z' P) (hz' P hP)
    have hDz := X.derivation_ne_zero_of_order_one3 hL.valZero hL.valMul2 hL.valInv P (hz' P hP)
    have hreg := orderGe_sub_basis_monomial X hAdditive5 hshift hconst hUpperTailIff hShiftIff2 hDz (fun i j => ((hpe P hP) j).2 i) j
    have hsplit : e' P j = (e' P j - z' P ^ negativeSucc j * X.D (z' P) ^ n) + z' P ^ negativeSucc j * X.D (z' P) ^ n := by ring
    rw [hsplit, AtlasCommon.twistedDeriv_add, differential_coeff_add X hAdditive5, hV P hP _ hreg _ ?_,
      ((hO k F X d a hlift).2 P (z' P) (hz' P hP)).2.2.2 n (negativeSucc j) (negativeSucc j)]
    · simp
    · unfold negativeSucc
      split_ifs at hj ⊢ <;> omega
  have hqr : ∀ (i : Fin r) (P : Place5 k F), P.OrderAtLeast3 (-(n * X.K P)) (q i) := fun i P => by
    have h := (hL.spaceMono k F (n • X.K + 0) (q i)).1 (hq i) P
    simpa [Finsupp.smul_apply] using h
  have hrange : Finset.range N ⊆ Finset.range N' := fun j hj =>
    Finset.mem_range.2 ((Finset.mem_range.1 hj).trans_le hN.le)
  obtain ⟨m, hm1, hTauSpec⟩ := hτ
  unfold IsLocalTraceValue IsTraceDecomposition
  beta_reduce at hm1 hTauSpec ⊢
  refine ⟨m, fun i => (hm1 i).trans ?_, hTauSpec.trans ?_⟩
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (q i)) • e x j
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, differentialCoeff X n (z' x) x (negativeSucc j) (weightedLieDerivative X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', differentialCoeff X n (z' x) x (negativeSucc j) (weightedLieDerivative X n a (q i)) • e' x j :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ hNotMem73 => by
            rw [hV x (hsub hx) _ (hqr i x) _ (by simp only [hx, ↓reduceIte]; simp at hNotMem73; unfold negativeSucc; omega),
              zero_smul]
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ => by
            rw [hV x hx _ (hqr i x) _ (by simp only [hxD, ↓reduceIte, Nat.cast_zero]; unfold negativeSucc; omega), zero_smul]
  · congr 1
    calc ∑ x ∈ D, ∑ j ∈ Finset.range N, (differentialCoeff X n (z x) x (negativeSucc j) (weightedLieDerivative X n a (e x j)) -
          x.laurentCoeff (z x) 1 (a (z x)) * ((negativeSucc j + n : ℤ) : k))
        = ∑ x ∈ D, ∑ j ∈ Finset.range N, (differentialCoeff X n (z' x) x (negativeSucc j) (weightedLieDerivative X n a (e' x j)) -
          x.laurentCoeff (z' x) 1 (a (z' x)) * ((negativeSucc j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => by rw [hz x hx, he x hx]
      _ = ∑ x ∈ D, ∑ j ∈ Finset.range N', (differentialCoeff X n (z' x) x (negativeSucc j) (weightedLieDerivative X n a (e' x j)) -
          x.laurentCoeff (z' x) 1 (a (z' x)) * ((negativeSucc j + n : ℤ) : k)) :=
          Finset.sum_congr rfl fun x hx => Finset.sum_subset hrange  fun j _ hNotMem73 =>
            hW x (hsub hx) j (by simp only [hx, ↓reduceIte]; simpa using hNotMem73)
      _ = _ := Finset.sum_subset hsub fun x hx hxD => Finset.sum_eq_zero fun j _ =>
            hW x hx j (by simp only [hxD, ↓reduceIte]; omega)

end ArithmeticCore.ValuedFunctionFields.Conjugation
