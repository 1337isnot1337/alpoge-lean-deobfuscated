/- Reading edition
Shows that a frame quantity attached to places is nonnegative where the coordinate is
regular, matches the original value at places lying over old places, and vanishes at
places where every old function is regular.
-/

import P.Arithmetic.S.ScalarExtensionModuliFramework
import P.Arithmetic.P.PlaceOrderAndDivisorDegreeBasics
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.curve2.FrameIndexBaseChange

open ArithmeticCore.ValuedFunctionFields

section Regular

variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsCurveFunctionField K L]

theorem frame_index_nonneg (hL : FunctionFieldInputs) (Y : Frame K L) (P : Place5 K L) (hx : P.OrderAtLeast3 0 Y.x) :
    0 ≤ Y.K P := by
  have hM := hL.existence3
  have hz := P.order_uniformizer hL.valNeZero
  have hPProp := P.uniformizer_ne_zero4 hL.valNeZero
  have hParamSpec := hL.valSub2 K L Y P P.uniformizer5 hz
  by_contra hneg
  replace hneg := not_le.mp hneg
  have hDz : P.OrderAtLeast3 0 (Y.D P.uniformizer5) := Or.inr (by omega)
  have hDerivMemR : ∀ f ∈ P.R, Y.D f ∈ P.R := by
    have h := (hL.latticeFrame K L P P.uniformizer5 (Y.D.restrictScalars ℤ) 0 hz (fun c => by simp)).1
    exact fun f hf => h.mpr ((hL.hMemIff K L P _).mpr hDz) f hf
  have hUpperTailD : ∀ f, P.OrderAtLeast3 0 f → P.OrderAtLeast3 0 (Y.D f) := fun f hf =>
    (hL.hMemIff K L P _).mp (hDerivMemR f ((hL.hMemIff K L P f).mpr hf))
  set t := Y.x - algebraMap K L (P.val Y.x) with ht
  have htSpec : P.OrderAtLeast3 1 t := P.sub_val_upperTail hL.valMul hx
  have hDtEqOne : Y.D t = 1 := by rw [ht, map_sub, Y.hD, Y.D.map_algebraMap, sub_zero]
  have htNeZero : t ≠ 0 := fun h => by rw [h, map_zero] at hDtEqOne; exact zero_ne_one hDtEqOne
  have hOneLeValT : 1 ≤ P.order3 t := htSpec.resolve_left htNeZero
  rcases hOneLeValT.lt_or_eq with h2 | h1
  ·
    set w := t / P.uniformizer5 with hw
    have hw0 : w ≠ 0 := div_ne_zero htNeZero hPProp
    have hw1 : P.OrderAtLeast3 1 w := Or.inr (by rw [hw, P.order_div9 hM htNeZero hPProp, hz]; omega)
    have htEqMulW : t = P.uniformizer5 * w := by rw [hw]; field_simp
    have hsum : P.OrderAtLeast3 1 (P.uniformizer5 • Y.D w + w • Y.D P.uniformizer5) := by
      refine hL.dualSpan K L P 1 _ _ ?_ ?_
      · simpa using P.bounded_mul67 hM (Or.inr hz.ge : P.OrderAtLeast3 1 P.uniformizer5) (hUpperTailD w (P.bounded_mono232 (by norm_num) hw1))
      · simpa using P.bounded_mul67 hM hw1 hDz
    rw [← Derivation.leibniz, ← htEqMulW, hDtEqOne] at hsum
    rcases hsum with h | h
    · exact one_ne_zero h
    · rw [P.order_one13 hM] at h
      omega
  ·
    have h := hL.valSub2 K L Y P t h1.symm
    rw [hDtEqOne, P.order_one13 hM] at h
    omega

end Regular

section Ext

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] {i : k →+* k'} {j : F →+* F'}

theorem exists_derivation_extending_frame (hA : ScalarExtensionBasics) (hE : IsFunctionFieldBaseChange i j) (X : Frame k F) :
    ∃ D' : Derivation k' F' F', ∀ f, D' (j f) = j (X.D f) := by
  obtain ⟨-, -, -, -, -, -, -, hBaseChangeSpec⟩ := hA k F k' F' i j hE
  obtain ⟨a, ha, hj⟩ := hBaseChangeSpec 0 (X.D.restrictScalars ℤ) 0 (fun c => by simp) (fun c => by simp)
  have h0 : ∀ c, a (algebraMap k' F' c) = 0 := fun c => by rw [ha c]; simp
  refine ⟨{ toFun := a
            map_add' := map_add a
            map_smul' := fun c f => by
              simp only [RingHom.id_apply, Algebra.smul_def, Derivation.leibniz, h0,
                Algebra.algebraMap_self, mul_zero, add_zero]
            map_one_eq_zero' := a.map_one_eq_zero
            leibniz' := a.leibniz }, fun f => ?_⟩
  exact (hj f).trans (by simp)

omit [IsAlgClosed k'] in
theorem frame_index_baseChange (hL : FunctionFieldInputs) [IsCurveFunctionField k' F'] (X : Frame k F) (X' : Frame k' F')
    (hD : ∀ f, X'.D (j f) = j (X.D f)) (P : Place5 k F) (P' : Place5 k' F')
    (h : ∀ f, P'.order3 (j f) = P.order3 f) : X'.K P' = X.K P := by
  have hz := P.order_uniformizer hL.valNeZero
  have hz' : P'.order3 (j P.uniformizer5) = 1 := by rw [h, hz]
  rw [hL.valSub2 k' F' X' P' _ hz', hL.valSub2 k F X P _ hz, hD, h]

theorem frame_index_zero_of_regular (hL : FunctionFieldInputs) (hA : ScalarExtensionBasics) (hE : IsFunctionFieldBaseChange i j) (X : Frame k F)
    (X' : Frame k' F') (hx : X'.x = j X.x) (hD : ∀ f, X'.D (j f) = j (X.D f)) (P' : Place5 k' F')
    (h : ∀ f, P'.OrderAtLeast3 0 (j f)) : X'.K P' = 0 := by
  obtain ⟨hC', hg, -, -, hPl, hPlSpec, -, -⟩ := hA k F k' F' i j hE
  have := hC'
  have hM := hL.existence3
  have hExistsPlaceExt : ∀ P : Place5 k F, ∃ Q : Place5 k' F', (∀ f, Q.order3 (j f) = P.order3 f) ∧
      ∀ Q' : Place5 k' F', (∀ f, Q'.order3 (j f) = P.order3 f) → Q' = Q := hPlSpec
  choose φ hφ hu using hExistsPlaceExt
  have hinj : Function.Injective φ := by
    intro P Q hPQ
    apply Place5.ext_of_valuation_subring_eq
    ext f
    have hf : P.order3 f = Q.order3 f := by rw [← hφ P f, ← hφ Q f, hPQ]
    rw [hL.hMemIff k F P f, hL.hMemIff k F Q f]
    simp only [Place5.OrderAtLeast3, hf]
  have hnon : ∀ Q : Place5 k' F', Q ∉ Set.range φ → 0 ≤ X'.K Q := by
    intro Q hQ
    rcases hPl Q with ⟨P, hP⟩ | hDenPos
    · exact absurd ⟨P, (hu P Q hP).symm⟩ hQ
    · exact frame_index_nonneg hL X' Q (by rw [hx]; exact hDenPos X.x)
  have hKMapEq : ∀ P, X'.K (φ P) = X.K P := fun P => frame_index_baseChange hL X X' hD P (φ P) (hφ P)
  set N : Divisor2 k' F' := X'.K - Finsupp.mapDomain φ X.K with hN
  have hNNonneg : ∀ Q, 0 ≤ N Q := by
    intro Q
    by_cases hQ : Q ∈ Set.range φ
    · obtain ⟨P, rfl⟩ := hQ
      simp [hN, Finsupp.mapDomain_apply_of_injective hinj, hKMapEq]
    · simp [hN, Finsupp.mapDomain_of_notMem_range _ _ hQ, hnon Q hQ]
  have hDegNEqZero : N.indexWeight = 0 := by
    rw [hN, Divisor2.degree_sub, hL.degreeAdd k' F' X', hg, ← hL.degreeAdd k F X]
    unfold Divisor2.indexWeight
    rw [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
    exact sub_self _
  have hs : ∑ Q ∈ N.support, N Q = 0 := hDegNEqZero
  have hNEqZero : ∀ Q, N Q = 0 := by
    intro Q
    by_contra hQ
    exact hQ ((Finset.sum_eq_zero_iff_of_nonneg fun Q _ => hNNonneg Q).mp hs Q
      (Finsupp.mem_support_iff.mpr hQ))
  have hP' : P' ∉ Set.range φ := by
    rintro ⟨P, rfl⟩
    have hp0 := P.uniformizer_ne_zero4 hL.valNeZero
    rcases h P.uniformizer5⁻¹ with h0 | h0
    · exact inv_ne_zero hp0 ((map_eq_zero j).mp h0)
    · rw [hφ, P.valuation_order_inv hM hp0, P.order_uniformizer hL.valNeZero] at h0
      omega
  simpa [hN, Finsupp.mapDomain_of_notMem_range _ _ hP'] using hNEqZero P'

end Ext

end ArithmeticCore.ValuedFunctionFields.curve2.FrameIndexBaseChange

namespace ArithmeticCore.ValuedFunctionFields.curve2

open ArithmeticCore.ValuedFunctionFields FrameIndexBaseChange

theorem frame_index_compatible : FrameExtensionStep := by
  intro hL hA k F k' F' _ _ _ _ _ _ _ _ i j hE X
  obtain ⟨hC', -, -, -, -, -, hAProp, -⟩ := hA k F k' F' i j hE
  have := hC'
  obtain ⟨D', hD'⟩ := exists_derivation_extending_frame hA hE X
  let X' : Frame k' F' := ⟨j X.x, D', by rw [hD', X.hD, map_one]⟩
  refine ⟨X', rfl, hD', fun n => ?_⟩
  refine hAProp (n • X.K + 0) (n • X'.K + 0) (fun P P' h => ?_) (fun P' h => ?_)
  · simp [frame_index_baseChange hL X X' hD' P P' h]
  · simp [frame_index_zero_of_regular hL hA hE X X' rfl hD' P' h]

end ArithmeticCore.ValuedFunctionFields.curve2
