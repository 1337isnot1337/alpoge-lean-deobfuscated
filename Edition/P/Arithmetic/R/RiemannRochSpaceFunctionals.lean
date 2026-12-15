/- Reading edition
Proves regularity facts for functions in a divisor space supported at one place and order
shifting under uniformizer division, then constructs a functional detecting singular
points of the coordinate map.
-/

import P.Arithmetic.B.BivariateEvaluationRegularity
import P.Arithmetic.F.FrameDerivationAtUniformizer

namespace ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus

open ArithmeticCore.ValuedFunctionFields

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem regular_of_mem_space_off_support [IsCurveFunctionField k F] (hL : FunctionFieldInputs) {P : Place5 k F} {E : Divisor2 k F}
    (hE : ∀ Q, Q ≠ P → E Q = 0) {h : F} (hh : h ∈ riemannRochSpace2 k E) {Q : Place5 k F} (hQ : Q ≠ P) :
    Q.OrderAtLeast3 0 h := by
  have := (hL.spaceMono k F E h).mp hh Q
  rwa [hE Q hQ, neg_zero] at this

theorem val_eq_zero_of_order_ge_one [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (Q : Place5 k F) {h : F} (hh : Q.OrderAtLeast3 1 h) :
    Q.val h = 0 :=
  Q.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul (by simpa using hh)

theorem regular_of_close_to_const [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (Q : Place5 k F) {h : F} {c : k} {m : ℤ}
    (hm : 0 ≤ m) (hh : Q.OrderAtLeast3 m (h - algebraMap k F c)) : Q.OrderAtLeast3 0 h := by
  have e : h = (h - algebraMap k F c) + algebraMap k F c := by ring
  rw [e]
  exact hL.dualSpan k F Q 0 _ _ (Q.bounded_mono232 hm hh) (Q.ordGe_zero_algebraMap hL.valZero c)

theorem order_ge_div_uniformizer [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (Q : Place5 k F) {z h : F} (hz : Q.order3 z = 1) {m : ℤ}
    (hh : Q.OrderAtLeast3 (m + 1) h) : Q.OrderAtLeast3 m (h / z) := by
  have hzNeZero5 : z ≠ 0 := by
    rintro rfl
    rw [Q.valuation_order_zero] at hz
    exact absurd hz (by norm_num)
  have hi : Q.OrderAtLeast3 (-1) z⁻¹ := Or.inr (by rw [Q.valuation_order_inv hL.existence3 hzNeZero5, hz])
  have := Q.bounded_mul67 hL.existence3 hh hi
  rw [div_eq_mul_inv]
  simpa using this

theorem exists_adjoint_functional [IsCurveFunctionField k F] (hL : FunctionFieldInputs) (P : Place5 k F) (v : Fin 2 → F) (p : Fin 2 → k)
    (hExistsUnique : (∃ Q : Place5 k F, ∀ i, Q.OrderAtLeast3 1 (v i - algebraMap k F (p i))) ∧
      ∀ Q : Place5 k F, (∀ i, Q.OrderAtLeast3 1 (v i - algebraMap k F (p i))) →
        (∀ Q' : Place5 k F, (∀ i, Q'.OrderAtLeast3 1 (v i - algebraMap k F (p i))) → Q' = Q) →
        ∀ i, Q.OrderAtLeast3 2 (v i - algebraMap k F (p i)))
    (hP : ∀ Q : Place5 k F, (∀ i, Q.OrderAtLeast3 1 (v i - algebraMap k F (p i))) → Q ≠ P) :
    ∃ (S : Finset (Place5 k F)) (τ : Place5 k F → F),
      (∀ Q ∈ S, ∀ i, Q.OrderAtLeast3 1 (v i - algebraMap k F (p i))) ∧ (∀ Q ∈ S, Q.OrderAtLeast3 0 (τ Q)) ∧
      ∀ E : Divisor2 k F, (∀ Q, Q ≠ P → E Q = 0) → ∃ lam : riemannRochSpace2 k E →ₗ[k] k,
        (∀ h : riemannRochSpace2 k E, (∃ g : MvPolynomial (Fin 2) k, (h : F) = MvPolynomial.aeval v g) →
          lam h = 0) ∧
        (∀ h : riemannRochSpace2 k E, (∀ Q ∈ S, Q.OrderAtLeast3 2 (h : F)) → lam h = 0) ∧
        (∀ h : riemannRochSpace2 k E, (∀ Q ∈ S, Q.OrderAtLeast3 2 ((h : F) - τ Q)) → lam h = 1) := by
  classical
  obtain ⟨⟨Q, hQ⟩, huniq⟩ := hExistsUnique
  have hM := hL.existence3
  have hA := hL.dualSpan
  have hC := hL.valZero
  have hV := hL.valMul
  have hUpperTail : ∀ R : Place5 k F, (∀ i, R.OrderAtLeast3 1 (v i - algebraMap k F (p i))) →
      ∀ g : MvPolynomial (Fin 2) k, R.val (MvPolynomial.aeval v g) = MvPolynomial.eval p g :=
    fun R hR g => R.val_eq_measure hM hA hC hV
      (order_ge_aeval_sub_eval hL R v p (fun i => regular_of_close_to_const hL R zero_le_one (hR i)) hR g)
  by_cases h2 : ∃ Q' : Place5 k F, (∀ i, Q'.OrderAtLeast3 1 (v i - algebraMap k F (p i))) ∧ Q' ≠ Q
  · obtain ⟨Q', hQ', hQNe⟩ := h2
    refine ⟨{Q, Q'}, fun R => if R = Q then 1 else 0, ?_, ?_, ?_⟩
    · intro R hR
      rcases Finset.mem_insert.mp hR with rfl | hR
      · exact hQ
      · rw [Finset.mem_singleton.mp hR]; exact hQ'
    · intro R _
      show R.OrderAtLeast3 0 (if R = Q then (1 : F) else 0)
      split_ifs
      · simpa using R.ordGe_zero_algebraMap hC 1
      · exact Or.inl rfl
    intro E hE
    have hreg : ∀ R : Place5 k F, (∀ i, R.OrderAtLeast3 1 (v i - algebraMap k F (p i))) →
        ∀ h : riemannRochSpace2 k E, R.OrderAtLeast3 0 (h : F) := fun R hR h => regular_of_mem_space_off_support hL hE h.2 (hP R hR)
    refine ⟨{ toFun := fun h => Q.val (h : F) - Q'.val (h : F), map_add' := ?_, map_smul' := ?_ },
      ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add]
      rw [Q.val_add16 hM hA hC hV (hreg Q hQ h) (hreg Q hQ h'),
        Q'.val_add16 hM hA hC hV (hreg Q' hQ' h) (hreg Q' hQ' h')]
      ring
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply]
      rw [Q.val_mul50 hM hA hC hV (Q.ordGe_zero_algebraMap hC c) (hreg Q hQ h),
        Q'.val_mul50 hM hA hC hV (Q'.ordGe_zero_algebraMap hC c) (hreg Q' hQ' h),
        Q.valuation_algebraMap_eq_one3 hM hA hC hV, Q'.valuation_algebraMap_eq_one3 hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      ring
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hg, hUpperTail Q hQ g, hUpperTail Q' hQ' g, sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [val_eq_zero_of_order_ge_one hL Q (Q.bounded_mono232 (by norm_num) (hh Q (by simp))),
        val_eq_zero_of_order_ge_one hL Q' (Q'.bounded_mono232 (by norm_num) (hh Q' (by simp))), sub_self]
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have h1 := hh Q (by simp)
      have h0 := hh Q' (by simp)
      simp only [ite_true] at h1
      simp only [hQNe, ite_false, sub_zero] at h0
      rw [Q.val_eq_measure hM hA hC hV (c := 1) (by simpa using Q.bounded_mono232 (by norm_num) h1),
        val_eq_zero_of_order_ge_one hL Q' (Q'.bounded_mono232 (by norm_num) h0), sub_zero]
  · push Not at h2
    have hQUnique := huniq Q hQ h2
    have hz := Q.order_uniformizer hL.valNeZero
    have hzNeZero5 := Q.uniformizer_ne_zero4 hL.valNeZero
    refine ⟨{Q}, fun _ => Q.uniformizer5, ?_, ?_, ?_⟩
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      exact hQ
    · intro R hR
      rw [Finset.mem_singleton.mp hR]
      show Q.OrderAtLeast3 0 Q.uniformizer5
      exact Or.inr (by rw [hz]; norm_num)
    intro E hE
    have hreg : ∀ h : riemannRochSpace2 k E, Q.OrderAtLeast3 0 (h : F) := fun h => regular_of_mem_space_off_support hL hE h.2 (hP Q hQ)
    have hq : ∀ h : F, Q.OrderAtLeast3 0 h → Q.OrderAtLeast3 0 ((h - algebraMap k F (Q.val h)) / Q.uniformizer5) :=
      fun h hh => order_ge_div_uniformizer hL Q hz (by simpa using Q.sub_val_upperTail hV hh)
    let residueMap : F → k := fun h => Q.val ((h - algebraMap k F (Q.val h)) / Q.uniformizer5)
    refine ⟨{ toFun := fun h => residueMap h, map_add' := ?_, map_smul' := ?_ }, ?_, ?_, ?_⟩
    · intro h h'
      simp only [Submodule.coe_add, residueMap]
      have e : ((h : F) + h' - algebraMap k F (Q.val ((h : F) + h'))) / Q.uniformizer5 =
          ((h : F) - algebraMap k F (Q.val h)) / Q.uniformizer5 +
            ((h' : F) - algebraMap k F (Q.val h')) / Q.uniformizer5 := by
        rw [Q.val_add16 hM hA hC hV (hreg h) (hreg h'), map_add]
        ring
      rw [e, Q.val_add16 hM hA hC hV (hq _ (hreg h)) (hq _ (hreg h'))]
    · intro c h
      simp only [Submodule.coe_smul, Algebra.smul_def, RingHom.id_apply, residueMap]
      have e : (algebraMap k F c * h - algebraMap k F (Q.val (algebraMap k F c * h))) / Q.uniformizer5 =
          algebraMap k F c * (((h : F) - algebraMap k F (Q.val h)) / Q.uniformizer5) := by
        rw [Q.val_mul50 hM hA hC hV (Q.ordGe_zero_algebraMap hC c) (hreg h), Q.valuation_algebraMap_eq_one3 hM hA hC hV, map_mul]
        ring
      rw [e, Q.val_mul50 hM hA hC hV (Q.ordGe_zero_algebraMap hC c) (hq _ (hreg h)), Q.valuation_algebraMap_eq_one3 hM hA hC hV]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
    · rintro h ⟨g, hg⟩
      simp only [LinearMap.coe_mk, AddHom.coe_mk, residueMap]
      rw [hg, hUpperTail Q hQ g]
      refine val_eq_zero_of_order_ge_one hL Q (order_ge_div_uniformizer hL Q hz ?_)
      simpa using order_ge_aeval_sub_eval hL Q v p (fun i => regular_of_close_to_const hL Q zero_le_one (hQ i)) hQUnique g
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, residueMap]
      have h2' := hh Q (by simp)
      rw [val_eq_zero_of_order_ge_one hL Q (Q.bounded_mono232 (by norm_num) h2'), map_zero, sub_zero]
      exact val_eq_zero_of_order_ge_one hL Q (order_ge_div_uniformizer hL Q hz (by simpa using h2'))
    · intro h hh
      simp only [LinearMap.coe_mk, AddHom.coe_mk, residueMap]
      have h2' := hh Q (by simp)
      have hUniformizerTail : Q.OrderAtLeast3 1 Q.uniformizer5 := Or.inr (by rw [hz])
      have h1 : Q.OrderAtLeast3 1 (h : F) := by
        have e : (h : F) = ((h : F) - Q.uniformizer5) + Q.uniformizer5 := by ring
        rw [e]
        exact hA k F Q 1 _ _ (Q.bounded_mono232 (by norm_num) h2') hUniformizerTail
      rw [val_eq_zero_of_order_ge_one hL Q h1, map_zero, sub_zero]
      apply Q.val_eq_measure hM hA hC hV
      have e : (h : F) / Q.uniformizer5 - algebraMap k F 1 = ((h : F) - Q.uniformizer5) / Q.uniformizer5 := by
        rw [map_one, sub_div, div_self hzNeZero5]
      rw [e]
      exact order_ge_div_uniformizer hL Q hz (by simpa using h2')

end ArithmeticCore.ValuedFunctionFields.curve2.PlaneCurveGenus
