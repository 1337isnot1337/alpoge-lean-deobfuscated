/- Reading edition
Proves Laurent coefficients vanish below the valuation, integer constants have nonnegative
order, and assembles pole order bounds for lifted derivations acting on n-differentials.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace PoleBoundsProof

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

theorem hWitness (X : Frame k F) (f h : F) : scaledDerivation2 X f h = f * X.D h := rfl

theorem coeff_eq_zero_below_val (P : Place5 k F) (z : F) {i : ℤ} {f : F} (h : i < P.order3 f) : P.laurentCoeff z i f = 0 := by
  unfold Place5.laurentCoeff; rw [if_pos h]

theorem derivation_zpow_eq_mul_log_derivative (a : Derivation ℤ F F) {u : F} (hu : u ≠ 0) (n : ℤ) :
    a (u ^ n) = n * u ^ n * (a u / u) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one₀ hu, a.leibniz, ih, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
  | pred m ih =>
    rw [zpow_sub_one₀ hu, a.leibniz, ih, a.leibniz_inv, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring

theorem intCast_order_nonneg (hC : FunctionFieldInputs) (P : Place5 k F) (n : ℤ) : P.OrderAtLeast3 0 (n : F) := by
  have := P.ordGe_zero_algebraMap hC.valZero (n : k)
  rwa [map_intCast] at this

end PoleBoundsProof

open PoleBoundsProof in
theorem derivation_pole_bounds : PoleBoundsStep := by
  intro hC co la k F _ _ _ _ X d a ha
  have hM := hC.existence3; have hA := hC.dualSpan
  refine ⟨?_, fun P z hz => ?_⟩
  · let Z : F → Finset (Place5 k F) := fun f => if hf : f = 0 then ∅ else (hC.finiteSupport2 k F f hf).toFinset
    have hUpperTailZero : ∀ f P, P ∉ Z f → P.OrderAtLeast3 0 f := by
      intro f P hP
      by_cases hf : f = 0
      · exact Or.inl hf
      · right
        simp only [Z, dif_neg hf, Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hP
        omega
    let D := X.K.support ∪ Z X.x ∪ Z (a X.x)
    refine ⟨D, D.sup fun P => (1 - P.order3 (a P.uniformizer5)).toNat, fun P hP => ⟨P.order_uniformizer hC.valNeZero, ?_⟩,
      fun P hP => ?_⟩
    · by_cases h0 : a P.uniformizer5 = 0
      · exact Or.inl h0
      · right
        beta_reduce
        have : (1 - P.order3 (a P.uniformizer5)).toNat ≤ D.sup fun P => (1 - P.order3 (a P.uniformizer5)).toNat :=
          Finset.le_sup (f := fun P : Place5 k F => (1 - P.order3 (a P.uniformizer5)).toNat) hP
        omega
    · simp only [D, Finset.mem_union, not_or] at hP
      obtain ⟨⟨hK0, hx⟩, hax⟩ := hP
      have hKP : X.K P = 0 := by simpa using hK0
      have hx0 := hUpperTailZero _ _ hx
      have hPointAux7 := hUpperTailZero _ _ hax
      obtain ⟨t, htd⟩ : ∃ t, t = X.x - algebraMap k F (P.val X.x) := ⟨_, rfl⟩
      have hTailT : P.OrderAtLeast3 1 t := htd ▸ P.sub_val_upperTail hC.valMul hx0
      have hDt : X.D t = 1 := by rw [htd, map_sub, X.hD, X.D.map_algebraMap, sub_zero]
      have hTNe : t ≠ 0 := by intro h; rw [h, X.D.map_zero] at hDt; exact zero_ne_one hDt
      have hz := P.order_uniformizer hC.valNeZero
      obtain ⟨c1, c2, hFirstMem7, hSecondMem7, hUpperTailIff2, hCoeffZero49, hThirdBound6, hFourthBound5, hFifthBound2, hLastBound⟩ := co k F X P P.uniformizer5 hz
      obtain ⟨hDz, hOrder⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
      have hm : P.order3 t = 1 := by
        have hTailQuot : P.OrderAtLeast3 (P.order3 t - 1) (X.D t / X.D P.uniformizer5) := by
          rw [hUpperTailIff2]; intro l hl; rw [hCoeffZero49, coeff_eq_zero_below_val P _ (show l + 1 < P.order3 t by omega), mul_zero]
        rw [hDt, P.upperTail_iff_of_ne_zero (one_div_ne_zero hDz), one_div, P.valuation_order_inv hM hDz] at hTailQuot
        have := (P.upperTail_iff_of_ne_zero hTNe).mp hTailT
        omega
      have hat : a t ∈ P.R := by
        rw [hC.hMemIff k F P]
        have : a t = a X.x - algebraMap k F (d (P.val X.x)) := by rw [htd, map_sub, ha]
        rw [this]; exact P.bounded_sub8 hM hA hPointAux7 (P.ordGe_zero_algebraMap hC.valZero _)
      have hpres := ((hC.latticeFrame k F P t a d hm ha).1).mpr hat
      rw [← hC.hMemIff k F P]
      exact hpres _ ((hC.hMemIff k F P _).mpr (Or.inr (by rw [hz]; norm_num)))
  obtain ⟨c1, c2, hFirstMem7, hSecondMem7, hUpperTailIff2, hCoeffZero49, hThirdBound6, hFourthBound5, hFifthBound2, hLastBound⟩ := co k F X P z hz
  obtain ⟨hDz, hK⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz
  have hLaSpec := ((la k F X).2.2.2 d a ha).2
  have shift : ∀ N : ℕ, P.OrderAtLeast3 (1 - N) (a z) → ∀ i h, P.OrderAtLeast3 i h → P.OrderAtLeast3 (i - N) (a h) := by
    intro N hN i h hh
    rw [hUpperTailIff2]; intro l hl
    rw [(hC.latticeFrame k F P z a d hz ha).2 h l, (hUpperTailIff2 i h).mp hh l (by omega), map_zero, zero_add]
    apply Finset.sum_eq_zero
    intro j hj
    by_cases hj' : j < 1 - N
    · rw [(hUpperTailIff2 _ _).mp hN j hj', zero_mul, zero_mul]
    · rw [(hUpperTailIff2 i h).mp hh (l - j + 1) (by omega), mul_zero]
  have hOperatorFormula : ∀ n h, weightedLieDerivative X n a h = X.D z ^ n * a (h / X.D z ^ n) + n * (X.D (a z) / X.D z) * h := by
    intro n h
    have e := hLaSpec n z h hDz
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have h1 : weightedLieDerivative X n a h = X.D z ^ n * (weightedLieDerivative X n a h / X.D z ^ n) := by field_simp
    have e2 : X.D z ^ n * (h / X.D z ^ n) = h := by field_simp
    rw [h1, e, mul_add, mul_left_comm, e2]
  have hTailPow : ∀ n : ℤ, P.OrderAtLeast3 (-(n * X.K P)) (X.D z ^ n) := fun n =>
    Or.inr (le_of_eq (by rw [P.order_zpow2 hM hDz, hK]; ring))
  refine ⟨fun N hN i h hh => ⟨shift N hN i h hh, fun n => ?_⟩, fun h0 h => ⟨fun hh => ?_, fun n hh => ?_⟩, ?_, ?_⟩
  · have hQuotTail : P.OrderAtLeast3 (-N) (X.D (a z) / X.D z) := by
      rw [hUpperTailIff2]; intro l hl; rw [hCoeffZero49, (hUpperTailIff2 _ _).mp hN _ (by omega), mul_zero]
    have hg : P.OrderAtLeast3 (i + n * X.K P) (h / X.D z ^ n) := (hFifthBound2 n (i + n * X.K P) h).mp (by simpa using hh)
    have t1 := P.bounded_mul67 hM (hTailPow n) (shift N hN _ _ hg)
    have t2 := P.bounded_mul67 hM (P.bounded_mul67 hM (intCast_order_nonneg hC P n) hQuotTail) hh
    rw [hOperatorFormula]
    exact hA k F P _ _ _ (P.bounded_mono232 (by omega) t1) (P.bounded_mono232 (by omega) t2)
  · have hp := ((hC.latticeFrame k F P z a d hz ha).1).mpr ((hC.hMemIff k F P _).mpr h0)
    exact (hC.hMemIff k F P _).mp (hp h ((hC.hMemIff k F P _).mpr hh))
  · have hp := ((hC.latticeFrame k F P z a d hz ha).1).mpr ((hC.hMemIff k F P _).mpr h0)
    have hQuotTail : P.OrderAtLeast3 0 (X.D (a z) / X.D z) := by
      rw [hUpperTailIff2]; intro l hl; rw [hCoeffZero49]
      by_cases h1 : l + 1 < 0
      · rw [(hUpperTailIff2 _ _).mp h0 _ h1, mul_zero]
      · have : l + 1 = 0 := by omega
        rw [this]; simp
    have hg : P.OrderAtLeast3 0 (h / X.D z ^ n) := (hFifthBound2 n 0 h).mp (by simpa using hh)
    have hTailQuotient : P.OrderAtLeast3 0 (a (h / X.D z ^ n)) := (hC.hMemIff k F P _).mp (hp _ ((hC.hMemIff k F P _).mpr hg))
    have := (hFifthBound2 n 0 (weightedLieDerivative X n a h)).mpr (by
      rw [hLaSpec n z h hDz]
      exact hA k F P 0 _ _ hTailQuotient (by simpa using P.bounded_mul67 hM (P.bounded_mul67 hM (intCast_order_nonneg hC P n) hQuotTail) hg))
    simpa using this
  · intro z' hz'
    obtain ⟨hDzAlt, hK'⟩ := X.canonical_order_eq_neg_order_deriv hC.valZero hC.valMul2 hC.valInv hC.valSub2 P hz'
    let a' : Derivation ℤ F F := a - scaledDerivation2 X (a z / X.D z)
    have hl' : ∀ c : k, a' (algebraMap k F c) = algebraMap k F (d c) := fun c => by
      simp only [a', Derivation.sub_apply, hWitness, X.D.map_algebraMap, mul_zero, sub_zero]; exact ha c
    have hAZero : a' z = 0 := by simp only [a', Derivation.sub_apply, hWitness]; field_simp; ring
    have hp := ((hC.latticeFrame k F P z a' d hz hl').1).mpr (by rw [hAZero]; exact P.R.zero_mem)
    have h1 : P.OrderAtLeast3 0 (a' z') := (hC.hMemIff k F P _).mp (hp _ ((hC.hMemIff k F P _).mpr (Or.inr (by rw [hz']; norm_num))))
    have h2 : P.OrderAtLeast3 (X.K P) (X.D z')⁻¹ := Or.inr (le_of_eq (by rw [P.valuation_order_inv hM hDzAlt, hK']))
    have e : a z' / X.D z' - a z / X.D z = a' z' * (X.D z')⁻¹ := by
      simp only [a', Derivation.sub_apply, hWitness]; field_simp
    rw [e]; simpa using P.bounded_mul67 hM h1 h2
  · intro n j l
    have z0 : z ≠ 0 := by rintro rfl; rw [P.valuation_order_zero] at hz; exact absurd hz (by norm_num)
    have hw : X.D z ^ n ≠ 0 := zpow_ne_zero _ hDz
    have e1 : weightedLieDerivative X n a (z ^ l * X.D z ^ n) / X.D z ^ n =
        (l : k) • (z ^ (l - 1) * a z) + (n : k) • (z ^ l * (X.D (a z) / X.D z)) := by
      rw [hLaSpec n z _ hDz, mul_div_cancel_right₀ _ hw, derivation_zpow_eq_mul_log_derivative a z0 l, zpow_sub_one₀ z0]
      simp only [Algebra.smul_def, map_intCast]
      field_simp
    unfold differentialCoeff
    rw [e1, c1, c2, c2, hFirstMem7, hFirstMem7, hCoeffZero49]
    have e2 : j - (l - 1) = j - l + 1 := by ring
    rw [e2]
    push_cast
    ring
