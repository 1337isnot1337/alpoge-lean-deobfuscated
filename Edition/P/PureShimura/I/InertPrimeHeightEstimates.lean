/- Reading edition
Proves reduction congruence, logarithmic height bounds for tuples and products, a prime
divisor log sum bound, and defines inert separating primes used to build approximate
closures.
-/

import P.PureShimura.P.PrimeCoverApproxClosure
import P.PureShimura.G.GaloisThetaConjugation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.U
open Matrix Complex Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible IsInertiaOnAlgebraic bracket2)
open scoped IntermediateField
open NumberField
variable {D : Datum2} {C : D.ThetaFamilyData} {ζ : ℂ} {m m₀ : ℕ}

theorem reduce_mod_eq_of_congr {n l : ℕ} {A B : SquareMatrix n ℤ} (h : sameValueAt l A B) : gatherAt l A = gatherAt l B := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Int.cast_sub _ _).symm.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (h i j)))
theorem map_mul4 {n l : ℕ} (A B : SquareMatrix n ℤ) : gatherAt l (A * B) = gatherAt l A * gatherAt l B := Matrix.map_mul (f := Int.castRingHom _)
theorem exists_relMatrix_constant (theta_values_galois_transform : GaloisConjugationStatement) (fr : explicitStabilizerConstants) (z : zFamily C ζ) (isActiveSlot : PowerValuesCommuteWithCells C) : ∃ c : ℕ, ∀ (I : BoundedIndexData C m) x S X U N v σ₁ u₁, FieldInequalityAt I ζ x S → Is I X S →
    I.t → (∀ i, IsAlgebraic ℚ (S i)) → IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N v → C.GaloisCompatibleData σ₁ (x false) (x true) u₁ →
    ∀ l Y (Λ : BoxOutputIndex C ζ m₀ l Y), 0 < l → 2 ≤ Y → ∃ (M : ℕ) (v' : _), 0 < M ∧ M ≤ 2 ^ Y ^ c ∧ ∀ (O : ValuationSubring ℂ) σ,
      O.valuation (M : ℂ) = 1 → (∀ i, S i ∈ O) → IsInertiaOnAlgebraic O σ → σ ζ = ζ → (∀ c, σ (S (I.u false c)) = S (I.u true c)) →
      relMatrix I Λ (gatherAt l v) v' X x S O true := by
  obtain ⟨c, fr⟩ := fr D C ζ z m₀
  refine ⟨c, fun I x S X U N v σ₁ u₁ hat his t alg hUniform12 hpr m1 l Y Λ hLambdaInput threshold15 => ?_⟩
  obtain ⟨M, M0, hSqLeCube, fr⟩ := fr l Y Λ threshold15
  obtain ⟨u', m', i⟩ := C.inv _ _ _ _ m1
  refine ⟨M, gatherAt l (u₁ l) * gatherAt l v * gatherAt l (u' l), M0, hSqLeCube, fun O σ index hO uniform_period_consequence2 e f g rel => ?_⟩
  obtain ⟨a1, a2, a3⟩ := hat.2 false
  obtain ⟨thetaWitness, hThetaWitness, hThetaValuesEq⟩ := hat.2 true
  obtain ⟨u, mk⟩ := theta_values_galois_transform D C ζ z σ I.c₀ _ a1 _ thetaWitness a2 e fun c => by rw [← a3, ← hThetaValuesEq, f]
  obtain ⟨g', r, h⟩ := Λ.is_galois_of_algebraic_alg_closed σ _ _ u e mk
  obtain ⟨T, q, A, -, hAuxSpec, hT⟩ := his.1
  obtain rfl : g' = g := Subtype.ext (Equiv.ext fun ω => fr _ thetaWitness _ O hThetaWitness index (fun c => hThetaValuesEq c ▸ hO _) ⟨T, q, by
      simp only [← hThetaValuesEq]
      exact Siegel2.IsKeyConsistent.val_eq_one_of_mul_eq_one _ ((O.valuation_le_one_iff _).2 (prod_mem fun c _ => hO _)) ((O.valuation_le_one_iff _).2 (hO (I.χ true)))
        (by rw [mul_comm, hT, hAuxSpec t, pow_zero, map_one])⟩ _ _ fun a => by
    have b := theta_coordinate_mem_hull (Λ := Λ) hat false (a, ω)
    have := O.valuation.map_add_lt (uniform_period_consequence2 _ (is_algebraic_of_mem_hull alg b) (mem_integral_hull_iff.1 b O hO)) (rel (a, ω))
    rwa [sub_add_sub_cancel, show σ (Λ.U I.c₀ (x false) (a, ω)) = Λ.U I.c₀ (x true) (a, g'.1 ω) from h _ _ _] at this)
  have hLocalConsequence := reduce_mod_eq_of_congr (i l hLambdaInput)
  have hProductConsequence := reduce_mod_eq_of_congr (isActiveSlot _ _ _ U N v (C.mul _ _ _ _ _ _ _ mk m') hUniform12 hpr l hLambdaInput)
  simp only [map_mul4] at hLocalConsequence hProductConsequence
  rw [r, mul_assoc, mul_assoc, ← hProductConsequence, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.1 (hLocalConsequence.trans (Matrix.map_one _ Int.cast_zero Int.cast_one)), one_mul]
theorem log_height_tuple_le (hH : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) {k : Type} [Field k] [NumberField k] {y : Fin m → k} {H : ℝ} (h : ∀ i, Height.logHeight₁ (y i) ≤ H) :
    (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) ≤ m * H := by
  simpa using (hH k k _ y).2.2.trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => h i)
theorem logHeight_prod_le2 {k : Type} [Field k] [NumberField k] {r : ℕ} {u : Fin r → k} {H : ℝ} (h : ∀ c, Height.logHeight₁ (u c) ≤ H)
    (H0 : 0 ≤ H) (T : Finset (Fin r)) : Height.logHeight₁ (∏ c ∈ T, u c) ≤ r * H := by
  have := (Height.logHeight₁_prod_le T u).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => h c)
  rw [nsmul_eq_mul] at this
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by simpa using T.card_le_univ)) H0)
theorem sum_log_prime_divisors_le {c : ℕ} (c0 : 0 < c) (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ∣ c) : ∑ p ∈ s, Real.log p ≤ c :=
  (sum_log_primes_le_log2 s c0 h).trans (log_le_of_le_two_pow2 c0 Nat.lt_two_pow_self.le)

def hPowLe14 (ζ : ℂ) {r : ℕ} (u : Fin r → ℂ) (T : Finset (Fin r)) {k : ComplexSubfield} (φ : k →+* ℂ) (c₁ : Fin r) (p : ℕ) : Prop :=
  p.Prime ∧ ∃ (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ), O.valuation (p : ℂ) < 1 ∧ IsInertiaOnAlgebraic O σ ∧ σ ζ = ζ ∧ (∀ a : k, σ a = φ a) ∧
    σ (u c₁) ≠ u c₁ ∧ O.valuation (∏ c ∈ T, u c) = 1 ∧ (∀ c, u c ∈ O) ∧ ∀ c, O.valuation (u c - σ (u c)) ≤ O.valuation (u c₁ - σ (u c₁))
theorem exists_approx_closure (theta_values_galois_transform : GaloisConjugationStatement) (fr : explicitStabilizerConstants) (hIndexJ : Siegel2.uniformHeightOrSubspace.CartanConjugacy) (hH : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) (z : zFamily C ζ) (isActiveSlot : PowerValuesCommuteWithCells C) (e : RefinementWitness (C.r 3) Empty ↪ Fin m)
    {a : ℕ} (ho : IsBoundedIntegral2 a ζ) : ∃ c : ℕ, ∀ y (k k₁ : ComplexSubfield) [NumberField k₁] η U N v c₀ T (φ : k₁ →+* ℂ) c₁ (s : Finset ℕ) (B : ℕ), C.Support2 k y →
    C.HasIntegralHeightBound k y η → k ≤ k₁ → ζ ∈ k₁ → IsSubalgebraAdmissible D U y → D.IsCellProjection U N v → C.θ 3 y c₀ ≠ 0 → T ∈ C.𝒯 3 →
    (m * ((C.r 3 + 6) * (a + 1)) + 1) * Module.finrank ℚ k₁ ^ 2 ≤ B → s.Nonempty →
    (∀ p ∈ s, hPowLe14 ζ (embed2 (C.θ 3) c₀ y) T φ c₁ p) → approxClosure C ζ m₀ m c B η y v s := by
  obtain ⟨c, exists_relMatrix_constant⟩ := exists_relMatrix_constant (m := m) (m₀ := m₀) theta_values_galois_transform fr z isActiveSlot
  refine ⟨c, fun y k k₁ _ η U N v c₀ T φ c₁ s B hBounds hs le hFieldInput hUniform12 hpr n0 hT hB ⟨p₁, hp₁⟩ hQ => ?_⟩
  obtain ⟨-, O₁, τ, -, -, f1, f2, hTauSpec, hConstraint, -⟩ := hQ p₁ hp₁
  obtain ⟨x', u₁, m1, -⟩ := (C.ex 3 τ three_pos dvd_rfl (galois_fix_level_three_root z f1)).1 y hBounds.1
  obtain ⟨n1, r1⟩ := ConjugateThetaCoordinates.projective_theta_conj z f1 m1 c₀
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := exists_compositum_two_embeddings k₁ φ
  have hKOneSubset : ∀ b ∈ k₁, b ∈ k' := fun b h => (congrArg (· ∈ k') (hι ⟨b, h⟩)).mp (ι ⟨b, h⟩).2
  have hTauMem : ∀ b ∈ k₁, τ b ∈ k' := fun b h => (congrArg (· ∈ k') ((hι' ⟨b, h⟩).trans (f2 ⟨b, h⟩).symm)).mp (ι' ⟨b, h⟩).2
  have hThetaRatioMem : ∀ c, embed2 (C.θ 3) c₀ y c ∈ k₁ := fun c => le (hBounds.2.2.2 c c₀)
  obtain ⟨u, u1, hUTrue⟩ : ∃ u : Bool → Fin (C.r 3) → k', (∀ c, (u false c : ℂ) = embed2 (C.θ 3) c₀ y c) ∧
      ∀ c, (u true c : ℂ) = τ (embed2 (C.θ 3) c₀ y c) :=
    ⟨fun j c => cond j ⟨_, hTauMem _ (hThetaRatioMem c)⟩ ⟨_, hKOneSubset _ (hThetaRatioMem c)⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨y', yz, hySpec, hyData, hyEq, hyBound, -, -, hyRestriction⟩ := exists_slot_assignment e c₀ true (u false c₁ - u true c₁) ⟨ζ, hKOneSubset _ hFieldInput⟩
    (fun j => (∏ c ∈ T, u j c)⁻¹) u (fun c => (u false c - u true c) / (u false c₁ - u true c₁)) (fun _ => 0) Empty.elim
  have z0 : u false c₁ - u true c₁ ≠ 0 := sub_ne_zero.2 fun e => hTauSpec (by rw [← hUTrue, ← e, u1])
  have p1 : ((∏ c ∈ T, u false c : k') : ℂ) = ∏ c ∈ T, embed2 (C.θ 3) c₀ y c := by simp [u1]
  have p2 : ((∏ c ∈ T, u true c : k') : ℂ) = τ (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) := by simp [hUTrue]
  have p0 : ∏ c ∈ T, embed2 (C.θ 3) c₀ y c ≠ 0 := fun e => by simp [e] at hConstraint
  have hat : FieldInequalityAt (slotIndices e c₀ true) ζ (cond · x' y) fun i => y' i := ⟨by simp only [hySpec], Bool.forall_bool.2
    ⟨⟨hBounds.1, n0, fun c => by simp only [hyEq, u1]; rfl⟩, (C.wf _ _ _ _ m1).2.1, n1.1 n0, fun c => by simp only [hyEq, hUTrue, r1]; rfl⟩⟩
  have his : ∀ X, Is (slotIndices e c₀ true) X y' := fun X => ⟨⟨T, hT, 0, Nat.zero_le _, fun _ => rfl, fun j => by
      simp only [hyData, hyEq, pow_zero]
      refine inv_mul_cancel₀ fun h => p0 ?_
      cases j
      exacts [p1.symm.trans (congrArg Subtype.val h), (map_eq_zero τ).1 (p2.symm.trans (congrArg Subtype.val h))]⟩,
    fun _ => ⟨⟨c₁, by rw [yz, hyEq, hyEq]⟩, fun c => by rw [yz, hyEq, hyEq, hyBound, mul_div_cancel₀ _ z0]⟩, fun h => absurd rfl h⟩
  have hSetCondition := hs.1
  obtain ⟨t, htSpec, t0, t1, t2⟩ := exists_integral_monic_minpoly_lift hs n0
  obtain ⟨H, hFinrankMulLeH, hScaledHLe⟩ : ∃ H : ℝ, Module.finrank ℚ k' * (η + a + 1) ≤ H ∧ m * ((C.r 3 + 6) * H) ≤ B * (η + 1) :=
    ⟨Module.finrank ℚ k₁ ^ 2 * ((a + 1) * (η + 1)), mul_le_mul (by exact_mod_cast hk') (by nlinarith [mul_nonneg a.cast_nonneg hSetCondition])
      (by positivity) (by positivity), by
      have : ((m * ((C.r 3 + 6) * (a + 1)) * Module.finrank ℚ k₁ ^ 2 : ℕ) : ℝ) ≤ B :=
        Nat.cast_le.2 ((Nat.mul_le_mul_right _ (Nat.le_succ _)).trans hB)
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right this (by positivity))
      push_cast; ring⟩
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')
  have d1 := mul_nonneg d0 hSetCondition
  have d2 := mul_nonneg d0 a.cast_nonneg
  have hu : ∀ j c, Height.logHeight₁ (u j c) ≤ H := Bool.forall_bool.2
    ⟨fun c => (height_bound4 _ (hKOneSubset _ (le htSpec)) t0 t1 (u1 c ▸ t2 c)).trans (by linarith), fun c => (height_bound4 _ (hTauMem _ (le htSpec))
      ((map_ne_zero τ).2 t0) (t1.map τ) (by rw [hUTrue, ← map_mul]; exact (t2 c).map τ)).trans (by linarith)⟩
  have hd : ∀ c, Height.logHeight₁ (u false c - u true c) ≤ 3 * H := fun c => by
    have a := Height.logHeight₁_sub_le (u false c) (u true c)
    rw [totalWeight_eq_finrank] at a
    have := mul_le_of_le_one_right d0 (show Real.log 2 ≤ 1 by have := Real.log_two_lt_d9; linarith)
    linarith [hu false c, hu true c]
  have H0 : 0 ≤ H := by linarith
  have H1 := mul_nonneg (C.r 3).cast_nonneg H0
  choose! pp O σ vp uniform_period_consequence2 g1 g2 _ un mem hMax2 using hQ
  have hSigmaEqTau : ∀ p ∈ s, ∀ b ∈ k₁, σ p b = τ b := fun p h b c => (g2 p h ⟨b, c⟩).trans (f2 ⟨b, c⟩).symm
  have lt : ∀ p ∈ s, ∀ b ∈ k₁, b ∈ O p → (O p).valuation (b - τ b) < 1 := fun p h b c d => by
    rw [Valuation.map_sub_swap, ← hSigmaEqTau p h b c]; exact uniform_period_consequence2 p h b (Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base _ c) d
  have hyMemO : ∀ p ∈ s, ∀ i, (y' i : ℂ) ∈ O p := fun p h => by
    have hCoordMemO := fun c => ((O p).valuation_le_one_iff _).1 (lt p h _ (hThetaRatioMem c) (mem p h c)).le
    refine hyRestriction (fun x => (x : ℂ) ∈ O p) (zero_mem _) (by simpa [u1, hUTrue] using hCoordMemO c₁) (Siegel2.ValuationGaloisDescent.integers_mem_valuationSubring _ z.1) (fun j => ?_)
      (Bool.forall_bool.2 ⟨fun c => u1 c ▸ mem p h c, fun c => by simpa [hUTrue] using sub_mem (mem p h c) (hCoordMemO c)⟩) (fun c => ?_)
      (fun _ => zero_mem _) (·.elim) <;> rw [← ValuationSubring.valuation_le_one_iff]
    · have := lt p h _ (prod_mem fun c _ => hThetaRatioMem c) (prod_mem (t := T) fun c _ => mem p h c)
      cases j <;> rw [IntermediateField.coe_inv, map_inv₀]
      · rw [p1, un p h, inv_one]
      · rw [p2, ← sub_sub_cancel (∏ c ∈ T, embed2 (C.θ 3) c₀ y c) (τ _), Valuation.map_sub_eq_of_lt_left _ (this.trans_eq (un p h).symm),
          un p h, inv_one]
    · simpa [u1, hUTrue, hSigmaEqTau p h _ (hThetaRatioMem _)] using div_le_one_of_le₀ (hMax2 p h c) zero_le
  have wp := fun p h => (valuation_comap_lt_one_iff (algebraMap k' ℂ) (O p) (p : k')).2 (by simpa using vp p h)
  refine ⟨slotIndices e c₀ true, (cond · x' y), k', ‹_›, y', fun p => (O p).comap (algebraMap k' ℂ), rfl, hat, by rwa [yz],
    hk'.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hB), (log_height_tuple_le hH (hyRestriction (Height.logHeight₁ · ≤ (C.r 3 + 6) * H)
      (by rw [Height.logHeight₁_zero]; linarith) (by linarith [hd c₁])
      ((height_bound4 _ (one_mem _) one_ne_zero (isBoundedIntegral_one.mono a.cast_nonneg) (by rwa [one_mul])).trans (by linarith))
      (fun j => by rw [Height.logHeight₁_inv]; linarith [logHeight_prod_le2 (hu j) H0 T]) (fun j c => by linarith [hu j c])
      (fun c => by linarith [hd c, hd c₁, logHeight_div_le_add (u false c - u true c) (u false c₁ - u true c₁)])
      (fun _ => by rw [Height.logHeight₁_zero]; linarith) (·.elim))).trans hScaledHLe, fun P _ => ⟨his P, fun p h => ⟨pp p h, wp p h, hyMemO p h,
      (valuation_comap_lt_one_iff _ _ _).2 (by simpa [yz, u1, hUTrue] using lt p h _ (hThetaRatioMem c₁) (mem p h c₁))⟩, fun l Y Λ lp _ threshold15 => ?_⟩⟩
  obtain ⟨M, v', M0, hSqLeCube, hM⟩ := exists_relMatrix_constant _ _ _ P U N v τ u₁ hat (bounded_type_map_mono (algebraMap k' ℂ) (his P) le_rfl) rfl
    (fun i => Siegel2.ValuationGaloisDescent.isAlgebraic_of_mem_base _ (y' i).2) hUniform12 hpr m1 l Y Λ lp.pos threshold15
  refine ⟨M, v', M0, hSqLeCube.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.le_add_left _ _) _)), fun p h n O' e' => ?_⟩
  replace e' : O'.comap (algebraMap k' ℂ) = (O p).comap (algebraMap k' ℂ) := e'
  obtain ⟨σ', hSigmaLift, hσ'⟩ := hIndexJ k' (O p) O' (σ p) e'.symm (uniform_period_consequence2 p h)
  have hSigmaLiftEqTau : ∀ b ∈ k₁, σ' b = τ b := fun b c => (hσ' b (hKOneSubset b c) (hSigmaEqTau p h b c ▸ hTauMem b c)).trans (hSigmaEqTau p h b c)
  exact hM O' σ' (valuation_natCast_eq_one6 O' (by rw [← map_natCast (algebraMap k' ℂ), ← valuation_comap_lt_one_iff, e']; exact wp p h) (pp p h) n)
    (fun i => (e'.ge (hyMemO p h i) : y' i ∈ O'.comap (algebraMap k' ℂ))) hSigmaLift ((hSigmaLiftEqTau _ hFieldInput).trans f1) fun c => by
      simp only [hyEq, u1, hUTrue, hSigmaLiftEqTau _ (hThetaRatioMem c)]

end PureShimura2.H.U
