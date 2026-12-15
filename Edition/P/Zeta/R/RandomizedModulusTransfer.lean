/- Reading edition
Constructs a finite-parameter transfer map between moduli satisfying height approximation
that preserves joint nondegeneracy with auxiliary maps and keeps level-r companions equal
off a small exceptional set.
-/

module
public import P.Zeta.S.StageChainCompatibilityPredicates
public import P.Zeta.B.BalancedModularCouplingMaps

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ModulusTransfer4
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_map_with_small_reduction_error : ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r q q' : ℕ) [NeZero q] [NeZero q'], E.AdmissibleModulus m r q → E.AdmissibleModulus m r q' →
      ∃ (Θ : Type) (_ : Fintype Θ) (_ : Nonempty Θ) (f : ResidueVector E.w.D q → Θ → ResidueVector E.w.D q'),
        (∀ (X : SampleDomain → ResidueVector E.w.D q) (W : SampleDomain → Θ) {Γ : Type} [Fintype Γ] (V : SampleDomain → Γ),
          Uniform2 (pair2 (pair2 X W) V) → Uniform2 (pair2 (fun o => f (X o) (W o)) V)) ∧
        ∀ (X : SampleDomain → ResidueVector E.w.D q) (W : SampleDomain → Θ), Uniform2 (pair2 X W) →
          prob (fun o => E.upper_companion r X o ≠ E.upper_companion r (fun o => f (X o) (W o)) o) ≤ E.sc.τ / 8 := by
  classical
  refine ⟨1, fun E hE m r q q' _ _ hq hq' => ?_⟩
  set a : ℕ := E.P ^ r with hAEq6
  have : NeZero a := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hUpsilonSqPos2 : 0 < E.Υ ^ 2 := pow_pos (NeZero.pos _) _
  have haq : a ≤ q := le_trans (Nat.le_mul_of_pos_right _ hUpsilonSqPos2) hq.2.1
  have haLeQPrime : a ≤ q' := le_trans (Nat.le_mul_of_pos_right _ hUpsilonSqPos2) hq'.2.1
  have hn : 0 < q / a := Nat.div_pos haq (NeZero.pos a)
  have hn' : 0 < q' / a := Nat.div_pos haLeQPrime (NeZero.pos a)
  refine ⟨(E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) × (E.w.D → ZMod q'), inferInstance,
    ⟨(fun _ => (0, ⟨0, hn⟩), fun _ => ⟨0, hn'⟩, fun _ => 0)⟩,
    fun x w => BalancedCoupling.tupleCouplingMap (q := q') (m := a)
      ((fun j => ((Quantitative2.KernelSplitting.splitDigit (q := q) (m := a) (x j, w.1 j)).1, w.2.1 j)), w.2.2), ?_, ?_⟩
  · intro X W Γ _ V h
    have h1 : Uniform2 (fun o => ((X o, (W o).1), (((W o).2.1, (W o).2.2), V o))) :=
      h.comp (uniform_fibers_equiv (Γ := (ResidueVector E.w.D q × ((E.w.D → ZMod a × Fin (q / a)) × (E.w.D → Fin (q' / a)) ×
          (E.w.D → ZMod q'))) × Γ)
        (Δ := (ResidueVector E.w.D q × (E.w.D → ZMod a × Fin (q / a))) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => ((p.1.1, p.1.2.1), ((p.1.2.2.1, p.1.2.2.2), p.2))
          invFun := fun p => ((p.1.1, (p.1.2, p.2.1.1, p.2.1.2)), p.2.2)
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h2 : Uniform2 (fun o => (Quantitative2.KernelSplitting.splitDigitFamily (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1),
        (((W o).2.1, (W o).2.2), V o))) :=
      h1.comp (Quantitative2.KernelSplitting.isBalanced_prodMap_id (Y := ((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ)
        (Quantitative2.KernelSplitting.isBalanced_splitDigitFamily (σ := E.w.D) (q := fun _ => q) (m := a)))
    have h3 : Uniform2 (fun o => ((fun j => (Quantitative2.KernelSplitting.splitDigitFamily (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).2),
        ((fun j => ((Quantitative2.KernelSplitting.splitDigitFamily (q := fun _ : E.w.D => q) (m := a) (X o, (W o).1) j).1, (W o).2.1 j),
          (W o).2.2), V o))) :=
      h2.comp (uniform_fibers_equiv (Γ := (E.w.D → ZMod a × Fin (q / a)) × (((E.w.D → Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        (Δ := (E.w.D → Fin (q / a)) × (((E.w.D → ZMod a × Fin (q' / a)) × (E.w.D → ZMod q')) × Γ))
        { toFun := fun p => (fun j => (p.1 j).2, ((fun j => ((p.1 j).1, p.2.1.1 j), p.2.1.2), p.2.2))
          invFun := fun p => (fun j => ((p.2.1.1 j).1, p.1 j), ((fun j => (p.2.1.1 j).2, p.2.1.2), p.2.2))
          left_inv := fun p => rfl
          right_inv := fun p => rfl })
    have h4 := Locality.nondegenerate_snd_of_pair h3
    exact h4.comp (Quantitative2.KernelSplitting.isBalanced_prodMap_id (Y := Γ)
      (BalancedCoupling.tupleCouplingMap_isBalanced (q := q') (m := a) (D := E.w.D)))
  · intro X W hLocality
    have hX : Uniform2 X := Locality.nondegenerate_fst_of_pair hLocality
    have hW : Uniform2 W := Locality.nondegenerate_snd_of_pair hLocality
    have hY : Uniform2 (fun o => (W o).2.2) :=
      Locality.nondegenerate_snd_of_pair (E := fun o => (W o).2.1)
        (Locality.nondegenerate_snd_of_pair (E := fun o => (W o).1) (E' := fun o => (W o).2) hW)
    have hres : ∀ {q₀ : ℕ} (Y : SampleDomain → ResidueVector E.w.D q₀) (o : SampleDomain),
        E.upper_companion r Y o = fun j => (((Y o j).val : ℕ) : ZMod a) :=
      fun Y o => BalancedCoupling.coordReduce_integerLift2 _ _ _
    have hsub : ∀ o, E.upper_companion r X o ≠ E.upper_companion r (fun o => BalancedCoupling.tupleCouplingMap (q := q') (m := a)
        ((fun j => ((Quantitative2.KernelSplitting.splitDigit (q := q) (m := a) (X o j, (W o).1 j)).1, (W o).2.1 j)), (W o).2.2)) o →
        ∃ j ∈ (Finset.univ : Finset E.w.D),
          (¬ (X o j).val < q / a * a ∨ ¬ ((W o).2.2 j).val < q' / a * a) := by
      intro o hO
      by_contra imported_bound_spec
      push Not at imported_bound_spec
      apply hO
      rw [hres, hres]
      funext j
      obtain ⟨hJLeft, hJRight⟩ := imported_bound_spec j (Finset.mem_univ _)
      simp only [BalancedCoupling.tupleCouplingMap, BalancedCoupling.encodeOrFallback, hJRight, ite_true, Quantitative2.KernelSplitting.splitDigit, hJLeft,
        dite_true]
      rw [Quantitative2.KernelSplitting.val_combineDigit, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
        ZMod.natCast_zmod_val]
    have hmono : ∀ {A A' : SampleDomain → Prop}, (∀ o, A o → A' o) → prob A ≤ prob A' := by
      intro A A' h; unfold prob; exact measureReal_mono fun o ho => h o ho
    have hUnionLeAdd : ∀ (A A' : SampleDomain → Prop), prob (fun o => A o ∨ A' o) ≤ prob A + prob A' := by
      intro A A'; unfold prob; exact (measureReal_mono fun o ho => ho).trans (measureReal_union_le _ _)
    have hRemainderBound : ∀ {q₀ : ℕ} [NeZero q₀] (Z : SampleDomain → ZMod q₀), Uniform2 Z →
        prob (fun o => ¬ (Z o).val < q₀ / a * a) ≤ (a : ℝ) / q₀ := by
      intro q₀ _ Z hZNondegenerate
      rw [Locality.prob_uniform_pred hZNondegenerate (fun x => ¬ x.val < q₀ / a * a), FiniteEntropy.prob, ZMod.card]
      have hlt := Nat.lt_div_mul_add (a := q₀) (NeZero.pos a)
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      have hc := Quantitative2.KernelSplitting.card_highRemainder (q := q₀) (m := a)
      refine Nat.cast_le.2 ?_
      calc _ = q₀ - q₀ / a * a := by convert hc
        _ ≤ a := by omega
    refine (hmono hsub).trans ((IntegerLiftShift.prob_exists_finset_le_sum _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun _ => (a : ℝ) / q + a / q') fun j _ => ?_).trans ?_
    · exact (hUnionLeAdd _ _).trans (add_le_add (hRemainderBound _ (IntegerLiftShift.nondegenerate_coord_family hX j)) (hRemainderBound _ (IntegerLiftShift.nondegenerate_coord_family hY j)))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hUpsilonSqPos : (0 : ℝ) < (E.Υ : ℝ) ^ 2 := by exact_mod_cast hUpsilonSqPos2
    have hADivQLeInvUpsilonSq : (a : ℝ) / q ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q) hUpsilonSqPos, one_mul]
      exact_mod_cast hq.2.1
    have hADivQPrimeLeInvUpsilonSq : (a : ℝ) / q' ≤ 1 / (E.Υ : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by exact_mod_cast NeZero.pos q') hUpsilonSqPos, one_mul]
      exact_mod_cast hq'.2.1
    have hd : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
      have h1 : Fintype.card E.w.D < E.P ^ Fintype.card E.w.D :=
        Nat.lt_pow_self (lt_of_lt_of_le (by norm_num) E.primeBound)
      have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ ((E.P ^ Fintype.card E.w.D : ℕ) : ℝ) := by exact_mod_cast h1.le
      push_cast at h2
      exact h2.trans E.pow_le
    have hLoSqLeUpsilon : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have := E.hLoLower
      simp only [ZeroDensityData2.Υ]
      push_cast
      exact this
    have hInvBetaLeTau : E.g.β⁻¹ ≤ E.sc.τ := E.width_params_exist.1.1.2
    have hW' := E.width_params_exist.1.2
    have hTPowLeBeta : E.sc.T ^ E.depth6 ≤ E.g.β := hW'.2.2.1
    have hBetaTPowLeLo : (E.g.β * E.sc.T) ^ E.depth6 ≤ E.sc.lo := hW'.2.2.2.1
    have hT : (100 : ℝ) ≤ E.sc.T := E.sc.hundred_le_T
    have hcR : 1 ≤ E.depth6 := hE.1
    have hZT : E.Z ≤ E.sc.T := by simpa using hE.2.1
    have hOneLeBeta : 1 ≤ E.g.β := (one_le_pow₀ (by linarith)).trans hTPowLeBeta
    have hOneLeBetaT : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta (by linarith)
    have hlo : E.g.β * E.sc.T ≤ E.sc.lo := (le_self_pow₀ hOneLeBetaT (by omega)).trans hBetaTPowLeLo
    have hBetaTFourthLeUpsilonSq : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
      calc (E.g.β * E.sc.T) ^ 4 ≤ E.sc.lo ^ 4 := pow_le_pow_left₀ (by linarith) hlo 4
        _ = (E.sc.lo ^ 2) ^ 2 := by ring
        _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hLoSqLeUpsilon 2
    have hSixteenLeTCube : 16 ≤ E.sc.T ^ 3 := by
      have : (100 : ℝ) ^ 3 ≤ E.sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
      linarith
    have hSixteenZLeTFourth : 16 * E.Z ≤ E.sc.T ^ 4 := by
      have e : E.sc.T ^ 4 = E.sc.T * E.sc.T ^ 3 := by ring
      have : E.sc.T * 16 ≤ E.sc.T * E.sc.T ^ 3 := mul_le_mul_of_nonneg_left hSixteenLeTCube (by linarith)
      linarith
    have hBetaLeFourth : E.g.β ≤ E.g.β ^ 4 := le_self_pow₀ hOneLeBeta (by norm_num)
    have key : E.g.β * (16 * E.Z) ≤ (E.Υ : ℝ) ^ 2 := by
      calc E.g.β * (16 * E.Z) ≤ E.g.β ^ 4 * E.sc.T ^ 4 :=
            mul_le_mul hBetaLeFourth hSixteenZLeTFourth (by linarith) (by positivity)
        _ = (E.g.β * E.sc.T) ^ 4 := by ring
        _ ≤ _ := hBetaTFourthLeUpsilonSq
    have hBetaNeZero : E.g.β ≠ 0 := by linarith
    have hZNonneg : (0 : ℝ) ≤ E.Z := by linarith [E.hundred_le]
    calc (Fintype.card E.w.D : ℝ) * ((a : ℝ) / q + a / q')
        ≤ E.Z * (1 / (E.Υ : ℝ) ^ 2 + 1 / (E.Υ : ℝ) ^ 2) :=
          mul_le_mul hd (add_le_add hADivQLeInvUpsilonSq hADivQPrimeLeInvUpsilonSq) (by positivity) hZNonneg
      _ = 2 * E.Z * 8 / (E.Υ : ℝ) ^ 2 / 8 := by ring
      _ ≤ E.g.β⁻¹ / 8 := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          rw [div_le_iff₀ hUpsilonSqPos]
          calc 2 * E.Z * 8 = E.g.β⁻¹ * (E.g.β * (16 * E.Z)) := by rw [inv_mul_cancel_left₀ hBetaNeZero]; ring
            _ ≤ E.g.β⁻¹ * (E.Υ : ℝ) ^ 2 := mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ E.sc.τ / 8 := by linarith

end ZetaTheory.ZeroDensityData2.ModulusTransfer4

end
