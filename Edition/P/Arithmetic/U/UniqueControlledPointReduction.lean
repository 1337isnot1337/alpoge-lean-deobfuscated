/- Reading edition
Proves existence and uniqueness of a reduced point with compatible evaluations under genus
equality, preservation of the parameter degree, and the stated integrality hypotheses.
-/

module
public import P.Arithmetic.G.GoodReductionRiemannRochLifts

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}
variable [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField]

omit [IsAlgClosed k] [hasGraphSizeBound k L] [IsAlgClosed residueField6] [hasGraphSizeBound residueField6 boundedField] in
variable (R) in
structure IsCompatiblePointReduction (t : L) (P : Place2 k L) (Q : Place2 residueField6 boundedField) : Prop where
  le_one : P.1 t ≤ 1
  ev_mem_base_valuation_subring : P.ev t ∈ R.baseValuationSubring
  hBallLeOne : Q.1 (R.residueMap8 t) ≤ 1
  hEvCompat : ∀ f ∈ affineRegularRing k t, f ∈ R.W → Q.ev (R.residueMap8 f) = R.reduceBase (P.ev f)

variable {t : L}

theorem IsGoodReductionParameter.exists_compatible_point_reduction (ht : R.IsGoodReductionParameter t) (hg : genus2 k L = genus2 residueField6 boundedField) {P : Place2 k L}
    (hP : P.1 t ≤ 1) (hWitness : P.ev t ∈ R.baseValuationSubring) : ∃ Q, R.IsCompatiblePointReduction t P Q := by
  have htA : R.residueMap8 t ∈ affineRegularRing residueField6 (R.residueMap8 t) := mem_affine_regular_ring.2 fun _ h => h
  have hSubalgProp : ∀ f ∈ affineRegularRing k t, f ∈ R.W → f - algebraMap k L (P.ev f) ∈ affineRegularRing k t ∧
      f - algebraMap k L (P.ev f) ∈ R.W ∧
      R.residueMap8 (f - algebraMap k L (P.ev f)) = R.residueMap8 f - algebraMap residueField6 boundedField (R.reduceBase (P.ev f)) ∧
      R.valuation4 (algebraMap k L (P.ev (f - algebraMap k L (P.ev f)))) < 1 := by
    intro f hf hFMemW
    have he := ht.ev_mem_base_valuation_subring hf hFMemW hP hWitness
    refine ⟨sub_mem hf (Subalgebra.algebraMap_mem _ _), sub_mem hFMemW he, by
      rw [reduce_sub hFMemW he, reduce_algebraMap], ?_⟩
    rw [P.ev_eq_of_residue (a := 0) (by simpa using P.valuation_sub_ev_lt_one (hf P hP))]
    simp
  let I : Ideal (affineRegularRing residueField6 (R.residueMap8 t)) :=
    { carrier := {b | ∃ f ∈ affineRegularRing k t, f ∈ R.W ∧ R.residueMap8 f = b ∧
        R.valuation4 (algebraMap k L (P.ev f)) < 1}
      add_mem' := by
        rintro a b ⟨f, hf, hFMemW, hfa, hfv⟩ ⟨g, hg', hgMem18, hgb, hgClose2⟩
        refine ⟨f + g, add_mem hf hg', add_mem hFMemW hgMem18, by
          rw [reduce_add2 hFMemW hgMem18, hfa, hgb, Subalgebra.coe_add], ?_⟩
        rw [P.ev_add (hf P hP) (hg' P hP), map_add]
        exact R.valuation4.map_add_lt hfv hgClose2
      zero_mem' := ⟨0, zero_mem _, zero_mem _, by simp, by
        rw [P.ev_eq_of_residue (a := 0) (by simp)]
        simp⟩
      smul_mem' := by
        rintro c b ⟨f, hf, hFMemW, hfb, hfv⟩
        obtain ⟨g, hg', hgMem18, hgc⟩ := ht.exists_lift_regular hg c.2
        have hEvalMem := ht.ev_mem_base_valuation_subring hg' hgMem18 hP hWitness
        refine ⟨g * f, mul_mem hg' hf, mul_mem hgMem18 hFMemW, by
          rw [reduce_mul3 hgMem18 hFMemW, hgc, hfb, smul_eq_mul, Subalgebra.coe_mul], ?_⟩
        rw [P.ev_mul (hg' P hP) (hf P hP), map_mul, map_mul]
        exact (mul_le_of_le_one_left' (mem_iff_valuation_le_one.1 hEvalMem)).trans_lt hfv }
  have h0 : I ≠ ⊥ := by
    refine (Submodule.ne_bot_iff I).2 ⟨⟨R.residueMap8 t - algebraMap residueField6 boundedField (R.reduceBase (P.ev t)),
      sub_mem htA (Subalgebra.algebraMap_mem _ _)⟩, ?_, fun e => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hSubalgProp t (mem_affine_regular_ring.2 fun _ h => h) ht.mem
      exact ⟨_, h1, h2, h3, h4⟩
    · have e' : R.residueMap8 t = algebraMap residueField6 boundedField (R.reduceBase (P.ev t)) :=
        sub_eq_zero.1 (congrArg Subtype.val e)
      exact ht.transcendental (e' ▸ isAlgebraic_algebraMap _)
  have h1 : I ≠ ⊤ := by
    refine (Ideal.ne_top_iff_one I).2 fun ⟨f, hf, hFMemW, hf1, hfv⟩ => ?_
    have hgMem18 : f - 1 ∈ R.W := sub_mem hFMemW (one_mem _)
    have hgClose2 : R.valuation4 (f - 1) < 1 := by
      rw [← reduce_eq_zero_iff_valuation_lt_one2 hgMem18, reduce_sub hFMemW (one_mem _), hf1]
      simp
    rcases eq_or_ne (f - 1) 0 with h | h
    · rw [sub_eq_zero.1 h, P.ev_eq_of_residue (a := 1) (by simp), map_one, map_one] at hfv
      exact lt_irrefl _ hfv
    obtain ⟨c, hc⟩ := ht.exists_scalar_unit_valuation h
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
    have hSmulMemW : c • (f - 1) ∈ R.W := mem_iff_valuation_le_one.2 hc.le
    have hSmulMemA : c • (f - 1) ∈ affineRegularRing k t := Subalgebra.smul_mem _ (sub_mem hf (one_mem _)) c
    have hce := ht.ev_mem_base_valuation_subring hSmulMemA hSmulMemW hP hWitness
    have hValEq : R.valuation4 (algebraMap k L c⁻¹) = R.valuation4 (f - 1) := by
      rw [Algebra.smul_def, map_mul] at hc
      rw [map_inv₀, map_inv₀, eq_inv_of_mul_eq_one_right hc]
    have hf' : f = 1 + algebraMap k L c⁻¹ * (c • (f - 1)) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
      ring
    have hPc : P.1 (algebraMap k L c⁻¹) ≤ 1 := (P.2.2 _ (inv_ne_zero hc0)).le
    rw [hf', P.ev_add (by simp) ((map_mul _ _ _).trans_le (mul_le_one' hPc (hSmulMemA P hP))),
      P.ev_mul hPc (hSmulMemA P hP), P.ev_eq_of_residue (f := (1 : L)) (a := 1) (by simp),
      P.ev_eq_of_residue (f := algebraMap k L c⁻¹) (a := c⁻¹) (by simp), map_add, map_one,
      R.valuation4.map_one_add_of_lt] at hfv
    · exact lt_irrefl _ hfv
    rw [map_mul, map_mul, hValEq]
    exact (mul_le_of_le_one_right' (mem_iff_valuation_le_one.1 hce)).trans_lt hgClose2
  obtain ⟨Q, hQMem2, hQSpec⟩ := exists_place_over_nonzero_ideal (affineRegularRing residueField6 (R.residueMap8 t)) I h0 h1
  refine ⟨Q, hP, hWitness, hQMem2 _ htA, fun f hf hFMemW => Q.ev_eq_of_residue ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hSubalgProp f hf hFMemW
  exact hQSpec ⟨_, sub_mem (ht.reduce_mem_integral_closure hf) (Subalgebra.algebraMap_mem _ _)⟩
    ⟨_, h1, h2, h3, h4⟩

theorem IsGoodReductionParameter.controlled_approx_unique (ht : R.IsGoodReductionParameter t) (hg : genus2 k L = genus2 residueField6 boundedField) {P : Place2 k L}
    {Q Q' : Place2 residueField6 boundedField} (h : R.IsCompatiblePointReduction t P Q) (h' : R.IsCompatiblePointReduction t P Q') : Q = Q' := by
  by_contra hNonzero
  obtain ⟨m₀, hm⟩ := eventually_exists_simple_zero_section ht.transcendental h.hBallLeOne
  obtain ⟨b, hb, hbOrd, hbOrdQ, hbSpec⟩ := hm m₀ le_rfl {Q'}
  have hJointZero : Q'.ord2 b = 0 := by
    rw [hbSpec Q' (Finset.mem_singleton_self _) (Ne.symm hNonzero), Finsupp.smul_apply,
      pole_divisor_eq_zero_iff.2 h'.hBallLeOne, smul_zero, neg_zero]
  have hbMem : b ∈ affineRegularRing residueField6 (R.residueMap8 t) := fun Q'' hQMem => (hb Q'').trans (by
    rw [Finsupp.smul_apply, pole_divisor_eq_zero_iff.2 hQMem, smul_zero, WithZero.exp_zero])
  obtain ⟨f, hf, hFMemW, rfl⟩ := ht.exists_lift_regular hg hbMem
  have hEvZero : Q.ev (R.residueMap8 f) = 0 :=
    (Q.ev_eq_zero_iff_lt_one ((Q.order_nonneg_iff_valuation_le_one2 _).1 (by omega))).2 ((Q.order_pos_iff_valuation_lt_one hbOrd).1 (by omega))
  have hEvNe : Q'.ev (R.residueMap8 f) ≠ 0 := fun e =>
    absurd ((Q'.order_pos_iff_valuation_lt_one hbOrd).2 ((Q'.ev_eq_zero_iff_lt_one ((Q'.order_nonneg_iff_valuation_le_one2 _).1 hJointZero.ge)).1 e)) (by omega)
  exact hEvNe ((h'.hEvCompat f hf hFMemW).trans ((h.hEvCompat f hf hFMemW).symm.trans hEvZero))

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
