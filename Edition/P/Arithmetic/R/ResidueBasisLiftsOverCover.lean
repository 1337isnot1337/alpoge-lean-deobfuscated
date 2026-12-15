/- Reading edition
Defines data lifting residue-field bases at each cover valuation to integral elements
vanishing at the other members, proves such data exist, and derives linear independence
and coefficient integrality.
-/

import P.Arithmetic.R.ResidueAdjoinLifting

noncomputable section
namespace ArithmeticCore.Pipeline.TraceDiscriminantUnit
open coordinateData.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L]

structure ResidueBasisLift (W : ValuationSubring K) (f : L) where
  d : residualTranscendenceLocus W f → ℕ
  rank : ∀ V, d V = finrank ((ResidueField W)⟮V.1.reduce2 f⟯) V.1.residueField4
  c : ∀ V : residualTranscendenceLocus W f, Basis (Fin (d V)) ((ResidueField W)⟮V.1.reduce2 f⟯) V.1.residueField4
  b : (Σ V : residualTranscendenceLocus W f, Fin (d V)) → L
  mem : ∀ i, b i ∈ hScaleBound10 W.toSubring f
  self : ∀ i : (Σ V : residualTranscendenceLocus W f, Fin (d V)), i.1.1.reduce2 (b i) = c i.1 i.2
  other : ∀ (i : Σ V : residualTranscendenceLocus W f, Fin (d V)) (V : residualTranscendenceLocus W f), V ≠ i.1 → V.1.reduce2 (b i) = 0

variable {W : ValuationSubring K} [IsAlgClosed K] [CharZero K] [hasGraphSizeBound K L] (h : HypClosure)
  (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem integral_mem_cover (hf : Transcendental K f) {x : L} (hx : x ∈ hScaleBound10 W.toSubring f) : ∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V :=
  (((h.closure K L W hW f hf).2.2.2.2.1 x).1 hx).2

theorem transfer_basis_nonempty (hf : Transcendental K f) : Nonempty (ResidueBasisLift W f) := by
  classical
  have hb := h.basic K L W hW
  have cl := h.closure K L W hW f hf
  haveI : IsAlgClosed (ResidueField W) := hb.1
  have fd : ∀ V : residualTranscendenceLocus W f, FiniteDimensional ((ResidueField W)⟮V.1.reduce2 f⟯) V.1.residueField4 := fun V => by
    haveI := (hb.2.2.1 V.1).1
    exact finite_dimensional_over_parameter (((hb.2.2.1 V.1).2.2.1 f).1 V.2)
  let d := fun V : residualTranscendenceLocus W f => finrank ((ResidueField W)⟮V.1.reduce2 f⟯) V.1.residueField4
  let c := fun V : residualTranscendenceLocus W f => Module.finBasis ((ResidueField W)⟮V.1.reduce2 f⟯) V.1.residueField4
  choose x hx using fun i : (Σ V : residualTranscendenceLocus W f, Fin (d V)) =>
    cl.2.2.2.2.2.2.2.2 (Function.update (0 : ∀ V : ResidualTranscendentalValuation L W, V.residueField4) i.1.1 (c i.1 i.2))
  choose p hp1 hpSpec6 using fun i => cl.2.2.2.2.2.2.1 (x i) fun V hV => (hx i V hV).1
  have hw : ∀ i : (Σ V : residualTranscendenceLocus W f, Fin (d V)), i.1.1.reduce2 (aeval f (p i)) ≠ 0 := fun i =>
    ResidualTranscendentalValuation.reduce_ne_zero_iff _ |>.2 (hp1 i _ i.1.2)
  have hMemAdjoin : ∀ i : (Σ V : residualTranscendenceLocus W f, Fin (d V)), i.1.1.reduce2 (aeval f (p i)) ∈ (ResidueField W)⟮i.1.1.reduce2 f⟯ :=
    fun i => reduce_aeval_mem_adjoin h hW i.1.2 ((aeval_mem_iff_coeff_mem2 h hW i.1.2 _).1 ((i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le))
  let w : ∀ V : residualTranscendenceLocus W f, Fin (d V) → ((ResidueField W)⟮V.1.reduce2 f⟯)ˣ := fun V j =>
    Units.mk0 ⟨_, hMemAdjoin ⟨V, j⟩⟩ fun e => hw ⟨V, j⟩ (congrArg Subtype.val e)
  refine ⟨⟨d, fun _ => rfl, fun V => (c V).unitsSMul (w V), fun i => aeval f (p i) * x i, hpSpec6, fun i => ?_,
    fun i V hV => ?_⟩⟩
  · have hm := (i.1.1.V.valuation_le_one_iff _).1 (hp1 i _ i.1.2).le
    rw [i.1.1.residue_mul2 hm (hx i _ i.1.2).1, (hx i _ i.1.2).2, Function.update_self, Basis.unitsSMul_apply,
      Units.smul_def, Algebra.smul_def, IntermediateField.algebraMap_apply, Units.val_mk0]
  · have hm := (V.1.V.valuation_le_one_iff _).1 (hp1 i _ V.2).le
    rw [V.1.residue_mul2 hm (hx i _ V.2).1, (hx i _ V.2).2, Function.update_of_ne (fun e => hV (Subtype.ext e)),
      Pi.zero_apply, mul_zero]

theorem exists_scalar_normalizing_combination (hf : Transcendental K f) (Λ : ResidueBasisLift W f) [Fintype (residualTranscendenceLocus W f)]
    {a : (Σ V : residualTranscendenceLocus W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯) (hNonzero : ∃ i, a i ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ (∀ i, ∀ V ∈ residualTranscendenceLocus W f, a i / algebraMap K L t ∈ V.V) ∧
      ∃ V ∈ residualTranscendenceLocus W f, V.V.valuation (∑ i, a i / algebraMap K L t * Λ.b i) = 1 := by
  classical
  obtain ⟨t, t0, ht, ⟨⟨V, hV⟩, hRep⟩, _, h1⟩ := exists_common_scale_unit h hW hf ha hNonzero
  refine ⟨t, t0, ht, V, hV, ?_⟩
  have bV : ∀ i, Λ.b i ∈ V.V := fun i => integral_mem_cover h hW hf (Λ.mem i) V hV
  have sV : ∀ i, a i / algebraMap K L t ∈ V.V := fun i => ht i V hV
  let μ : Fin (Λ.d ⟨V, hV⟩) → (ResidueField W)⟮V.reduce2 f⟯ := fun j =>
    ⟨V.reduce2 (a ⟨⟨V, hV⟩, j⟩ / algebraMap K L t),
      residue_mem_adjoin_residue h hW hf hV (div_mem (ha _) (IntermediateField.algebraMap_mem _ _)) (sV _)⟩
  have hDecomp : V.reduce2 (∑ i, a i / algebraMap K L t * Λ.b i) = ∑ j, μ j • Λ.c ⟨V, hV⟩ j := by
    rw [residue_sum _ _ _ fun i _ => V.V.mul_mem _ _ (sV i) (bV i), Fintype.sum_sigma,
      Finset.sum_eq_single (⟨V, hV⟩ : residualTranscendenceLocus W f)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.residue_mul2 (sV _) (bV _), Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩)
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.residue_mul2 (sV _) (bV _), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  refine V.reduce_ne_zero_iff.1 fun e => ?_
  rw [hDecomp] at e
  have := Fintype.linearIndependent_iff.1 (Λ.c ⟨V, hV⟩).linearIndependent μ e hRep
  exact V.reduce_ne_zero_iff.2 (h1 V hV) (congrArg Subtype.val this)

theorem linear_independent_of_cover (hf : Transcendental K f) (Λ : ResidueBasisLift W f) [Fintype (residualTranscendenceLocus W f)] :
    LinearIndependent K⟮f⟯ Λ.b := by
  classical
  refine Fintype.linearIndependent_iff.2 fun g hg i => by_contra fun hi => ?_
  obtain ⟨t, t0, _, V, _, h1⟩ := exists_scalar_normalizing_combination h hW hf Λ (a := fun i => (g i : L)) (fun i => (g i).2)
    ⟨i, fun e => hi (Subtype.ext e)⟩
  have : ∑ i, (g i : L) / algebraMap K L t * Λ.b i = (algebraMap K L t)⁻¹ * ∑ i, g i • Λ.b i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
  rw [this, hg, mul_zero, map_zero] at h1
  exact zero_ne_one h1

theorem coeff_mem_of_sum_mem (hf : Transcendental K f) (Λ : ResidueBasisLift W f) [Fintype (residualTranscendenceLocus W f)]
    {a : (Σ V : residualTranscendenceLocus W f, Fin (Λ.d V)) → L} (ha : ∀ i, a i ∈ K⟮f⟯)
    (hx : ∀ V ∈ residualTranscendenceLocus W f, ∑ i, a i * Λ.b i ∈ V.V) : ∀ i, ∀ V ∈ residualTranscendenceLocus W f, a i ∈ V.V := by
  classical
  by_contra hc
  push_neg at hc
  obtain ⟨idx, valData, hV1, hi1⟩ := hc
  obtain ⟨t, t0, ht, V, hV, h1⟩ := exists_scalar_normalizing_combination h hW hf Λ ha ⟨idx, fun e => hi1 (e ▸ valData.V.zero_mem)⟩
  have htNotMem : t ∉ W := fun htMem => hi1 (by
    have := valData.V.mul_mem _ _ (ht idx valData hV1) ((algebraMap_mem_iff valData t).2 htMem)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this)
  have hValInvLtOne : W.valuation t⁻¹ < 1 := (valuation_lt_one_iff_inv_not_mem5 W (inv_ne_zero t0)).2 (by rwa [inv_inv])
  have : ∑ i, a i / algebraMap K L t * Λ.b i = (∑ i, a i * Λ.b i) * algebraMap K L t⁻¹ := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_inv₀]; ring
  rw [this] at h1
  have := val_mul_lt_one_of_mem_left V.V (hx V hV) ((valuation_algebraMap_lt_one_iff V _).2 hValInvLtOne)
  rw [h1] at this; exact lt_irrefl _ this

end ArithmeticCore.Pipeline.TraceDiscriminantUnit
