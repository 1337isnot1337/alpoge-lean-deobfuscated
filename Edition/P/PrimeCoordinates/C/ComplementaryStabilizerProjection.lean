/- Reading edition
Constructs an orthogonal opposite for a complementary summand and identifies a stabilizer
projection under symmetry, order, and Gram pairing hypotheses.
-/

module

public import P.PrimeCoordinates.B.BarycenterLimitsAndIndependentLabels

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
open MetricCone CompleteCATZeroSpace
variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem exists_opposite_orthogonal_on {a c : (SampleDomain → Γ) → W.M.F} (ha : EquivariantPolarFamily a) (hc : EquivariantPolarFamily c) (flat : Le c c)
    (compl : ∀ E, Uniform2 E → a E ⊞₂ c E = partitionValue W E) {E E' : SampleDomain → Γ} (hE : Uniform2 (pair2 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, Invariant2 E v → MetricCone.Orthogonal2 (a E') a' v) ∧
      (∀ x, Invariant2 E' x → InFixedPolar x → pairing2 x (partitionValue W E') ≤ pairing2 x (a E') + pairing2 x (c E') → MetricCone.Orthogonal2 (a E') a' x) ∧
      ∀ b, Invariant2 (fun ω => E ω + E' ω) b → InFixedPolar b →
        pairing2 b (partitionValue W fun ω => E ω + E' ω) ≤ pairing2 b (c fun ω => E ω + E' ω) → MetricCone.Orthogonal2 (a E') a' b := by
  obtain ⟨Z, -, hZIndep⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks hZIndep.symm
  have u₁ := nondegenerate_fst_of_pair hE
  have secondVolume := nondegenerate_snd_of_pair hE
  have ind := indep_of_nondegenerate_pair hE
  have hIndFirst := indep_of_nondegenerate_pair (nondegenerate_pair_add_left hE)
  have ind₂ := indep_of_nondegenerate_pair (nondegenerate_pair_snd_add hE)
  have u₃ := nondegenerate_snd_of_pair (nondegenerate_pair_add_left hE)
  have hOnOfFixedE : ∀ v : W.M.F, Invariant2 E v → B.On2 v := fun v hWitness =>
    (hWitness.mono (Z' := pair2 E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have hOnOfFixedEPrime : ∀ v : W.M.F, Invariant2 E' v → B.On2 v := fun v hWitness =>
    (hWitness.mono (Z' := pair2 E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have hOnOfFixedSum : ∀ v : W.M.F, Invariant2 (fun ω => E ω + E' ω) v → B.On2 v := fun v hWitness =>
    (hWitness.mono (Z' := pair2 E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := partitionElement_fixedByStabilizer (W := W) u₁.1
  have F₂ := partitionElement_fixedByStabilizer (W := W) secondVolume.1
  have top : B.top W = partitionValue W E ⊞₂ partitionValue W E' := hB.top.trans (partitionElement_pair_of_indep ind).1
  have sum : a E' ⊞₂ (partitionValue W E ⊞₂ c E') = B.top W := by
    rw [box_comm (a E'), ← (dist_box_and_assoc_of_indep ind (polar_partitionElement u₁.1) F₁ (hc.eqv.perm_apply_eq_of_fixes_torsion secondVolume) (ha.eqv.perm_apply_eq_of_fixes_torsion secondVolume)).2,
      box_comm (c E'), compl E' secondVolume, top]
  obtain ⟨of_equiv2, -, -, hPairAux⟩ := composeLeft ⟨ha.outputNode _ secondVolume, hOnOfFixedEPrime _ (ha.eqv.perm_apply_eq_of_fixes_torsion secondVolume)⟩
    ⟨(invariantPart_and_polar_box_of_indep ind (polar_partitionElement u₁.1) F₁ (hc.eqv.perm_apply_eq_of_fixes_torsion secondVolume)).2 (hc.outputNode _ secondVolume),
      (on_closed_subcone B).1.box _ (hOnOfFixedE _ F₁) _ (hOnOfFixedEPrime _ (hc.eqv.perm_apply_eq_of_fixes_torsion secondVolume))⟩ sum
  have par : ∀ u, B.On2 u → pairing2 u (partitionValue W E ⊞₂ partitionValue W E') ≤ pairing2 u (a E') + pairing2 u (partitionValue W E ⊞₂ c E') →
      MetricCone.Orthogonal2 (a E') ((partitionValue W E ⊞₂ c E') ⊞₂ B.neg2 W) u := fun u hu h =>
    (of_equiv2.compatible_iff_inner_add_eq_zero u).1 ((hPairAux u hu).2 (top ▸ h))
  refine ⟨_, of_equiv2, fun v hWitness => par v (hOnOfFixedE v hWitness) ?_, fun x hx hN h => par x (hOnOfFixedEPrime x hx) ?_,
    fun b hb hN h => par b (hOnOfFixedSum b hb) ?_⟩
  · rw [box_comm (partitionValue W E), box_comm (partitionValue W E), inner_comm v, inner_comm v, inner_comm v,
      gram_box_add_left_eq_of_indep ind.symm (polar_partitionElement secondVolume.1) F₂ F₁ hWitness, gram_box_add_left_eq_of_indep ind.symm (hc.outputNode _ secondVolume) (hc.eqv.perm_apply_eq_of_fixes_torsion secondVolume) F₁ hWitness,
      gram_eq_zero_of_indep ind.symm (ha.outputNode _ secondVolume) (ha.eqv.perm_apply_eq_of_fixes_torsion secondVolume) hWitness, zero_add]
  · rwa [inner_comm x (_ ⊞₂ _), inner_comm x (_ ⊞₂ _), gram_box_add_left_eq_of_indep ind (polar_partitionElement u₁.1) F₁ F₂ hx,
      gram_box_add_left_eq_of_indep ind (polar_partitionElement u₁.1) F₁ (hc.eqv.perm_apply_eq_of_fixes_torsion secondVolume) hx, inner_comm _ x, inner_comm _ x]
  · have hSumDecomposition : partitionValue W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, box_comm (a E), box_comm _ (c E'), box_comm _ (c E'),
        (dist_box_and_assoc_of_indep ind.symm (hc.outputNode _ secondVolume) (hc.eqv.perm_apply_eq_of_fixes_torsion secondVolume) (hc.eqv.perm_apply_eq_of_fixes_torsion u₁) (ha.eqv.perm_apply_eq_of_fixes_torsion u₁)).2]
    have h₁ := inner_box_left_of_compatible b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := inner_box_left_of_compatible b (c fun ω => E ω + E' ω) (c E')
    rw [gram_eq_zero_of_indep hIndFirst.symm hN hb (ha.eqv.perm_apply_eq_of_fixes_torsion u₁)] at h₁
    rw [gram_eq_zero_of_indep ind₂.symm hN hb (hc.eqv.perm_apply_eq_of_fixes_torsion secondVolume)] at h₂
    rw [← partition_element_le_self E E' hE, box_comm, inner_comm, gram_box_add_left_eq_of_indep ind₂ (polar_partitionElement secondVolume.1) F₂ (partitionElement_fixedByStabilizer u₃.1) hb, inner_comm, hSumDecomposition,
      gram_eq_zero_of_indep ind₂.symm hN hb (ha.eqv.perm_apply_eq_of_fixes_torsion secondVolume)]
    linarith

theorem stabilizerProj_box_of_complement {a c x b : (SampleDomain → Γ) → W.M.F} (ha : EquivariantPolarFamily a) (hc : EquivariantPolarFamily c) (hx : EquivariantPolarFamily x) (hb : EquivariantPolarFamily b)
    (hxb : EquivariantPolarFamily fun E => x E ⊞₂ b E) (flat : Le c c) (hFlatX2 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, Uniform2 E → x (fun ω => -E ω) = x E) (compl : ∀ E, Uniform2 E → a E ⊞₂ c E = partitionValue W E)
    (add : ∀ E, Uniform2 E → pairing2 (x E) (partitionValue W E) ≤ pairing2 (x E) (a E) + pairing2 (x E) (c E))
    (hDisjoint7 : ∀ E, Uniform2 E → pairing2 (b E) (partitionValue W E) ≤ pairing2 (b E) (c E)) (ϱ : ℝ≥0) {E E' : SampleDomain → Γ} (hE : Uniform2 (pair2 E E')) :
    stabilizerProj E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', of_equiv2, hACompat, hAside, hAResult⟩ := exists_opposite_orthogonal_on ha hc flat compl hE
  have u₁ := nondegenerate_fst_of_pair hE
  have secondVolume := nondegenerate_snd_of_pair hE
  have hIndFirst := indep_of_nondegenerate_pair (nondegenerate_pair_add_left hE)
  have ind₂ := indep_of_nondegenerate_pair (nondegenerate_pair_snd_add hE)
  have u₃ := nondegenerate_snd_of_pair (nondegenerate_pair_add_left hE)
  set S : SampleDomain → Γ := fun ω => E ω + E' ω with hS
  have hScaledFixed2 := (stabilizer_fixed_closed_subcone (X := W.M.F) E').1.smul ϱ _ (ha.eqv.perm_apply_eq_of_fixes_torsion secondVolume)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [box_comm, (dist_box_and_assoc_of_indep ind₂.symm (hxb.outputNode _ u₃) (hxb.eqv.perm_apply_eq_of_fixes_torsion u₃) (hx.eqv.perm_apply_eq_of_fixes_torsion secondVolume) hScaledFixed2).2, box_comm _ (x E')]
  have hRelationAtSum : MetricCone.Orthogonal2 (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(dist_box_and_assoc_of_indep ind₂ (hx.outputNode _ secondVolume) (hx.eqv.perm_apply_eq_of_fixes_torsion secondVolume) (hx.eqv.perm_apply_eq_of_fixes_torsion u₃) (hb.eqv.perm_apply_eq_of_fixes_torsion u₃)).2, box_comm (x E'),
      hFlatX2 E E' hE]
    exact MetricCone.Orthogonal2.box of_equiv2
      (MetricCone.Orthogonal2.box of_equiv2 (hACompat _ (hx.eqv.perm_apply_eq_of_fixes_torsion u₁)) (hAside _ (hx.eqv.perm_apply_eq_of_fixes_torsion secondVolume) (hx.outputNode _ secondVolume) (add _ secondVolume)))
      (hAResult _ (hb.eqv.perm_apply_eq_of_fixes_torsion u₃) (hb.outputNode _ u₃) (hDisjoint7 _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (nondegenerate_comp_equiv (nondegenerate_pair_add_left hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := stabilizer_fixed_closed_subcone (X := W.M.F) E
  rw [stabilizerProj, proj_eq_of_inner_eq_on_subcone cone.1 cone.2 (z' := x E) fun v hWitness => ?_]
  · exact proj_eq_self (cone.1.closed_convex_nonempty cone.2) (hx.eqv.perm_apply_eq_of_fixes_torsion u₁)
  · rw [split, inner_comm, MetricCone.Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero of_equiv2 ϱ) (hRelationAtSum.smul_left2 ϱ) ((hACompat v hWitness).smul_left2 ϱ), shift,
      inner_comm v, inner_comm v, gram_eq_zero_of_indep (indep_of_nondegenerate_pair hE).symm ((ha.outputNode _ secondVolume).smul ϱ) hScaledFixed2 hWitness, add_zero, box_comm,
      gram_box_add_left_eq_of_indep hIndFirst.symm (hxb.outputNode _ u₃) (hxb.eqv.perm_apply_eq_of_fixes_torsion u₃) (hx.eqv.perm_apply_eq_of_fixes_torsion u₁) hWitness]

end AuxiliaryTheory.PrimeCoordinates.WeightedDigitApproximation
