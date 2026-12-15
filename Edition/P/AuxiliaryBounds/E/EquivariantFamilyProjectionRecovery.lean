/- Reading edition
Uses complementary flat equivariant polar families to build opposite partners, showing
that projecting a combined sum onto the points fixed by a stabilizer recovers the original
family value.
-/

module

public import P.AuxiliaryBounds.B.BoxSumAndNondegeneratePairLemmas

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (Is IsAdapted top)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion.Is
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion.Is (top)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion.Is
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
export _root_.AuxiliaryTheory.PrimeCoordinates.Invariant2 (agreeOff on)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
export _root_.AuxiliaryTheory.PrimeCoordinates.Indep (symm)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (polar_box_of_adapted dist_box_and_assoc_of_adapted gram_eq_zero_of_on_adapted indicator2 proj_eq_of_inner_eq_on_subcone)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
export _root_.AuxiliaryTheory.PrimeCoordinates.Uniform2 (exists_representative_of_blocks)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense]
  {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem gram_partition_pair_eq_of_indep {Δ Θ : Type} {Z : SampleDomain → Δ} {Z' : SampleDomain → Θ} (h : Indep Z Z') {y : W.M.F}
    (hy : Invariant2 Z y) :
    pairing2 y (partitionValue W (pair2 Z Z')) = pairing2 y (partitionValue W Z) := by
  rw [(partitionElement_pair_of_indep h).1, MetricCone.box_comm, MetricCone.inner_comm,
    gram_add_eq_right_of_indep_fixed_polar h.symm (polar_partitionElement h.2.1) (partitionElement_fixedByStabilizer h.2.1) (partitionElement_fixedByStabilizer h.1) hy, MetricCone.inner_comm]

theorem exists_opposite_orthogonal_on {a c : (SampleDomain → Γ) → W.M.F} (ha : EquivariantPolarFamily a) (hc : EquivariantPolarFamily c) (flat : Le c c)
    (compl : ∀ E, Uniform2 E → a E ⊞₂ c E = partitionValue W E) {E E' : SampleDomain → Γ} (hE : Uniform2 (pair2 E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, Invariant2 E v → MetricCone.Orthogonal2 (a E') a' v) ∧
      (∀ x, Invariant2 E' x → InFixedPolar x → pairing2 x (partitionValue W E') ≤ pairing2 x (a E') + pairing2 x (c E') → MetricCone.Orthogonal2 (a E') a' x) ∧
      ∀ b, Invariant2 (fun ω => E ω + E' ω) b → InFixedPolar b →
        pairing2 b (partitionValue W fun ω => E ω + E' ω) ≤ pairing2 b (c fun ω => E ω + E' ω) → MetricCone.Orthogonal2 (a E') a' b := by
  have u1 := nondegenerate_fst_of_pair hE
  have hNondegAux := nondegenerate_snd_of_pair hE
  have ind := indep_of_nondegenerate_pair hE
  have hIndepSymm := (indep_of_nondegenerate_pair (nondegenerate_pair_right_add hE)).symm
  have hIndepPair := indep_of_nondegenerate_pair (nondegenerate_pair_add_left hE)
  obtain ⟨B, hB, -⟩ := Uniform2.exists_representative_of_blocks hE (Z := fun _ : SampleDomain => ()) (by
    obtain ⟨I, hI⟩ := hE.1
    exact indep_of_disjoint_supports (I' := ∅) hI (fun _ _ _ => rfl) (Finset.disjoint_empty_right I))
  obtain ⟨B₁, hB₁, hB1Spec⟩ := Uniform2.exists_representative_of_blocks u1 ind
  obtain ⟨B₂, hB₂, hB2Spec⟩ := Uniform2.exists_representative_of_blocks hNondegAux (Indep.symm ind)
  obtain ⟨B₃, hB3, hB3Spec⟩ := Uniform2.exists_representative_of_blocks hNondegAux (Indep.symm hIndepSymm)
  obtain ⟨B₄, hB4, hB4Spec⟩ := Uniform2.exists_representative_of_blocks u1 hIndepPair
  have hPolarAux := partitionElement_fixedByStabilizer (W := W) u1.1
  have hPolar := polar_partitionElement (W := W) u1.1
  have hFixedOn : ∀ {y : W.M.F} {Δ : Type} {Z : SampleDomain → Δ}, Invariant2 Z y → determinedBy Z (pair2 E E') → B.On2 y :=
    fun hy hDataZ => Invariant2.on (Invariant2.mono hy hDataZ) hB.ge
  have fst : determinedBy E (pair2 E E') := fun _ _ => congrArg Prod.fst
  have snd : determinedBy E' (pair2 E E') := fun _ _ => congrArg Prod.snd
  have zero : ∀ {B' : SignedDigitExpansion} {Δ : Type} {Z : SampleDomain → Δ} {x y : W.M.F}, B'.Is Z → InFixedPolar x → Invariant2 Z x →
      SignedDigitExpansion.IsAdapted W B' y → MetricCone.pairing2 y x = 0 := fun hDataZ hx fx hy =>
    (MetricCone.inner_comm _ _).trans (gram_eq_zero_of_on_adapted hx (Invariant2.on fx hDataZ.ge) hy)
  set cornerBox := MetricCone.box (partitionValue W E) (c E') with hxc
  have top : MetricCone.box (a E') cornerBox = SignedDigitExpansion.top W B := by
    have h₁ := (dist_box_and_assoc_of_adapted hPolar (Invariant2.on hPolarAux hB₁.ge)
      (Invariant2.agreeOff (hc.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) hB1Spec) (Invariant2.agreeOff (ha.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) hB1Spec)).2
    rw [SignedDigitExpansion.Is.top hB, (partitionElement_pair_of_indep ind).1, ← compl E' hNondegAux, hxc,
      MetricCone.box_comm, ← h₁, MetricCone.box_comm (c E')]
  have cm := composeLeft ⟨ha.outputNode E' hNondegAux, hFixedOn (ha.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) snd⟩
    ⟨polar_box_of_adapted hPolar (Invariant2.on hPolarAux hB₁.ge) (Invariant2.agreeOff (hc.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) hB1Spec)
      (hc.outputNode E' hNondegAux), (on_closed_subcone B).1.box _ (hFixedOn hPolarAux fst) _ (hFixedOn (hc.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) snd)⟩ top
  refine ⟨_, cm.1, fun v hWitness => ?_, fun x hx hxCond hle => ?_, fun b hb nb hle => ?_⟩
  · rw [← cm.1.compatible_iff_params_ok, cm.2.2.2 v (hFixedOn hWitness fst), SignedDigitExpansion.Is.top hB, gram_partition_pair_eq_of_indep ind hWitness]
    linarith [zero hB₂ (ha.outputNode E' hNondegAux) (ha.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) (Invariant2.agreeOff hWitness hB2Spec),
      zero hB₂ (hc.outputNode E' hNondegAux) (hc.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) (Invariant2.agreeOff hWitness hB2Spec), MetricCone.inner_box_left_of_compatible v (partitionValue W E) (c E')]
  · rw [← cm.1.compatible_iff_params_ok, cm.2.2.2 x (hFixedOn hx snd), SignedDigitExpansion.Is.top hB,
      partitionElement_eq_of_refines (Z' := pair2 E' E) (fun _ _ e => by simp_all) (fun _ _ e => by simp_all),
      gram_partition_pair_eq_of_indep ind.symm hx]
    linarith [zero hB₁ hPolar hPolarAux (Invariant2.agreeOff hx hB1Spec), MetricCone.inner_box_left_of_compatible x (partitionValue W E) (c E')]
  · have hu := hFixedOn hb fun _ _ => congrArg fun z : Γ × Γ => z.1 + z.2
    have assoc := (dist_box_and_assoc_of_adapted (hc.outputNode E' hNondegAux) (Invariant2.on (hc.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) hB₂.ge)
      (Invariant2.agreeOff (hc.eqv.perm_apply_eq_of_fixes_torsion u1) hB2Spec) (Invariant2.agreeOff (ha.eqv.perm_apply_eq_of_fixes_torsion u1) hB2Spec)).2
    have split : cornerBox = MetricCone.box (a E) (MetricCone.box (c fun ω => E ω + E' ω) (c E')) := by
      rw [flat E E' hE, hxc, ← compl E u1, MetricCone.box_comm (a E),
        MetricCone.box_comm (MetricCone.box (c E) (a E)), MetricCone.box_comm (a E), MetricCone.box_comm (c E) (c E'),
        assoc]
    rw [← cm.1.compatible_iff_params_ok, cm.2.2.2 b hu, SignedDigitExpansion.Is.top hB,
      partitionElement_eq_of_refines (Z' := pair2 (fun ω => E ω + E' ω) E')
        (fun _ _ e => by
          simp only [pair2, Prod.mk.injEq] at e ⊢
          exact ⟨by rw [e.2] at e; exact add_right_cancel e.1, e.2⟩)
        (fun _ _ e => by simp_all [pair2]),
      gram_partition_pair_eq_of_indep hIndepSymm hb, ← hxc, split]
    linarith [zero hB3 (ha.outputNode E' hNondegAux) (ha.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) (Invariant2.agreeOff hb hB3Spec),
      zero hB3 (hc.outputNode E' hNondegAux) (hc.eqv.perm_apply_eq_of_fixes_torsion hNondegAux) (Invariant2.agreeOff hb hB3Spec),
      zero hB4 (ha.outputNode E u1) (ha.eqv.perm_apply_eq_of_fixes_torsion u1) (Invariant2.agreeOff hb hB4Spec),
      MetricCone.inner_box_left_of_compatible b (a E) (MetricCone.box (c fun ω => E ω + E' ω) (c E')),
      MetricCone.inner_box_left_of_compatible b (c fun ω => E ω + E' ω) (c E')]

theorem stabilizer_proj_shifted_sum_eq {a c x b : (SampleDomain → Γ) → W.M.F} (ha : EquivariantPolarFamily a) (hc : EquivariantPolarFamily c) (hx : EquivariantPolarFamily x) (hb : EquivariantPolarFamily b)
    (hxb : EquivariantPolarFamily fun E => x E ⊞₂ b E) (flat : Le c c) (hXLe6 : Le x x) (le : Le x fun E => x E ⊞₂ b E)
    (neg : ∀ E, Uniform2 E → x (fun ω => -E ω) = x E) (compl : ∀ E, Uniform2 E → a E ⊞₂ c E = partitionValue W E)
    (add : ∀ E, Uniform2 E → pairing2 (x E) (partitionValue W E) ≤ pairing2 (x E) (a E) + pairing2 (x E) (c E))
    (hDisjoint7 : ∀ E, Uniform2 E → pairing2 (b E) (partitionValue W E) ≤ pairing2 (b E) (c E)) (ϱ : ℝ≥0) {E E' : SampleDomain → Γ}
    (hE : Uniform2 (pair2 E E')) :
    stabilizerProj E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', hAMem, p₁, p₂, p₃⟩ := exists_opposite_orthogonal_on ha hc flat compl hE
  have v₁ := nondegenerate_fst_of_pair hE
  have v₂ := nondegenerate_snd_of_pair hE
  have v₃ := nondegenerate_snd_of_pair (nondegenerate_pair_add_left hE)
  have i₁ := indep_of_nondegenerate_pair (nondegenerate_pair_add_left hE)
  have i₂ := indep_of_nondegenerate_pair (nondegenerate_pair_right_add hE)
  set T : SampleDomain → Γ := fun ω => E ω + E' ω with hT
  have fa := (stabilizer_fixed_closed_subcone (X := W.M.F) E').1.smul ϱ _ (ha.eqv.perm_apply_eq_of_fixes_torsion v₂)
  have re : (x E' ⊞₂ ϱ • a E') ⊞₂ (x T ⊞₂ b T) = (x E' ⊞₂ (x T ⊞₂ b T)) ⊞₂ ϱ • a E' := by
    rw [box_comm, (dist_box_and_assoc_of_indep i₂.symm (hxb.outputNode _ v₃) (hxb.eqv.perm_apply_eq_of_fixes_torsion v₃) (hx.eqv.perm_apply_eq_of_fixes_torsion v₂) fa).2,
      box_comm _ (x E')]
  have hRel : MetricCone.Orthogonal2 (a E') a' (x E' ⊞₂ (x T ⊞₂ b T)) := by
    rw [(dist_box_and_assoc_of_indep i₂ (hx.outputNode _ v₂) (hx.eqv.perm_apply_eq_of_fixes_torsion v₂) (hx.eqv.perm_apply_eq_of_fixes_torsion v₃) (hb.eqv.perm_apply_eq_of_fixes_torsion v₃)).2,
      box_comm (x E'), hXLe6 E E' hE]
    exact MetricCone.Orthogonal2.box hAMem (MetricCone.Orthogonal2.box hAMem (p₁ _ (hx.eqv.perm_apply_eq_of_fixes_torsion v₁))
      (p₂ _ (hx.eqv.perm_apply_eq_of_fixes_torsion v₂) (hx.outputNode _ v₂) (add _ v₂)))
      (p₃ _ (hb.eqv.perm_apply_eq_of_fixes_torsion v₃) (hb.outputNode _ v₃) (hDisjoint7 _ v₃))
  have sh : x E' ⊞₂ (x T ⊞₂ b T) = x E ⊞₂ (x T ⊞₂ b T) := by
    simpa only [hT, neg_add_cancel_left, neg E v₁] using
      le (fun ω => -E ω) T (nondegenerate_comp_equiv (nondegenerate_pair_add_left hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
  have K := stabilizer_fixed_closed_subcone (X := W.M.F) E
  rw [stabilizerProj, proj_eq_of_inner_eq_on_subcone K.1 K.2 (z' := x E) fun v hWitness => ?_]
  · exact proj_eq_self (K.1.closed_convex_nonempty K.2) (hx.eqv.perm_apply_eq_of_fixes_torsion v₁)
  rw [re, inner_comm, MetricCone.Orthogonal2.inner_box_left_of_compatible (smul_box_eq_zero hAMem ϱ) (hRel.smul_left2 ϱ) ((p₁ v hWitness).smul_left2 ϱ), sh,
    inner_comm v, inner_comm v, gram_eq_zero_of_indep (indep_of_nondegenerate_pair hE).symm ((ha.outputNode _ v₂).smul ϱ) fa hWitness, add_zero,
    box_comm, gram_add_eq_right_of_indep_fixed_polar i₁.symm (hxb.outputNode _ v₃) (hxb.eqv.perm_apply_eq_of_fixes_torsion v₃) (hx.eqv.perm_apply_eq_of_fixes_torsion v₁) hWitness]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EvalBounds
