/- Reading edition
Proves that shifting a nondegenerate variable by a function of an independent one keeps
nondegeneracy and independence, records functional determination facts, and bounds
displacement and approximation for tagged slot index families.
-/

module

public import P.AuxiliaryBounds.S.StrictMinimizerDisplacementTransfer

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
export _root_.AuxiliaryTheory.PrimeCoordinates.EventMeasure (exists_rename_fixing_independent stabilizer_proj_displacement_le fixed_proj fixed_smul approx_le_of_one_uniform_pair rename_eq_of_determinedBy)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (isBoundedBy_truncate)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.EventMeasure
open MetricCone

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : SampleDomain → ZMod q} {Z : SampleDomain → Θ}

theorem shift_nondegenerate_and_indep2 (hX : Uniform2 X) (hi : Indep X Z) (f : Θ → ℤ) :
    Uniform2 (shift2 X fun ω => f (Z ω)) ∧ Indep (shift2 X fun ω => f (Z ω)) Z :=
  hi.shearMatrix hX fun t => Equiv.addRight (f t : ZMod q)

omit [NeZero q] in
theorem shift_determined_by_pair (f : Θ → ℤ) : determinedBy (shift2 X fun ω => f (Z ω)) (pair2 X Z) := fun ω ω' e => by
  simp only [shift2, show X ω = X ω' from congrArg Prod.fst e, show Z ω = Z ω' from congrArg Prod.snd e]
theorem fst_factors_through_pair {A : SampleDomain → Γ} : determinedBy A (pair2 A Z) := fun _ _ e => congrArg Prod.fst e
theorem snd_factors_through_pair {A : SampleDomain → Γ} : determinedBy Z (pair2 A Z) := fun _ _ e => congrArg Prod.snd e
theorem factors_through_self : determinedBy Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {lam η : ℝ}
  {T : TowerConstants2 W n lam η} {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (SampleDomain → ZMod q) → W.M.F} {Θ : Type}
  {X : SampleDomain → ZMod q} {Z : SampleDomain → Θ}

theorem shifted_partition_displacement_le (h : IsShiftCompatible T j δ yo) (hX : Uniform2 X) (hi : Indep X Z) {X' : SampleDomain → ZMod q}
    (hX' : Uniform2 X') (hi' : Indep X' (pair2 X Z)) {g : RenamingGroup} (hRenameShift : rename2 g X = fun ω => X ω + X' ω)
    (hRenameX : rename2 g X' = X') (hRenameZ5 : rename2 g Z = Z) (f : Θ → ℤ) {y : W.M.F} (hy : Invariant2 Z y) :
    dist (g • (hiNNReal η lam • partitionValue W X' ⊞₂ (yo (shift2 X fun ω => f (Z ω)) ⊞₂ y)))
      (hiNNReal η lam • partitionValue W X' ⊞₂ (yo (shift2 X fun ω => f (Z ω)) ⊞₂ y)) ≤ δ := by
  have hFixed := (shift_nondegenerate_and_indep2 hX hi f).1
  have hShiftDet := shift_determined_by_pair (X := X) (Z := Z) f
  have hRenameShift2 : rename2 g (shift2 X fun ω => f (Z ω)) = fun ω => shift2 X (fun ω => f (Z ω)) ω + X' ω :=
    funext fun ω => by simp only [rename2, Function.comp_apply, shift2, show X (g.1.symm ω) = _ from
      congrFun hRenameShift ω, show Z (g.1.symm ω) = _ from congrFun hRenameZ5 ω, add_right_comm]
  have fb : Invariant2 (pair2 X Z) (yo (shift2 X fun ω => f (Z ω))) := fun g' hg => by
    rw [h.eqv g' _ hFixed, rename_eq_of_determinedBy hShiftDet hg]
  have hFixedPair : Invariant2 (pair2 X Z) y := fun g' hg => hy g' (rename_eq_of_determinedBy snd_factors_through_pair hg)
  rw [(dist_box_and_assoc_of_indep hi' ((polar_partitionElement hX'.1).smul _) (fixed_smul (partitionElement_fixedByStabilizer hX'.1) _) fb hFixedPair).2, smul_box2,
    smul_box2, smul_comm, smul_partitionElement g hX'.1, hRenameX, h.eqv g _ hFixed, hRenameShift2, hy g hRenameZ5]
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, add_zero, box_comm (hiNNReal η lam • partitionValue W X'), box_comm (hiNNReal η lam • partitionValue W X')]
  exact h.up _ _ (nondegenerate_pair_iff.2 ⟨hFixed, hX', (hi'.mono factors_through_self hShiftDet).symm⟩)

theorem approx_le_orbit_extension_partition (h : IsShiftCompatible T j δ yo) (hX : Uniform2 X) (hi : Indep X Z) {ι : Type} [Fintype ι]
    (f : ι → Θ → ℤ) {y : W.M.F} (hy : Invariant2 Z y) {L : EvaluationTransfer W.M W.mass}
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F} (hu : Invariant2 (pair2 X Z) u)
    (hs : IsSplitAlong L ν ϑ R τ D (pair2 X Z) (fun i => yo (shift2 X fun ω => f i (Z ω)) ⊞₂ y) u)
    {a : ℝ≥0} (ha : (hiNNReal η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : SampleDomain → ZMod q, Uniform2 X' → hiNNReal η lam * dist (partitionValue W X') ((partitionValue W X').truncate2 a) ≤ τ) :
    ApproxLe (δ + 2 * τ + D) (orbitExtension X (stabilizerProj X u)) fun X => hiNNReal η lam • partitionValue W X := by
  obtain ⟨X', hNondegXPrime, hXPrimeSpec⟩ := exists_nondegenerate_indep (ZMod q) (hX.1.pair2 hi.2.1)
  have i₂ : Indep X (pair2 X' Z) := (hXPrimeSpec.box_assoc2 hi).2
  obtain ⟨uS, hUS⟩ := i₂.shearMatrix hX fun w => Equiv.addRight w.1
  obtain ⟨g, hRenameShift, hG⟩ := exists_rename_fixing_independent hX uS i₂ hUS
  have hRenameShift : rename2 g X = fun ω => X ω + X' ω := hRenameShift
  have hRenameX : rename2 g X' = X' := funext fun ω => congrArg Prod.fst (congrFun hG ω)
  have hRenameZ5 : rename2 g Z = Z := funext fun ω => congrArg Prod.snd (congrFun hG ω)
  have hScaledPart : InFixedPolar (hiNNReal η lam • partitionValue W X') := (polar_partitionElement hNondegXPrime.1).smul _
  have fa : Invariant2 X' (hiNNReal η lam • partitionValue W X') := fixed_smul (partitionElement_fixedByStabilizer hNondegXPrime.1) _
  have hDistLe : dist (hiNNReal η lam • (partitionValue W X').truncate2 a) (hiNNReal η lam • partitionValue W X') ≤ τ := by
    rw [MetricCone.dist_smul_smul, dist_comm]; exact clip X' hNondegXPrime
  have rc : IsBoundedBy (hiNNReal η lam • (partitionValue W X').truncate2 a) R := ((isBoundedBy_truncate a _).smul _).mono ha
  generalize hiNNReal η lam • (partitionValue W X').truncate2 a = c at hDistLe rc
  have mv : ∀ z, dist (g • (hiNNReal η lam • partitionValue W X' ⊞₂ z)) (hiNNReal η lam • partitionValue W X' ⊞₂ z) ≤ δ →
      dist (g • (c ⊞₂ z)) (c ⊞₂ z) ≤ δ + 2 * τ := fun z hz => by
    linarith [dist_smul_self_le_add_two_mul_dist g (c ⊞₂ z) (hiNNReal η lam • partitionValue W X' ⊞₂ z),
      show dist (c ⊞₂ z) (_ ⊞₂ z) ≤ _ by simpa using dist_box_eq_of_compatible c z (hiNNReal η lam • partitionValue W X') z]
  have move := hs X' (fun _ => _) (fun _ => c) _ (L.constantFiltration c) g
    (δ + 2 * τ) hNondegXPrime hXPrimeSpec (fun _ => ⟨hScaledPart, fa, rc, hDistLe⟩) hScaledPart fa
    ((L.evalAt_bounded_iff 0).1 (by rwa [L.evalAt_constantFiltration])) (by simp [L.totalDegree_constantFiltration]) (by simp [L.totalDegree_constantFiltration])
    (fun _ => by rw [L.evalAt_constantFiltration]; linarith) (by rw [L.evalAt_constantFiltration]; linarith)
    fun i => mv _ (shifted_partition_displacement_le h hX hi hNondegXPrime hXPrimeSpec hRenameShift hRenameX hRenameZ5 (f i) hy)
  have hRenamePair : rename2 g (pair2 X' X) = pair2 X' fun ω => X ω + X' ω := by
    show pair2 (rename2 g X') (rename2 g X) = _; rw [hRenameX, hRenameShift]
  have f₁ : determinedBy (pair2 X' X) (pair2 X' fun ω => X ω + X' ω) := fun _ _ e => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj e; beta_reduce at h₂; rw [h₁] at h₂
    exact Prod.ext h₁ (add_right_cancel h₂)
  have pm := stabilizer_proj_displacement_le (g := g) (Z := pair2 X' X) (by rw [hRenamePair]; exact f₁)
    (by rw [hRenamePair]; exact fun _ _ e => by simp_all) (hiNNReal η lam • partitionValue W X' ⊞₂ u)
  rw [pair_proj_box_of_indep hXPrimeSpec fst_factors_through_pair hScaledPart fa hu, smul_box2, smul_comm, smul_partitionElement g hNondegXPrime.1, hRenameX] at pm
  obtain ⟨eq, hEqSpec⟩ := orbit_extension_eqv_and_base hX (fixed_proj X u)
  refine approx_le_of_one_uniform_pair eq (fun g' E hE => by rw [smul_comm, smul_partitionElement g' hE.1])
    (nondegenerate_pair_iff.2 ⟨hX, hNondegXPrime, i₂.mono factors_through_self fst_factors_through_pair⟩) ?_
  rw [← hRenameShift, orbit_extension_apply_smul (fixed_proj X u), hEqSpec, box_comm _ (hiNNReal η lam • partitionValue W X'), box_comm (stabilizerProj X u)]
  exact pm.trans move

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EventMeasure
