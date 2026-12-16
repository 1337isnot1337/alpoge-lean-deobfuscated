/- Reading edition
Shows family residue sums are invariant under invertible matrix changes, combines
per-coordinate controlled approximations into a family approximation, and bounds fibre
interpolations and rescaled growth functions under cautious structural hypotheses.
-/

module

public import P.AuxiliaryBounds.P.PencilCombinationSums

import P.AuxiliaryBounds.W.WindowSplitTransitionLiftBounds

import P.AuxiliaryBounds.S.ShearCombinationAndWindowDigitSplitting

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (refinesBlock)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Eqv
export _root_.AuxiliaryTheory.PrimeCoordinates.Eqv (perm_apply_eq_of_fixes_torsion)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Eqv
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InFixedPolar
export _root_.AuxiliaryTheory.PrimeCoordinates.InFixedPolar (smul)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.InFixedPolar
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Le
export _root_.AuxiliaryTheory.PrimeCoordinates.Le (smul)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Le
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (cancellation_and_gram_of_adapted sum_inner_le_inner_finset_box_sum meet2 projected_shift_eq_of_pair stabilizerProj stabilizer_proj_eq_of_mutual_dep)
export _root_.AuxiliaryTheory.PrimeCoordinates (pair_proj_box_of_indep subcone_projection_estimates up)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

variable [W.IsDense] {D : WeightedSupportData W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem family_prefix_sum_matrix_and_expansion {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : familyResidueSum W n (fun α => ratio_scalar_descends (g α) E) = familyResidueSum W n E ∧
      familyResidueSum W n E = coneSum (Finset.range n) fun i => partitionValue W fun ω α => reduce2 p i (E α ω) :=
  ⟨SamePrefixFibres.familyPrefixPartitionSum_flat (same_prefix_fibres_matrix E hg) hE, family_residue_sum_eq_sum_low_residues hE⟩

private theorem gram_partition_element_add_of_indep {Γ Δ Θ : Type} {A : SampleDomain → Γ} {C : SampleDomain → Δ} {J : SampleDomain → Θ}
    (hind : Indep A C) (hsplit : partitionValue W A ⊞₂ partitionValue W C = partitionValue W J) {y : W.M.F} (hy : Invariant2 A y ∨ Invariant2 C y) :
    pairing2 y (partitionValue W J) = pairing2 y (partitionValue W A) + pairing2 y (partitionValue W C) := by
  rw [← hsplit, ← (partitionElement_pair_of_indep hind).1]
  rcases hy with hy | hy
  · rw [(gram_partition_pair_of_indep hind hy).1, (gram_partition_pair_of_indep hind hy).2, add_zero]
  · rw [(partitionElement_pair_of_indep hind).1, box_comm, ← (partitionElement_pair_of_indep hind.symm).1, (gram_partition_pair_of_indep hind.symm hy).1,
      (gram_partition_pair_of_indep hind.symm hy).2, zero_add]

theorem exists_opposite_family_prefix_sum {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) {B : SignedDigitExpansion}
    (hB : B.Is fun ω α => E α ω) : ∃ targetElement, Filtration2.IsOpposite (familyResidueSum W n E) targetElement ∧
        (InFixedPolar (familyResidueSum W n E) ∧ B.On2 (familyResidueSum W n E)) ∧
      (InFixedPolar targetElement ∧ B.On2 targetElement) ∧ (∀ y, B.IsAdapted W y → Filtration2.CancelsOnSteps (familyResidueSum W n E) targetElement y) ∧
      ∀ i < n, ∀ y, Invariant2 (fun ω α => slotCompression p i (E α ω)) y → Filtration2.CancelsOnSteps (familyResidueSum W n E) targetElement y := by
  obtain ⟨D⟩ := exists_pow_two_decay_bound (W := W)
  obtain ⟨𝒦, hK'⟩ := exists_digit_support_flat D hE
  have hK := hK'.flat
  have hKN : ∀ x ∈ 𝒦, InFixedPolar x ∧ Invariant2 (fun ω α => E α ω) x := fun x hx => ⟨hK'.outputNode x hx, hK'.fix x hx⟩
  have hFromE := family_residue_sum_eq_sum_low_residues (W := W) hE
  have hind : ∀ k ≤ n, Indep (reduceCoords k E) (highDigits k E) := fun k hk => indep_low_residues_high_digits hE hk
  have hsplit : ∀ k ≤ n, partitionValue W (reduceCoords k E) ⊞₂ partitionValue W (highDigits k E) = partitionValue W fun ω α => E α ω :=
      fun k hk => by
    rw [← partition_element_pair_low_high_residues hk, (partitionElement_pair_of_indep (hind k hk)).1]
  have hPartitionMem : (partitionValue W fun ω α => E α ω) ∈ 𝒦 := by
    rw [← hsplit 0 (Nat.zero_le _)]; exact hK.box _ (hK'.low (Nat.zero_le _)) _ (hK'.high 0)
  have hlo : ∀ k ∈ Finset.range n, partitionValue W (reduceCoords k E) ∈ 𝒦 := fun k hk => hK'.low
      (Finset.mem_range.1 hk).le
  have hhi : ∀ k ∈ Finset.range n, partitionValue W (highDigits k E) ∈ 𝒦 := fun k _ => hK'.high k
  have hx : familyResidueSum W n E ∈ 𝒦 := hFromE ▸ hK.finsetBoxSum_mem hlo
  have hxc : (coneSum (Finset.range n) fun k => partitionValue W (highDigits k E)) ∈ 𝒦 := hK.finsetBoxSum_mem hhi
  have hon : ∀ z ∈ 𝒦, B.On2 z := fun z hz => Invariant2.on (hKN z hz).2 (le_of_eq hB.symm)
  have htop : SignedDigitExpansion.top W B = partitionValue W fun ω α => E α ω := SignedDigitExpansion.Is.top hB
  have hsum : familyResidueSum W n E ⊞₂ (coneSum (Finset.range n) fun k => partitionValue W (highDigits k E)) = (n : NNReal) •
      SignedDigitExpansion.top W B := by
    rw [htop]
    refine hK.ext (hK.box _ hx _ hxc) (hK.smul _ _ hPartitionMem) fun z hz => ?_
    rw [hK.add _ hx _ hxc _ hz, hFromE, hK.sum_inner_le_inner_finset_box_sum hz hlo, hK.sum_inner_le_inner_finset_box_sum hz hhi,
      ← Finset.sum_add_distrib, inner_smul_right2,
      Finset.sum_congr rfl fun k hk => (hK.add _ (hlo k hk) _ (hhi k hk) _ hz).symm]
    rw [Finset.sum_congr rfl fun k hk => by rw [hsplit k (Finset.mem_range.1 hk).le]]
    simp
  obtain ⟨opposite, hN', hAlgebraicCondition, hCancels⟩ := opposite_and_cancels_of_add_eq_smul_top ⟨(hKN _ hxc).1, hon _ hxc⟩ (hon _ hx) hsum
  refine ⟨_, opposite, ⟨(hKN _ hx).1, hon _ hx⟩, ⟨hN', hAlgebraicCondition⟩,
    fun y hy => (cancellation_and_gram_of_adapted opposite ⟨(hKN _ hx).1, hon _ hx⟩ ⟨hN', hAlgebraicCondition⟩ hy).1, fun i hi y hy => ?_⟩
  have hDeterminedBy : determinedBy (fun ω α => slotCompression p i (E α ω)) fun ω α => E α ω := fun ω ω' e => by
    funext α; exact congrArg (slotCompression p i) (congrFun e α)
  have hBOnY : B.On2 y := Invariant2.on hy (by unfold SignedDigitExpansion.refinesBlock; rw [← hB]; exact ker_le_of_refines hDeterminedBy)
  refine hCancels y hBOnY ?_
  have heq : ∀ k ∈ Finset.range n, pairing2 y (SignedDigitExpansion.top W B) = pairing2 y (partitionValue W (reduceCoords k E)) + pairing2 y
      (partitionValue W (highDigits k E)) :=
    fun k hk => by
      have hKLe := (Finset.mem_range.1 hk).le
      rw [htop]
      refine gram_partition_element_add_of_indep (hind k hKLe) (hsplit k hKLe) ?_
      by_cases hik : k ≤ i
      · exact .inr (Invariant2.mono hy fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      · refine .inl (Invariant2.mono hy fun ω ω' e => funext fun α => ?_)
        rw [← digit_reduce (not_le.1 hik) hKLe, show reduce2 p k (E α ω) = _ from congrFun e α,
          digit_reduce (not_le.1 hik) hKLe]
  have h1 := sum_inner_le_inner_finset_box_sum y (Finset.range n) fun k => partitionValue W (reduceCoords k E)
  have h2 := sum_inner_le_inner_finset_box_sum y (Finset.range n) fun k => partitionValue W (highDigits k E)
  rw [hFromE]
  calc ((n : NNReal) : ℝ) * pairing2 y (SignedDigitExpansion.top W B)
      = ∑ k ∈ Finset.range n, (pairing2 y (partitionValue W (reduceCoords k E)) + pairing2 y (partitionValue W (highDigits k E))) := by
        rw [← Finset.sum_congr rfl heq]; simp
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

theorem chart2 {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0)
        (hγ : ∀ α i, isAdmissibleWeight p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, Invariant2 (ratio_scalar_descends (g α) E) (x α))
    (h : ∀ α, ControlledApprox (prefixPartitionSum W (n + 1) (ratio_scalar_descends (g α) E)) (x α) (digitWeightedSum D (n + 1) (γ α) (ratio_scalar_descends (g α) E)))
        (hp : 3 ≤ p) :
    ControlledApprox (familyResidueSum W (n + 1) E) (coneSum Finset.univ x) (coneSum Finset.univ fun α =>
      coneSum (Finset.range (n + 1)) fun i => D.digitCone (γ α i) (digitLinearCombination i (g α) E)) := by
  have key := controlled_approx_digitwise_matrix_sum (D := D) hE hg hγ hx h hp
  convert key using 2
  funext α
  rw [digitWeightedSum]
  exact finsetBoxSum_congr fun i hi => by rw [slot_compression_digitwise_linear_combination _ _ (Finset.mem_range.1 hi)]

theorem controlled_approx_iff_subfamily {n : ℕ} {E : σ → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : Invariant2 (fun ω β => E (i β) ω) x) (hy : Invariant2 (fun ω β => E (i β) ω) y) :
    ControlledApprox (familyResidueSum W n E) x y ↔ ControlledApprox (familyResidueSum W n (E ∘ i)) x y := by
  show asymptoticDist _ x y = 0 ↔ asymptoticDist _ x y = 0
  rw [asymptotic_dist_eq_subfamily hE i hx hy]

theorem fibre_interp_shifted_step_approx_and_polar (h : WindowBounds p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : isAdmissibleWeight p γ)
    {q y : DigitFamily W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (hNondegBound : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (q L) (degree4 D η l j ϱ γ L))
    (ny : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (y L) (degree4 D η l j ϱ 0 L))
        {E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1))}
    (hE : Uniform2 (pair2 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    norm2 (fibreInterp p C (component2 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * logWindowWidth η) + ∫ μ, (exists_integrand_fibre_interp_norm_sq C).choose μ (γ μ) ∂logMeasure p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * logWindowWidth η) + ∫ μ, (exists_integrand_fibre_interp_norm_sq C).choose μ (γ μ) ∂logMeasure p ≤
        norm2 (fibreInterp p C (component2 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      ControlledApprox (familyResidueSum W (j + 1) ![E₁, E₂]) (fibreInterp p C (component2 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • pairWindowDigitSum D η l j E₁ E₂ ⊞₂ splitWindowFibreInterp D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, InFixedPolar (fibreInterp p C (component2 q y E₁ E₂) s ⊞₂ t • familyResidueSum W (j + 1) ![E₁, E₂])) :=
  fibre_interp_controlled_approx_and_polar hE h hγ hq hy hNondegBound ny C s

private theorem eq_of_norm_le_and_norm_sq_le_gram {x y : W.M.F} (h : norm2 x ≤ norm2 y)
    (h' : norm2 y ^ 2 ≤ pairing2 x y) : x = y := by
  have hx : 0 ≤ norm2 x := dist_nonneg
  have hd : dist x y ^ 2 ≤ 0 := by simp only [pairing2] at h'; nlinarith
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

private theorem eqv_smul2 {j : ℕ} {G : DigitFamily W j} (hG : Eqv G) (t : ℝ≥0) : Eqv fun L => t • G L :=
  fun g L hL => by rw [smul_comm, hG g L hL]

theorem Good.meet_smul_eq_smul (h : WindowBounds p η l) {j : ℕ} {G : DigitFamily W j} (hG : Good D η l j G)
    {c ϱ : ℝ≥0} (hGammaLe10 : c ≤ ϱ)
    {E : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 E) : meet2 W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', hEPrimeNondeg, hI⟩ := exists_nondegenerate_indep (ZMod (p ^ j)) hE.1
  have hP : Uniform2 (pair2 E E') := nondegenerate_pair_iff.mpr ⟨hE, hEPrimeNondeg, hI.symm⟩
  rw [projected_shift_eq_of_pair (eqv_smul2 hG.symmetric2.eqv ϱ) c hP]
  obtain ⟨-, -, hI⟩ := nondegenerate_pair_iff.mp hP
  have hK := stabilizer_fixed_closed_subcone (X := W.M.F) E
  have hpr := subcone_projection_estimates hK.1 hK.2 (ϱ • G E' ⊞₂ c • partitionValue W fun ω => E ω + E' ω)
  cases j with
  | zero =>
    have hz : ∀ {L : SampleDomain → ZMod (p ^ 0)}, Uniform2 L → G L = 0 := fun hL => by
      have h := Good.norm_sq_eq_weighted_step_sum h hG hL
      rw [Nat.cast_zero, zero_mul] at h
      exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have hA : (fun ω => E ω + E' ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ =>
        Subsingleton.elim _ _
    rw [hA, partitionElement_const, hz hE, hz hEPrimeNondeg, MetricCone.smul_zero2, MetricCone.smul_zero2, box_zero]
    have h2 := (subcone_projection_estimates hK.1 hK.2 0).2.1
    rw [gram_zero_left4] at h2
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2.symm)
  | succ n =>
  set A : SampleDomain → ZMod (p ^ (n + 1)) := fun ω => E ω + E' ω with hA
  have hIndepAE : Indep A E := (Indep.shearMatrix hEPrimeNondeg hI.symm fun a => Equiv.addLeft a).2
  have hIndepAEPrime : Indep A E' := (Indep.shearMatrix hE hI fun a => Equiv.addRight a).2
  have hANondeg : Uniform2 A := (Indep.shearMatrix hE hI fun a => Equiv.addRight a).1
  have hfix : ∀ {Γ : Type} (Z : SampleDomain → Γ), _ := fun {Γ} Z => (stabilizer_fixed_closed_subcone (X := W.M.F) Z).1
  have hGFixed : ∀ {L : SampleDomain → ZMod (p ^ (n + 1))}, Uniform2 L → Invariant2 L (G L) := fun hL =>
      Eqv.perm_apply_eq_of_fixes_torsion hG.symmetric2.eqv hL
  have hGInFixedPolar : ∀ {L : SampleDomain → ZMod (p ^ (n + 1))}, Uniform2 L → InFixedPolar (G L) := fun hL => hG.symmetric2.outputNode _ hL
  have hSmulPartFixed : Invariant2 A (c • partitionValue W A) := (hfix A).smul c _ (partitionElement_fixedByStabilizer hANondeg.1)
  have hu : Invariant2 E (c • G E) := (hfix E).smul c _ (hGFixed hE)
  set z := ϱ • G E' ⊞₂ c • partitionValue W A with hz
  show proj {y | Invariant2 E y} z = c • G E
  set m := proj {y : W.M.F | Invariant2 E y} z
  have hnm : norm2 m ^ 2 ≤ norm2 (c • G E) * norm2 m := by
    rw [← hpr.2.1, hz, box_comm]; exact Good.gram_partition_add_growth_le hP h hG hGammaLe10 hpr.1
  have h1 : norm2 m ≤ norm2 (c • G E) := by
    by_contra hlt
    have h0 : 0 ≤ norm2 (c • G E) := dist_nonneg
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) (h0.trans_lt (not_le.1 hlt))]
  have hX : ϱ • G E' = (ϱ - c) • G E' ⊞₂ c • G E' := by rw [smul_box_smul_same, tsub_add_cancel_of_le hGammaLe10]
  have hSumInFixedPolar : InFixedPolar ((ϱ - c) • G E' ⊞₂ c • G E') := by rw [← hX]; exact InFixedPolar.smul (hGInFixedPolar hEPrimeNondeg) ϱ
  have hPolarSplit := (indep_product_formulas hIndepAEPrime.symm (InFixedPolar.smul (hGInFixedPolar hEPrimeNondeg) (ϱ - c)) (InFixedPolar.smul (hGInFixedPolar hEPrimeNondeg) c) hSumInFixedPolar
    ((hfix E').smul _ _ (hGFixed hEPrimeNondeg)) ((hfix E').smul _ _ (hGFixed hEPrimeNondeg)) (hfix A).zero hSmulPartFixed).2.2
  rw [box_zero, box_comm 0, box_zero] at hPolarSplit
  have hneg : (fun ω => E ω + -A ω) = fun ω =>
      (((-1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E' ω) := by
    funext ω; simp only [hA, Units.val_neg, Units.val_one]; ring
  have hshift := shift_eq_of_le_partition (eqv_smul2 hG.symmetric2.eqv c) (Le.smul (Good.le_partition_element_bound h hG) c) hE
      hIndepAE.symm fun a => -a
  beta_reduce at hshift
  rw [hneg, hG.unit _ E' hEPrimeNondeg] at hshift
  have hzeq : z = (ϱ - c) • G E' ⊞₂ (c • G E ⊞₂ c • partitionValue W A) := by rw [hz, hX, ← hPolarSplit, hshift]
  have hGramGEPrimeZero : pairing2 (c • G E) ((ϱ - c) • G E') = 0 := gram_eq_zero_of_indep hI (InFixedPolar.smul (hGInFixedPolar hE) c) hu
      ((hfix E').smul _ _ (hGFixed hEPrimeNondeg))
  have hGramPartZero : pairing2 (c • G E) (c • partitionValue W A) = 0 := gram_eq_zero_of_indep hIndepAE.symm (InFixedPolar.smul (hGInFixedPolar hE) c) hu hSmulPartFixed
  have hNormSqLeGram : norm2 (c • G E) ^ 2 ≤ pairing2 (c • G E) z := by
    rw [hzeq]
    have e1 := inner_box_left_of_compatible (c • G E) ((ϱ - c) • G E') (c • G E ⊞₂ c • partitionValue W A)
    have e2 := inner_box_left_of_compatible (c • G E) (c • G E) (c • partitionValue W A)
    have hSmulGEBound := inner_self (c • G E)
    linarith
  exact eq_of_norm_le_and_norm_sq_le_gram h1 ((hNormSqLeGram.trans_eq (inner_comm _ _)).trans (hpr.2.2.1 _ hu))

theorem Good.stabilizer_proj_shift_eq_smul_prepend_digit (h : WindowBounds p η l) {j : ℕ} {G : DigitFamily W j} (hG : Good D η l j G)
    {c ϱ : ℝ≥0} (hGammaLe10 : c ≤ ϱ)
    {E : SampleDomain → ZMod (p ^ (j + 1))} {E' : SampleDomain → ZMod (p ^ j)} (hE : Uniform2 (pair2 E E')) :
    stabilizerProj E (c • partitionValue W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • prependDigit G E := by
  obtain ⟨hFstNondeg, hSndNondeg, hI⟩ := nondegenerate_pair_iff.1 hE
  have hS : Uniform2 (pair2 (slotCompression p 0 ∘ E) (down3 p j ∘ E)) :=
    hFstNondeg.comp (uniform_fibers_equiv (Equiv.ofBijective _ (digit_zero_down_bijective j)))
  obtain ⟨v₀, v₁, hSIndep⟩ := nondegenerate_pair_iff.1 hS
  have hEDeterminedByPair : determinedBy E (pair2 (slotCompression p 0 ∘ E) (down3 p j ∘ E)) := fun _ _ e => (digit_zero_down_bijective j).1 e
  have hPairDependsOnE : determinedBy (pair2 (slotCompression p 0 ∘ E) (down3 p j ∘ E)) E := fun _ _ e => by simp [e]
  have iA : Indep (slotCompression p 0 ∘ E) (pair2 E' (down3 p j ∘ E)) :=
    ((hI.symm.mono (fun _ _ e => e) hPairDependsOnE).box_assoc2 hSIndep).2
  have hIndepDownEPrime : Indep (down3 p j ∘ E) E' := hI.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hU := (hIndepDownEPrime.shearMatrix v₁ fun a => Equiv.addRight a).1
  change Uniform2 fun ω => (down3 p j ∘ E) ω + E' ω at hU
  have lo : determinedBy (fun ω => (down3 p j ∘ E) ω + E' ω) (pair2 E' (down3 p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have hF : partitionValue W (fun ω => E ω + up p j (E' ω)) = partitionValue W (slotCompression p 0 ∘ E) ⊞₂ partitionValue W fun ω => (down3 p j ∘ E)
      ω + E' ω := by
    rw [← (partitionElement_pair_of_indep (iA.mono (fun _ _ e => e) lo)).1]
    refine partitionElement_eq_of_refines (fun ω ω' e => (digit_zero_down_bijective j).1 ?_) fun ω ω' e => ?_
    · simp only [down_and_digit_zero_add_up]; exact e
    · have := congrArg (fun a => (slotCompression p 0 a, down3 p j a)) e
      simp only [down_and_digit_zero_add_up] at this; exact this
  have hSmulVZero := (polar_partitionElement (W := W) v₀.1).smul c
  have hPartVZeroFixed := (stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer (W := W) v₀.1)
  have hPartUFixed := (stabilizer_fixed_closed_subcone _).1.smul c _ ((partitionElement_fixedByStabilizer (W := W) hU.1).mono lo)
  have hPairFixed := (stabilizer_fixed_closed_subcone (pair2 E' (down3 p j ∘ E))).1.smul ϱ _
      ((hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hSndNondeg).mono fun _ _ => congrArg Prod.fst)
  rw [hF, smul_box, ← (dist_box_and_assoc_of_indep iA hSmulVZero hPartVZeroFixed hPartUFixed hPairFixed).2, stabilizer_proj_eq_of_mutual_dep hEDeterminedByPair hPairDependsOnE,
    pair_proj_box_of_indep iA (fun _ _ => congrArg Prod.snd) hSmulVZero hPartVZeroFixed ((stabilizer_fixed_closed_subcone _).1.box _ hPartUFixed _ hPairFixed),
        box_comm _ (ϱ • _),
    ← projected_shift_eq_of_pair (eqv_smul2 hG.symmetric2.eqv ϱ) c (nondegenerate_pair_iff.2 ⟨v₁, hSndNondeg, hIndepDownEPrime⟩), hG.meet_smul_eq_smul h hGammaLe10 v₁,
    prependDigit, smul_box]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
