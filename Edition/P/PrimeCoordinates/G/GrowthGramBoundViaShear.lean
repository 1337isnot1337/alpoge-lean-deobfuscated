/- Reading edition
Under W.IsDense, Uniform2 (pair2 E E'), WindowParams, Good, c ≤ ϱ, and Invariant2 E
x, proves pairing2 (c•partitionValue W (E+E') ⊞₂ ϱ•G E') x ≤ norm2 (c•G E) * norm2 x
via window-complement digit splitting, unit shear, and orthogonal distance limits.
-/

module

public import P.PrimeCoordinates.S.ShearCombinationsOfDigitPairs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

private theorem dist_box_sq_of_orth {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {n n' a b : X} (h : n ⊞₂ n' = 0)
    (ha : MetricCone.PairingSumZero n n' a) (hb : MetricCone.PairingSumZero n n' b) :
    dist (a ⊞₂ n) b ^ 2 = dist a b ^ 2 + norm2 n ^ 2 + 2 * (pairing2 n a - pairing2 n b) := by
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, inner_comm _ b, MetricCone.PairingSumZero.inner_box_right_of_pairingSumZero h ha hb, inner_comm b a, inner_comm n, inner_comm n]
  ring

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {η l : ℝ}

private theorem window_admissible_const (η l : ℝ) (_ : ℕ) : isAdmissibleWeight p (windowIndicator η l) := window_indicator_admissible η l
private theorem complement_admissible_const (η l : ℝ) (_ : ℕ) : isAdmissibleWeight p (1 - windowIndicator η l) := (isAdmissibleWeight.const 1).sub2 (window_indicator_admissible (p := p) η l).1

private theorem complement_add_window {j : ℕ} {L : SampleDomain → ZMod (p ^ j)} (hL : Uniform2 L) :
    complementDigitSum D η l j L ⊞₂ windowDigitSum D η l j L = partitionValue W L ∧ pairing2 (complementDigitSum D η l j L) (windowDigitSum D η l j L) = 0 := by
  have cases : ∀ μ, windowIndicator η l μ = 0 ∨ windowIndicator η l μ = 1 := fun μ => by by_cases h : μ ∈ scaleWindow η l <;> simp [windowIndicator, h]
  obtain ⟨add, -, prod⟩ := weighted_digit_sum_linear_and_gram (D := D) (complement_admissible_const η l) (window_admissible_const η l) 0 hL
  refine ⟨add.symm.trans ?_, prod.trans (Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_))⟩
  · rw [← weighted_digit_sum_one (D := D) hL]
    refine congrArg (weightedDigitConeSum D j · L) (funext fun _ => funext fun μ => ?_)
    rcases cases μ with e | e <;> simp [e]
  · rcases cases μ with e | e <;> simp [e]

variable {n : ℕ} {E E' : SampleDomain → ZMod (p ^ (n + 1))} (hE : Uniform2 (pair2 E E'))
private def shearOne (E E' : SampleDomain → ZMod (p ^ (n + 1))) : SampleDomain → ZMod (p ^ (n + 1)) := shearCombination E E' (1 : ZMod p)

omit [W.IsDense] in
private theorem shearOne_comm (E E' : SampleDomain → ZMod (p ^ (n + 1))) : shearOne E E' = shearOne E' E := by
  refine funext fun ω => (digits_bijective _).1 (funext fun i => ?_)
  refine (congrFun (digit_shearCombination E E' _ i.2) ω).trans (.trans ?_ (congrFun (digit_shearCombination E' E _ i.2) ω).symm)
  simp [projectiveForm, add_comm]

include hE
omit [W.IsDense] in
private theorem nondegenerate_shearOne_pairs : Uniform2 (pair2 (shearOne E E') E') ∧ Uniform2 (pair2 (shearOne E E') E) := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  exact ⟨nondegenerate_shear_pair _ hE, shearOne_comm E E' ▸ nondegenerate_shear_pair _ (uniform_pair_iff.2 ⟨h₂, h₁, ind.symm⟩)⟩

private theorem prefixSum_shearOne : familyPrefixPartitionSum W _ ![E, E'] = familyPrefixPartitionSum W _ ![shearOne E E', E] := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  rw [shearOne_comm]
  refine .trans ?_ ((same_residue_partitions_shear E' E (1 : ZMod p)).family_residue_sum_eq (nondegenerate_fin_two_iff_pair.2 (uniform_pair_iff.2 ⟨h₂, h₁, ind.symm⟩))).symm
  rw [familyPrefixPartitionSum, familyPrefixPartitionSum, cone_sum_fin_two, cone_sum_fin_two, box_comm]
  rfl

private theorem exists_window_opposite {𝒦 : Set W.M.F} (hClosed16 : DigitFlatSubcone D ![E, E'] 𝒦) : ∃ Y', windowDigitSum D η l _ E' ⊞₂ Y' = 0 ∧
    (∀ x, Invariant2 E x → MetricCone.PairingSumZero (windowDigitSum D η l _ E') Y' x) ∧ (∀ x ∈ 𝒦, MetricCone.PairingSumZero (windowDigitSum D η l _ E') Y' x) ∧
    MetricCone.PairingSumZero (windowDigitSum D η l _ E') Y' (complementDigitSum D η l _ (shearOne E E')) := by
  obtain ⟨T, -, ind⟩ := exists_uniform_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := uniform_pair_iff.1 (nondegenerate_shearOne_pairs hE).1
  have h₃₁ := (uniform_pair_iff.1 (nondegenerate_shearOne_pairs hE).2).2.2
  have hSymm : EquivariantPolarFamily (windowDigitSum D η l (n + 1)) := weighted_digit_sum_symmetric (window_admissible_const η l)
  have hSymm5 : EquivariantPolarFamily (complementDigitSum D η l (n + 1)) := weighted_digit_sum_symmetric (complement_admissible_const η l)
  have ker : ∀ ω ω', pair2 E E' ω = pair2 E E' ω' ↔ pair2 (shearOne E E') E' ω = pair2 (shearOne E E') E' ω' := fun ω ω' => by
    have := (same_residue_partitions_shear E E' (1 : ZMod p)).same_fibers ω ω'
    simp only [funext_iff, Fin.forall_fin_two] at this
    rw [Prod.ext_iff, Prod.ext_iff]
    exact this
  have on : ∀ z ∈ 𝒦, InFixedPolar z ∧ B.On2 z := fun z hz => ⟨hClosed16.inFixedPolar z hz, ((hClosed16.fix z hz).mono (Z' := pair2 E E')
    fun ω ω' e => funext (Fin.forall_fin_two.2 ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)).on hB.ge⟩
  have hMem28 : windowDigitSum D η l _ E ∈ 𝒦 ∧ windowDigitSum D η l _ E' ∈ 𝒦 := ⟨hClosed16.weightedDigitConeSum (window_admissible_const η l) 0, hClosed16.weightedDigitConeSum (window_admissible_const η l) 1⟩
  have hInCone : complementDigitSum D η l _ E ∈ 𝒦 ∧ complementDigitSum D η l _ E' ∈ 𝒦 := ⟨hClosed16.weightedDigitConeSum (complement_admissible_const η l) 0, hClosed16.weightedDigitConeSum (complement_admissible_const η l) 1⟩
  have mF : partitionValue W E ∈ 𝒦 := (complement_add_window (D := D) (η := η) (l := l) h₁).1 ▸ hClosed16.flat.box _ hInCone.1 _ hMem28.1
  have hFlatBox2 := hClosed16.flat.box _ mF _ hInCone.2
  have sum : windowDigitSum D η l _ E' ⊞₂ (partitionValue W E ⊞₂ complementDigitSum D η l _ E') = B.top W := by
    rw [box_comm, hClosed16.flat.box_assoc2 mF hInCone.2 hMem28.2, (complement_add_window h₂).1, hB.top, (partitionElement_pair_of_indep h₁₂).1]
  obtain ⟨hOpp, -, -, hBoxConclusion⟩ := opposite_of_box_eq_top (on _ hMem28.2) (on _ hFlatBox2) sum
  simp only [hOpp.compatible_iff_inner_add_eq_zero] at hBoxConclusion
  refine ⟨_, hOpp, fun x hx => (hBoxConclusion x ((hx.mono fun _ _ => congrArg Prod.fst).on hB.ge)).2 ?_,
    fun x hx => (hBoxConclusion x (on x hx).2).2 ?_, (hBoxConclusion _ (((hSymm5.eqv.invariant_of_uniform h₃).mono fun ω ω' e =>
      congrArg Prod.fst ((ker ω ω').1 e)).on hB.ge)).2 ?_⟩
  · have := inner_add_le_inner_box x (partitionValue W E) (complementDigitSum D η l _ E')
    rw [inner_comm x (complementDigitSum ..), gram_eq_zero_of_indep h₁₂.symm (hSymm5.inFixedPolar _ h₂) (hSymm5.eqv.invariant_of_uniform h₂) hx] at this
    rw [hB.top, (gram_pair_of_indep_fixed h₁₂ hx).1, inner_comm x (windowDigitSum ..), gram_eq_zero_of_indep h₁₂.symm (hSymm.inFixedPolar _ h₂) (hSymm.eqv.invariant_of_uniform h₂) hx]
    linarith
  · rw [← sum, hClosed16.flat.add _ hMem28.2 _ hFlatBox2 _ hx]
  ·
    obtain ⟨flatSubcone, h'⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_shearOne_pairs hE).1)
    have hComplementPairingZero : ∀ {Z : SampleDomain → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep (shearOne E E') Z → Invariant2 Z y →
        pairing2 (complementDigitSum D η l _ (shearOne E E')) y = 0 := fun h => gram_eq_zero_of_indep h (hSymm5.inFixedPolar _ h₃) (hSymm5.eqv.invariant_of_uniform h₃)
    have hComplementShearBox : complementDigitSum D η l _ (shearOne E E') ⊞₂ complementDigitSum D η l _ E' = complementDigitSum D η l _ E ⊞₂ complementDigitSum D η l _ E' := by
      rw [complementDigitSum, shearOne]
      exact digitSum_shear_box _ hE (complement_admissible_const η l)
    have e₁ : pairing2 (complementDigitSum D η l _ (shearOne E E')) (B.top W) = norm2 (complementDigitSum D η l _ (shearOne E E')) ^ 2 := by
      have hComplementMemFlat : complementDigitSum D η l _ (shearOne E E') ∈ flatSubcone := h'.weightedDigitConeSum (complement_admissible_const η l) 0
      have mY' : windowDigitSum D η l _ (shearOne E E') ∈ flatSubcone := h'.weightedDigitConeSum (window_admissible_const η l) 0
      have top : B.top W = partitionValue W (pair2 (shearOne E E') E') :=
        hB.top.trans (partitionElement_eq_of_refines (fun ω ω' => (ker ω ω').2) fun ω ω' => (ker ω ω').1)
      rw [top, (gram_pair_of_indep_fixed h₃₂ (hSymm5.eqv.invariant_of_uniform h₃)).1,
        ← (complement_add_window (D := D) (η := η) (l := l) h₃).1, h'.flat.add _ hComplementMemFlat _ mY' _ hComplementMemFlat, inner_self,
        (complement_add_window h₃).2, add_zero]
    have e₂ := inner_add_le_inner_box (complementDigitSum D η l _ (shearOne E E')) (windowDigitSum D η l _ E) (complementDigitSum D η l _ (shearOne E E') ⊞₂ complementDigitSum D η l _ E')
    have e₃ := inner_add_le_inner_box (complementDigitSum D η l _ (shearOne E E')) (complementDigitSum D η l _ (shearOne E E')) (complementDigitSum D η l _ E')
    rw [inner_self, hComplementPairingZero h₃₂ (hSymm5.eqv.invariant_of_uniform h₂)] at e₃
    rw [hComplementPairingZero h₃₁ (hSymm.eqv.invariant_of_uniform h₁)] at e₂
    rw [e₁, hComplementPairingZero h₃₂ (hSymm.eqv.invariant_of_uniform h₂), ← (complement_add_window (D := D) (η := η) (l := l) h₁).1, box_comm (complementDigitSum D η l _ E),
      hClosed16.flat.box_assoc2 hMem28.1 hInCone.1 hInCone.2, ← hComplementShearBox]
    linarith

private theorem dist_sq_lower_bound (c ϱ t : ℝ≥0) {x : W.M.F} (hx : Invariant2 E x) :
    (norm2 (c • windowDigitSum D η l _ E) - norm2 x) ^ 2 + norm2 (c • complementDigitSum D η l _ (shearOne E E')) ^ 2 + norm2 (ϱ • windowDigitSum D η l _ E') ^ 2 ≤
      dist ((c • complementDigitSum D η l _ (shearOne E E') ⊞₂ (c • windowDigitSum D η l _ E ⊞₂ ϱ • windowDigitSum D η l _ E')) ⊞₂ t • familyPrefixPartitionSum W _ ![E, E'])
        (x ⊞₂ t • familyPrefixPartitionSum W _ ![E, E']) ^ 2 := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  obtain ⟨h₃, -, h₃₂⟩ := uniform_pair_iff.1 (nondegenerate_shearOne_pairs hE).1
  have h₃₁ := (uniform_pair_iff.1 (nondegenerate_shearOne_pairs hE).2).2.2
  have hSymm : EquivariantPolarFamily (windowDigitSum D η l (n + 1)) := weighted_digit_sum_symmetric (window_admissible_const η l)
  have hSymm5 : EquivariantPolarFamily (complementDigitSum D η l (n + 1)) := weighted_digit_sum_symmetric (complement_admissible_const η l)
  obtain ⟨𝒦, hClosed16⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 hE)
  obtain ⟨Y', hOpp, hLiftFixed, hOrthLift, hOrthComplement⟩ := exists_window_opposite (η := η) (l := l) hE hClosed16
  have hOpp := smul_box_eq_zero hOpp ϱ
  have hScaledOrthComplement := (hOrthComplement.smul c).smul_left2 ϱ
  have hScaledLiftFixed := ((hLiftFixed _ (hSymm.eqv.invariant_of_uniform h₁)).smul c).smul_left2 ϱ
  have hScaledOrthLift := ((hOrthLift _ hClosed16.family_residue_sum_mem).smul t).smul_left2 ϱ
  have hLiftFixedSmulLeft := (hLiftFixed x hx).smul_left2 ϱ
  have hLiftBox := hScaledOrthComplement.box hOpp hScaledLiftFixed
  have hWindowPairingZero : ∀ {Z : SampleDomain → ZMod (p ^ (n + 1))} {y : W.M.F}, Indep Z E' → Invariant2 Z y → pairing2 (ϱ • windowDigitSum D η l _ E') y = 0 :=
    fun h hy => by rw [inner_smul_left2, gram_eq_zero_of_indep h.symm (hSymm.inFixedPolar _ h₂) (hSymm.eqv.invariant_of_uniform h₂) hy, mul_zero]
  have hSmulFixedRight := (stabilizer_fixed_closed_subcone _).1.smul c _ (hSymm5.eqv.invariant_of_uniform h₃)
  have hSmulFixedLeft := (stabilizer_fixed_closed_subcone _).1.smul c _ (hSymm.eqv.invariant_of_uniform h₁)
  rw [← MetricCone.PairingSumZero.box_assoc2 hOpp hScaledOrthComplement hScaledLiftFixed, box_comm _ (t • _), ← MetricCone.PairingSumZero.box_assoc2 hOpp hScaledOrthLift hLiftBox, box_comm (t • _),
    dist_box_sq_of_orth hOpp (hLiftBox.box hOpp hScaledOrthLift) (hLiftFixedSmulLeft.box hOpp hScaledOrthLift), hLiftBox.inner_box_of_compatible hOpp hScaledOrthLift, hLiftFixedSmulLeft.inner_box_of_compatible hOpp hScaledOrthLift,
    hScaledOrthComplement.inner_box_of_compatible hOpp hScaledLiftFixed, hWindowPairingZero h₃₂ hSmulFixedRight, hWindowPairingZero h₁₂ hSmulFixedLeft, hWindowPairingZero h₁₂ hx, add_zero, sub_self, mul_zero, add_zero,
    add_le_add_iff_right]
  obtain ⟨flatSubcone, h'⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_shearOne_pairs hE).2)
  have hInCone : c • complementDigitSum D η l _ (shearOne E E') ∈ flatSubcone := h'.flat.smul c _ (h'.weightedDigitConeSum (complement_admissible_const η l) 0)
  have hMem28 : c • windowDigitSum D η l _ E ∈ flatSubcone := h'.flat.smul c _ (h'.weightedDigitConeSum (window_admissible_const η l) 1)
  have mQ : t • prefixPartitionSum W _ (shearOne E E') ∈ flatSubcone := h'.flat.smul t _ (h'.residue_partition_sum_mem 0)
  have hSmulMemFlat : t • prefixPartitionSum W _ E ∈ flatSubcone := h'.flat.smul t _ (h'.residue_partition_sum_mem 1)
  have hSmulPrefixFixedRight := (stabilizer_fixed_closed_subcone _).1.smul t _ (prefix_sum_fixed_polar_and_stabilized (W := W) h₃).2
  have hSmulPrefixFixedLeft := (stabilizer_fixed_closed_subcone _).1.smul t _ (prefix_sum_fixed_polar_and_stabilized (W := W) h₁).2
  have split : t • familyPrefixPartitionSum W _ ![E, E'] = t • prefixPartitionSum W _ (shearOne E E') ⊞₂ t • prefixPartitionSum W _ E := by
    rw [prefixSum_shearOne hE, familyPrefixPartitionSum, cone_sum_fin_two, smul_box]
    rfl
  have hFlatBox := h'.flat.box _ hInCone _ mQ
  rw [split, h'.flat.box_box_comm2 hInCone hMem28 mQ hSmulMemFlat, box_comm x, ← (dist_box_and_assoc_of_indep h₃₁ (h'.inFixedPolar _ mQ) hSmulPrefixFixedRight hSmulPrefixFixedLeft hx).2,
    (indep_product_formulas h₃₁ (h'.inFixedPolar _ hFlatBox) (h'.inFixedPolar _ mQ) (h'.inFixedPolar _ (h'.flat.box _ hFlatBox _ mQ)) ((stabilizer_fixed_closed_subcone _).1.box _ hSmulFixedRight _ hSmulPrefixFixedRight) hSmulPrefixFixedRight
      ((stabilizer_fixed_closed_subcone _).1.box _ hSmulFixedLeft _ hSmulPrefixFixedLeft) ((stabilizer_fixed_closed_subcone _).1.box _ hSmulPrefixFixedLeft _ hx)).1, box_comm (c • complementDigitSum ..), dist_comm,
    dist_self_box, add_comm, add_le_add_iff_left, box_comm, ← dist_self_box (t • prefixPartitionSum W _ E) x,
    ← dist_self_box (t • prefixPartitionSum W _ E) (c • windowDigitSum ..), dist_comm (t • _), dist_comm (t • _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_dist_sub_le _ _ _) 2

variable (h : WindowParams p η l) {G : LevelFunction W (n + 1)} (hG : Good D η l (n + 1) G) {c ϱ : ℝ≥0} (hcLeRho : c ≤ ϱ)
include h hG hcLeRho
private theorem controlled_shear_combination : ControlledApprox (familyPrefixPartitionSum W _ ![E, E']) (c • partitionValue W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E')
    (c • complementDigitSum D η l _ (shearOne E E') ⊞₂ (c • windowDigitSum D η l _ E ⊞₂ ϱ • windowDigitSum D η l _ E')) := by
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 (nondegenerate_shearOne_pairs hE).1).1
  have line : projectiveForm (p := p) E E' (1 : ZMod p) = fun ω => E ω + E' ω := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    simp [projectiveForm, ZMod.val_one]
  have hL : Uniform2 fun ω => E ω + E' ω := line ▸ (uniform_pair_iff.1 (nondegenerate_shear (p := p) hE (1 : ZMod p)).1).1
  have one : ∀ _ : ℕ, isAdmissibleWeight p 1 := fun _ => isAdmissibleWeight.const 1
  have hConstantDigitSum : ∀ L, Uniform2 L → weightedDigitConeSum D (n + 1) (c • fun _ => 1) L = c • partitionValue W L := fun L hL => by
    rw [(weighted_digit_sum_linear_and_gram one one c hL).2.1, weighted_digit_sum_one hL]
  have hScaledWindowDigitSum : weightedDigitConeSum D (n + 1) (ϱ • fun _ => windowIndicator η l) E' = ϱ • windowDigitSum D η l _ E' :=
    (weighted_digit_sum_linear_and_gram (window_admissible_const η l) (window_admissible_const η l) ϱ h₂).2.1
  have smul : ∀ (a : ℝ≥0) {γ}, isAdmissibleWeight p γ → ∀ i, isAdmissibleWeight p ((a • fun _ : ℕ => γ) i) := fun a _ hγ _ => hγ.smul a
  have hp : 3 ≤ p := le_trans (by norm_num) h.seven_le_p
  have hDigitSumComparison := fun x y => controlled_box_shear (D := D) (1 : ZMod p) hE hp (smul c (one 0)) (smul ϱ (window_admissible_const η l 0))
    (x := x) (y := y)
  specialize hDigitSumComparison (c • partitionValue W fun ω => E ω + E' ω) (ϱ • G E')
  rw [line, show projectiveCompanion (p := p) E E' (1 : ZMod p) = E' from rfl, hConstantDigitSum _ hL, hScaledWindowDigitSum, ← shearOne, hConstantDigitSum _ h₃] at hDigitSumComparison
  have controlled_approx := hDigitSumComparison ((stabilizer_fixed_closed_subcone _).1.smul c _ (partitionElement_fixedByStabilizer hL.1)) ((stabilizer_fixed_closed_subcone _).1.smul ϱ _ (hG.symmetric2.eqv.invariant_of_uniform h₂))
    (ControlledApprox.refl2 _ _) ((hG.controlled_approx E' h₂).smul ϱ)
  obtain ⟨𝒦, hClosed16⟩ := exists_digit_flat_subcone D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_shearOne_pairs hE).1)
  have hMem28 : windowDigitSum D η l _ (shearOne E E') ∈ 𝒦 ∧ windowDigitSum D η l _ E' ∈ 𝒦 := hClosed16.digitFlat_mem_pair (window_admissible_const η l)
  have hInCone : complementDigitSum D η l _ (shearOne E E') ∈ 𝒦 := (hClosed16.digitFlat_mem_pair (complement_admissible_const η l)).1
  have hWindowShearBox : windowDigitSum D η l _ (shearOne E E') ⊞₂ windowDigitSum D η l _ E' = windowDigitSum D η l _ E ⊞₂ windowDigitSum D η l _ E' := by
    rw [windowDigitSum, shearOne]
    exact digitSum_shear_box _ hE (window_admissible_const η l)
  have flat : c • windowDigitSum D η l _ E ⊞₂ ϱ • windowDigitSum D η l _ E' = c • windowDigitSum D η l _ (shearOne E E') ⊞₂ ϱ • windowDigitSum D η l _ E' := by
    rw [← add_tsub_cancel_of_le hcLeRho, ← box_smul_assoc, ← box_smul_assoc, ← smul_box, ← smul_box, hWindowShearBox]
  rw [flat, ← hClosed16.flat.box_assoc2 (hClosed16.flat.smul c _ hInCone) (hClosed16.flat.smul c _ hMem28.1) (hClosed16.flat.smul ϱ _ hMem28.2), ← smul_box,
    (complement_add_window h₃).1]
  exact controlled_approx

theorem Good.gram_le_norm_mul_norm {x : W.M.F} (hx : Invariant2 E x) :
    pairing2 (c • partitionValue W (fun ω => E ω + E' ω) ⊞₂ ϱ • G E') x ≤ norm2 (c • G E) * norm2 x := by
  obtain ⟨h₁, h₂, h₁₂⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 (nondegenerate_shearOne_pairs hE).1).1
  obtain ⟨hL, ind⟩ := h₁₂.uniform_and_indep_fiberwise_equiv h₁ fun a => Equiv.addRight a
  have hLimitSqBound := ge_of_tendsto' ((tendsto_dist_translates _ _ _).pow 2) fun t => dist_sq_lower_bound (D := D) (η := η) (l := l) hE c ϱ t hx
  rw [← (controlled_shear_combination hE h hG hcLeRho).asymptoticDist_congr_left] at hLimitSqBound
  replace hLimitSqBound := hLimitSqBound.trans (pow_le_pow_left₀ (asymptotic_dist_nonneg _ _ _) (asymptotic_dist_le_dist _ _ _) 2)
  have hWindowNormEq : ∀ L, Uniform2 L → norm2 (windowDigitSum D η l _ L) = norm2 (G E) := fun L hL => by
    rw [← (hG.controlled_approx L hL).measure_norm_pairing_eq.2.1, ← sq_eq_sq₀ (normOf_nonneg _) (normOf_nonneg _), hG.norm_sq_eq_level_mul_windowLogWidth h hL, hG.norm_sq_eq_level_mul_windowLogWidth h h₁]
  have hPartitionNormSqSplit : norm2 (partitionValue W fun ω => E ω + E' ω) ^ 2 = norm2 (complementDigitSum D η l _ (shearOne E E')) ^ 2 + norm2 (G E) ^ 2 := by
    have := normOf_box_sq (complementDigitSum D η l _ (shearOne E E')) (windowDigitSum D η l _ (shearOne E E'))
    rw [(complement_add_window h₃).1, (complement_add_window h₃).2, hWindowNormEq _ h₃, normFromZero_partitionElement_sq h₃.1, h₃.H, mul_zero, add_zero] at this
    exact (normFromZero_partitionElement_sq hL.1).trans (hL.H.trans this)
  have hPartitionGPairingZero : pairing2 (partitionValue W fun ω => E ω + E' ω) (G E') = 0 :=
    gram_eq_zero_of_indep ind (polar_partitionElement hL.1) (partitionElement_fixedByStabilizer hL.1) (hG.symmetric2.eqv.invariant_of_uniform h₂)
  rw [dist_sq_eq_norm_sq_sub_inner, normOf_box_sq, inner_smul_smul, hPartitionGPairingZero] at hLimitSqBound
  simp only [normOf_smul, mul_pow, hPartitionNormSqSplit, hWindowNormEq _ h₁, hWindowNormEq _ h₂, (hG.controlled_approx E' h₂).measure_norm_pairing_eq.2.1] at hLimitSqBound ⊢
  nlinarith

end AuxiliaryTheory.PrimeCoordinates
