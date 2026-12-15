/- Reading edition
Shows group actions preserve distances, involutive swaps transport coordinate dependence,
and the weighted wide preimage of a family keeps polynomial-input bounds with enlarged
parameters, also computing its unselected factor.
-/

module

public import P.Zeta.P.PeakWindowRampProfileDefinitions
public import P.Zeta.S.SquaredDistanceOfDisjointBoxSums
public import P.Zeta.T.TransportOfGeneratedStepsBySwaps
public import P.PrimeCoordinates.R.RenamingSupportsAndConjugationPart2
public import P.PrimeCoordinates.D.DisjointSwapsAndOutputIndependence
public import P.ZeroEstimates.I.IndependentFiltrationBoxSums
public import P.ZeroEstimates.R.RationalApproximationOfBoxSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.WidePreimageInputs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

private theorem dist_smul_eq (g : RenamingGroup) (a b : w.A.M.F) : dist (g • a) (g • b) = dist a b := by
  rw [AuxiliaryTheory.EquivariantModel.smul_eq_actOn, AuxiliaryTheory.EquivariantModel.smul_eq_actOn]
  exact (w.A.toEquivariantModel.isometry_actOn g).dist_eq a b

private theorem dependsOn_rename_of_swap {Δ : Type} {g : RenamingGroup} {I I' : Finset CoordSlot} (hg : isInvolutiveSwap g I I')
    {Z : SampleDomain → Δ} (hDataZ : DependsOn Z (I : Set CoordSlot)) : DependsOn (rename2 g Z) (I' : Set CoordSlot) := by
  obtain ⟨τ, hτ, -, hTauAux, -⟩ := hg
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hτ]
  apply hDataZ
  intro n hn
  rw [Locality.permute_sample_symm_apply, Locality.permute_sample_symm_apply]
  apply hω
  rw [← hTauAux, Finset.coe_image]
  exact Set.mem_image_of_mem _ hn

private theorem fixed_by_stabilizer_first_moment_zero_smul {Γ : Type} {Z : SampleDomain → Γ} {a : w.A.M.F} (h : PrimeCoordinates.Invariant2 Z a ∧ a.mean2 = 0) (c : ℝ≥0) :
    PrimeCoordinates.Invariant2 Z (c • a) ∧ (c • a).mean2 = 0 := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [smul_comm, h.1 g hg]
  · rw [Filtration2.degree_smul, h.2, mul_zero]

private theorem supported_on_first_moment_zero_smul {I : Finset CoordSlot} {a : w.A.M.F} (h : SupportedOn I a ∧ a.mean2 = 0) (c : ℝ≥0) :
    SupportedOn I (c • a) ∧ (c • a).mean2 = 0 :=
  ⟨(supported_on_closed_subcone I).1.smul c a h.1, by rw [Filtration2.degree_smul, h.2, mul_zero]⟩

private theorem exists_rat_approx_stack_smul {Γ : Type} [Fintype Γ] {y : StructuralData w Γ} {R D o : ℝ} (h : HasUniformPathApproximation y R D o) {N : ℕ}
    (hN : 0 < N) (X₀ : SampleDomain → (Fin N → Γ)) (hXZeroNondegenerate : Uniform2 X₀) (c : Fin N → ℝ≥0) (hc : ∀ i, c i ≤ 1) :
    ∃ X : SampleDomain → (Fin N → Γ), Uniform2 X ∧ ∃ u : Fin N → w.A.M.F, (∀ i, IsRat w.d (u i) R D) ∧
      dist (coneSum Finset.univ fun i => c i • u i) ((StructuralData.stack fun i => y.smul (c i)).Y X) ≤ Real.sqrt N * o := by
  have hU := (nondegenerate_family_iff (E := fun i ω => X₀ ω i)).1 hXZeroNondegenerate
  have hX₁ : Uniform2 fun ω => X₀ ω ⟨0, hN⟩ := hU.1 ⟨0, hN⟩
  obtain ⟨u₀, huZero, hd₀⟩ := h _ hX₁
  obtain ⟨I, hI⟩ := huZero.fin.exists_on
  obtain ⟨I₂, hI₂⟩ := hX₁.1
  obtain ⟨σ, J, hσ, -, hJAux⟩ := RenamingInvariance.exists_pairwise_disjoint_swaps (I ∪ I₂) ∅
  have hw₀ := hI (I ∪ I₂) Finset.subset_union_left
  have hDataZ : DependsOn (fun ω => X₀ ω ⟨0, hN⟩) ((I ∪ I₂ : Finset CoordSlot) : Set CoordSlot) := fun ω ω' h' =>
    hI₂ fun n hn => h' n (by rw [Finset.coe_union]; exact Or.inr hn)
  have hRenameDependsOnJ : ∀ i : Fin N, DependsOn (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩) (J i : Set CoordSlot) :=
    fun i => dependsOn_rename_of_swap (hσ i) hDataZ
  have hJ' : Pairwise fun i j : Fin N => Disjoint (J i) (J j) := fun i j hij => hJAux (Fin.val_injective.ne hij)
  have hX : Uniform2 fun ω (i : Fin N) => rename2 (σ i) (fun ω => X₀ ω ⟨0, hN⟩) ω :=
    (nondegenerate_family_iff (E := fun (i : Fin N) => rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).2
      ⟨fun i => hX₁.rename2 (σ i), Locality.joint_indep_of_disjoint_supports hRenameDependsOnJ hJ'⟩
  have hU' := (nondegenerate_family_iff (E := fun (i : Fin N) => rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).1 hX
  have hdist : ∀ i : Fin N, dist (σ i • u₀) (y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o := fun i => by
    rw [← y.eqv (σ i) _ hX₁, dist_smul_eq]
    exact hd₀
  have ho : 0 ≤ o := dist_nonneg.trans hd₀
  refine ⟨_, hX, fun i => σ i • u₀, fun i => IsRat.g w.additionLawsExistIff huZero (σ i), ?_⟩
  have hx : ∀ i : Fin N, SupportedOn (J i) (c i • σ i • u₀) ∧ (c i • σ i • u₀).mean2 = 0 := fun i =>
    supported_on_first_moment_zero_smul ⟨supported_of_steps_in_approx_closure fun a => FiniteRankModel.generated_mem_approxClosure
      (RationalReplication.DisjointSupport2.generated_steps_smul_of_swap (hσ i) hw₀ a), (IsRat.g w.additionLawsExistIff huZero (σ i)).mean⟩ (c i)
  have hx' : ∀ i : Fin N, SupportedOn (J i) (c i • y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ∧
      (c i • y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)).mean2 = 0 := fun i =>
    supported_on_first_moment_zero_smul ⟨Invariant2.supported_on_of_depends_on (fun g hg => y.fix _ (hU'.1 i) g hg) (hRenameDependsOnJ i), y.mean _ (hU'.1 i)⟩ (c i)
  have hb := RationalReplication.DisjointSupport2.dist_sq_box_sum_eq_sum_dist_sq hJ' hx hx'
  change dist (coneSum Finset.univ fun i => c i • σ i • u₀)
    (coneSum Finset.univ fun i => c i • y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ _
  have hsum : ∑ i, dist (c i • σ i • u₀) (c i • y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ^ 2 ≤
      N * o ^ 2 := by
    calc _ ≤ ∑ _i : Fin N, o ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [MetricCone.dist_smul_smul]
          have h1 : (c i : ℝ) ≤ 1 := hc i
          have h2 := hdist i
          have h3 : 0 ≤ dist (σ i • u₀) (y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) := dist_nonneg
          have h4 : (c i : ℝ) * dist (σ i • u₀) (y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩)) ≤ o :=
            le_trans (mul_le_of_le_one_left h3 h1) h2
          exact pow_le_pow_left₀ (mul_nonneg (c i).2 h3) h4 2
      _ = N * o ^ 2 := by simp
  calc _ ≤ |dist (coneSum Finset.univ fun i => c i • σ i • u₀)
        (coneSum Finset.univ fun i => c i • y.Y (rename2 (σ i) fun ω => X₀ ω ⟨0, hN⟩))| := le_abs_self _
    _ ≤ Real.sqrt (N * o ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
    _ = Real.sqrt N * o := by rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq ho]

private theorem segment_coefficient_le_one4 (l : Fin (segmentDegree β r + 1)) : levelFraction β r l ≤ 1 := by
  unfold levelFraction
  apply div_le_one_of_le₀ _ (by positivity)
  have hl := l.isLt
  exact_mod_cast (show segmentDegree β r - (l : ℕ) + r ≤ shiftedLevelCount β r by unfold shiftedLevelCount; omega)

private theorem finset_box_sum_zero4 {ι : Type} (s : Finset ι) : coneSum s (fun _ : ι => (0 : w.A.M.F)) = 0 := by
  unfold coneSum
  induction s.toList with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [ih]
    exact MetricCone.box_zero 0

private theorem stack_scaled_comap_eval_of_action_eq {q : ℕ} [NeZero q] (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q))
    (heightBudget : SampleDomain → WeightedStepFiberCompatibility.Box fun _ : GridParameters Φ β r => q) (X : SampleDomain → (Fin (segmentDegree β r + 1) → WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q))
    (hX : Uniform2 X) (g : RenamingGroup) (hg : rename2 g X = fun ω => wideBoxEquiv q (heightBudget ω)) :
    (stackScaledComap (β := β) y).Y heightBudget = g • (StructuralData.stack fun l => y.smul (levelFraction β r l)).Y X := by
  rw [(StructuralData.stack fun l => y.smul (levelFraction β r l)).eqv g X hX, hg]
  rfl

theorem widePreimage_preserves_inputs {S S₁ δ : ℝ} (hr : ApproxRegime S S₁ δ) {q : ℕ} [NeZero q]
    {y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)} {R D o : ℝ}
    (hR : ((segmentDegree β r : ℝ) + 1) * (R + 1) ≤ S₁)
    (hD : ((segmentDegree β r : ℝ) + 1) * D + ((segmentDegree β r : ℝ) + 1) * S₁ ^ 6 * Real.log S ≤ S) (h : HasUniformPathApproximation y R D o) :
    HasUniformPathApproximation (stackScaledComap (β := β) y) (((segmentDegree β r : ℝ) + 1) * (R + δ))
      ((∑ l, (levelFraction β r l : ℝ)) * D + ((segmentDegree β r : ℝ) + 1) * S₁ ^ 6 * Real.log S)
      (Real.sqrt ((segmentDegree β r : ℝ) + 1) * o + δ) := by
  intro heightBudget hWitnessNondeg2
  have hX' : Uniform2 fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) :=
    nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv _) heightBudget hWitnessNondeg2
  obtain ⟨X, hX, u, hu, hd⟩ := exists_rat_approx_stack_smul h (Nat.succ_pos _) _ hX' (fun l => levelFraction β r l) segment_coefficient_le_one4
  obtain ⟨g, hg⟩ := Uniform2.conj hX hX'
  obtain ⟨ω, hΛ⟩ := hr.output
  have hS := hr.hHundredLe7
  have hS₁ := hr.hBase3
  have hSAux := hr.hScaleLe10
  have hS0 : (0 : ℝ) < S := by linarith
  have hSOnePos : (0 : ℝ) < S₁ := by linarith
  have hDeltaNonneg : 0 ≤ δ := le_trans (by positivity) hr.lo_le2
  have hLogSNonneg : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have hRNonneg : 0 ≤ R := (hu 0).range.radius_nonneg2 (mass_sub_eq_one w.A)
  set n : ℝ := (segmentDegree β r : ℝ) + 1 with hn
  have hn1 : 1 ≤ n := by rw [hn]; linarith [(Nat.cast_nonneg (segmentDegree β r) : (0 : ℝ) ≤ segmentDegree β r)]
  have hCardUnivEqN : ((Finset.univ : Finset (Fin (segmentDegree β r + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fin, hn]; push_cast; ring
  have hc1 : ∀ l, (levelFraction β r l : ℝ) ≤ 1 := fun l => by exact_mod_cast segment_coefficient_le_one4 l
  have hc0 : ∀ l, (0 : ℝ) ≤ levelFraction β r l := fun l => (levelFraction β r l).2
  have hnR : n * R + 1 ≤ S₁ := by nlinarith
  have hRS : R ≤ S := by nlinarith
  have hDLeS : D ≤ S := by
    have hNSOnePowLogSNonneg : 0 ≤ n * S₁ ^ 6 * Real.log S := by positivity
    rcases le_or_gt 0 D with hD0 | hD0
    · nlinarith
    · linarith
  have hcard : ((Finset.univ : Finset (Fin (segmentDegree β r + 1))).card : ℝ) ≤ S := by
    rw [hCardUnivEqN]; nlinarith
  have hOneDivSLeDelta : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le hSOnePos hSAux) hr.lo_le2
  have hSPowSeventyLeLambda : S ^ 70 ≤ ω.Λ := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  obtain ⟨v, hv, hvAux, -⟩ := exists_rational_finset_sum w.additionLawsExistIff ω hS hOneDivSLeDelta hr.hInvLeOne Finset.univ hcard
    (u := fun l => levelFraction β r l • u l) (R := fun l => (levelFraction β r l : ℝ) * R)
    (B := fun l => (levelFraction β r l : ℝ) * D) (fun l _ => IsRat.smul w.additionLawsExistIff (hu l) _)
    (fun l _ => le_trans (mul_le_of_le_one_left hRNonneg (hc1 l)) hRS)
    (fun l _ => by
      rcases le_or_gt 0 D with hD0 | hD0
      · exact le_trans (mul_le_of_le_one_left hD0 (hc1 l)) hDLeS
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hc0 l) hD0.le) hS0.le) hSPowSeventyLeLambda
  have hWeightedSumLeNR : ∑ l, (levelFraction β r l : ℝ) * R ≤ n * R := by
    calc ∑ l, (levelFraction β r l : ℝ) * R ≤ ∑ _l : Fin (segmentDegree β r + 1), R :=
          Finset.sum_le_sum fun l _ => mul_le_of_le_one_left hRNonneg (hc1 l)
      _ = n * R := by rw [Finset.sum_const, nsmul_eq_mul, hCardUnivEqN]
  have hWeightedSumNonneg : 0 ≤ ∑ l, (levelFraction β r l : ℝ) * R :=
    Finset.sum_nonneg fun l _ => mul_nonneg (hc0 l) hRNonneg
  have h5 : (2 * 10 ^ 5 : ℝ) ≤ S₁ ^ 5 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hS₁ 5)
  have hScaledSumLeSOnePow : 2 * 10 ^ 5 * (∑ l, (levelFraction β r l : ℝ) * R + 1) ≤ S₁ ^ 6 := by
    calc 2 * 10 ^ 5 * (∑ l, (levelFraction β r l : ℝ) * R + 1) ≤ S₁ ^ 5 * S₁ :=
          mul_le_mul h5 (by linarith) (by positivity) (by positivity)
      _ = S₁ ^ 6 := by ring
  refine ⟨g • v, (IsRat.g w.additionLawsExistIff hv g).mono ?_ ?_, ?_⟩
  · nlinarith
  · rw [hCardUnivEqN, Finset.sum_mul]
    have := mul_le_mul_of_nonneg_left hScaledSumLeSOnePow (mul_nonneg (by linarith : (0 : ℝ) ≤ n) hLogSNonneg)
    nlinarith
  · rw [stack_scaled_comap_eval_of_action_eq y heightBudget X hX g hg, dist_smul_eq]
    have hN : Real.sqrt ((segmentDegree β r + 1 : ℕ) : ℝ) = Real.sqrt n := by rw [hn]; push_cast; ring_nf
    rw [hN] at hd
    calc _ ≤ dist v (coneSum Finset.univ fun l => levelFraction β r l • u l) +
          dist (coneSum Finset.univ fun l => levelFraction β r l • u l)
            ((StructuralData.stack fun l => y.smul (levelFraction β r l)).Y X) := dist_triangle _ _ _
      _ ≤ δ + Real.sqrt n * o := add_le_add hvAux hd
      _ = Real.sqrt n * o + δ := by ring

theorem unselectedFactor_widePreimage {q : ℕ} [NeZero q] (y : StructuralData w (WeightedStepFiberCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) :
    familyNorm (stackScaledComap (β := β) y) ≤ Real.sqrt ((segmentDegree β r : ℝ) + 1) * familyNorm y := by
  have hy0 : 0 ≤ familyNorm y := by
    unfold familyNorm
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  by_cases hex : ∃ X : SampleDomain → WeightedStepFiberCompatibility.Box (fun _ : GridParameters Φ β r => q), Uniform2 X
  · obtain ⟨heightBudget, hWitnessNondeg2⟩ := hex
    have hX' : Uniform2 fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) :=
      nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv _) heightBudget hWitnessNondeg2
    have hU := (nondegenerate_family_iff (E := fun l ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l)).1 hX'
    have hx : ∀ l : Fin (segmentDegree β r + 1),
        PrimeCoordinates.Invariant2 (fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l)
          (levelFraction β r l • y.Y fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l) ∧
        (levelFraction β r l • y.Y fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l).mean2 = 0 :=
      fun l => fixed_by_stabilizer_first_moment_zero_smul ⟨y.fix _ (hU.1 l), y.mean _ (hU.1 l)⟩ _
    have hx0 : ∀ l : Fin (segmentDegree β r + 1),
        PrimeCoordinates.Invariant2 (fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l) (0 : w.A.M.F) ∧
        (0 : w.A.M.F).mean2 = 0 := fun l => ⟨fun g _ => action_zero g, Filtration2.first_moment_eq_zero2⟩
    have hb := (independent_boxSum_identities w.A hU.2 hx hx0).1
    rw [finset_box_sum_zero4] at hb
    rw [unselectedFactor_eq_normFromZero _ heightBudget hWitnessNondeg2]
    change norm2 (coneSum Finset.univ fun l => levelFraction β r l • y.Y fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l) ≤ _
    have hScaledDistSqLe : ∀ l : Fin (segmentDegree β r + 1),
        dist (levelFraction β r l • y.Y fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l) 0 ^ 2 ≤ familyNorm y ^ 2 := by
      intro l
      have e1 : dist (levelFraction β r l • y.Y fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l) 0 =
          (levelFraction β r l : ℝ) * familyNorm y := by
        rw [unselectedFactor_eq_normFromZero y _ (hU.1 l), ← MetricCone.normOf_smul]
        rfl
      rw [e1]
      have h1 : (levelFraction β r l : ℝ) ≤ 1 := by exact_mod_cast segment_coefficient_le_one4 l
      have h2 : (levelFraction β r l : ℝ) * familyNorm y ≤ familyNorm y := mul_le_of_le_one_left hy0 h1
      exact pow_le_pow_left₀ (mul_nonneg (levelFraction β r l).2 hy0) h2 2
    have hsum : ∑ l : Fin (segmentDegree β r + 1),
        dist (levelFraction β r l • y.Y fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l) 0 ^ 2 ≤
        ((segmentDegree β r : ℝ) + 1) * familyNorm y ^ 2 := by
      calc _ ≤ ∑ _l : Fin (segmentDegree β r + 1), familyNorm y ^ 2 := Finset.sum_le_sum fun l _ => hScaledDistSqLe l
        _ = ((segmentDegree β r : ℝ) + 1) * familyNorm y ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hIndexCountNonneg : (0 : ℝ) ≤ (segmentDegree β r : ℝ) + 1 := by positivity
    calc norm2 (coneSum Finset.univ fun l => levelFraction β r l • y.Y fun ω => wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l)
        ≤ |dist (coneSum Finset.univ fun l => levelFraction β r l • y.Y fun ω =>
            wideBoxEquiv (Φ := Φ) (β := β) (r := r) q (heightBudget ω) l) 0| := le_abs_self _
      _ ≤ Real.sqrt (((segmentDegree β r : ℝ) + 1) * familyNorm y ^ 2) := Real.abs_le_sqrt (hb.trans_le hsum)
      _ = Real.sqrt ((segmentDegree β r : ℝ) + 1) * familyNorm y := by rw [Real.sqrt_mul hIndexCountNonneg, Real.sqrt_sq hy0]
  · have h0 : familyNorm (stackScaledComap (β := β) y) = 0 := by
      unfold familyNorm
      simp [hex]
    rw [h0]
    positivity

end ZetaTheory.SieveParams.WidePreimageInputs
