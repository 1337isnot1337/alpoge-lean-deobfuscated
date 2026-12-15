/- Reading edition
Combines local pairing inequalities and stabilizer invariance to bound the Gram pairing of
an interpolated fibre with a box sum of paired and unpaired digit contributions.
-/

module

public import P.Zeta.F.FibreInterpGramLowerBounds
public import P.Zeta.P.ProjectivePairingsForInterlacedProfiles

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.InterpolationGramBounds
open ZeroEstimates ZeroEstimates.Cone AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.IsAdmissibleZeta

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n : ℕ}

private theorem fixed_by_stabilizer_foldr_box4 {Γ ι : Type} {T : SampleDomain → Γ} (f : ι → W.M.F) (hf : ∀ j, Invariant2 T (f j)) :
    ∀ l : List ι, Invariant2 T ((l.map f).foldr (· ⊞₂ ·) 0)
  | [] => (stabilizer_fixed_closed_subcone T).1.zero
  | a :: l => (stabilizer_fixed_closed_subcone T).1.box _ (hf a) _ (fixed_by_stabilizer_foldr_box4 f hf l)

private theorem local_pairing_le_foldr_box_of_mem2 {Γ ι : Type} {T : SampleDomain → Γ} (hT : Loc T) (η : FrobeniusProjectiveFiltration p W.M)
    (hAdapted5 : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η) (s : OnePoint (PrimeFieldClosure p)) (f : ι → W.M.F)
    (hf : ∀ j, Invariant2 T (f j)) (j₀ : ι) :
    ∀ l : List ι, j₀ ∈ l → ProjectiveFiltration.localPairing s (f j₀) η ≤ ProjectiveFiltration.localPairing s ((l.map f).foldr (· ⊞₂ ·) 0) η
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    simp only [List.map_cons, List.foldr_cons]
    by_cases ha : a = j₀
    · subst ha
      have hb := ProjectiveFiltration.local_pairing_add_limit_le η s (f a) ((l.map f).foldr (· ⊞₂ ·) 0)
      have h0 := hAdapted5 _ (Invariant2.fixed_by_finite_coord_stabilizer (fixed_by_stabilizer_foldr_box4 f hf l) hT)
      linarith
    · have hl : j₀ ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      have ih := local_pairing_le_foldr_box_of_mem2 hT η hAdapted5 s f hf j₀ l hl
      rw [MetricCone.box_comm]
      have hb := ProjectiveFiltration.local_pairing_add_limit_le η s ((l.map f).foldr (· ⊞₂ ·) 0) (f a)
      have h0 := hAdapted5 _ (Invariant2.fixed_by_finite_coord_stabilizer (hf a) hT)
      linarith

private theorem local_pairing_le_finset_box_sum_box2 {Γ ι : Type} [Fintype ι] {T : SampleDomain → Γ} (hT : Loc T) (η : FrobeniusProjectiveFiltration p W.M)
    (hAdapted5 : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η) (s : OnePoint (PrimeFieldClosure p)) (f : ι → W.M.F)
    (hf : ∀ j, Invariant2 T (f j)) (j₀ : ι) {e : W.M.F} (he : FixedByFiniteCoordStabilizer e) :
    ProjectiveFiltration.localPairing s (f j₀) η ≤ ProjectiveFiltration.localPairing s (coneSum Finset.univ f ⊞₂ e) η := by
  have h1 : ProjectiveFiltration.localPairing s (f j₀) η ≤ ProjectiveFiltration.localPairing s (coneSum Finset.univ f) η :=
    local_pairing_le_foldr_box_of_mem2 hT η hAdapted5 s f hf j₀ _ (Finset.mem_toList.2 (Finset.mem_univ _))
  have h2 := ProjectiveFiltration.local_pairing_add_limit_le η s (coneSum Finset.univ f) e
  have h3 := hAdapted5 e he
  linarith

private theorem sum_gram_le_gram (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → W.M.F) (u : W.M.F)
    (s : OnePoint (ZMod p)) : ∑ w ∈ N, pairing2 (z w) u ≤ pairing2 (fibreInterp p N z s) u := by
  have h1 := sum_gram_le_constant_lift N z u
  have h2 := ProjectiveFiltration.gram_le_gram_genericFiber (ProjectiveFiltration.constantLift _ u) (hEval6 N z) (embed2 (K := PrimeFieldClosure p) p s)
  rw [ProjectiveFiltration.genericFiber_constantLift, filtration_generic_fiber_eq] at h2
  rw [MetricCone.inner_comm (fibreInterp p N z s) u]
  linarith

private theorem nondegenerate_coord3 {ι : Type} [Fintype ι] [DecidableEq ι] {G : SampleDomain → ι → ZMod (p ^ n)} (h : Uniform2 G)
    (i : ι) : Uniform2 fun ω => G ω i :=
  h.comp (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i) fun x => ⟨fun _ => x, rfl⟩)

private theorem nondegenerate_pair_coord {ι : Type} [Fintype ι] [DecidableEq ι] {G G' : SampleDomain → ι → ZMod (p ^ n)}
    (h : Uniform2 (pair2 G G')) (i : ι) : Uniform2 (pair2 (fun ω => G ω i) fun ω => G' ω i) :=
  h.comp (uniform_fibers_surjective_add_hom ((Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i).prodMap
    (Pi.evalAddMonoidHom (fun _ : ι => ZMod (p ^ n)) i)) fun x => ⟨(fun _ => x.1, fun _ => x.2), rfl⟩)

private theorem determined_by_trans {Γ Δ Θ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {T : SampleDomain → Θ} (h : determinedBy Z Z')
    (h' : determinedBy Z' T) : determinedBy Z T :=
  fun ω ω' e => h ω ω' (h' ω ω' e)

private theorem fixed_by_stabilizer_of_determined_pair {Γ : Type} {T : SampleDomain → Γ} {a c : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (hc : IsDecreasingProfile n c)
    {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (hT : determinedBy (pair2 E₁ E₂) T) (v : OnePoint (ZMod p)) :
    Invariant2 T (pairedCone S n a c E₁ E₂ v) := by
  obtain ⟨hu, hf, -⟩ := nondegenerate_shear (p := p) hE v
  have h1 : Invariant2 T (layeredDigitSum S n a (projectiveForm E₁ E₂ v)) :=
    (ZeroEstimates.TorusWeights.fixed_layeredDigitSum S ha (Locality.nondegenerate_fst_of_pair hu)).mono
      (determined_by_trans (determined_by_trans (Locality.fst_factors_through_pair _ _) hf) hT)
  have h2 : Invariant2 T (layeredDigitSum S n c (projectiveCompanion E₁ E₂ v)) :=
    (ZeroEstimates.TorusWeights.fixed_layeredDigitSum S hc (Locality.nondegenerate_snd_of_pair hu)).mono
      (determined_by_trans (determined_by_trans (Locality.snd_factors_through_pair _ _) hf) hT)
  exact (stabilizer_fixed_closed_subcone T).1.box _ h1 _ h2



open Classical in
theorem fibreInterp_boxSum_gram_lower (hW : StandardWindowConventions) {Pl Rest : Type} [Fintype Pl] [Fintype Rest]
    {a c : Pl → ℕ → ℝ → ℝ≥0} {d : Rest → ℕ → ℝ → ℝ≥0}
    (ha : ∀ π, IsDecreasingProfile n (a π)) (hc : ∀ π, IsDecreasingProfile n (c π)) (hd : ∀ i, IsDecreasingProfile n (d i))
    (hac : ∀ π m, ∀ μ ∈ admissibleWindow p, c π m μ ≤ a π m μ ∧ a π (m + 1) μ ≤ c π m μ)
    (hOneLeA3 : ∀ π m μ, a π m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ π m μ, a π m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)
    (E₁ E₂ : Pl → SampleDomain → ZMod (p ^ n)) (F : Rest → SampleDomain → ZMod (p ^ n))
    (hE : Uniform2 fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
    (N : Finset (OnePoint (ZMod p)))
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, FixedByFiniteCoordStabilizer e ∧
      z v = coneSum Finset.univ (Sum.elim (fun π => pairedCone S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => layeredDigitSum S n (σ • d i) (F i))) ⊞₂ e)
    (s : OnePoint (ZMod p))
    (hNormSmall2 : 8 * √(n : ℝ) * norm2 (fibreInterp p N z s) ≤ p) :
    N.card * σ * (∑ π, pairBlockMinGram p n (a π) (c π) + ∑ i, blockMinGram p n (d i) (d i)) - ∑ π, windowMomentDiff p n (a π) (c π) -
        2 * Fintype.card Pl ≤
      pairing2 (fibreInterp p N z s)
        (coneSum Finset.univ (Sum.elim (fun π => pairedCone S n (a π) (c π) (E₁ π) (E₂ π) s)
          (fun i => layeredDigitSum S n (d i) (F i)))) := by
  classical
  have hT : Loc fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)) := hE.1
  obtain ⟨hFirstNondeg, hSecondNondeg, hIndependence⟩ := (nondegenerate_pair_iff (E := fun o π => E₁ π o)
    (E' := pair2 (fun o π => E₂ π o) fun o i => F i o)).1 hE
  have hE2Nondeg : Uniform2 fun o π => E₂ π o := Locality.nondegenerate_fst_of_pair hSecondNondeg
  have hFNondeg : Uniform2 fun o i => F i o := Locality.nondegenerate_snd_of_pair hSecondNondeg
  have hAB : Uniform2 (pair2 (fun o π => E₁ π o) fun o π => E₂ π o) :=
    nondegenerate_pair_iff.2 ⟨hFirstNondeg, hE2Nondeg, hIndependence.mono (Locality.factors_through_self _) (Locality.fst_factors_through_pair _ _)⟩
  have hPairENondeg : ∀ π, Uniform2 (pair2 (E₁ π) (E₂ π)) := fun π => nondegenerate_pair_coord hAB π
  have hEachFNondeg : ∀ i, Uniform2 (F i) := fun i => nondegenerate_coord3 hFNondeg i
  have hPairEDet : ∀ π, determinedBy (pair2 (E₁ π) (E₂ π))
      (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro π ω ω' h
    simp only [Prod.mk.injEq] at h
    show (E₁ π ω, E₂ π ω) = (E₁ π ω', E₂ π ω')
    rw [show E₁ π ω = E₁ π ω' from congrFun h.1 π, show E₂ π ω = E₂ π ω' from congrFun h.2.1 π]
  have hFDetBy : ∀ i, determinedBy (F i) (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o))) := by
    intro i ω ω' h
    simp only [Prod.mk.injEq] at h
    exact congrFun h.2.2 i
  have hVertFixed : ∀ (v : OnePoint (ZMod p)) j, Invariant2 (fun o => ((fun π => E₁ π o), (fun π => E₂ π o), (fun i => F i o)))
      (Sum.elim (fun π => pairedCone S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v)
        (fun i => layeredDigitSum S n (σ • d i) (F i)) j) := by
    intro v j
    rcases j with π | i
    · exact fixed_by_stabilizer_of_determined_pair S (ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 σ (ha π)) (ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 σ (hc π)) (hPairENondeg π)
        (hPairEDet π) v
    · exact (ZeroEstimates.TorusWeights.fixed_layeredDigitSum S (ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 σ (hd i)) (hEachFNondeg i)).mono (hFDetBy i)
  have hUniformLowerEstimate : ∀ π, (N.card : ℝ) * σ * pairBlockMinGram p n (a π) (c π) - windowMomentDiff p n (a π) (c π) - 2 ≤
      pairing2 (fibreInterp p N z s) (pairedCone S n (a π) (c π) (E₁ π) (E₂ π) s) := by
    intro π
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hl : pairedCone S 0 (a π) (c π) (E₁ π) (E₂ π) s = 0 := by
        unfold pairedCone component2
        rw [ZeroEstimates.Cone.ConeBounds3.weighted_sum_depth_zero, ZeroEstimates.Cone.ConeBounds3.weighted_sum_depth_zero, box_zero]
      rw [hl]
      simp [pairBlockMinGram, windowMomentDiff, blockMinGram]
    · have hp' : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p := by
        have h0 : (0 : ℝ) ≤ 16 * (n : ℝ) ^ 2 * hi := by positivity
        nlinarith
      have h := ZetaTheory.FibreInterpInftyLowerBound.interlaced_profiles_with_coord_levels S hW (ha π) (hc π) (hac π) (hOneLeA3 π) hσ hlo hlh hhi (hsupp π)
        (hPairENondeg π) hn N (fun _ => 0) hp' z (fun v hV η' hEtaPrime => by
          obtain ⟨e, he, hZEq12⟩ := hz v hV
          rw [hZEq12]
          exact local_pairing_le_finset_box_sum_box2 hT η' hEtaPrime _ _ (hVertFixed v) (Sum.inl π) he) s hNormSmall2
      have h0 : ZetaTheory.IsAdmissibleZeta.ThreeBranchProfileIdentities.branchTargetValue p n σ lo hi (a π) (c π) 0 = σ * pairBlockMinGram p n (a π) (c π) := rfl
      rw [Finset.sum_const, nsmul_eq_mul, h0] at h
      have h1 : windowMomentDiff p n (a π) (c π) =
          ∑ m ∈ Finset.range n, ∫ μ in admissibleWindow p, ((a π m μ : ℝ) - c π m μ) * μ ∂logMeasure p := rfl
      rw [h1]
      linarith
  have idle : ∀ i, (N.card : ℝ) * σ * blockMinGram p n (d i) (d i) ≤
      pairing2 (fibreInterp p N z s) (layeredDigitSum S n (d i) (F i)) := by
    intro i
    have hu : FixedByFiniteCoordStabilizer (layeredDigitSum S n (d i) (F i)) :=
      Invariant2.fixed_by_finite_coord_stabilizer (ZeroEstimates.TorusWeights.fixed_layeredDigitSum S (hd i) (hEachFNondeg i)) (hEachFNondeg i).1
    have hsum := sum_gram_le_gram N z (layeredDigitSum S n (d i) (F i)) s
    have hpos : ∀ {a' : ℕ → ℝ → ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}, IsDecreasingProfile n a' → Uniform2 E →
        0 ≤ pairing2 (layeredDigitSum S n (d i) (F i)) (layeredDigitSum S n a' E) := fun ha' hECond => by
      rw [MetricCone.inner_comm]
      exact gram_layered_digit_sum_nonneg S ha' hECond hu
    have hPairingNonneg : ∀ v π, 0 ≤ pairing2 (layeredDigitSum S n (d i) (F i)) (pairedCone S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) v) := by
      intro v π
      obtain ⟨hVSpec, -, -⟩ := nondegenerate_shear (p := p) (hPairENondeg π) v
      have h1 := MetricCone.inner_box_left_of_compatible (layeredDigitSum S n (d i) (F i)) (layeredDigitSum S n (σ • a π) (projectiveForm (E₁ π) (E₂ π) v))
        (layeredDigitSum S n (σ • c π) (projectiveCompanion (E₁ π) (E₂ π) v))
      have h2 := hpos (ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 σ (ha π)) (Locality.nondegenerate_fst_of_pair hVSpec)
      have h3 := hpos (ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 σ (hc π)) (Locality.nondegenerate_snd_of_pair hVSpec)
      exact le_trans (by linarith) h1
    have hBlockMinLeGram : ∀ w ∈ N, (σ : ℝ) * blockMinGram p n (d i) (d i) ≤ pairing2 (z w) (layeredDigitSum S n (d i) (F i)) := by
      intro w hw
      obtain ⟨e, he, hZEq12⟩ := hz w hw
      rw [hZEq12, MetricCone.inner_comm]
      have h1 := MetricCone.inner_box_left_of_compatible (layeredDigitSum S n (d i) (F i)) (coneSum Finset.univ
        (Sum.elim (fun π => pairedCone S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => layeredDigitSum S n (σ • d i) (F i)))) e
      have h2 := AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum (layeredDigitSum S n (d i) (F i)) Finset.univ
        (Sum.elim (fun π => pairedCone S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w)
          (fun i => layeredDigitSum S n (σ • d i) (F i)))
      rw [Fintype.sum_sum_type] at h2
      simp only [Sum.elim_inl, Sum.elim_inr] at h2
      have h3 : 0 ≤ pairing2 (layeredDigitSum S n (d i) (F i)) e := gram_layered_digit_sum_nonneg S (hd i) (hEachFNondeg i) he
      have h4 : 0 ≤ ∑ π, pairing2 (layeredDigitSum S n (d i) (F i)) (pairedCone S n (σ • a π) (σ • c π) (E₁ π) (E₂ π) w) :=
        Finset.sum_nonneg fun π _ => hPairingNonneg w π
      have h5 : pairing2 (layeredDigitSum S n (d i) (F i)) (layeredDigitSum S n (σ • d i) (F i)) ≤
          ∑ i', pairing2 (layeredDigitSum S n (d i) (F i)) (layeredDigitSum S n (σ • d i') (F i')) :=
        Finset.single_le_sum (f := fun i' => pairing2 (layeredDigitSum S n (d i) (F i)) (layeredDigitSum S n (σ • d i') (F i')))
          (fun i' _ => hpos (ZeroEstimates.TorusWeights.isDecreasingProfile_smul4 σ (hd i')) (hEachFNondeg i')) (Finset.mem_univ i)
      have hGramSmulEq : pairing2 (layeredDigitSum S n (d i) (F i)) (layeredDigitSum S n (σ • d i) (F i)) = σ * blockMinGram p n (d i) (d i) := by
        rw [layeredDigitSum_smul S (hd i) σ (hEachFNondeg i), MetricCone.inner_smul_right2, gram_layered_digit_sum S (hd i) (hd i) (hEachFNondeg i)]
      linarith
    have hN := Finset.sum_le_sum hBlockMinLeGram
    rw [Finset.sum_const, nsmul_eq_mul] at hN
    linarith
  have hUnivEstimate := AuxiliaryTheory.PrimeCoordinates.sum_inner_le_inner_finset_box_sum (fibreInterp p N z s) Finset.univ
    (Sum.elim (fun π => pairedCone S n (a π) (c π) (E₁ π) (E₂ π) s) (fun i => layeredDigitSum S n (d i) (F i)))
  rw [Fintype.sum_sum_type] at hUnivEstimate
  simp only [Sum.elim_inl, Sum.elim_inr] at hUnivEstimate
  have hP := Finset.sum_le_sum fun π (_ : π ∈ Finset.univ) => hUniformLowerEstimate π
  have hI := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => idle i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hP hI
  linarith

end ZetaTheory.InterpolationGramBounds
