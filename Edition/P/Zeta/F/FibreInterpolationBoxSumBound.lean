/- Reading edition
Bounds the distance between three-point fiber interpolation of a finite box sum of scaled
profile evaluations and the corresponding combined-profile box sum by the index
cardinality times a square-root error.
-/

module
public import P.Zeta.H.HighSupportLayerBound
public import P.Zeta.D.DecreasingTablesAndConeTransport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.B.BalancedPairProjection
public import P.ZeroEstimates.I.IndependenceTransferUnderDeterminedMaps
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.RampTable

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.GridApproximation ZetaTheory.LayerDecomposition

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}

theorem dist_fibre_interp_box_sum_le (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p) {𝔅 : Type}
    [Fintype 𝔅] [DecidableEq 𝔅] (L : 𝔅 → LayerData p n) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v)
    (hhi : ∀ b j μ, μ ∉ highRange (L b).a → (L b).b j μ = 0 ∧ (L b).c j μ = 0)
    {E : SampleDomain → 𝔅 × Fin (r + 1) → ZMod (p ^ n)} (hE : Uniform2 E) (s : IntegralProjectivePoint) :
    dist (fibreInterp p N (fun v => coneSum Finset.univ fun b =>
        nodeShellPoint S n ((L b).a • linearStageWeights r (L b).b (L b).c) (fun o l => E o (b, l)) (ℓ v)) (s.weightLevelSet p))
      (coneSum Finset.univ fun b => nodeShellPoint S n (highWeightTable r (L b).a (L b).b (L b).c) (fun o l => E o (b, l)) s) ≤
      (Fintype.card 𝔅 : ℝ) * Real.sqrt (logPrimeErrorBound p r n) := by
  classical
  have hX : ∀ b, IsDecreasingTable n ((L b).a • linearStageWeights r (L b).b (L b).c) := fun b => by
    have hb : ZeroEstimates.IsDecreasingProfile n (L b).b := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).bBounded
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).rankLeN.trans hm')⟩
    have hc : ZeroEstimates.IsDecreasingProfile n (L b).c := by
      obtain ⟨hm, hB, ha, hz⟩ := (L b).cBounded
      exact ⟨hm, hB, ha, fun m hm' => hz m ((L b).rankLeN.trans hm')⟩
    exact ZetaTheory.GridApproximation.TableConeTransport.scaled_linear_table_decreasing (L b).a hb hc
  have hSliceNondeg : ∀ b, Uniform2 (fun o (i : Fin (r + 1)) => E o (b, i)) := fun b => by
    let φ : (𝔅 × Fin (r + 1) → ZMod (p ^ n)) →+ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x i => x (b, i)
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hφ : Function.Surjective φ := fun y => ⟨fun x => if x.1 = b then y x.2 else 0, by
      funext i
      simp [φ]⟩
    exact ZetaTheory.TransferCertificate.nondegenerate_comp_balanced (ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound.isBalancedMap_of_surjective_hom φ hφ) E hE
  have hEComponentSpec := ((nondegenerate_family_iff (E := fun x o => E o x)).1 hE).2
  have key : ∀ l : List 𝔅, l.Nodup →
      dist (fibreInterp p N (fun v => (l.map fun b =>
          nodeShellPoint S n ((L b).a • linearStageWeights r (L b).b (L b).c) (fun o i => E o (b, i)) (ℓ v)).foldr (· ⊞₂ ·) 0) (s.weightLevelSet p))
        ((l.map fun b => nodeShellPoint S n (highWeightTable r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s).foldr (· ⊞₂ ·) 0) ≤
        (l.length : ℝ) * Real.sqrt (logPrimeErrorBound p r n) := by
    intro l
    induction l with
    | nil =>
      intro _
      simp only [List.map_nil, List.foldr_nil, List.length_nil, Nat.cast_zero, zero_mul]
      rw [AuxiliaryTheory.PrimeCoordinates.ImportedGap.forty_sigma_le_two_hundred_sq, dist_self]
    | cons b l ih =>
      intro hl
      have hbl : b ∉ l := (List.nodup_cons.1 hl).1
      have ih' := ih (List.nodup_cons.1 hl).2
      set Z' : SampleDomain → 𝔅 × Fin (r + 1) → ZMod (p ^ n) := fun o x => if x.1 = b then 0 else E o x with hZ'
      have hEachFixedByZPrime : ∀ β ∈ l, ∀ v, Invariant2 Z' (nodeShellPoint S n ((L β).a • linearStageWeights r (L β).b (L β).c) (fun o i => E o (β, i)) v) := by
        intro β hβ v
        have hBetaNeB : β ≠ b := fun h => hbl (h ▸ hβ)
        refine Invariant2.mono (nodeShellPoint_fixedByStabilizer S (hX β) (hSliceNondeg β) v) fun o o' h => ?_
        funext i
        have := congrFun h (β, i)
        simpa [hZ', hBetaNeB] using this
      have hListFixedByZPrime : ∀ (l' : List 𝔅) (g : 𝔅 → W.M.F), (∀ β ∈ l', Invariant2 Z' (g β)) →
          Invariant2 Z' ((l'.map g).foldr (· ⊞₂ ·) 0) := by
        intro l' g
        induction l' with
        | nil => intro _; exact fun g' _ => action_zero g'
        | cons β l' ih2 =>
          intro hg
          have h1 := hg β (List.mem_cons_self ..)
          have h2 := ih2 fun γ hγ => hg γ (List.mem_cons_of_mem _ hγ)
          exact fun g' hg' => by
            show g' • (g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0) = g β ⊞₂ (l'.map g).foldr (· ⊞₂ ·) 0
            rw [smul_box2, h1 g' hg', h2 g' hg']
      set y : OnePoint (ZMod p) → W.M.F := fun v => (l.map fun β =>
        nodeShellPoint S n ((L β).a • linearStageWeights r (L β).b (L β).c) (fun o i => E o (β, i)) (ℓ v)).foldr (· ⊞₂ ·) 0 with hy
      have hYFixedByZPrime : ∀ v ∈ N, Invariant2 Z' (y v) := fun v _ => hListFixedByZPrime l _ fun β hβ => hEachFixedByZPrime β hβ (ℓ v)
      have hind : Indep (fun o (i : Fin (r + 1)) => E o (b, i)) Z' := by
        have hT := ZeroEstimates.indep_families_of_coordinatewise hEComponentSpec
          (A := fun x o => if x.1 = b then E o x else (0 : ZMod (p ^ n)))
          (B := fun x o => if x.1 = b then (0 : ZMod (p ^ n)) else E o x)
          (fun x o o' h => by simp only [h])
          (fun x o o' h => by simp only [h])
          (fun x => by
            by_cases hx : x.1 = b
            · simp only [hx, if_true]
              exact (ZeroEstimates.indep_const_unit 0 (hEComponentSpec.1 x)).symm
            · simp only [hx, if_false]
              exact ZeroEstimates.indep_const_unit 0 (hEComponentSpec.1 x))
        refine hT.mono ?_ ?_
        · intro o o' h
          funext i
          have := congrFun h (b, i)
          simpa using this
        · intro o o' h
          exact h
      have hH := interpolated_dist_sq_le_of_high S hW hn hp hrp (L b) hN ℓ hℓ hYFixedByZPrime (hSliceNondeg b) hind (hhi b) s
      have hBlockDist : dist (interpolatedLayer S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (nodeShellPoint S n (highWeightTable r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ fibreInterp p N y (s.weightLevelSet p)) ≤
          Real.sqrt (logPrimeErrorBound p r n) := by
        have := Real.abs_le_sqrt hH
        rwa [abs_of_nonneg dist_nonneg] at this
      have hCombinedDist : dist (nodeShellPoint S n (highWeightTable r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂ fibreInterp p N y (s.weightLevelSet p))
          (nodeShellPoint S n (highWeightTable r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => nodeShellPoint S n (highWeightTable r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          (l.length : ℝ) * Real.sqrt (logPrimeErrorBound p r n) := by
        refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
        rw [dist_self, zero_add]
        exact ih'
      show dist (interpolatedLayer S (L b) r N ℓ y (fun o i => E o (b, i)) s)
          (nodeShellPoint S n (highWeightTable r (L b).a (L b).b (L b).c) (fun o i => E o (b, i)) s ⊞₂
            (l.map fun β => nodeShellPoint S n (highWeightTable r (L β).a (L β).b (L β).c) (fun o i => E o (β, i)) s).foldr (· ⊞₂ ·) 0) ≤
          ((b :: l).length : ℝ) * Real.sqrt (logPrimeErrorBound p r n)
      calc _ ≤ Real.sqrt (logPrimeErrorBound p r n) + (l.length : ℝ) * Real.sqrt (logPrimeErrorBound p r n) :=
            (dist_triangle _ _ _).trans (add_le_add hBlockDist hCombinedDist)
        _ = ((b :: l).length : ℝ) * Real.sqrt (logPrimeErrorBound p r n) := by
            rw [List.length_cons, Nat.cast_succ]
            ring
  have h := key (Finset.univ : Finset 𝔅).toList (Finset.nodup_toList _)
  rw [Finset.length_toList, Finset.card_univ] at h
  exact h

end ZetaTheory.SieveParams.RampTable
