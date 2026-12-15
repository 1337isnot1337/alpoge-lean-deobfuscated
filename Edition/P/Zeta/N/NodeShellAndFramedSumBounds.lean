/- Reading edition
Proves closure and equivariance of box sums, equivariance and entropy-distance bounds for
node shell points and framed node sums, polar membership of prefix lift sums, and a
renaming-stability entropy bound.
-/

module

public import P.Zeta.S.StackedFamilyDefinitions
public import P.Zeta.C.ConeEntropyDistanceBounds
public import P.Zeta.S.ScaleConstantBounds
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.R.RenamingGroupFixedProjection
public import P.PrimeCoordinates.N.NondegeneratePairsAndEquivariantFamilies
public import P.Auxiliary.C.CatZeroProjectionProperties
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.U.UniformResidueEventProbabilities
public import P.ZeroEstimates.T.TriangularModularRecursion
public import P.ZeroEstimates.W.WeightedConeSumIdentities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.NodeShellEquivariance

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions
open AuxiliaryTheory.CoordinateModels Matrix CompleteCATZeroSpace

variable {w : ZeroEstimates.Setup2}

section Gen
variable {K : Type} [Field K] {W : EquivariantModel K} {ι : Type}

theorem finsetBoxSum_mem_of_closed (S : Set W.M.F) (h0 : (0 : W.M.F) ∈ S) (hb : ∀ x ∈ S, ∀ y ∈ S, x ⊞₂ y ∈ S)
    (s : Finset ι) (u : ι → W.M.F) (hu : ∀ i ∈ s, u i ∈ S) : coneSum s u ∈ S := by
  unfold coneSum
  have : ∀ l : List ι, (∀ i ∈ l, u i ∈ S) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ S := by
    intro l
    induction l with
    | nil => intro _; simpa using h0
    | cons a l ih =>
      intro hl
      simp only [List.map_cons, List.foldr_cons]
      exact hb _ (hl a (by simp)) _ (ih fun i hi => hl i (by simp [hi]))
  exact this _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem smul_finsetBoxSum3 (g : RenamingGroup) (s : Finset ι) (u : ι → W.M.F) : g • coneSum s u = coneSum s fun i => g • u i := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => simp [action_zero]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, smul_box2, ih]

theorem dist_finset_box_sum_le_sum_dist10 (s : Finset ι) (u u' : ι → W.M.F) :
    dist (coneSum s u) (coneSum s u') ≤ ∑ i ∈ s, dist (u i) (u' i) := by
  unfold coneSum
  have : ∀ l : List ι, dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map u').foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (u' i)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)
  exact (this _).trans (le_of_eq (Finset.sum_map_toList s fun i => dist (u i) (u' i)))

end Gen


section Table
variable (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) (n : ℕ) {r : ℕ}

theorem nondegenerate_binomialMatrix_map {Z : SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hDataZ : Uniform2 Z) (u : ℤ) :
    Uniform2 fun o => binomialMatrix (u : ZMod ((P : ℕ) ^ n)) (Z o) := by
  refine hDataZ.comp (uniform_fibers_surjective_add_hom (pascalShiftMatrix r (u : ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom fun y => ⟨pascalShiftMatrix r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y, ?_⟩)
  show pascalShiftMatrix r (u : ZMod ((P : ℕ) ^ n)) *ᵥ (pascalShiftMatrix r (-(u : ZMod ((P : ℕ) ^ n))) *ᵥ y) = y
  rw [Matrix.mulVec_mulVec, pascalShiftMatrix_mul, add_neg_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]

theorem eqv_nodeShellPoint {a : ProfileFamily r} (ha : IsDecreasingTable n a) (v : IntegralProjectivePoint) :
    Eqv fun Z : SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n) => nodeShellPoint (w.sys P h7) n a Z v := by
  intro g Z hDataZ
  cases v with
  | none => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar (w.sys P h7) fun i => ha (Fin.rev i)).eqv g Z hDataZ
  | some u => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar (w.sys P h7) ha).eqv g _ (nondegenerate_binomialMatrix_map P n hDataZ u)

theorem dist_nodeShellPoint_le {a : ProfileFamily r} (ha : IsDecreasingTable n a) {ϱ : ℝ≥0} (hGammaLe10 : ∀ i, ∀ μ ∈ admissibleWindow (P : ℕ), a i 0 μ ≤ ϱ)
    (v : IntegralProjectivePoint) {Z₁ Z₂ : SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : Uniform2 Z₁) (h₂ : Uniform2 Z₂) :
    dist (nodeShellPoint (w.sys P h7) n a Z₁ v) (nodeShellPoint (w.sys P h7) n a Z₂ v) ≤ 4 * ϱ * √(H fun o => Z₁ o - Z₂ o) := by
  cases v with
  | none =>
    exact ZeroEstimates.Cone.dist_cone_sum_le_entropy (w.sys P h7) (fun i => ha (Fin.rev i)) (fun i μ hμ => hGammaLe10 (Fin.rev i) μ hμ) h₁ h₂
  | some u =>
    refine (ZeroEstimates.Cone.dist_cone_sum_le_entropy (w.sys P h7) ha hGammaLe10 (nondegenerate_binomialMatrix_map P n h₁ u) (nondegenerate_binomialMatrix_map P n h₂ u)).trans ?_
    gcongr
    refine entropy_le_of_measurable ((h₁.1.pair2 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
    simp only [binomialMatrix, ← Matrix.mulVec_sub]
    exact congrArg _ h

end Table

section PrimeReduction2
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (n : ℕ)

theorem nondegenerate_slice {E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (φ : Φ) :
    Uniform2 fun o (l : Fin (r + 1)) => E o (φ, l) := by
  classical
  refine hE.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun l : Fin (r + 1) =>
    Pi.evalAddMonoidHom (fun _ : Φ × Fin (r + 1) => ZMod ((P : ℕ) ^ n)) (φ, l)) fun y =>
      ⟨fun α => if α.1 = φ then y α.2 else 0, ?_⟩)
  funext l
  show (if (φ, l).1 = φ then y (φ, l).2 else 0) = y l
  simp

theorem smul_framedNodeSum (h7 : 7 ≤ (P : ℕ)) (a : Φ → ProfileFamily r) (ha : ∀ φ, IsDecreasingTable n (a φ)) (v : IntegralProjectivePoint)
    {E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (hE : Uniform2 E) (g : RenamingGroup) :
    g • framedNodeSum (w := w) P n a E v = framedNodeSum (w := w) P n a (rename2 g E) v := by
  unfold framedNodeSum
  simp only [h7, ↓reduceDIte]
  rw [smul_finsetBoxSum3]
  refine finsetBoxSum_congr fun φ _ => ?_
  exact eqv_nodeShellPoint P h7 n (ha φ) v g _ (nondegenerate_slice P n hE φ)

theorem dist_framedNodeSum_le (h7 : 7 ≤ (P : ℕ)) (a : Φ → ProfileFamily r) (ha : ∀ φ, IsDecreasingTable n (a φ)) {ϱ : ℝ≥0}
    (hGammaLe10 : ∀ φ i, ∀ μ ∈ admissibleWindow (P : ℕ), a φ i 0 μ ≤ ϱ) (v : IntegralProjectivePoint)
    {E₁ E₂ : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)} (h₁ : Uniform2 E₁) (h₂ : Uniform2 E₂) :
    dist (framedNodeSum (w := w) P n a E₁ v) (framedNodeSum (w := w) P n a E₂ v) ≤
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
  unfold framedNodeSum
  simp only [h7, ↓reduceDIte]
  refine (dist_finset_box_sum_le_sum_dist10 _ _ _).trans ?_
  have hsum : ∑ _φ : Φ, (4 * (ϱ : ℝ) * √(H fun o => E₁ o - E₂ o)) =
      Fintype.card Φ * (4 * ϱ * √(H fun o => E₁ o - E₂ o)) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← hsum]
  refine Finset.sum_le_sum fun φ _ => ?_
  refine (dist_nodeShellPoint_le P h7 n (ha φ) (hGammaLe10 φ) v (nondegenerate_slice P n h₁ φ) (nondegenerate_slice P n h₂ φ)).trans ?_
  gcongr
  refine entropy_le_of_measurable ((h₁.1.pair2 h₂.1).comp fun x => x.1 - x.2) fun o o' h => ?_
  funext l
  have := congrFun h (φ, l)
  simpa using this

end PrimeReduction2

section ControlledApprox
variable {K : Type} [Field K] {W : EquivariantModel K}

theorem exists_fixed_by_stabilizer_dist_le {Γ : Type} (Z : SampleDomain → Γ) {η : ℝ} {u : W.M.F}
    (h : ∀ g : RenamingGroup, rename2 g Z = Z → dist (g • u) u ≤ η) : ∃ q : W.M.F, Invariant2 Z q ∧ dist q u ≤ η := by
  let G : Subgroup RenamingGroup := diagonal_equalizer_stable (Setoid.ker Z)
  have : IsIsometricSMul G W.M.F := ⟨fun c => isometry_smul W.M.F (c : RenamingGroup)⟩
  have hK : ClosedConvexSet (Set.univ : Set W.M.F) :=
    ⟨isClosed_univ, fun _ _ _ _ _ _ => Set.mem_univ _, Set.univ_nonempty⟩
  obtain ⟨q, -, hq, hQApprox⟩ := exists_fixedPoint_mem_of_orbit_subset (G := G) hK u η (fun _ => Set.mem_univ _)
    (fun c => h c.1 (rename_eq_self_iff.2 c.2))
  exact ⟨q, fun c hc => hq ⟨c, rename_eq_self_iff.1 hc⟩, hQApprox⟩

end ControlledApprox


section Estimates4

theorem mutually_indep_of_nondegenerate5 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {A : SampleDomain → ∀ α, ZMod (q α)} (hA : Uniform2 A) : mutuallyIndep fun α o => A o α := by
  have hU : Uniform2 fun o α => (fun α o => A o α) α o := hA
  refine ⟨fun α => (nondegenerate_component3 hU α).1, fun c => ?_⟩
  have h1 : prob (fun ω => ∀ α, A ω α = c α) = 1 / Fintype.card (∀ α, ZMod (q α)) := by
    rw [← hA.2 c]
    congr 1
    funext ω
    exact propext funext_iff.symm
  have h2 : ∀ α, prob (fun ω => A ω α = c α) = 1 / (q α : ℝ) := by
    intro α
    rw [(nondegenerate_component3 hU α).2 (c α), ZMod.card]
  rw [h1, Finset.prod_congr rfl fun α _ => h2 α, Fintype.card_pi]
  simp [ZMod.card]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem nondegenerate_prefixRestrict {A : SampleDomain → ∀ α, ZMod (Q α)} (hA : Uniform2 A) (i : ℕ) :
    Uniform2 fun o => prefixRestrict i (A o) := by
  classical
  refine hA.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} =>
    Pi.evalAddMonoidHom (fun α => ZMod (Q α)) (p.1, p.2.1)) fun y =>
      ⟨fun α => if h : (α.2 : ℕ) ≤ i then y (α.1, ⟨α.2, h⟩) else 0, ?_⟩)
  funext p
  show (if h : (p.2.1 : ℕ) ≤ i then y (p.1, ⟨p.2.1, h⟩) else 0) = y p
  simp only [p.2.2, ↓reduceDIte]

theorem inFixedPolar_prefixLiftSum (P : Nat.Primes) (ρ₀ : ℝ≥0) {A : SampleDomain → ∀ α, ZMod (Q α)} (hA : Uniform2 A) :
    InFixedPolar (prefixLiftSum (w := w) P ρ₀ A) ∧ Invariant2 A (prefixLiftSum (w := w) P ρ₀ A) := by
  classical
  set W := (w.core P).W'
  have hL : ∀ α, Loc fun o => A o α := fun α => hA.1.comp fun x => x α
  obtain ⟨𝒦, hConeValid, hmem, hN⟩ := exists_flatSubcone_of_indep (W := W) (mutually_indep_of_nondegenerate5 hA) (x := fun α => partitionValue W fun o => A o α)
    fun α => ⟨polar_partitionElement (hL α), partitionElement_fixedByStabilizer (hL α)⟩
  have hPartialPartitionMem : ∀ i, partitionValue W (fun o => prefixRestrict i (A o)) ∈ 𝒦 := fun i => by
    have hU := nondegenerate_prefixRestrict hA i
    have hPartialCoordLoc : ∀ p : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i}, Loc fun o => prefixRestrict i (A o) p :=
      fun p => hU.1.comp fun x => x p
    have hm := ZeroEstimates.mix_rows_one_eq_partition_element W (mutually_indep_of_nondegenerate5 hU) hPartialCoordLoc
    rw [show (partitionValue W fun o => prefixRestrict i (A o)) = partitionValue W (fun ω j => prefixRestrict i (A ω) j) from rfl, ← hm]
    exact finsetBoxSum_mem_of_closed 𝒦 hConeValid.zero hConeValid.box _ _ fun p _ => hConeValid.smul _ _ (hmem (p.1, p.2.1))
  have hPartitionMem : partitionValue W A ∈ 𝒦 := by
    have hm := ZeroEstimates.mix_rows_one_eq_partition_element W (mutually_indep_of_nondegenerate5 hA) hL
    rw [show partitionValue W A = partitionValue W (fun ω j => A ω j) from rfl, ← hm]
    exact finsetBoxSum_mem_of_closed 𝒦 hConeValid.zero hConeValid.box _ _ fun p _ => hConeValid.smul _ _ (hmem p)
  have hCombinedMem : prefixLiftSum (w := w) P ρ₀ A ∈ 𝒦 :=
    hConeValid.box _ (finsetBoxSum_mem_of_closed 𝒦 hConeValid.zero hConeValid.box _ _ fun i _ => hPartialPartitionMem i) _ (hConeValid.smul _ _ hPartitionMem)
  refine ⟨hN _ hCombinedMem, ?_⟩
  have hS0 : Invariant2 A (0 : W.M.F) := fun g _ => action_zero g
  have hFixedBox : ∀ x : W.M.F, Invariant2 A x → ∀ y : W.M.F, Invariant2 A y → Invariant2 A (x ⊞₂ y) := fun x hx y hy g hg => by
    rw [smul_box2, hx g hg, hy g hg]
  have hFixedSmul : ∀ (c : ℝ≥0) (x : W.M.F), Invariant2 A x → Invariant2 A (c • x) := fun c x hx g hg => by
    rw [smul_comm, hx g hg]
  refine hFixedBox _ (finsetBoxSum_mem_of_closed {y | Invariant2 A y} hS0 hFixedBox _ _ fun i _ => ?_) _ (hFixedSmul _ _ (partitionElement_fixedByStabilizer hA.1))
  exact (partitionElement_fixedByStabilizer (hA.1.comp fun x => prefixRestrict i x)).mono fun o o' h => by simp only [Function.comp, h]

end Estimates4


section EntropyBound
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q' : Φ × Fin (r + 1) → ℕ}

theorem sqrt_entropy_sub_rename_le {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (P : Nat.Primes) (hPMem5 : P ∈ sc.ω.S)
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (X : SampleDomain → ∀ α, ZMod (Q' α)) (hX : Loc X)
    (E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) (hE : Uniform2 E)
    (hMismatchLe3 : ∀ α, prob (fun o => E o α ≠ project2 _ (fun o' => ((X o' α).val : ℤ)) o) ≤ sc.τ / sc.T)
    (g : RenamingGroup) (hg : rename2 g X = X) :
    √(H fun o => E o - rename2 g E o) ≤ 2 * sc.e := by
  classical
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with hN
  set R : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n) := fun o α => (((X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
    with hR
  have hRenameR : rename2 g R = R := by
    show (fun o α => (((rename2 g X o α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))) = R
    rw [hg]
  have hLE : Loc E := hE.1
  have hRLoc : Loc R := hX.comp fun x α => (((x α).val : ℤ) : ZMod ((P : ℕ) ^ sc.n))
  set π₁ := prob fun o => E o ≠ R o with hπ₁
  have hPi1Bound : π₁ ≤ N * (sc.τ / sc.T) := by
    calc π₁ ≤ prob (fun o => ∃ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), E o α ≠ R o α) :=
          ZeroEstimates.Counting6.prob_mono11 fun o h => by
            by_contra hc
            simp only [not_exists, not_and, not_not] at hc
            exact h (funext fun α => hc α (Finset.mem_univ _))
      _ ≤ ∑ α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), prob (fun o => E o α ≠ R o α) :=
          ZeroEstimates.measure_finset_exists_le_sum _ _
      _ ≤ ∑ _α ∈ (Finset.univ : Finset (Φ × Fin (r + 1))), sc.τ / sc.T := Finset.sum_le_sum fun α _ => hMismatchLe3 α
      _ = N * (sc.τ / sc.T) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have hπ₂ : prob (fun o => rename2 g E o ≠ R o) = π₁ := by
    have hloc : Loc fun o => E o ≠ R o := (hLE.pair2 hRLoc).comp fun x => x.1 ≠ x.2
    rw [hπ₁, ← prob_rename g hloc]
    congr 1
    funext o
    show (rename2 g E o ≠ R o) = (rename2 g E o ≠ rename2 g R o)
    rw [hRenameR]
  set D := fun o => E o - rename2 g E o with hD
  have hDLoc : Loc D := (hLE.pair2 (hE.rename2 g).1).comp fun x => x.1 - x.2
  set π := prob fun o => D o ≠ 0 with hπ
  have hPiLeTwiceRatio : π ≤ 2 * (N * (sc.τ / sc.T)) := by
    calc π ≤ prob (fun o => E o ≠ R o ∨ rename2 g E o ≠ R o) :=
          ZeroEstimates.Counting6.prob_mono11 fun o h => by
            by_contra hc
            simp only [not_or, not_not] at hc
            exact h (by simp only [hD, hc.1, hc.2, sub_self])
      _ ≤ π₁ + prob (fun o => rename2 g E o ≠ R o) := ZeroEstimates.Counting6.prob_or_le_add2 _ _
      _ ≤ 2 * (N * (sc.τ / sc.T)) := by rw [hπ₂]; linarith
  have hF := entropy_le_fano_const hDLoc 0
  set L := Real.log (Fintype.card (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n))) with hL
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hScaleBounds := sc.tauPos
  have hu := ZetaTheory.PrimePowerApproximation.ScaleConstantBounds.ten_pow_thousandth_le_T hScaled8
  have hc3 := ZetaTheory.PrimePowerApproximation.ScaleConstantBounds.tau_mul_T_cube_le_e_four (sc := sc)
  set u := sc.T ^ (1 / 1000 : ℝ) with huDef
  have hu0 : 0 ≤ u := Real.rpow_nonneg (by linarith) _
  have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
  have hPLeY : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.bounded2 P hPMem5).2
  have hLogPNonneg : 0 ≤ Real.log ((P : ℕ) : ℝ) := Real.log_nonneg hP1
  have hLogPLeLogY : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) hPLeY
  have hNLogYLeU : (sc.n : ℝ) * Real.log sc.Y ≤ u := hScaled8.2.1
  have hNLogPLeU : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ u :=
    le_trans (mul_le_mul_of_nonneg_left hLogPLeLogY (Nat.cast_nonneg _)) hNLogYLeU
  have hLEqLogProduct : L = N * (sc.n * Real.log ((P : ℕ) : ℝ)) := by
    rw [hL, Fintype.card_fun, ZMod.card, ← hN]
    push_cast
    rw [Real.log_pow, Real.log_pow]
  have hLNonneg : 0 ≤ L := by rw [hLEqLogProduct]; positivity
  have hLLeUSq : L ≤ u * u := by
    rw [hLEqLogProduct]
    exact mul_le_mul hnm hNLogPLeU (by positivity) hu0
  have hPiNonneg : 0 ≤ π := Locality.prob_nonneg _
  have hTPos : 0 < sc.T := by linarith
  have hPiLeScaledTau : π ≤ 2 * u * sc.τ / sc.T := by
    have : 2 * (N * (sc.τ / sc.T)) ≤ 2 * (u * (sc.τ / sc.T)) := by gcongr
    calc π ≤ 2 * (u * (sc.τ / sc.T)) := hPiLeTwiceRatio.trans this
      _ = 2 * u * sc.τ / sc.T := by ring
  have hTauTCubeLeEFourth : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := hc3
  have hTauLeEFourth : sc.τ ≤ sc.e ^ 4 := by
    have : sc.τ ≤ sc.τ * sc.T ^ 3 := le_mul_of_one_le_right hScaleBounds.le (one_le_pow₀ (by linarith))
    linarith
  have hULeT : u ≤ sc.T := by linarith
  have hPiLeTau : π ≤ sc.τ := by
    refine hPiLeScaledTau.trans ?_
    rw [div_le_iff₀ hTPos]
    nlinarith
  have hPiLLeEFourth : π * L ≤ sc.e ^ 4 := by
    have h1 : π * L ≤ (2 * u * sc.τ / sc.T) * (u * u) := mul_le_mul hPiLeScaledTau hLLeUSq hLNonneg (by positivity)
    have h2 : (2 * u * sc.τ / sc.T) * (u * u) ≤ sc.τ * sc.T ^ 3 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hTPos]
      have hu3 : u * u * u ≤ sc.T * sc.T * sc.T := by
        have := mul_le_mul hULeT hULeT hu0 (by linarith)
        exact mul_le_mul this hULeT hu0 (by positivity)
      have hTwiceTCubeLeFourth : 2 * sc.T ^ 3 ≤ sc.T ^ 4 := by nlinarith [pow_pos hTPos 3]
      nlinarith [mul_le_mul_of_nonneg_left hu3 hScaleBounds.le]
    linarith
  have hApproxBound := ZetaTheory.PrimePowerApproximation.ScaleConstantBounds.binEntropy_add_le_sq (sc := sc) hPiNonneg (hPiLeTau.trans hTauLeEFourth) hPiLLeEFourth
  have hH : H D ≤ (2 * sc.e) ^ 2 := hF.trans hApproxBound
  calc √(H D) ≤ √((2 * sc.e) ^ 2) := Real.sqrt_le_sqrt hH
    _ = 2 * sc.e := Real.sqrt_sq (by linarith [sc.tPowInvPos])

end EntropyBound


end ZetaTheory.NodeShellEquivariance
