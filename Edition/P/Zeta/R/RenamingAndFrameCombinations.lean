/- Reading edition
Shows box sums agree when their summands agree on a prefix, and that frame combination
values for invertible matrices lie in the fixed polar.
-/

module

public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
public import P.PrimeCoordinates.B.BoxSumGrowthAndDegreeBounds
public import P.Zeta.P.PrincipalUnitDiagonalReduction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.FrameCombinationRenaming2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {n : ℕ} {ζ : AuxiliaryTheory.EffectiveMixedShimuraModelForm.PrimePowerCombination W n} {ξ : WittMatrixFiltrationFamily W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

section DisjointCopySystem

theorem exists_disjoint_support_swaps {Γ : Type} {Z : SampleDomain → Γ} (hDataZ : Loc Z) :
    ∃ (g : ℕ → RenamingGroup) (I : ℕ → Finset CoordSlot), Pairwise (fun i j => Disjoint (I i) (I j)) ∧
      ∀ i, DependsOn (rename2 (g i) Z) (I i : Set CoordSlot) := by
  choose f J hIndexJ hCoordinateDependence using fun K : Finset CoordSlot => Locality.exists_rename_depends_on_disjoint hDataZ K
  let acc : ℕ → Finset CoordSlot := fun k => Nat.rec ∅ (fun _ A => A ∪ J A) k
  refine ⟨fun i => f (acc i), fun i => J (acc i), ?_, fun i => hCoordinateDependence _⟩
  have hsub : ∀ i j, i < j → J (acc i) ⊆ acc j := by
    intro i j hij
    induction j with
    | zero => omega
    | succ j ih =>
      show J (acc i) ⊆ acc j ∪ J (acc j)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | h
      · exact (ih h).trans Finset.subset_union_left
      · subst h
        exact Finset.subset_union_right
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hIndexJ (acc j)).mono_left (hsub i j h)
  · exact ((hIndexJ (acc i)).mono_left (hsub j i h)).symm

theorem boxSum_congr_prefix {u v : ℕ → W.M.F} {N : ℕ} (h : ∀ k < N, u k = v k) :
    ∀ K ≤ N, PrimeCoordinates.boxSum u K = PrimeCoordinates.boxSum v K := by
  intro K hK
  induction K with
  | zero => rfl
  | succ K ih =>
    show PrimeCoordinates.boxSum u K ⊞₂ u K = PrimeCoordinates.boxSum v K ⊞₂ v K
    rw [ih (by omega), h K (by omega)]

end DisjointCopySystem

theorem frame_comb_reduce_submatrix {ρ : Type} [Fintype ρ] [DecidableEq ρ] (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) {w : Matrix ι ι (WittRing2 p)}
    (hw : HasIndependentResidueRows w) {M : Matrix ρ ρ (WittRing2 p)} (hM : HasIndependentResidueRows M) (e : ι ↪ ρ) (L : Matrix ι ρ ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → WittRing2 p))
    (Z : ρ → SampleDomain → ZMod (p ^ n)) (hDataZ : Uniform2 fun ω α => Z α ω) (Y : ι → SampleDomain → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (hYNondeg3 : Uniform2 fun ω α => Y α ω)
    (b : ρ × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (hNonneg6 : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hLinearSumNondegenerate : Uniform2 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact hYNondeg3
  have hPull := hξ.pull Z L w a hDataZ hLinearSumNondegenerate hw
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at hPull
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b hDataZ hM hNonneg6, hML, hb, hPull]

theorem frameCombination_inFixedPolar (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) {w : Matrix ι ι (WittRing2 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0)
    {E : SampleDomain → ι → ZMod (p ^ n)} (hE : Uniform2 E) : InFixedPolar (ξ (fun α ω => E ω α) w a) := by
  have hwValid : HasIndependentResidueRows w := ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 hw
  obtain ⟨g, I, hdisj, hCoordinateDependence⟩ := exists_disjoint_support_swaps hE.1
  have hSmulEqRename : ∀ i, g i • ξ (fun α ω => E ω α) w a = ξ (fun α ω => rename2 (g i) E ω α) w a := fun i =>
    hξ.hEquivariant (fun α ω => E ω α) w a (g i) hE hwValid
  refine in_fixed_polar_of_orthogonal_orbit g fun N => ?_
  let renamedE : Fin (N + 1) → SampleDomain → ι → ZMod (p ^ n) := fun i => rename2 (g i) E
  have hRenamedNondeg : Uniform2 fun ω (i : Fin (N + 1)) => renamedE i ω :=
    nondegenerate_family_iff.2 ⟨fun i => Uniform2.rename2 hE _, Locality.joint_indep_of_disjoint_supports (I := fun i : Fin (N + 1) => I i)
      (fun i => hCoordinateDependence i) fun i j hij => hdisj (Fin.val_injective.ne hij)⟩
  let Y : ι × Fin (N + 1) → SampleDomain → ZMod (p ^ n) := fun q ω => renamedE q.2 ω q.1
  have hY : Uniform2 fun ω q => Y q ω :=
    Locality.nondegenerate_comp_equiv hRenamedNondeg
      ⟨fun F q => F q.2 q.1, fun G i α => G (α, i), fun F => rfl, fun G => rfl⟩
  let blockW : Matrix (ι × Fin (N + 1)) (ι × Fin (N + 1)) (WittRing2 p) := Matrix.blockDiagonal fun _ => w
  have hBlockValid : HasIndependentResidueRows blockW := ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4
    (by rw [Matrix.det_blockDiagonal, Finset.prod_const]; exact hw.pow _)
  let sliceA : ℕ → (ι × Fin (N + 1)) × Fin n → ℝ≥0 := fun k q => if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0
  have hXiSliceEq : ∀ k (hk : k < N + 1), ξ Y blockW (sliceA k) = g k • ξ (fun α ω => E ω α) w a := by
    intro k hk
    rw [hSmulEqRename k]
    set t : Fin (N + 1) := ⟨k, hk⟩
    refine frame_comb_reduce_submatrix hξ hwValid hBlockValid (Function.Embedding.sectL ι t)
      (Matrix.of fun α q => if q = (α, t) then 1 else 0) ?_ Y hY _ ?_ (Uniform2.rename2 hE (g k)) (sliceA k) a ?_
      fun q => if_pos rfl
    · refine Matrix.ext fun α q => ?_
      obtain ⟨β, j⟩ := q
      by_cases h : t = j
      · subst h
        simp [blockW, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
      · simp [blockW, Matrix.blockDiagonal_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply, h, Ne.symm h]
    · intro α ω
      simp [Y, renamedE, t, Matrix.of_apply]
    · rintro ⟨⟨β, j⟩, l⟩ h
      show (if (j : ℕ) = k then a (β, l) else 0) = 0
      rw [if_neg]
      intro hj
      exact h ⟨β, Prod.ext rfl (Fin.ext hj.symm)⟩
  have hXiZero : ξ Y blockW 0 = 0 := by
    have h0 := hξ.smul Y blockW 0 0 hY hBlockValid
    rw [zero_smul, MetricCone.zero_smul'] at h0
    exact h0
  have hsum : ∀ K, ξ Y blockW (∑ k ∈ Finset.range K, sliceA k) = PrimeCoordinates.boxSum (fun k => ξ Y blockW (sliceA k)) K := by
    intro K
    induction K with
    | zero => rw [Finset.sum_range_zero, hXiZero]; rfl
    | succ K ih =>
      rw [Finset.sum_range_succ, hξ.add Y blockW _ _ hY hBlockValid, ih]
      rfl
  have hGramZero : pairing2 (ξ Y blockW (∑ k ∈ Finset.range N, sliceA k)) (ξ Y blockW (sliceA N)) = 0 := by
    rw [hξ.gram Y blockW _ _ hY hBlockValid]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun q' _ => ?_
    simp only [EffectiveMixedShimuraModelForm.blockMinGram]
    split_ifs with h
    · by_cases hN : (q'.1.2 : ℕ) = N
      · have h0 : (∑ k ∈ Finset.range N, sliceA k) q = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun k hk => ?_
          show (if (q.1.2 : ℕ) = k then a (q.1.1, q.2) else 0) = 0
          rw [if_neg]
          rw [h, hN]
          exact (Finset.mem_range.1 hk).ne'
        rw [h0]
        simp
      · have h0 : sliceA N q' = 0 := if_neg hN
        rw [h0]
        simp
    · simp
  have hL : PrimeCoordinates.boxSum (fun i => g i • ξ (fun α ω => E ω α) w a) N =
      ξ Y blockW (∑ k ∈ Finset.range N, sliceA k) := by
    rw [hsum N]
    exact boxSum_congr_prefix (N := N) (fun k hk => (hXiSliceEq k (by omega)).symm) N le_rfl
  rw [hL, ← hXiSliceEq N (Nat.lt_succ_self N)]
  exact hGramZero

end ZetaTheory.ProjectiveLineShells.FrameCombinationRenaming2
