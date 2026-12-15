/- Reading edition
Rewrites prefix partition sums as a weighted row mixture, shows level sums are unchanged
by label-dependent shifts under independence, and records that node shears preserve
nondegeneracy.
-/

module

public import P.Zeta.N.NodeRowTransform
public import P.Zeta.N.NodeShellAndFramedSumBounds
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights
public import P.ZeroEstimates.I.IndependentPartitionRowMixtures
public import P.ZeroEstimates.L.LayeredDigitSumProjectiveIdentities
public import P.ZeroEstimates.M.MultiCoordinateLayeredConeProperties
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Pair

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate ZetaTheory.GradedFlag ZetaTheory.GradedFlag.StackedFamilyDefinitions

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

private theorem prefix_indicator_sum_eq_wt (ρ₀ : ℝ≥0) :
    (∑ i ∈ Finset.range r, ∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0)) + ρ₀ • 1 =
      wt ρ₀ := by
  classical
  funext α
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, wt]
  congr 1
  have hk : ∀ i, (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
      (Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) (1 : ℝ≥0) : Φ × Fin (r + 1) → ℝ≥0) α) =
      if (α.2 : ℕ) ≤ i then 1 else 0 := by
    intro i
    split_ifs with h
    · rw [Finset.sum_eq_single (α.1, ⟨α.2, h⟩)]
      · simp
      · rintro ⟨a, b⟩ _ hPairNe
        rw [Pi.single_apply, ite_eq_right_iff]
        rintro rfl
        exact absurd rfl hPairNe
      · simp
    · refine Finset.sum_eq_zero fun k _ => ?_
      rw [Pi.single_apply, ite_eq_right_iff]
      rintro rfl
      exact absurd k.2.2 h
  simp only [hk]
  rw [Finset.sum_boole]
  have : (Finset.range r).filter (fun i => (α.2 : ℕ) ≤ i) = Finset.Ico (α.2 : ℕ) r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [this, Nat.card_Ico]

theorem prefix_partition_sum_eq_mixRows {K : Type} [Field K] (W : EquivariantModel K) (hK : ∃ a : K, a ≠ 0 ∧ a ≠ 1) (ρ₀ : ℝ≥0)
    (A : SampleDomain → ∀ α, ZMod (Q α)) (hA : Uniform2 A) :
    coneSum (Finset.range r) (fun i => partitionValue W fun o => prefixRestrict i (A o)) ⊞₂ ρ₀ • partitionValue W A =
      mixRows W (fun α o => A o α) (wt ρ₀) := by
  classical
  have hI : mutuallyIndep (fun α o => A o α) := ZetaTheory.NodeShellEquivariance.mutually_indep_of_nondegenerate5 hA
  have hL : ∀ α, Loc (fun o => A o α) := fun α => hA.1.comp fun x => x α
  have hPartitionFamilyEq : (fun i => partitionValue W fun o => prefixRestrict i (A o)) = fun i =>
      mixRows W (fun α o => A o α) (∑ k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i},
        Pi.single ((k.1, k.2.1) : Φ × Fin (r + 1)) 1) := by
    funext i
    exact partition_subfamily_eq_mixRows W hK hI hL (fun k : Φ × {l : Fin (r + 1) // (l : ℕ) ≤ i} => (k.1, k.2.1))
      (by rintro ⟨a, b⟩ ⟨c, d⟩ h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, h2⟩ := h; rw [Subtype.ext h2])
  have hPartitionEq : partitionValue W A = mixRows W (fun α o => A o α) 1 := (mix_rows_one_eq_partition_element W hI hL).symm
  rw [hPartitionFamilyEq, finsetBoxSum_mixRows_eq W hK hI hL, hPartitionEq, ← mix_rows_smul, ← mix_rows_add W hK hI hL, prefix_indicator_sum_eq_wt]

private theorem is_decreasing_profile_smul4 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0) : IsDecreasingProfile n (c • a) := by
  obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ha
  refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (h3 m μ) (by positivity)
  · rw [Pi.smul_apply, h4 m hm, _root_.smul_zero]

private theorem exists_common_set_of_fixed_coordinates {K : Type} [Field K] {W : EquivariantModel K} [W.IsDense] {m : ℕ} [NeZero m]
    {E : SampleDomain → Φ × Fin (r + 1) → ZMod m} {A : SampleDomain → ∀ α, ZMod (Q α)} (h : Uniform2 (pair2 E A))
    (x y : Φ × Fin (r + 1) → W.M.F) (hx : ∀ α, InFixedPolar (x α) ∧ Invariant2 (fun o => E o α) (x α))
    (hy : ∀ α, InFixedPolar (y α) ∧ Invariant2 (fun o => A o α) (y α)) :
    ∃ 𝒦 : Set W.M.F, FlatSubcone 𝒦 ∧ (∀ α, x α ∈ 𝒦) ∧ ∀ α, y α ∈ 𝒦 := by
  classical
  let Γ : (Φ × Fin (r + 1)) ⊕ (Φ × Fin (r + 1)) → Type := Sum.elim (fun _ => ZMod m) fun α => ZMod (Q α)
  let _ : ∀ s, Fintype (Γ s) := fun s => Sum.rec (motive := fun s => Fintype (Γ s))
    (fun _ => (inferInstance : Fintype (ZMod m))) (fun α => (inferInstance : Fintype (ZMod (Q α)))) s
  let Z : ∀ s, SampleDomain → Γ s := fun s => Sum.rec (motive := fun s => SampleDomain → Γ s) (fun α o => E o α) (fun α o => A o α) s
  let e : (Φ × Fin (r + 1) → ZMod m) × (∀ α, ZMod (Q α)) ≃ ∀ s, Γ s := (Equiv.sumPiEquivProdPi Γ).symm
  have hU : Uniform2 fun o s => Z s o := by
    have h' := Locality.nondegenerate_comp_equiv h e
    convert h' using 1
    funext o s
    cases s <;> rfl
  have hI : mutuallyIndep Z := ((nondegenerate_family_iff (E := Z)).1 hU).2
  obtain ⟨𝒦, hKValid, hmem, -⟩ := exists_flatSubcone_of_indep (W := W) hI
    (x := fun s => Sum.rec (motive := fun _ => W.M.F) x y s)
    (fun s => Sum.rec (motive := fun s => InFixedPolar (Sum.rec (motive := fun _ => W.M.F) x y s) ∧
      Invariant2 (Z s) (Sum.rec (motive := fun _ => W.M.F) x y s)) hx hy s)
  exact ⟨𝒦, hKValid, fun α => hmem (Sum.inl α), fun α => hmem (Sum.inr α)⟩

theorem levelSum_shift_invariant (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, IsDecreasingProfile n (g α)) (hg : ∀ α m μ, g α m μ ≤ 1)
    (F : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (A : SampleDomain → ∀ α, ZMod (Q α))
    (hI : mutuallyIndep (fun α => pair2 (fun o => F o α) (fun o => A o α)))
    (hU : ∀ α, Uniform2 (pair2 (fun o => F o α) (fun o => A o α)))
    (κ : ∀ α, ZMod (Q α) → ZMod ((P : ℕ) ^ n)) :
    coneSum Finset.univ (fun α => layeredDigitSum (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂
        mixRows (w.core P).W' (fun α o => A o α) (wt ρ₀) =
      coneSum Finset.univ (fun α => layeredDigitSum (w.sys P h) n (wt ρ₀ α • g α) fun o => F o α) ⊞₂
        mixRows (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  set W := (w.core P).W'
  have hV : Uniform2 fun o α => (F o α, A o α) :=
    (nondegenerate_family_iff (E := fun α => pair2 (fun o => F o α) (fun o => A o α))).2 ⟨hU, hI⟩
  let piProdEquiv : (∀ α, ZMod ((P : ℕ) ^ n) × ZMod (Q α)) ≃ (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun v => (fun α => (v α).1, fun α => (v α).2), invFun := fun q α => (q.1 α, q.2 α),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have hPairFANondeg : Uniform2 (pair2 F A) := Locality.nondegenerate_comp_equiv hV piProdEquiv
  let residuePairEquiv : (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × (∀ α, ZMod (Q α)) ≃
      (Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) × ∀ α, ZMod (Q α) :=
    { toFun := fun q => (fun α => q.1 α + κ α (q.2 α), q.2),
      invFun := fun q => (fun α => q.1 α - κ α (q.2 α), q.2),
      left_inv := fun q => by ext <;> simp, right_inv := fun q => by ext <;> simp }
  have hShiftedPairNondeg : Uniform2 (pair2 (fun o α => F o α + κ α (A o α)) A) := Locality.nondegenerate_comp_equiv hPairFANondeg residuePairEquiv
  have hCoordNondegOfPair : ∀ {E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, Uniform2 (pair2 E A) → ∀ α, Uniform2 fun o => E o α :=
    fun hE α => ((nondegenerate_family_iff (E := fun α o => _)).1 (nondegenerate_pair_iff.1 hE).1).1 α
  have hL : ∀ α, Loc fun o => A o α := fun α => (nondegenerate_pair_iff.1 (hU α)).2.1.1
  have hPartitionFixed : ∀ α, InFixedPolar (partitionValue W fun o => A o α) ∧ Invariant2 (fun o => A o α) (partitionValue W fun o => A o α) :=
    fun α => ⟨polar_partitionElement (hL α), partitionElement_fixedByStabilizer (hL α)⟩
  have hCoeffBound15 : ∀ {E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)}, Uniform2 (pair2 E A) → ∀ α,
      InFixedPolar (layeredDigitSum S n (wt ρ₀ α • g α) fun o => E o α) ∧
        Invariant2 (fun o => E o α) (layeredDigitSum S n (wt ρ₀ α • g α) fun o => E o α) :=
    fun hE α => (S.generator_cone_flat_polar_fixed (hCoordNondegOfPair hE α)).2 _ (Cone.layered_digit_sum_mem_cone S (is_decreasing_profile_smul4 (hst α) _))
  obtain ⟨K₁, hK₁, hu₁, hp₁⟩ := exists_common_set_of_fixed_coordinates hShiftedPairNondeg _ _ (hCoeffBound15 hShiftedPairNondeg) hPartitionFixed
  obtain ⟨K₂, hK₂, hu₂, hp₂⟩ := exists_common_set_of_fixed_coordinates hPairFANondeg _ _ (hCoeffBound15 hPairFANondeg) hPartitionFixed
  have hWeightedShiftEq : ∀ α, (layeredDigitSum S n (wt ρ₀ α • g α) fun o => F o α + κ α (A o α)) ⊞₂ wt ρ₀ α • partitionValue W (fun o => A o α) =
      (layeredDigitSum S n (wt ρ₀ α • g α) fun o => F o α) ⊞₂ wt ρ₀ α • partitionValue W (fun o => A o α) := fun α =>
    Cone.layeredDigitSum_shift_absorbed S (κ α) (is_decreasing_profile_smul4 (hst α) _)
      (fun μ _ => by simpa [smul_eq_mul] using mul_le_mul_of_nonneg_left (hg α 0 μ) (by positivity))
      (nondegenerate_pair_iff.1 (hU α)).1 (nondegenerate_pair_iff.1 (hU α)).2.2
  unfold ZeroEstimates.mixRows
  rw [box_add_finset_box_sum hK₁ _ hu₁ fun α => hK₁.smul _ _ (hp₁ α), box_add_finset_box_sum hK₂ _ hu₂ fun α => hK₂.smul _ _ (hp₂ α)]
  exact congrArg _ (funext hWeightedShiftEq)

private theorem eq_of_gram_eq {X : Type} [MetricSpace X] [MetricCone X] {y y' : X}
    (h₁ : pairing2 y y = pairing2 y y') (h₂ : pairing2 y' y = pairing2 y' y') : y = y' := by
  have key : ∀ a b : X, pairing2 a b = (norm2 a ^ 2 + norm2 b ^ 2 - dist a b ^ 2) / 2 := fun _ _ => rfl
  rw [key, key, dist_self] at h₁ h₂
  rw [dist_comm y' y] at h₂
  have hd : dist y y' ^ 2 = 0 := by nlinarith [sq_nonneg (dist y y')]
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hd)

private def binomialShiftAddHom (m : ℕ) (u : ℤ) : (Φ × Fin (r + 1) → ZMod m) →+ (Φ × Fin (r + 1) → ZMod m) where
  toFun := nodeTransform (some u)
  map_zero' := by
    funext p
    simp only [nodeTransform, binomialMatrix, Pi.zero_apply]
    exact congrFun (Matrix.mulVec_zero _) p.2
  map_add' x y := by
    funext p
    simp only [nodeTransform, binomialMatrix, Pi.add_apply]
    exact congrFun (Matrix.mulVec_add _ (fun l => x (p.1, l)) (fun l => y (p.1, l))) p.2

private theorem nondegenerate_shear_some {m : ℕ} [NeZero m] (u : ℤ) {E₁ : SampleDomain → Φ × Fin (r + 1) → ZMod m} (hFirstNondeg2 : Uniform2 E₁) :
    Uniform2 fun o => nodeTransform (some u) (E₁ o) := by
  refine hFirstNondeg2.comp (uniform_fibers_surjective_add_hom (binomialShiftAddHom m u) fun y => ⟨nodeTransform (some (-u)) y, ?_⟩)
  funext p
  show (Matrix.mulVec (pascalShiftMatrix r (u : ZMod m)) (Matrix.mulVec (pascalShiftMatrix r ((-u : ℤ) : ZMod m)) fun l => y (p.1, l))) p.2 = y p
  rw [Matrix.mulVec_mulVec, pascalShiftMatrix_mul, Int.cast_neg, add_neg_cancel, pascalShiftMatrix_zero, Matrix.one_mulVec]

theorem node_frame_sum_eq_weighted (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0)
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hst : ∀ α, IsDecreasingProfile n (g α))
    (E₁ : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hFirstNondeg2 : Uniform2 E₁) (A : SampleDomain → ∀ α, ZMod (Q α))
    (hA : Uniform2 A) :
    framedNodeSum (w := w) P n (scaledTable ρ₀ g) E₁ v ⊞₂ prefixLiftSum (w := w) P ρ₀ A =
      coneSum Finset.univ (fun α => layeredDigitSum (w.sys P h) n (wt ρ₀ α • g α) fun o => nodeTransform v (E₁ o) α) ⊞₂
        mixRows (w.core P).W' (fun α o => A o α) (wt ρ₀) := by
  classical
  set S := w.sys P h
  have hK : ∃ a : algClosureZMod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod P))
    exact ⟨a, fun e => ha (by simp [e]), fun e => ha (by simp [e])⟩
  unfold prefixLiftSum
  rw [prefix_partition_sum_eq_mixRows (w.core P).W' hK ρ₀ A hA]
  congr 1
  unfold framedNodeSum
  simp only [h, ↓reduceDIte]
  have hWeightedTerm : ∀ α, IsDecreasingProfile n (wt ρ₀ α • g α) := fun α => is_decreasing_profile_smul4 (hst α) _
  cases v with
  | none =>
    obtain ⟨ℒ, hFlatSubcone, hmem, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun α o => E₁ o α) hFirstNondeg2
    have hCoeffBound15 : ∀ α (a : ℕ → ℝ → ℝ≥0), IsDecreasingProfile n a → layeredDigitSum S n a (fun o => E₁ o α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.layered_digit_sum_mem_cone S ha)
    have hBounds2 : ∀ φ, nodeShellPoint S n (scaledTable ρ₀ g φ) (fun o l => E₁ o (φ, l)) none ∈ ℒ := fun φ =>
      ZeroEstimates.finsetBoxSum_mem hFlatSubcone _ fun j => hCoeffBound15 (φ, j) _ (hWeightedTerm (φ, Fin.rev j))
    have hMemLattice3 : ∀ α, (layeredDigitSum S n (wt ρ₀ α • g α) fun o => nodeTransform none (E₁ o) α) ∈ ℒ :=
      fun α => hCoeffBound15 (α.1, Fin.rev α.2) _ (hWeightedTerm α)
    have hip : ∀ z ∈ ℒ, pairing2 z (coneSum Finset.univ fun φ => nodeShellPoint S n (scaledTable ρ₀ g φ) (fun o l => E₁ o (φ, l)) none) =
        pairing2 z (coneSum Finset.univ fun α => layeredDigitSum S n (wt ρ₀ α • g α) fun o => nodeTransform none (E₁ o) α) := by
      intro z hz
      rw [ZeroEstimates.gram_finset_box_sum hFlatSubcone hz _ hBounds2, ZeroEstimates.gram_finset_box_sum hFlatSubcone hz _ hMemLattice3, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show nodeShellPoint S n (scaledTable ρ₀ g φ) (fun o l => E₁ o (φ, l)) none =
          coneSum Finset.univ (fun j => layeredDigitSum S n (wt ρ₀ (φ, Fin.rev j) • g (φ, Fin.rev j)) fun o => E₁ o (φ, j)) from rfl,
        ZeroEstimates.gram_finset_box_sum hFlatSubcone hz _ fun j => hCoeffBound15 (φ, j) _ (hWeightedTerm (φ, Fin.rev j))]
      exact Fintype.sum_equiv Fin.revPerm _ _ fun j => by simp [nodeTransform, wt]
    exact eq_of_gram_eq (hip _ (ZeroEstimates.finsetBoxSum_mem hFlatSubcone _ hBounds2)) (hip _ (ZeroEstimates.finsetBoxSum_mem hFlatSubcone _ hMemLattice3))
  | some u =>
    have hG := nondegenerate_shear_some u hFirstNondeg2
    obtain ⟨ℒ, hFlatSubcone, hmem, -⟩ := S.exists_common_flat_orthogonal_cone (E := fun α o => nodeTransform (some u) (E₁ o) α) hG
    have hCoeffBound15 : ∀ α (a : ℕ → ℝ → ℝ≥0), IsDecreasingProfile n a → layeredDigitSum S n a (fun o => nodeTransform (some u) (E₁ o) α) ∈ ℒ :=
      fun α a ha => hmem α _ (Cone.layered_digit_sum_mem_cone S ha)
    have hBounds2 : ∀ φ, nodeShellPoint S n (scaledTable ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) ∈ ℒ := fun φ =>
      ZeroEstimates.finsetBoxSum_mem hFlatSubcone _ fun i => hCoeffBound15 (φ, i) _ (hWeightedTerm (φ, i))
    have hMemLattice3 : ∀ α, (layeredDigitSum S n (wt ρ₀ α • g α) fun o => nodeTransform (some u) (E₁ o) α) ∈ ℒ :=
      fun α => hCoeffBound15 α _ (hWeightedTerm α)
    have hip : ∀ z ∈ ℒ, pairing2 z (coneSum Finset.univ fun φ => nodeShellPoint S n (scaledTable ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u)) =
        pairing2 z (coneSum Finset.univ fun α => layeredDigitSum S n (wt ρ₀ α • g α) fun o => nodeTransform (some u) (E₁ o) α) := by
      intro z hz
      rw [ZeroEstimates.gram_finset_box_sum hFlatSubcone hz _ hBounds2, ZeroEstimates.gram_finset_box_sum hFlatSubcone hz _ hMemLattice3, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [show nodeShellPoint S n (scaledTable ρ₀ g φ) (fun o l => E₁ o (φ, l)) (some u) =
          coneSum Finset.univ (fun i => layeredDigitSum S n (wt ρ₀ (φ, i) • g (φ, i)) fun o => nodeTransform (some u) (E₁ o) (φ, i)) from rfl]
      exact ZeroEstimates.gram_finset_box_sum hFlatSubcone hz _ fun i => hCoeffBound15 (φ, i) _ (hWeightedTerm (φ, i))
    exact eq_of_gram_eq (hip _ (ZeroEstimates.finsetBoxSum_mem hFlatSubcone _ hBounds2)) (hip _ (ZeroEstimates.finsetBoxSum_mem hFlatSubcone _ hMemLattice3))

end ZetaTheory.Pair
