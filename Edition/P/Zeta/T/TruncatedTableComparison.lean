/- Reading edition
Analyzes prefix rows of binomial shears on tables vanishing above m, proving partition
equalities and flat subcones, and compares shifted pushes with table and scaled families.
-/

module

public import P.Zeta.P.PushedGradedFamilyConstruction
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.AddLiftTableComparison
public import P.Zeta.O.OffsetActionApproximation
public import P.Zeta.R.RefiningPartitionSubcone
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.B.BoxSumsOverFlatSubcones

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GradedFlag

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

variable {Γ : Type} [Fintype Γ]

section PartitionEstimates

private theorem prefixRows_none_apply {Ψ : Type} {n : ℕ} (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) : prefixRows none i x p = x (p.1, Fin.rev p.2.1) := rfl

private theorem prefixRows_some_apply {Ψ : Type} {n : ℕ} (a : ℤ) (i : ℕ) (x : Ψ × Fin (n + 1) → ℤ)
    (p : Ψ × {l : Fin (n + 1) // (l : ℕ) ≤ i}) :
    prefixRows (some a) i x p = binomialMatrix a (fun l => x (p.1, l)) p.2.1 := rfl

private theorem partitionElement_congr_of_iff {Δ Δ' : Type} (X : SampleDomain → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ γ γ', f γ = f γ' ↔ f' γ = f' γ') :
    partitionValue w.A.toEquivariantModel (fun o => f (X o)) = partitionValue w.A.toEquivariantModel (fun o => f' (X o)) :=
  partitionElement_eq_of_refines (fun _ _ e => (h _ _).mpr e) (fun _ _ e => (h _ _).mp e)

private theorem binomialMatrix_vanish_above {m : ℕ} (a : ℤ) (Z : Fin (r + 1) → ℤ) (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0)
    (l : Fin (r + 1)) (hl : m < (l : ℕ)) : binomialMatrix a Z l = 0 := by
  rw [ProjectiveLineShells.binomialMatrix_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < l
  · rw [Nat.choose_eq_zero_of_lt hk]; simp
  · rw [hz k (by omega)]; simp

private theorem binomialMatrix_neg_cancel (a : ℤ) (Z : Fin (r + 1) → ℤ) : binomialMatrix (-a) (binomialMatrix a Z) = Z := by
  unfold binomialMatrix
  rw [Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul, neg_add_cancel, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

private theorem binomialMatrix_castLE {m : ℕ} (hm : m ≤ r) (a : ℤ) (Z : Fin (r + 1) → ℤ)
    (hz : ∀ l : Fin (r + 1), m < (l : ℕ) → Z l = 0) (l' : Fin (m + 1)) :
    binomialMatrix a (fun l => Z (Fin.castLE (Nat.succ_le_succ hm) l)) l' =
      binomialMatrix a Z (Fin.castLE (Nat.succ_le_succ hm) l') := by
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ k, g k =
      if h : k < r + 1 then ((k.choose (l' : ℕ) : ℤ) * a ^ (k - (l' : ℕ)) * Z ⟨k, h⟩) else 0 :=
    ⟨_, fun _ => rfl⟩
  simp only [ProjectiveLineShells.binomialMatrix_apply]
  trans ∑ k : Fin (m + 1), g k
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hk : (k : ℕ) < r + 1 := by have := k.2; omega
    rw [hg, dif_pos hk]; rfl
  trans ∑ k : Fin (r + 1), g k
  · rw [Fin.sum_univ_eq_sum_range g, Fin.sum_univ_eq_sum_range g]
    apply Finset.sum_subset
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      rw [hg, dif_pos hk, hz ⟨k, hk⟩ (by show m < k; omega), mul_zero]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, dif_pos k.2]; rfl

variable {m : ℕ}

private theorem eq_iff_truncate_eq_of_zero_above (hm : m ≤ r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    T γ = T γ' ↔ truncateTable hm T γ = truncateTable hm T γ' := by
  constructor
  · intro h; funext p; simp only [truncateTable, h]
  · intro h
    funext ⟨φ, l⟩
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have := congrFun h (φ, ⟨l, by omega⟩)
      simp only [truncateTable] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this

private theorem prefixRows_none_eq_zero {i : ℕ} (hi : i + m < r) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ : Γ) :
    prefixRows none i (T γ) = fun _ => 0 := by
  funext p
  rw [prefixRows_none_apply]
  apply hz
  have := p.2.2
  rw [Fin.val_rev]; omega

private theorem prefixRows_none_shift_eq_iff (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    prefixRows none (j + (r - m)) (T γ) = prefixRows none (j + (r - m)) (T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev l : Fin (r + 1)) : ℕ) ≤ j + (r - m) := by rw [Fin.val_rev]; omega
      have := congrFun h (φ, ⟨Fin.rev l, hp⟩)
      simpa only [prefixRows_none_apply, Fin.rev_rev] using this
  · intro h
    funext p
    rw [prefixRows_none_apply, prefixRows_none_apply]
    apply h
    have := p.2.2
    rw [Fin.val_rev]; omega

private theorem prefixRows_none_truncate_eq_iff (hm : m ≤ r) {j : ℕ} (hj : j < m) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    prefixRows none j (truncateTable hm T γ) = prefixRows none j (truncateTable hm T γ') ↔
      ∀ φ (l : Fin (r + 1)), m - j ≤ (l : ℕ) → T γ (φ, l) = T γ' (φ, l) := by
  constructor
  · intro h φ l hl
    by_cases hlm : m < (l : ℕ)
    · rw [hz γ φ l hlm, hz γ' φ l hlm]
    · have hp : ((Fin.rev (⟨l, by omega⟩ : Fin (m + 1)) : Fin (m + 1)) : ℕ) ≤ j := by
        rw [Fin.val_rev]; show m + 1 - ((l : ℕ) + 1) ≤ j; omega
      have := congrFun h (φ, ⟨Fin.rev ⟨l, by omega⟩, hp⟩)
      simp only [prefixRows_none_apply, Fin.rev_rev, truncateTable] at this
      have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
      rwa [hl'] at this
  · intro h
    funext p
    rw [prefixRows_none_apply, prefixRows_none_apply]
    simp only [truncateTable]
    apply h
    have := p.2.2
    simp only [Fin.coe_castLE, Fin.val_rev]; omega

private theorem prefixRows_some_truncate_iff (hm : m ≤ r) {i : ℕ} (hi : i < m) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    prefixRows (some a) i (T γ) = prefixRows (some a) i (T γ') ↔
      prefixRows (some a) i (truncateTable hm T γ) = prefixRows (some a) i (truncateTable hm T γ') := by
  have key : ∀ γ φ (l' : Fin (m + 1)), binomialMatrix a (fun l => truncateTable hm T γ (φ, l)) l' =
      binomialMatrix a (fun l => T γ (φ, l)) (Fin.castLE (Nat.succ_le_succ hm) l') :=
    fun γ φ l' => binomialMatrix_castLE hm a (fun l => T γ (φ, l)) (fun l h => hz γ φ l h) l'
  constructor
  · intro h
    funext ⟨φ, ⟨l', hl'⟩⟩
    simp only [prefixRows_some_apply]
    rw [key, key]
    have := congrFun h (φ, ⟨Fin.castLE (Nat.succ_le_succ hm) l', by simpa using hl'⟩)
    simpa only [prefixRows_some_apply] using this
  · intro h
    funext ⟨φ, ⟨l, hl⟩⟩
    have := congrFun h (φ, ⟨⟨l, by omega⟩, hl⟩)
    simp only [prefixRows_some_apply] at this ⊢
    rw [key, key] at this
    have hl' : Fin.castLE (Nat.succ_le_succ hm) (⟨l, by omega⟩ : Fin (m + 1)) = l := Fin.ext rfl
    rwa [hl'] at this

private theorem prefixRows_some_eq_iff {i : ℕ} (hi : m ≤ i) (a : ℤ) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) (γ γ' : Γ) :
    prefixRows (some a) i (T γ) = prefixRows (some a) i (T γ') ↔ T γ = T γ' := by
  constructor
  · intro h
    have ht : ∀ φ, binomialMatrix a (fun l => T γ (φ, l)) = binomialMatrix a (fun l => T γ' (φ, l)) := by
      intro φ; funext l
      by_cases hl : (l : ℕ) ≤ i
      · have := congrFun h (φ, ⟨l, hl⟩)
        simpa only [prefixRows_some_apply] using this
      · rw [binomialMatrix_vanish_above (m := m) a _ (fun l' h' => hz γ φ l' h') l (by omega),
          binomialMatrix_vanish_above (m := m) a _ (fun l' h' => hz γ' φ l' h') l (by omega)]
    funext ⟨φ, l⟩
    have := congrFun (congrArg (binomialMatrix (-a)) (ht φ)) l
    simpa only [binomialMatrix_neg_cancel] using this
  · intro h; rw [h]

private theorem exists_flatSubcone_prefixRows (v : IntegralProjectivePoint) (T : Γ → Φ × Fin (r + 1) → ℤ) (X : SampleDomain → Γ) (hX : Uniform2 X) :
    ∃ 𝒦 : Set w.A.M.F, FlatSubcone 𝒦 ∧
      (∀ i, i < r → partitionValue w.A.toEquivariantModel (fun o => prefixRows v i (T (X o))) ∈ 𝒦) ∧
      partitionValue w.A.toEquivariantModel (fun o => T (X o)) ∈ 𝒦 := by
  classical
  obtain ⟨g, hgd⟩ : ∃ g : ℕ → Γ → (Φ × Fin (r + 1) → ℤ) ⊕ (Φ × Fin (r + 1) → ℤ), ∀ i γ, g i γ =
      if i < r then Sum.inl (fun p => if (p.2 : ℕ) ≤ i then rowTransform v (fun l => T γ (p.1, l)) p.2 else 0)
      else Sum.inr (T γ) := ⟨_, fun _ _ => rfl⟩
  have hg : ∀ i j, i ≤ j → ∀ a b, g j a = g j b → g i a = g i b := by
    intro i j hij a b h
    rw [hgd, hgd] at h
    rw [hgd, hgd]
    by_cases hj : j < r
    · have hi : i < r := by omega
      simp only [hj, hi, ↓reduceIte, Sum.inl.injEq] at h ⊢
      funext p
      by_cases hp : (p.2 : ℕ) ≤ i
      · have := congrFun h p
        simp only [hp, show (p.2 : ℕ) ≤ j by omega, ↓reduceIte] at this ⊢
        exact this
      · simp only [hp, ↓reduceIte]
    · simp only [hj, ↓reduceIte, Sum.inr.injEq] at h
      rw [h]
  obtain ⟨𝒦, hCone5, hmem⟩ := StepPathGramFormula.exists_flat_subcone_of_refining (w := w) X hX g hg
  refine ⟨𝒦, hCone5, fun i hi => ?_, ?_⟩
  · have e : partitionValue w.A.toEquivariantModel (fun o => prefixRows v i (T (X o))) =
        partitionValue w.A.toEquivariantModel (fun o => g i (X o)) := by
      refine partitionElement_congr_of_iff (w := w) X (fun γ => prefixRows v i (T γ)) (fun γ => g i γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [hi, ↓reduceIte, Sum.inl.injEq]
      constructor
      · intro h; funext p
        by_cases hp : (p.2 : ℕ) ≤ i
        · simp only [hp, ↓reduceIte]; exact congrFun h (p.1, ⟨p.2, hp⟩)
        · simp only [hp, ↓reduceIte]
      · intro h; funext p
        have := congrFun h (p.1, p.2.1)
        simp only [p.2.2, ↓reduceIte] at this
        exact this
    rw [e]; exact hmem i
  · have e : partitionValue w.A.toEquivariantModel (fun o => T (X o)) = partitionValue w.A.toEquivariantModel (fun o => g r (X o)) := by
      refine partitionElement_congr_of_iff (w := w) X (fun γ => T γ) (fun γ => g r γ) fun γ γ' => ?_
      rw [hgd, hgd]
      simp only [lt_irrefl, ↓reduceIte, Sum.inr.injEq]
    rw [e]; exact hmem r

end PartitionEstimates

theorem shift_le_tableFamily {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : StructuralData w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => addLift Z (T γ)) (pushNodeFamily q' v ρ₀ Y) (tableFamily r v ρ₀ T) (PrimePowerApproximation.lowDigitSum sc 5) := by
  exact AddLiftTableComparison.addLift_pullback_table_le hScaled8 v ρ₀ hρ Y T hT hq hΓ hnm

theorem shift_le_scaledFamily {sc : InfiniteDepthScaling} (hScaled8 : PrimePowerApproximation.isAdmissible2 sc) (v : IntegralProjectivePoint) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T)
    (Y : StructuralData w (∀ α, ZMod (q α))) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hT : ∀ γ α, (|T γ α| : ℝ) * sc.T ^ 4 ≤ q' α)
    (hq : Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) ≤ sc.T ^ (1 / 100 : ℝ))
    (hΓ : Real.log (Fintype.card Γ) ≤ sc.T ^ (1 / 100 : ℝ))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Le (fun Z γ => addLift Z (T γ)) (pushNodeFamily q' v ρ₀ Y) (scaledPartitionFamily2 ((r : ℝ≥0) + ρ₀) T) (PrimePowerApproximation.lowDigitSum sc 5) := by
  exact OffsetActionApprox.offset_action_le_scaled_partition hScaled8 v ρ₀ hρ Y T hT hq hΓ hnm

theorem tableFamily_truncate_some {m : ℕ} (hm : m ≤ r) (a : ℤ) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    ControlledApprox (tableFamily (w := w) r (some a) ρ₀ T)
      (tableFamily m (some a) (((r - m : ℕ) : ℝ≥0) + ρ₀) (truncateTable hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, hCone5, hBaseMem2, hKSpec⟩ := exists_flatSubcone_prefixRows (w := w) (some a) T X hX
  have hP : partitionValue w.A.toEquivariantModel (fun o => T (X o)) = partitionValue w.A.toEquivariantModel (fun o => truncateTable hm T (X o)) :=
    partitionElement_congr_of_iff (w := w) X _ _ (eq_iff_truncate_eq_of_zero_above hm T hz)
  have hsplit : Finset.range r = Finset.range m ∪ Finset.Ico m r := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hd : Disjoint (Finset.range m) (Finset.Ico m r) := by
    rw [Finset.disjoint_left]; intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_Ico] at hk hk'; omega
  have hlo : coneSum (Finset.range m) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows (some a) i (T (X o))) =
      coneSum (Finset.range m)
        (fun j => partitionValue w.A.toEquivariantModel fun o => prefixRows (some a) j (truncateTable hm T (X o))) := by
    refine AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.finsetBoxSum_congr fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact partitionElement_congr_of_iff (w := w) X _ _ (prefixRows_some_truncate_iff hm hj a T hz)
  have hhi : coneSum (Finset.Ico m r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows (some a) i (T (X o))) =
      ((r - m : ℕ) : ℝ≥0) • partitionValue w.A.toEquivariantModel (fun o => T (X o)) := by
    rw [AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.finsetBoxSum_congr
        (v := fun _ => partitionValue w.A.toEquivariantModel (fun o => T (X o))) fun i hi => ?_,
      AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.cone_sum_const hCone5 hKSpec, Nat.card_Ico]
    simp only [Finset.mem_Ico] at hi
    exact partitionElement_congr_of_iff (w := w) X _ _ (prefixRows_some_eq_iff hi.1 a T hz)
  have hPartitionSumMem : coneSum (Finset.range m)
      (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows (some a) i (T (X o))) ∈ 𝒦 :=
    ZeroEstimates.boxSum_mem hCone5 _ fun i hi => hBaseMem2 i (by simp only [Finset.mem_range] at hi; omega)
  simp only [tableFamily, tableEval, filterFamily, filterSum]
  rw [hsplit, ZeroEstimates.boxSum_union hCone5 hd fun i hi => hBaseMem2 i (by
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hi; omega), hhi,
    MetricCone.FlatSubcone.box_assoc2 hCone5 hPartitionSumMem (hCone5.smul _ _ hKSpec) (hCone5.smul _ _ hKSpec), MetricCone.smul_box_smul_same, hlo, hP]
  exact (dist_self _).le

theorem tableFamily_truncate_none {m : ℕ} (hm : m ≤ r) (ρ₀ : ℝ≥0) (T : Γ → Φ × Fin (r + 1) → ℤ)
    (hinj : Function.Injective T) (hz : ∀ γ φ (l : Fin (r + 1)), m < (l : ℕ) → T γ (φ, l) = 0) :
    ControlledApprox (tableFamily (w := w) r none ρ₀ T) (tableFamily m none ρ₀ (truncateTable hm T)) 0 := by
  intro X hX
  obtain ⟨𝒦, hCone5, hBaseMem2, -⟩ := exists_flatSubcone_prefixRows (w := w) none T X hX
  have hP : partitionValue w.A.toEquivariantModel (fun o => T (X o)) = partitionValue w.A.toEquivariantModel (fun o => truncateTable hm T (X o)) :=
    partitionElement_congr_of_iff (w := w) X _ _ (eq_iff_truncate_eq_of_zero_above hm T hz)
  have hsplit : Finset.range r =
      Finset.range (r - m) ∪ (Finset.range m).map (addRightEmbedding (r - m)) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_map, addRightEmbedding_apply]
    constructor
    · intro hk
      by_cases hk' : k < r - m
      · exact Or.inl hk'
      · exact Or.inr ⟨k - (r - m), by omega, by omega⟩
    · rintro (hk | ⟨j, hj, rfl⟩) <;> omega
  have hd : Disjoint (Finset.range (r - m)) ((Finset.range m).map (addRightEmbedding (r - m))) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [Finset.mem_range, Finset.mem_map, addRightEmbedding_apply] at hk hk'
    obtain ⟨j, -, rfl⟩ := hk'
    omega
  have hShiftedBoxSum : coneSum ((Finset.range m).map (addRightEmbedding (r - m)))
      (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows none i (T (X o))) =
      coneSum (Finset.range m) (fun j => partitionValue w.A.toEquivariantModel fun o => prefixRows none (j + (r - m)) (T (X o))) :=
    AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.cone_sum_map hCone5 (addRightEmbedding (r - m)) fun i hi => hBaseMem2 _ (by
      simp only [Finset.mem_range] at hi; simp only [addRightEmbedding_apply]; omega)
  have hPrefixBoxSumZero : coneSum (Finset.range (r - m)) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows none i (T (X o))) = 0 :=
    AuxiliaryTheory.PrimeCoordinates.finsetBoxSum_zero fun i hi => by
      simp only [Finset.mem_range] at hi
      simp only [prefixRows_none_eq_zero (m := m) (i := i) (by omega) T hz]
      exact partitionElement_const _
  have hA : coneSum (Finset.range r) (fun i => partitionValue w.A.toEquivariantModel fun o => prefixRows none i (T (X o))) =
      coneSum (Finset.range m) (fun j => partitionValue w.A.toEquivariantModel fun o => prefixRows none j (truncateTable hm T (X o))) := by
    rw [hsplit, ZeroEstimates.boxSum_union hCone5 hd fun i hi => hBaseMem2 i (by
        rw [← hsplit] at hi; simpa only [Finset.mem_range] using hi), hPrefixBoxSumZero, MetricCone.zero_box, hShiftedBoxSum]
    refine AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.finsetBoxSum_congr fun j hj => ?_
    simp only [Finset.mem_range] at hj
    exact partitionElement_congr_of_iff (w := w) X (fun γ => prefixRows none (j + (r - m)) (T γ))
      (fun γ => prefixRows none j (truncateTable hm T γ))
      fun γ γ' => (prefixRows_none_shift_eq_iff hm hj T hz γ γ').trans (prefixRows_none_truncate_eq_iff hm hj T hz γ γ').symm
  simp only [tableFamily, tableEval, filterFamily, filterSum]
  rw [hA, hP]
  exact (dist_self _).le

end ZetaTheory.GradedFlag
