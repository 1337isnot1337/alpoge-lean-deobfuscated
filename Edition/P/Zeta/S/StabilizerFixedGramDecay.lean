/- Reading edition
Bounds the Gram pairing of a transferred gathered sum with a stabilizer-fixed vector by
its norm times Z⁻ᵏ under joint nondegeneracy.
-/

module
public import P.Zeta.G.GatherConcentrationEstimates
public import P.Zeta.B.BoundedStripsForGatheredPoints
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.Zeta.F.FlatBoxSumMetricIdentities
public import P.Zeta.R.ReductionAndDisjointSupportEstimates
public import P.Zeta.S.SingleGatherNormEstimate

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.ExistenceBounds
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FixedVectorEstimates

def splitCoordinateEquiv {ν : Type} [DecidableEq ν] (C : ν → Type) (Γ : Type) (i₀ : ν) :
    Γ × (∀ i, C i) ≃ C i₀ × (Γ × ∀ j : {i // i ≠ i₀}, C j.1) where
  toFun p := (p.2 i₀, p.1, fun j => p.2 j.1)
  invFun r := (r.2.1, fun i => if h : i = i₀ then cast (congrArg C h.symm) r.1 else r.2.2 ⟨i, h⟩)
  left_inv p := by
    obtain ⟨g, f⟩ := p
    refine Prod.ext rfl (funext fun i => ?_)
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv r := by
    obtain ⟨x, g, f⟩ := r
    refine Prod.ext (by simp) (Prod.ext rfl (funext fun j => ?_))
    simp [j.2]

theorem norm_from_zero_box_le3 {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] (x y : X) :
    norm2 (x ⊞₂ y) ≤ norm2 x + norm2 y := by
  have h1 := MetricCone.normOf_box_sq x y
  have h2 := MetricCone.abs_inner_le_norm_mul_norm x y
  have h3 := MetricCone.normOf_nonneg x
  have h4 := MetricCone.normOf_nonneg y
  have h5 := MetricCone.normOf_nonneg (x ⊞₂ y)
  have hNormSqLe : norm2 (x ⊞₂ y) ^ 2 ≤ (norm2 x + norm2 y) ^ 2 := by nlinarith [le_abs_self (pairing2 x y)]
  exact (pow_le_pow_iff_left₀ h5 (by positivity) two_ne_zero).1 hNormSqLe

theorem bounded_strip_mono {h : Ext L} {ρ ρ' o o' : ℝ} {z : h.W.M.F} (hz : NearBoundedPoint h ρ o z) (hρ : ρ ≤ ρ') (ho : o ≤ o') :
    NearBoundedPoint h ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := hz
  exact ⟨z', hz'.mono hρ, hd.trans ho⟩

end FixedVectorEstimates

open FixedVectorEstimates

theorem gram_gather_sum_fixed_le_norm_mul : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (b : ν → GaloisWeightFamily L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (coords3 : ∀ i, SampleDomain → ResidueVector E.w.D (q i)) {Γ : Type} [Fintype Γ] (T' : SampleDomain → Γ) (v : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (b i) (q i)) →
      Uniform2 (fun ω => (T' ω, fun i => coords3 i ω)) → Invariant2 T' v →
      pairing2 (E.S.reduce2 (E.combinedOutput b q coords3)) v ≤ norm2 v * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cS, hS⟩ := gram_mapRefl_gatherAt_add_le (L := L) (κ + 3) (k + κ)
  obtain ⟨depth6, hR⟩ := boundedStrip_gatherAt (L := L)
  obtain ⟨sConst, hT⟩ := isFlatAt_boxSum_gather_partition (L := L) κ
  obtain ⟨cN, hN⟩ := GatherNormEstimates.norm_gather_at_le_scale (L := L)
  refine ⟨cS + depth6 + sConst + cN + κ + 2, ?_⟩
  intro E hE ν _ _ m b q _ coords3 Γ _ T' v hν hb hU hIndepAux
  have ok : ∀ c' : ℕ, c' ≤ cS + depth6 + sConst + cN + κ + 2 → E.withinBounds c' := fun c' h => ZeroDensityData2.withinBounds.mono h hE
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos hOneLeT
  have hZT : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ hOneLeZ (by omega : κ ≤ cS + depth6 + sConst + cN + κ + 2)) hE.2.1
  have hDecompZero : E.S.reduce2 (0 : E.w.W.M.F) = 0 := by
    have h : E.S.reduce2 ((0 : ℝ≥0) • (0 : E.w.W.M.F)) = (0 : ℝ≥0) • E.S.reduce2 0 :=
      ZetaTheory.ImportedHeightTransferSite.ReductionIndependence.reduction_smul3 E.S _ _
    rw [MetricCone.zero_smul2, MetricCone.zero_smul2] at h
    exact h
  have key : ∀ n : ℕ, ∀ (μ : Type) [Fintype μ] [DecidableEq μ], Fintype.card μ = n →
      ∀ (b : μ → GaloisWeightFamily L) (q : μ → ℕ) [∀ i, NeZero (q i)] (coords3 : ∀ i, SampleDomain → ResidueVector E.w.D (q i)),
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.SizeParams m (b i) (q i)) →
      Uniform2 (fun ω => (T' ω, fun i => coords3 i ω)) →
      norm2 (E.combinedOutput b q coords3) ≤ Fintype.card μ * E.Z ^ 2 ∧
      (0 < Fintype.card μ → NearBoundedPoint E.w.toExt (Fintype.card μ * Real.sqrt E.sc.T)
        (Fintype.card μ * (E.sc.T ^ 3)⁻¹) (E.combinedOutput b q coords3)) ∧
      pairing2 (E.S.reduce2 (E.combinedOutput b q coords3)) v ≤ Fintype.card μ * (norm2 v * (E.Z ^ (k + κ))⁻¹) := by
    intro n
    induction n with
    | zero =>
      intro μ _ _ hμ b q _ coords3 _ _ _
      have hEmptyZero : E.combinedOutput b q coords3 = 0 := by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 hμ)
        simp [ZeroDensityData2.combinedOutput, coneSum, h]
      refine ⟨?_, fun h => by omega, ?_⟩
      · rw [hEmptyZero, hμ]; simp
      · rw [hEmptyZero, hDecompZero, hμ]; simp
    | succ n ih =>
      intro μ _ _ hμ b q _ coords3 hcard hb hU
      obtain ⟨i₀⟩ : Nonempty μ := Fintype.card_pos_iff.1 (by omega)
      have hCardEq : Fintype.card {i : μ // i ≠ i₀} = n := by
        have h := Fintype.card_congr (Equiv.optionSubtypeNe i₀)
        rw [Fintype.card_option] at h
        omega
      have hCardLe : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.Z ^ κ := by
        refine le_trans ?_ hcard
        rw [hCardEq, hμ]
        push_cast
        linarith
      have hBounds : ∀ i, ShiftChainCondition E.w E.sc E.depth6 E.B m (b i) := fun i =>
        ⟨(hb i).1, (hb i).2.1, E.g, E.width_params_exist, E.hAdmit, (hb i).2.2.2.1⟩
      have hJointLoc : Uniform2 (fun ω i => coords3 i ω) := Locality.nondegenerate_snd_of_pair (E := T') hU
      have hLoc : ∀ i, Uniform2 (coords3 i) := fun i => (nondegenerate_family_iff.1 hJointLoc).1 i
      have hy : ∀ i, InFixedPolar (E.ℛ.evalOrZero (b i) (q i) (coords3 i)) := fun i =>
        E.ℛ.outputNode (coords3 i) (hBounds i) (hb i).2.2.2.2 (hLoc i)
      have hf : ∀ i, Invariant2 (coords3 i) (E.ℛ.evalOrZero (b i) (q i) (coords3 i)) := fun i =>
        E.ℛ.fix (coords3 i) (hBounds i) (hb i).2.2.2.2 (hLoc i)
      let e : Option {i : μ // i ≠ i₀} ≃ μ := Equiv.optionSubtypeNe i₀
      have hA : Uniform2 (fun o (j : Option {i : μ // i ≠ i₀}) => coords3 (e j) o) :=
        Locality.nondegenerate_comp_equiv hJointLoc (Equiv.piCongrLeft' (fun i => ResidueVector E.w.D (q i)) e.symm)
      have hC : Uniform2 (fun ω => (coords3 i₀ ω, (T' ω, fun j : {i : μ // i ≠ i₀} => coords3 j.1 ω))) :=
        Locality.nondegenerate_comp_equiv hU (splitCoordinateEquiv (fun i => ResidueVector E.w.D (q i)) Γ i₀)
      have hB : Uniform2 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => coords3 j.1 ω)) :=
        Locality.nondegenerate_snd_of_pair hC
      obtain ⟨z, hZDef⟩ : ∃ z, z = E.combinedOutput (fun j : {i : μ // i ≠ i₀} => b j.1) (fun j => q j.1)
          (fun j => coords3 j.1) := ⟨_, rfl⟩
      have hsplit : E.combinedOutput b q coords3 = E.ℛ.evalOrZero (b i₀) (q i₀) (coords3 i₀) ⊞₂ z := by
        rw [hZDef]
        unfold ZeroDensityData2.combinedOutput
        rw [← RealizationSystem.finset_box_sum_reindex_of_flat hJointLoc (fun i => E.ℛ.evalOrZero (b i) (q i) (coords3 i)) hy hf e]
        rw [RealizationSystem.finset_box_sum_option_of_flat (X := fun j o => coords3 (e j) o) hA ((fun i => E.ℛ.evalOrZero (b i) (q i) (coords3 i)) ∘ e)
          (fun j => hy (e j)) (fun j => hf (e j))]
        all_goals rfl
      obtain ⟨hSubSpec, hSubNondeg, hSpec⟩ := ih {i : μ // i ≠ i₀} hCardEq (fun j => b j.1) (fun j => q j.1)
        (fun j => coords3 j.1) hCardLe (fun j => hb j.1) hB
      rw [← hZDef] at hSubSpec hSubNondeg hSpec
      have hCardZero : Fintype.card {i : μ // i ≠ i₀} = 0 → z = 0 := fun h0 => by
        have h := Finset.univ_eq_empty_iff.2 (Fintype.card_eq_zero_iff.1 h0)
        rw [hZDef]
        simp [ZeroDensityData2.combinedOutput, coneSum, h]
      have hR₀ := hR E (ok _ (by omega)) m (q i₀) (b i₀) (coords3 i₀) (hb i₀) (hLoc i₀)
      have hApplyEmpty := hT E (ok _ (by omega)) (ν := {i : μ // i ≠ i₀}) (μ := Empty) m (fun j => b j.1)
        (fun j => q j.1) (fun j => coords3 j.1) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun j => j.elim)
        hCardLe (by rw [Fintype.card_eq_zero]; simpa using pow_nonneg hZPos.le κ) (fun j => hb j.1)
        (fun j => hLoc j.1) (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
      have hZProp : E.IsFlatAt z := by
        rw [hZDef]
        simpa [coneSum, ZeroDensityData2.combinedOutput, one_smul] using hApplyEmpty
      have hNormZLe : norm2 z ≤ E.Z ^ (κ + 3) := by
        calc norm2 z ≤ _ := hSubSpec
          _ ≤ E.Z ^ κ * E.Z ^ 2 := mul_le_mul_of_nonneg_right hCardLe (by positivity)
          _ ≤ E.Z ^ (κ + 3) := by rw [← pow_add]; exact pow_le_pow_right₀ hOneLeZ (by omega)
      have hApproxZ : NearBoundedPoint E.w.toExt (E.Z ^ (κ + 3) * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z := by
        rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · have h1 := RealizationSystem.bounded_strip_smul_of_le_one (κ := 0) zero_le_one hR₀
          rw [MetricCone.zero_smul2, ← hCardZero h0] at h1
          exact bounded_strip_mono h1 (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ hOneLeZ))
            (inv_anti₀ (pow_pos hTPos 2) (pow_le_pow_right₀ hOneLeT (by norm_num)))
        · refine bounded_strip_mono (hSubNondeg hpos) ?_ ?_
          · exact mul_le_mul_of_nonneg_right (le_trans hCardLe (pow_le_pow_right₀ hOneLeZ (by omega)))
              (Real.sqrt_nonneg _)
          · have hc : (Fintype.card {i : μ // i ≠ i₀} : ℝ) ≤ E.sc.T := le_trans hCardLe hZT
            have h3 : E.sc.T * (E.sc.T ^ 3)⁻¹ = (E.sc.T ^ 2)⁻¹ := by
              field_simp
            rw [← h3]
            exact mul_le_mul_of_nonneg_right hc (inv_nonneg.2 (pow_nonneg hTPos.le 3))
      have hNondegSub : Uniform2 (fun ω (j : {i : μ // i ≠ i₀}) => coords3 j.1 ω) := Locality.nondegenerate_snd_of_pair hB
      have hfz : Invariant2 (fun ω (j : {i : μ // i ≠ i₀}) => coords3 j.1 ω) z := by
        rw [hZDef]
        exact RealizationSystem.fixed_by_stabilizer_finset_box_sum4 hNondegSub (fun j => E.ℛ.evalOrZero (b j.1) (q j.1) (coords3 j.1)) (fun j => hy j.1)
          (fun j => hf j.1)
      have hFixedZ : Invariant2 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => coords3 j.1 ω)) z :=
        hfz.mono (fun ω ω' h => congrArg Prod.snd h)
      have hFixedV : Invariant2 (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => coords3 j.1 ω)) v :=
        hIndepAux.mono (fun ω ω' h => congrArg Prod.fst h)
      have hStep := hS E (ok _ (by omega)) m (q i₀) (b i₀) (coords3 i₀)
        (fun ω => (T' ω, fun j : {i : μ // i ≠ i₀} => coords3 j.1 ω)) z v (hb i₀) hC hFixedZ hFixedV hZProp.1.1 hNormZLe hApproxZ
      have hCardSucc : (Fintype.card μ : ℝ) = Fintype.card {i : μ // i ≠ i₀} + 1 := by
        rw [hμ, hCardEq]; push_cast; ring
      rw [hsplit, hCardSucc]
      refine ⟨?_, fun _ => ?_, ?_⟩
      · calc norm2 (E.ℛ.evalOrZero (b i₀) (q i₀) (coords3 i₀) ⊞₂ z)
            ≤ norm2 (E.ℛ.evalOrZero (b i₀) (q i₀) (coords3 i₀)) + norm2 z := norm_from_zero_box_le3 _ _
          _ ≤ E.Z ^ 2 + Fintype.card {i : μ // i ≠ i₀} * E.Z ^ 2 :=
            add_le_add (hN E (ok _ (by omega)) m (q i₀) (b i₀) (coords3 i₀) (hb i₀) (hLoc i₀)) hSubSpec
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * E.Z ^ 2 := by ring
      · rcases Nat.eq_zero_or_pos (Fintype.card {i : μ // i ≠ i₀}) with h0 | hpos
        · rw [hCardZero h0, MetricCone.box_zero, h0]
          simpa using hR₀
        · exact bounded_strip_mono (RealizationSystem.bounded_strip_box_add hR₀ (hSubNondeg hpos)) (le_of_eq (by ring)) (le_of_eq (by ring))
      · calc _ ≤ pairing2 (E.S.reduce2 z) v + norm2 v * (E.Z ^ (k + κ))⁻¹ := hStep
          _ ≤ Fintype.card {i : μ // i ≠ i₀} * (norm2 v * (E.Z ^ (k + κ))⁻¹) + norm2 v * (E.Z ^ (k + κ))⁻¹ := by
            linarith [hSpec]
          _ = (Fintype.card {i : μ // i ≠ i₀} + 1) * (norm2 v * (E.Z ^ (k + κ))⁻¹) := by ring
  obtain ⟨-, -, hI⟩ := key _ ν rfl b q coords3 hν hb hU
  have hScaledNonneg : 0 ≤ norm2 v * (E.Z ^ (k + κ))⁻¹ :=
    mul_nonneg (MetricCone.normOf_nonneg v) (inv_nonneg.2 (pow_nonneg hZPos.le _))
  calc _ ≤ Fintype.card ν * (norm2 v * (E.Z ^ (k + κ))⁻¹) := hI
    _ ≤ E.Z ^ κ * (norm2 v * (E.Z ^ (k + κ))⁻¹) := mul_le_mul_of_nonneg_right hν hScaledNonneg
    _ = norm2 v * (E.Z ^ k)⁻¹ := by
      have h1 := pow_pos hZPos κ
      have h2 := pow_pos hZPos k
      rw [pow_add]
      field_simp

end ZetaTheory.ZeroDensityData2.ExistenceBounds

end
