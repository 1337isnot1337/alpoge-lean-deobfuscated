import EffectiveSubspace.Basic
import EffectiveSubspace.SpineB
import EffectiveSubspace.SubspaceFiltrationCore
import EffectiveSubspace.SubspaceWittSetup
import EffectiveSubspace.BranchB1Helpers
import EffectiveSubspace.BranchB2Helpers

/-!
# Final Branches: Log-Gap Reduction, Decoupled Log-Defect Bound, and Unit-Sum Reduction

Reading edition of project 11:
- `P.M81703` (lines 13–50): log-gap height bound and decoupled/unit-sum reduction specs
  (`SubspaceLogGapHeightBound`, `LogGapHeightReduction`, `logSubspaceOrthoFactor`,
  `SubspaceLogDecoupledReduction`, `UnitSumNotExceptional`, `UnitSumLogReduction`,
  scoped under `EffectiveSubspaceReading.FinalBranches`)
- `P.M35142` (lines 10–215): `unit_sum_not_exceptional : FinalBranches.UnitSumNotExceptional`
- `P.M84365` (lines 11–101): rescaled frame logarithmic volume bound
- `P.M19416` (lines 15–479): decoupled subspace log-defect alternative and reduction
- `P.M64803` (lines 13–64): `unit_sum_log_reduction : FinalBranches.UnitSumLogReduction`
- `P.M28215` (lines 11–36): finite-place total sum vs. excess sum bound
- `P.M28638` (lines 11–574): `log_gap_height_reduction : FinalBranches.LogGapHeightReduction`
-/

open scoped BigOperators
open NumberField Matrix

noncomputable section

namespace EffectiveSubspaceReading

/-! ## Log-Gap and Unit-Sum Specifications (`P.M81703`) -/

namespace FinalBranches

-- Project 11 · P.M81703 · lines 13–50
def SubspaceLogGapHeightBound (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IntegralBoundedForms L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin n → Fin R)
      (fF : FinitePlace K → Fin n → Fin R), Frames L T fI fF →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ),
      SuccessiveMinimaBasis (AdelicFrame.ofLinearForms L T fI fF) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      Real.log (placeNormProduct T) / d + h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (fieldHeightOverhead K h₁ + S₀) ≤ h →
      affineHeight (pluckerCoords (prefixVectors x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def LogGapHeightReduction : Prop :=
  ∀ (bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₄ : ℕ → ℕ → ℕ → ℕ),
    ExcessIntegralOrthogonalBound bound → SuccessiveMinimaProductBound C₃ →
    PerturbedBasisBound C₄ → CompoundMatrixCauchyBinet → DetMinRowColBound → UltrametricDetBound →
    PluckerDualBasisExists → SubspaceLogGapHeightBound (gapHeightConst bound C₃ C₄)

def logSubspaceOrthoFactor (n : ℕ) : ℕ := 4 ^ n * n * (n + 1)

def SubspaceLogDecoupledReduction : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ),
    SuccessiveMinimaExists → SuccessiveMinimaProductBound C₃ → ExceptionalGapCriterion C₇ →
    ExceptionalSubspaceListHeightBound → SubspaceOrthogonalVectorBound →
    ClearFormDenominatorsBound Cₛ → IntegralPointScalingBound Cₚ →
    SubspaceLogGapHeightBound G →
    SubspaceLogDecoupledBound (subspaceBoundFn G C₃ C₇ Cₛ Cₚ) logSubspaceOrthoFactor

def UnitSumNotExceptional : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)),
    IsExceptionalSubspace (unitSumForms (K := K) n) T → ∀ x : Fin (n + 1) → K, ∑ i, x i = 0 →
      (fun j : Fin n => x j.succ) ∈ T → ¬ NoVanishingSubsum x

def UnitSumLogReduction : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ : ℕ → ℕ → ℕ → ℕ) (Cₚ : ℕ → ℕ),
    SuccessiveMinimaExists → SuccessiveMinimaProductBound C₃ → ExceptionalGapCriterion C₇ →
    IntegralPointScalingBound Cₚ → SubspaceLogGapHeightBound G → UnitSumNotExceptional →
    UnitSumLogExplicitBound fun n d t => subspaceBoundFn G C₃ C₇ (fun _ _ _ => 0) Cₚ n (n + 1) d t

end FinalBranches

open FinalBranches

/-! ## Exceptional Subspaces for Unit-Sum Forms (`P.M35142`) -/

section UnitSumNotExceptional

-- Project 11 · P.M35142 · lines 10–35
private theorem pluckerCoords_dotProduct {R : Type} [CommRing R] {n s : ℕ} (v u : Fin s → Fin n → R) :
    pluckerCoords v ⬝ᵥ pluckerCoords u = (of fun a b => v a ⬝ᵥ u b).det := by
  have h : (of fun a b => v a ⬝ᵥ u b : Matrix (Fin s) (Fin s) R) =
      (of fun a i => v a i : Matrix (Fin s) (Fin n) R) * (of fun i b => u b i) := by
    ext a b
    simp [mul_apply, dotProduct]
  rw [h, BranchB1.cauchy_binet, dotProduct]
  refine Finset.sum_congr rfl fun I _ => ?_
  congr 1
  rw [← det_transpose]
  rfl

private theorem linearMap_eq_dotProduct {K : Type} [Field K] {n : ℕ} (f : (Fin n → K) →ₗ[K] K)
    (z : Fin n → K) : f z = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ z := by
  rw [LinearMap.pi_apply_eq_sum_univ f z, dotProduct]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

private theorem exists_orthogonal_nonvanishing {K : Type} [Field K] {n : ℕ} {T : Submodule K (Fin n → K)}
    {z : Fin n → K} (hz : z ∉ T) : ∃ y : Fin n → K, (∀ w ∈ T, y ⬝ᵥ w = 0) ∧ y ⬝ᵥ z ≠ 0 := by
  obtain ⟨f, hfz, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  refine ⟨fun i => f fun j => if i = j then 1 else 0, fun w hw => ?_, ?_⟩
  · rw [← linearMap_eq_dotProduct]
    have hfw : f w ∈ T.map f := Submodule.mem_map_of_mem hw
    rwa [hf, Submodule.mem_bot] at hfw
  · rwa [← linearMap_eq_dotProduct]

-- Project 11 · P.M35142 · lines 36–76
private theorem exists_dual_biorthogonal {K : Type} [Field K] {n k : ℕ} {u : Fin k → Fin n → K}
    (hu : LinearIndependent K u) :
    ∃ F : Fin k → Fin n → K, ∀ a b, F a ⬝ᵥ u b = if a = b then 1 else 0 := by
  classical
  let φ : (Fin k → K) →ₗ[K] (Fin n → K) := (of fun i b => u b i).mulVecLin
  have hφ : ∀ b, φ (Pi.single b 1) = u b := by
    intro b
    ext i
    simp [φ, mulVec, dotProduct, Pi.single_apply]
  have hker : LinearMap.ker φ = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro g hg
    have h0 : ∑ b, g b • u b = 0 := by
      ext i
      have hi := congrFun hg i
      simp only [φ, mulVecLin_apply, mulVec, dotProduct, of_apply, Pi.zero_apply] at hi
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← hi]
      exact Finset.sum_congr rfl fun b _ => mul_comm _ _
    funext b
    exact Fintype.linearIndependent_iff.mp hu g h0 b
  obtain ⟨ψ, hψ⟩ := φ.exists_leftInverse_of_injective hker
  refine ⟨fun a i => ψ (fun j => if i = j then 1 else 0) a, fun a b => ?_⟩
  have h1 : ψ (u b) = Pi.single b 1 := by
    rw [← hφ b, ← LinearMap.comp_apply, hψ, LinearMap.id_apply]
  have h2 := linearMap_eq_dotProduct ((LinearMap.proj a).comp ψ) (u b)
  simp only [LinearMap.comp_apply, LinearMap.proj_apply] at h2
  rw [← h2, h1, Pi.single_apply]

private theorem unitSumForms_mul_dotProduct {K : Type} [Field K] {n : ℕ} (y : Fin n → K) (c : K)
    (z : Fin n → K) (hz : y ⬝ᵥ z = 0) (r : Fin (n + 1)) :
    unitSumForms n r ⬝ᵥ (fun i => (c + y i) * z i) =
      (Fin.cons c (fun i => c + y i) : Fin (n + 1) → K) r * (unitSumForms n r ⬝ᵥ z) := by
  cases r using Fin.cases with
  | zero =>
    have hz' : ∑ i, y i * z i = 0 := hz
    simp only [unitSumForms, dotProduct, true_or, ite_true, one_mul, Fin.cons_zero, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, hz', add_zero]
  | succ i =>
    simp [unitSumForms, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]

-- Project 11 · P.M35142 · lines 77–202
private theorem exists_nonempty_subsum_zero_of_exceptional {K : Type} [Field K] [NumberField K] {n : ℕ}
    {T : Submodule K (Fin n → K)} (hT : IsExceptionalSubspace (unitSumForms (K := K) n) T) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ ∀ z ∈ T, ∑ i ∈ I, z i = 0 := by
  classical
  obtain ⟨_, hTtop, hTorth⟩ := hT
  set u := subspaceBasis T
  have huMem : ∀ b, u b ∈ T := fun b => (Module.finBasisOfFinrankEq K T rfl b).2
  have huSpan : Submodule.span K (Set.range u) = T := by
    have hr : Set.range u = T.subtype '' Set.range (Module.finBasisOfFinrankEq K T rfl) := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, Module.Basis.span_eq, Submodule.map_subtype_top]
  obtain ⟨z, -, hz⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hTtop)
  obtain ⟨y, hyT, hyz⟩ := exists_orthogonal_nonvanishing hz
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, y i₀ ≠ 0 :=
    Function.ne_iff.mp fun h => hyz (by simp [h, dotProduct])
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun i => -y i)
  set t : Fin n → K := fun i => c + y i
  have ht : ∀ i, t i ≠ 0 := by
    intro i h
    have h' : c + y i = 0 := h
    exact hc (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by linear_combination -h'⟩)
  set u' : Fin (Module.finrank K T) → Fin n → K := fun b i => t i * u b i with hu'
  have hmem : pluckerCoords u' ∈ orthFrameMinorSubmodule (unitSumForms (K := K) n) (pluckerCoords u) := by
    intro J hJ
    rw [frameMinorVector, pluckerCoords_dotProduct] at hJ ⊢
    have heq : (of fun a b => unitSumForms n (J a) ⬝ᵥ u' b) =
        of fun a b => (Fin.cons c t : Fin (n + 1) → K) (J a) * (unitSumForms n (J a) ⬝ᵥ u b) := by
      ext a b
      exact unitSumForms_mul_dotProduct y c (u b) (hyT _ (huMem b)) (J a)
    have hcol := det_mul_column (fun a => (Fin.cons c t : Fin (n + 1) → K) (J a))
      (of fun a b => unitSumForms (K := K) n (J a) ⬝ᵥ u b)
    simp only [of_apply] at hcol
    rw [heq, hcol, hJ, mul_zero]
  rw [hTorth, Submodule.mem_span_singleton] at hmem
  obtain ⟨γ, hγ⟩ := hmem
  have hu'Li : LinearIndependent K u' := by
    have huLi : LinearIndependent K u :=
      (Module.finBasisOfFinrankEq K T rfl).linearIndependent.map' T.subtype T.ker_subtype
    rw [Fintype.linearIndependent_iff] at huLi ⊢
    intro g hg
    apply huLi g
    ext i
    have hi := congrFun hg i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hu'] at hi ⊢
    have hi' : t i * ∑ b, g b * u b i = 0 := by
      rw [Finset.mul_sum, ← hi]
      exact Finset.sum_congr rfl fun b _ => by ring
    exact (mul_eq_zero.mp hi').resolve_left (ht i)
  obtain ⟨F, hF⟩ := exists_dual_biorthogonal hu'Li
  have hinv : ∀ b, u' b ∈ T := by
    intro b
    by_contra hb
    obtain ⟨y', hy'T, hy'u⟩ := exists_orthogonal_nonvanishing hb
    set v := Function.update F b y' with hv
    have h1 : pluckerCoords v ⬝ᵥ pluckerCoords u' = y' ⬝ᵥ u' b := by
      rw [pluckerCoords_dotProduct]
      have hupd : (of fun a d => v a ⬝ᵥ u' d) = updateRow 1 b (fun d => y' ⬝ᵥ u' d) := by
        ext a d
        by_cases h : a = b
        · subst h
          simp [hv]
        · simp [hv, h, hF, one_apply]
      rw [hupd, ← transpose_one, updateRow_transpose, det_transpose, ← cramer_apply, cramer_one,
        Module.End.one_apply]
    have h2 : pluckerCoords v ⬝ᵥ pluckerCoords u' = 0 := by
      rw [← hγ, dotProduct_smul, pluckerCoords_dotProduct, smul_eq_mul,
        det_eq_zero_of_row_eq_zero b (fun d => by simp [hv, hy'T _ (huMem d)]), mul_zero]
    exact hy'u (h1.symm.trans h2)
  have hmulMem : ∀ w ∈ T, (fun i => t i * w i) ∈ T := by
    intro w hw
    rw [← huSpan] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      exact hinv b
    | zero =>
      convert T.zero_mem using 1
      ext i
      simp
    | add w₁ w₂ _ _ h₁ h₂ =>
      convert T.add_mem h₁ h₂ using 1
      ext i
      simp [mul_add]
    | smul a w _ h =>
      convert T.smul_mem a h using 1
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
  have hpolyMem : ∀ S : Finset K, ∀ w ∈ T, (fun i => (∏ s ∈ S, (t i - s)) * w i) ∈ T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro w hw
      simpa using hw
    | insert s S hs ih =>
      intro w hw
      have h1 := ih w hw
      convert T.sub_mem (hmulMem _ h1) (T.smul_mem s h1) using 1
      ext i
      simp only [Finset.prod_insert hs, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  set S := (Finset.univ.image t).erase (t i₀)
  set P₀ := ∏ s ∈ S, (t i₀ - s)
  have hP₀ : P₀ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s hs => sub_ne_zero.mpr (Finset.ne_of_mem_erase hs).symm
  have hP : ∀ i, ∏ s ∈ S, (t i - s) = if t i = t i₀ then P₀ else 0 := by
    intro i
    split_ifs with h
    · rw [h]
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨h, Finset.mem_image_of_mem t
        (Finset.mem_univ i)⟩) (sub_self _)
  refine ⟨Finset.univ.filter fun i => t i = t i₀, ⟨i₀, by simp⟩, fun w hw => ?_⟩
  have hdot := hyT _ (hpolyMem S w hw)
  have heval : y ⬝ᵥ (fun i => (∏ s ∈ S, (t i - s)) * w i) =
      y i₀ * P₀ * ∑ i ∈ Finset.univ.filter fun i => t i = t i₀, w i := by
    rw [dotProduct, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hP i]
    split_ifs with h
    · have hy : y i = y i₀ := add_left_cancel (show c + y i = c + y i₀ from h)
      rw [hy]
      ring
    · simp
  rw [hdot] at heval
  exact (mul_eq_zero.mp heval.symm).resolve_left (mul_ne_zero hi₀ hP₀)

-- Project 11 · P.M35142 · lines 204–215
theorem unit_sum_not_exceptional : UnitSumNotExceptional := by
  intro n K _ _ T hT x _ hxMem hNoVan
  obtain ⟨I, hI, hIzero⟩ := exists_nonempty_subsum_zero_of_exceptional hT
  refine hNoVan (I.map (Fin.succEmb n)) hI.map ?_ ?_
  · intro h
    have h0 : (0 : Fin (n + 1)) ∈ I.map (Fin.succEmb n) := h ▸ Finset.mem_univ 0
    simp only [Finset.mem_map, Fin.coe_succEmb] at h0
    obtain ⟨i, _, hi⟩ := h0
    exact Fin.succ_ne_zero i hi
  · rw [Finset.sum_map]
    simpa using hIzero _ hxMem

end UnitSumNotExceptional

/-! ## Strict Rescaled Frame Logarithmic Bound (`P.M84365`) -/

section StrictRescaledLogVolume

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M84365 · lines 11–32
private theorem finiteLogShift_mul_log_norm_eq_neg_log (v : FinitePlace K) {y : K} (hy : y ≠ 0)
    (hyi : IsIntegral ℤ y) :
    (BranchB2.finiteLogShift v y : ℝ) * Real.log (finitePlaceNorm v) = -Real.log (v y) := by
  have hx : (⟨y, hyi⟩ : 𝓞 K) ≠ 0 := fun h => hy (by
    have h1 : y = ((0 : 𝓞 K) : K) := congrArg (fun z : 𝓞 K => (z : K)) h
    simpa using h1)
  obtain ⟨m, he⟩ : ∃ m : ℕ, v y * finitePlaceNorm v ^ m = 1 := ⟨_, by
    have h := FinitePlace.apply_mul_absNorm_pow_eq_one v hx
    exact h⟩
  have hN : 0 < Real.log (finitePlaceNorm v) := Real.log_pos (by linarith [BranchB2.two_le_place_norm v])
  have hNormPos : 0 < finitePlaceNorm v := by linarith [BranchB2.two_le_place_norm v]
  have hvPos : 0 < v y := FinitePlace.pos_iff.mpr hy
  have hlog : Real.log (v y) = -((m : ℝ) * Real.log (finitePlaceNorm v)) := by
    have h1 := congrArg Real.log he
    rw [Real.log_mul hvPos.ne' (pow_pos hNormPos m).ne', Real.log_pow, Real.log_one] at h1
    linarith
  have hk : BranchB2.finiteLogShift v y = m := by
    unfold BranchB2.finiteLogShift
    rw [hlog, neg_neg, mul_div_cancel_right₀ _ hN.ne']
    exact Nat.floor_natCast m
  rw [hk, hlog, neg_neg]

-- Project 11 · P.M84365 · lines 33–101
private theorem rescaled_frame_log_sum_le_strict {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (hL'int : ∀ r j, IsIntegral ℤ (L' r j))
    (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (fI w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x ≠ 0) :
    adelicLogVolume (AdelicFrame.ofLinearForms L' T fI fF)
        (fun v i => BranchB2.finiteLogShift v (L' (fF v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (fI w i) ⬝ᵥ x))) ≤
      Real.log (leftHandSide L T fI fF x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
  have hFinPos : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => BranchB2.finite_norm_pos v hx
  have hFinLeOne : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => BranchB2.finite_place_le_one_of_integral2 v (hxi j)) zero_le_one
  have hmNe : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hDot : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have hInfSum : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (fI w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (fI w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (fI w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (fI w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
          (Real.log (infiniteNorm w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (fI w i) := by exact_mod_cast hm _
      rw [hDot, map_mul, BranchB2.infinite_place_nat_cast,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (fI w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have hFinSum : ∀ v ∈ T, -∑ i, (BranchB2.finiteLogShift v (L' (fF v i) ⬝ᵥ x) : ℝ) * Real.log (finitePlaceNorm v) ≤
      ∑ i, (Real.log (v (L (fF v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
    intro v hv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hy : 0 < v (L (fF v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v hv i)
    have hy0 : L' (fF v i) ⬝ᵥ x ≠ 0 := by
      rw [hDot]
      exact mul_ne_zero (hmNe _) (hT v hv i)
    have hy' : 0 < v (L' (fF v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr hy0
    have hle : v (L' (fF v i) ⬝ᵥ x) ≤ v (L (fF v i) ⬝ᵥ x) := by
      rw [hDot, map_mul]
      exact mul_le_of_le_one_left (apply_nonneg v _)
        (BranchB2.finite_place_le_one_of_integral2 v (BranchB2.is_integral_nat_cast _))
    have h2 := finiteLogShift_mul_log_norm_eq_neg_log v hy0 (BranchB2.is_integral_dot_product (fun j => hL'int _ j) hxi)
    have h3 := Real.log_le_log hy' hle
    have h4 := Real.log_nonpos (hFinPos v).le (hFinLeOne v)
    linarith
  have hInfTotal := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hInfSum w
  have hFinTotal := Finset.sum_le_sum hFinSum
  rw [Finset.sum_add_distrib] at hInfTotal
  rw [Finset.sum_neg_distrib] at hFinTotal
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have hLhs := BranchB2.log_lhs_eq_sum_log_ratios L T fI fF hx hI hT
  simp only [adelicLogVolume, AdelicFrame.ofLinearForms]
  rw [e1] at hInfTotal
  linarith

end StrictRescaledLogVolume

/-! ## Decoupled Subspace Log-Defect Alternative and Reduction (`P.M19416`) -/

section SubspaceLogDefectAlternative

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M19416 · lines 15–40
private theorem subspaceLogDefect_eq_neg_log_lhs_div {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (fI w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x ≠ 0) :
    subspaceLogDefect L T fI fF x = -Real.log (leftHandSide L T fI fF x) / (Module.finrank ℚ K : ℝ) := by
  rw [BranchB2.log_lhs_eq_sum_log_ratios L T fI fF hx hI hT]
  unfold subspaceLogDefect
  congr 1
  have e1 : ∀ w : InfinitePlace K, ∑ i : Fin n, (w.mult : ℝ) * Real.log (infiniteNorm w x / w (L (fI w i) ⬝ᵥ x)) =
      -((w.mult : ℝ) * ∑ i, (Real.log (w (L (fI w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x))) := by
    intro w
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (BranchB2.infinite_norm_pos w hx).ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
    ring
  have e2 : ∀ v ∈ T, ∑ i : Fin n, Real.log (finiteNorm v x / v (L (fF v i) ⬝ᵥ x)) =
      -∑ i, (Real.log (v (L (fF v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
    intro v hv
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (BranchB2.finite_norm_pos v hx).ne' (FinitePlace.pos_iff.mpr (hT v hv i)).ne']
    ring
  rw [Finset.sum_congr rfl fun w _ => e1 w, Finset.sum_congr rfl e2, Finset.sum_neg_distrib,
    Finset.sum_neg_distrib]
  ring

-- Project 11 · P.M19416 · lines 42–445
set_option maxHeartbeats 800000 in
private theorem subspace_log_defect_alternative (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ)
    (Cₚ : ℕ → ℕ) (hMin : SuccessiveMinimaExists) (hMk : SuccessiveMinimaProductBound C₃)
    (hGapCrit : ExceptionalGapCriterion C₇) (hSP : IntegralPointScalingBound Cₚ)
    (hGapBound : SubspaceLogGapHeightBound G) {R d t : ℕ} (hn : 2 ≤ n)
    (hd : Module.finrank ℚ K = d) (L : Fin R → Fin n → K) (m : Fin R → ℕ) (hm : ∀ r, 0 < m r)
    (hInt : IntegralBoundedForms (fun r j => (m r : K) * L r j) (Cₛ n R d * (1 + listHeight L)))
    (hLogM : ∀ r, Real.log (m r) ≤ Cₛ n R d * (1 + listHeight L)) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin n → Fin R) (fF : FinitePlace K → Fin n → Fin R)
    (hF : Frames L T fI fF) {x : Fin n → K} (hx : x ≠ 0)
    (hA : (subspaceBoundFn G C₃ C₇ Cₛ Cₚ n R d t : ℝ) * archimedeanOverhead L < affineHeight x) :
    (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ (∃ U : Submodule K (Fin n → K), IsExceptionalSubspace L U ∧ x ∈ U) ∨
      subspaceLogDefect L T fI fF x ≤ ((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x +
        (n.choose 2 : ℝ) * (Real.log (placeNormProduct T) / (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨hHs, hLhsScale, hHtPos, -, -, -, hOvNonneg, hMinProps⟩ := BranchB2.height_and_frame_norm_properties
  by_cases hD0 : (∃ w i, L (fI w i) ⬝ᵥ x = 0) ∨ ∃ v ∈ T, ∃ i, L (fF v i) ⬝ᵥ x = 0
  · left
    rcases hD0 with ⟨w, i, h0⟩ | ⟨v, hv, i, h0⟩
    · exact ⟨fI w i, (hF.1 w).ne_zero i, h0⟩
    · exact ⟨fF v i, (hF.2 v hv).ne_zero i, h0⟩
  right
  push Not at hD0
  obtain ⟨hI, hT⟩ := hD0
  have hnPos : 0 < n := by omega
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hR : 0 < R := Fin.pos (fI w₀ ⟨0, hnPos⟩)
  have hdPos : 0 < d := by
    rw [← hd]
    exact Module.finrank_pos
  obtain ⟨hD, hT0, hL0, -⟩ := hOvNonneg K n R L T
  obtain ⟨_, hx0⟩ := hHtPos K n x hx
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hdPos
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hnPos
  have hRR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = archimedeanOverhead L := ⟨_, rfl⟩
  have hHeq : H = 1 + listHeight L + Real.log |(discr K : ℝ)| := by
    rw [hH]
    rfl
  have hH1 : 1 ≤ H := by
    rw [hHeq]
    linarith
  rw [← hH] at hA
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : ℝ, h₁ = (Cₛ n R d : ℝ) * (1 + listHeight L) := ⟨_, rfl⟩
  obtain ⟨L', hL'⟩ : ∃ L' : Fin R → Fin n → K, L' = fun r => (m r : K) • L r := ⟨_, rfl⟩
  have hL'entry : ∀ r j, L' r j = (m r : K) * L r j := fun r j => by rw [hL']; rfl
  have hL'int : IntegralBoundedForms L' h₁ := by
    intro r j
    rw [hL'entry, hh₁]
    exact hInt r j
  have hh₁Nonneg : 0 ≤ h₁ := by
    rw [hh₁]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hh₁Bound : h₁ ≤ (Cₛ n R d : ℝ) * H := by
    rw [hh₁]
    exact mul_le_mul_of_nonneg_left (by rw [hHeq]; linarith) (Nat.cast_nonneg _)
  have hLogM' : ∀ r, Real.log (m r) ≤ h₁ := fun r => by
    rw [hh₁]
    exact hLogM r
  have hmNe : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have hLiScale : ∀ g : Fin n → Fin R, LinearIndependent K (fun i => L (g i)) →
      LinearIndependent K (fun i => L' (g i)) := by
    intro g hg
    have h2 := hg.units_smul fun i => Units.mk0 (m (g i) : K) (hmNe _)
    convert h2 using 1
    funext i
    rw [hL']
    simp [Pi.smul_apply', Units.smul_def]
  have hF' : Frames L' T fI fF := ⟨fun w => hLiScale _ (hF.1 w), fun v hv => hLiScale _ (hF.2 v hv)⟩
  obtain ⟨μ, hμ, hμInt, hμInf, hμFin⟩ := hSP n d K hd x hx
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Cₚ d : ℝ) * (1 + Real.log |(discr K : ℝ)|) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hcBound : c ≤ (Cₚ d : ℝ) * H := by
    rw [hc]
    exact mul_le_mul_of_nonneg_left (by rw [hHeq]; linarith) (Nat.cast_nonneg _)
  obtain ⟨x', hx'⟩ : ∃ x' : Fin n → K, x' = μ • x := ⟨_, rfl⟩
  rw [← hx', ← hc] at hμInf
  rw [← hx', ← hc] at hμFin
  have hx'Ne : x' ≠ 0 := by
    rw [hx']
    exact smul_ne_zero hμ hx
  have hx'Int : ∀ j, IsIntegral ℤ (x' j) := fun j => by
    rw [hx']
    exact hμInt j
  have hDot' : ∀ r, L' r ⬝ᵥ x' = (m r : K) * μ * (L r ⬝ᵥ x) := by
    intro r
    rw [hL', hx']
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  have hI' : ∀ w i, L' (fI w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hDot']
    exact mul_ne_zero (mul_ne_zero (hmNe _) hμ) (hI w i)
  have hT' : ∀ v ∈ T, ∀ i, L' (fF v i) ⬝ᵥ x' ≠ 0 := fun v hv i => by
    rw [hDot']
    exact mul_ne_zero (mul_ne_zero (hmNe _) hμ) (hT v hv i)
  have hI'' : ∀ w i, L (fI w i) ⬝ᵥ x' ≠ 0 := fun w i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hI w i)
  have hT'' : ∀ v ∈ T, ∀ i, L (fF v i) ⬝ᵥ x' ≠ 0 := fun v hv i => by
    rw [hx', dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hμ (hT v hv i)
  have hgx' : affineHeight x' = affineHeight x := by
    rw [hx']
    exact hHs K n x μ hμ
  have hLhs' : leftHandSide L T fI fF x' = leftHandSide L T fI fF x := by
    rw [hx']
    exact hLhsScale K n R L T fI fF x μ hμ
  obtain ⟨a, ha⟩ : ∃ a : FinitePlace K → Fin n → ℕ,
      a = fun v i => BranchB2.finiteLogShift v (L' (fF v i) ⬝ᵥ x') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : InfinitePlace K → Fin n → ℝ,
      b = fun (w : InfinitePlace K) i => Real.log (w (L' (fI w i) ⬝ᵥ x')) := ⟨_, rfl⟩
  have hx'Lat : x' ∈ adelicLattice (AdelicFrame.ofLinearForms L' T fI fF) a := by
    rw [ha]
    exact BranchB2.mem_local_shift_point_of_integral L' T fI fF (fun r j => (hL'int r j).1) hx'Int hT'
  have hx'Norm : weightedSupNorm (AdelicFrame.ofLinearForms L' T fI fF) b x' = 1 := by
    rw [hb]
    exact BranchB2.weighted_sup_eq_one_of_log_values L' T fI fF hnPos hI'
  have hLogN0 : 0 ≤ Real.log n := Real.log_nonneg hnR
  have hLogNLe : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n)
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = affineHeight x + Real.log n + h₁ + c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    linarith
  have hwB : ∀ r (w : InfinitePlace K), Real.log (w (L' r ⬝ᵥ x')) ≤ B := by
    intro r w
    rcases eq_or_lt_of_le (apply_nonneg w (L' r ⬝ᵥ x')) with h0 | hpos
    · rw [← h0, Real.log_zero]
      exact hB0
    · rw [Real.log_le_iff_le_exp hpos]
      have h1 := BranchB2.infinite_place_dot_product_le w (fun j => (hL'int r j).2) x'
      have h2 := hμInf w
      calc w (L' r ⬝ᵥ x') ≤ n * Real.exp h₁ * infiniteNorm w x' := h1
        _ ≤ n * Real.exp h₁ * Real.exp (affineHeight x + c) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = Real.exp B := by
          rw [hB]
          simp only [Real.exp_add]
          rw [Real.exp_log (by linarith : (0 : ℝ) < n)]
          ring
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = R * (Real.log n + h₁ + c) := ⟨_, rfl⟩
  have hS₀0 : 0 ≤ S₀ := by
    rw [hS₀]
    exact mul_nonneg (by linarith) (by linarith)
  have hBS : B ≤ affineHeight x + S₀ := by
    rw [hB, hS₀]
    have := le_mul_of_one_le_left (by linarith : 0 ≤ Real.log n + h₁ + c) hRR
    linarith
  have hBnd : ∀ w i, b w i ≤ affineHeight x + S₀ := fun w i => by
    rw [hb]
    exact (hwB _ w).trans hBS
  have hVol : -adelicLogVolume (AdelicFrame.ofLinearForms L' T fI fF) a b ≤ d * (R * affineHeight x + S₀) := by
    have h1 := BranchB2.neg_frame_log_sum_le L' T fI fF hF' (fun r j => (hL'int r j).1) hx'Int hT' hB0 hwB
    rw [← ha, ← hb, hd] at h1
    calc _ ≤ R * d * B := h1
      _ = d * (R * affineHeight x + S₀) := by
          rw [hB, hS₀]
          ring
  obtain ⟨xs, lam, hMinBasis⟩ := hMin n R K L' T fI fF hF' a b
  obtain ⟨hLamPos, hlm⟩ := hMinProps K n R L' T fI fF hF' a b xs lam hMinBasis
  have hli : LinearIndependent K xs := hMinBasis.1
  have htop : prefixSpan xs n = ⊤ := BranchB2.initial_span_eq_top hli
  obtain ⟨k₀, hk₀Mem, hk₀Min⟩ : ∃ k₀, x' ∈ prefixSpan xs k₀ ∧ ∀ k < k₀, x' ∉ prefixSpan xs k := by
    classical
    have hex : ∃ k, x' ∈ prefixSpan xs k := ⟨n, by rw [htop]; exact Submodule.mem_top⟩
    exact ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hk₀1 : 1 ≤ k₀ := by
    rcases Nat.eq_zero_or_pos k₀ with h0 | h0
    · rw [h0, BranchB2.initial_span_zero, Submodule.mem_bot] at hk₀Mem
      exact absurd hk₀Mem hx'Ne
    · exact h0
  have hk₀n : k₀ ≤ n := by
    by_contra hcon
    push Not at hcon
    exact hk₀Min n hcon (by rw [htop]; exact Submodule.mem_top)
  have hLamK0 : lam ⟨k₀ - 1, by omega⟩ ≤ 1 := by
    have h1 := (hMinBasis.2 ⟨k₀ - 1, by omega⟩).2.2 x' hx'Lat (hk₀Min (k₀ - 1) (by omega))
    rwa [hx'Norm] at h1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ((C₃ n R d : ℝ) + C₇ n R d + Cₚ d + 1) * ((Cₛ n R d : ℝ) + 1) *
      ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = (G n R d (n ^ 2 * (t + 1) - 1)
      (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) := ⟨_, rfl⟩
  have hSubEq : (subspaceBoundFn G C₃ C₇ Cₛ Cₚ n R d t : ℝ) =
      8 * n ^ 2 * (t + 1) * M * (g + 1) + 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by
    rw [hM, hg]
    unfold subspaceBoundFn
    push_cast
    ring
  obtain ⟨_, hM1, hM2, hM3, hM4⟩ := BranchB2.explicit_size_factor_bounds (C₃ n R d) (C₇ n R d) (Cₛ n R d) (Cₚ d)
    n R d t (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1))
    (by omega) hR hM
  rw [← hg] at hM2 hM3 hM4
  have hg0 : 0 ≤ g := by
    rw [hg]
    exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ C₇ n R d := Nat.cast_nonneg _
  have hRn0 : (0 : ℝ) ≤ (R : ℝ) ^ n := by positivity
  have hTail0 : (0 : ℝ) ≤ 4 ^ n * n * (2 * Cₛ n R d + n + 1) := by positivity
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hScaleLt : ∀ X : ℝ, X ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) →
      X * H ≤ (subspaceBoundFn G C₃ C₇ Cₛ Cₚ n R d t : ℝ) * H := fun X hX =>
    mul_le_mul_of_nonneg_right (by rw [hSubEq]; linarith) hH0
  have hsS : fieldHeightOverhead K h₁ ≤ ((Cₛ n R d : ℝ) + 1) * H := by
    have e : fieldHeightOverhead K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have hDH : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [hHeq]
      linarith
    rw [e]
    linarith
  have hOvS₀ : fieldHeightOverhead K h₁ + S₀ ≤ M * H := by
    have e : fieldHeightOverhead K h₁ = 1 + h₁ + Real.log |(discr K : ℝ)| := rfl
    have hS₀' : (R : ℝ) * (Real.log n + h₁ + c) ≤
        R * (n * H + Cₛ n R d * H + Cₚ d * H) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have : (n : ℝ) ≤ n * H := le_mul_of_one_le_right (by linarith) hH1
      linarith
    have hM' : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + Cₚ d)) * H ≤ M * H :=
      mul_le_mul_of_nonneg_right hM1 hH0
    have hDH : 1 + Real.log |(discr K : ℝ)| ≤ H := by
      rw [hHeq]
      linarith
    have hAlg : ((Cₛ n R d : ℝ) + 1 + R * (n + Cₛ n R d + Cₚ d)) * H =
        H + Cₛ n R d * H + R * (n * H + Cₛ n R d * H + Cₚ d * H) := by
      ring
    rw [e, hS₀]
    linarith
  have hGapInput : (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) : ℝ) *
      (fieldHeightOverhead K h₁ + S₀) ≤ affineHeight x := by
    rw [← hg]
    have h1 : g * (fieldHeightOverhead K h₁ + S₀) ≤ g * (M * H) :=
      mul_le_mul_of_nonneg_left hOvS₀ hg0
    have h2 := hScaleLt (g * M) hM2
    have h3' : g * (M * H) = g * M * H := by ring
    linarith
  have hs₁ : ((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1 = (n : ℝ) ^ 2 * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ n ^ 2 * (t + 1) := Nat.mul_pos (pow_pos hnPos 2) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hu₁ : ((2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1) := by
    have h1 : 1 ≤ 2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (pow_pos hR n))
        (pow_pos hnPos 2)) (by omega)) (Nat.succ_pos t)
    rw [Nat.cast_sub h1]
    push_cast
    ring
  have hnNe : (n : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < n).ne'
  have htNe : (t : ℝ) + 1 ≠ 0 := by positivity
  have hnRNe : (n : ℝ) + R + 1 ≠ 0 := by positivity
  have hRnNe : (R : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by linarith)
  have hq : (0 : ℝ) < (n : ℝ) ^ 2 * ((t : ℝ) + 1) := mul_pos (pow_pos (by linarith) 2) (by linarith)
  by_cases hE : ∃ k, ∃ hk : k < n, k₀ ≤ k ∧
      Real.log (placeNormProduct T) / d + affineHeight x / (((n ^ 2 * (t + 1) - 1 : ℕ) : ℝ) + 1) ≤
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩)
  ·
    left
    obtain ⟨k, hk, hk₀k, hGap⟩ := hE
    have hk1 : 1 ≤ k := le_trans hk₀1 hk₀k
    have hω := hGapBound n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1)
      hn K hd L' h₁ hL'int hh₁Nonneg T fI fF hF' a b xs lam hMinBasis (affineHeight x) S₀ hS₀0 hBnd hVol k hk hk1 hGap
      hGapInput
    rw [hu₁] at hω
    have e1 : (R : ℝ) ^ n * (((n : ℝ) + R + 1) * affineHeight x /
        (2 * (R : ℝ) ^ n * (n : ℝ) ^ 2 * ((n : ℝ) + R + 1) * ((t : ℝ) + 1))) =
        affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      field_simp
    have e2 : (R : ℝ) ^ n * affineHeight (pluckerCoords (prefixVectors xs k hk.le)) ≤
        affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [← e1]
      exact mul_le_mul_of_nonneg_left hω hRn0
    have hC₇ : (C₇ n R d : ℝ) * fieldHeightOverhead K h₁ < affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have h1 : (C₇ n R d : ℝ) * fieldHeightOverhead K h₁ ≤ (C₇ n R d : ℝ) * (((Cₛ n R d : ℝ) + 1) * H) :=
        mul_le_mul_of_nonneg_left hsS h7
      have h2 := mul_le_mul_of_nonneg_right h1
        (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * 2)
      have h3' := hScaleLt _ hM3
      linarith
    rw [hs₁] at hGap
    have hN1 : 0 ≤ Real.log (placeNormProduct T) / d := div_nonneg hT0 (by linarith)
    have hOrth := hGapCrit n R d K hd L' h₁ hL'int hh₁Nonneg T fI fF hF' a b xs lam hMinBasis k hk hk1
      (by linarith)
    refine ⟨prefixSpan xs k, BranchB2.initial_span_rigid_of_wedge_span L hli hk hk1 ?_, ?_⟩
    · have e := BranchB2.wedge_kernel_space_smul_forms L hmNe (pluckerCoords (prefixVectors xs k hk.le))
      rw [← hL'] at e
      rw [← e]
      exact hOrth
    · have h1 : x' ∈ prefixSpan xs k := BranchB2.initial_span_mono xs hk₀k hk₀Mem
      have h2 : x = μ⁻¹ • x' := by rw [hx', smul_smul, inv_mul_cancel₀ hμ, one_smul]
      rw [h2]
      exact Submodule.smul_mem _ _ h1
  ·
    right
    push Not at hE
    obtain ⟨q, hq'⟩ : ∃ q : ℝ, q = affineHeight x / ((n : ℝ) ^ 2 * ((t : ℝ) + 1)) := ⟨_, rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = Real.log (placeNormProduct T) / d := ⟨_, rfl⟩
    have hdNe : (d : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < d).ne'
    have hq0 : 0 ≤ q := by
      rw [hq']
      exact div_nonneg hx0 hq.le
    have hν0 : 0 ≤ ν := by
      rw [hν]
      exact div_nonneg hT0 (by linarith)
    have hRatio : ∀ k (hk : k < n), k₀ ≤ k →
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < ν + q := by
      intro k hk hk₀k
      have := hE k hk hk₀k
      rwa [hs₁, ← hq', ← hν] at this
    have hsum := BranchB2.sum_log_le_of_successive_ratio_bound lam hLamPos hlm hk₀1 hk₀n (fun _ => hLamK0)
      (add_nonneg hν0 hq0) hRatio
    obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = affineHeight x / ((t : ℝ) + 1) := ⟨_, rfl⟩
    have hε'0 : 0 ≤ ε' := by
      rw [hε']
      positivity
    have hqHalf : q * ((n : ℝ) * ((n : ℝ) - 1) / 2) ≤ ε' / 2 := by
      have e : ε' / 2 - q * ((n : ℝ) * ((n : ℝ) - 1) / 2) = ε' / (2 * n) := by
        rw [hε', hq']
        field_simp
        ring
      have : 0 ≤ ε' / (2 * n) := by positivity
      linarith
    have hdν : (d : ℝ) * ν = Real.log (placeNormProduct T) := by
      rw [hν]
      field_simp
    have hch : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := Nat.cast_choose_two ℝ n
    have hdSumLog : (d : ℝ) * ∑ j : Fin n, Real.log (lam j) ≤
        (n.choose 2 : ℝ) * Real.log (placeNormProduct T) + d * (ε' / 2) := by
      have h1 := mul_le_mul_of_nonneg_left hsum (by linarith : (0 : ℝ) ≤ d)
      have h2 := mul_le_mul_of_nonneg_left hqHalf (by linarith : (0 : ℝ) ≤ d)
      have e : (d : ℝ) * ((ν + q) * ((n : ℝ) * ((n : ℝ) - 1) / 2)) =
          (n.choose 2 : ℝ) * (d * ν) + d * (q * ((n : ℝ) * ((n : ℝ) - 1) / 2)) := by
        rw [hch]
        ring
      rw [hdν] at e
      linarith
    have hMkBnd := hMk n R d K hd L' h₁ hL'int hh₁Nonneg T fI fF hF' a b xs lam hMinBasis
    rw [Real.log_prod (fun j _ => (hLamPos j).ne')] at hMkBnd
    have hVolLow := (abs_le.mp hMkBnd).1
    have hV := rescaled_frame_log_sum_le_strict L L' m hL'entry (fun r j => (hL'int r j).1) T fI fF hx'Ne hx'Int hm
      hLogM' hI'' hT''
    rw [← ha, ← hb, hd] at hV
    have hip : 0 < ∏ w : InfinitePlace K, infiniteNorm w x' ^ w.mult :=
      Finset.prod_pos fun w _ => pow_pos (BranchB2.infinite_norm_pos w hx'Ne) _
    have hfp : 0 < ∏ᶠ v : FinitePlace K, finiteNorm v x' := lt_of_lt_of_le (Real.exp_pos _) hμFin
    have hW : ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') ≤ d * affineHeight x + c := by
      have h1 : Real.log (relativeLogHeight x') = ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x') +
          Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') := by
        unfold relativeLogHeight
        rw [Real.log_mul hip.ne' hfp.ne',
          Real.log_prod (fun w _ => (pow_pos (BranchB2.infinite_norm_pos w hx'Ne) _).ne')]
        simp only [Real.log_pow]
      have h2 : Real.log (relativeLogHeight x') = d * affineHeight x := by
        have e : affineHeight x' = Real.log (relativeLogHeight x') / (Module.finrank ℚ K : ℝ) := rfl
        rw [← hgx', e, hd]
        field_simp
      have h3 : -c ≤ Real.log (∏ᶠ v : FinitePlace K, finiteNorm v x') :=
        (Real.le_log_iff_exp_le hfp).mpr hμFin
      linarith
    have hnW := mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
    have hC₃H : (C₃ n R d : ℝ) * fieldHeightOverhead K h₁ ≤
        d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) := by
      have h1 := mul_le_mul_of_nonneg_left hsS h3
      have h2 : (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H ≤
          d * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hnc : (n : ℝ) * c ≤ d * ((n : ℝ) * Cₚ d * H) := by
      have h1 := mul_le_mul_of_nonneg_left hcBound (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have h2 : (n : ℝ) * Cₚ d * H ≤ d * ((n : ℝ) * Cₚ d * H) :=
        le_mul_of_one_le_left (by positivity) hdR
      linarith
    have hndh₁ : (n : ℝ) * d * h₁ ≤ d * ((n : ℝ) * Cₛ n R d * H) := by
      have h1 := mul_le_mul_of_nonneg_left hh₁Bound (by positivity : (0 : ℝ) ≤ (n : ℝ) * d)
      linarith
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (n : ℝ) * (Cₚ d + Cₛ n R d + 1) +
        (C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) := ⟨_, rfl⟩
    have hZH : 2 * ((t : ℝ) + 1) * Z * H ≤ affineHeight x := by
      have := hScaleLt _ hM4
      rw [hZ]
      linarith
    have hZ2 : Z * H ≤ ε' / 2 := by
      rw [hε', div_div, le_div_iff₀ (by positivity)]
      linarith
    have hdZ := mul_le_mul_of_nonneg_left hZ2 (by linarith : (0 : ℝ) ≤ d)
    have hdZSum : (d : ℝ) * ((C₃ n R d : ℝ) * ((Cₛ n R d : ℝ) + 1) * H) + d * ((n : ℝ) * Cₚ d * H) +
        d * ((n : ℝ) * Cₛ n R d * H) ≤ d * (Z * H) := by
      have : (0 : ℝ) ≤ d * n * H := by positivity
      rw [hZ]
      linarith
    have hLogLhs : -Real.log (leftHandSide L T fI fF x) ≤
        d * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x) + (n.choose 2 : ℝ) * Real.log (placeNormProduct T) := by
      have e : (d : ℝ) * (((n : ℝ) + 1 / ((t : ℝ) + 1)) * affineHeight x) = n * (d * affineHeight x) + d * ε' := by
        rw [hε']
        ring
      rw [← hLhs', e]
      linarith
    rw [subspaceLogDefect_eq_neg_log_lhs_div L T fI fF hx hI hT, hd, div_le_iff₀ (by linarith : (0 : ℝ) < d)]
    have e : (n.choose 2 : ℝ) * (Real.log (placeNormProduct T) / d) * d = (n.choose 2 : ℝ) * Real.log (placeNormProduct T) := by
      rw [mul_assoc, div_mul_cancel₀ _ hdNe]
    rw [add_mul, e]
    linarith

-- Project 11 · P.M19416 · lines 447–479
theorem subspace_log_decoupled_reduction : SubspaceLogDecoupledReduction := by
  intro G C₃ C₇ Cₛ Cₚ hMin hMk hGapCrit hExcHeight hOrth hClear hSP hGapBound n R d t hn K _ _ hd L x hx hno hA T fI fF hF
  obtain ⟨-, -, -, -, -, hFormLe, hOvNonneg, -⟩ := BranchB2.height_and_frame_norm_properties
  obtain ⟨-, -, hL0, -⟩ := hOvNonneg K n R L T
  obtain ⟨m, hm, hInt, hLogM⟩ := hClear n R d K hd L
  have hB : ((logSubspaceOrthoFactor n : ℕ) : ℝ) = 4 ^ n * n * ((n : ℝ) + 1) := by
    unfold logSubspaceOrthoFactor
    push_cast
    ring
  have hc : (0 : ℝ) ≤ 4 ^ n * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases subspace_log_defect_alternative G C₃ C₇ Cₛ Cₚ hMin hMk hGapCrit hSP hGapBound hn hd L m hm hInt hLogM T fI fF hF
      hx hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩ | h
  · exfalso
    obtain ⟨_, h2⟩ := hFormLe K n R L r hr0
    refine hno (L r) hr0 ?_ hr
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * n * ((n : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        hn1) (by linarith)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ 1 + listHeight L) h4
    linarith
  · exfalso
    obtain ⟨y, hy0, hyU, hyh⟩ := hOrth n K U hU.2.1
    have hExc := hExcHeight n R K L U hU
    refine hno y hy0 ?_ (hyU x hxU)
    rw [hB]
    have key : listHeight L + n ≤ ((n : ℝ) + 1) * (1 + listHeight L) := by nlinarith
    have := mul_le_mul_of_nonneg_left key hc
    linarith
  · exact h

end SubspaceLogDefectAlternative

/-! ## Unit-Sum Log Reduction (`P.M64803`) -/

section UnitSumLogReduction

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

-- Project 11 · P.M64803 · lines 13–52
omit [NumberField K] in
private theorem ne_zero_of_noVanishingSubsum (hn : 2 ≤ n) {x : Fin (n + 1) → K}
    (hx : NoVanishingSubsum x) (i : Fin (n + 1)) : x i ≠ 0 := by
  have hne : ({i} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro h1
    have h2 := congrArg Finset.card h1
    rw [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at h2
    omega
  simpa using hx {i} (Finset.singleton_nonempty i) hne

omit [NumberField K] in
private theorem unitSumForms_dotProduct_ne_zero (hn : 2 ≤ n) {x : Fin (n + 1) → K} (hs : ∑ i, x i = 0)
    (hx : NoVanishingSubsum x) (r : Fin (n + 1)) :
    unitSumForms n r ⬝ᵥ (fun j : Fin n => x j.succ) ≠ 0 := by
  cases r using Fin.cases with
  | zero =>
    have e : unitSumForms (K := K) n 0 ⬝ᵥ (fun j : Fin n => x j.succ) = -x 0 := by
      have h2 := hs
      rw [Fin.sum_univ_succ] at h2
      simp only [unitSumForms, dotProduct, true_or, ite_true, one_mul]
      linear_combination h2
    rw [e]
    exact neg_ne_zero.mpr (ne_zero_of_noVanishingSubsum hn hx 0)
  | succ k =>
    have e : unitSumForms (K := K) n k.succ ⬝ᵥ (fun j : Fin n => x j.succ) = x k.succ := by
      simp [unitSumForms, dotProduct, Fin.succ_ne_zero, Fin.succ_inj]
    rw [e]
    exact ne_zero_of_noVanishingSubsum hn hx _

private theorem unitSumForms_integralBounded :
    IntegralBoundedForms (fun r j => ((1 : ℕ) : K) * unitSumForms (K := K) n r j)
      (((0 : ℕ) : ℝ) * (1 + listHeight (unitSumForms (K := K) n))) := by
  intro r j
  simp only [Nat.cast_zero, zero_mul, Real.exp_zero, Nat.cast_one, one_mul]
  unfold unitSumForms
  split_ifs
  · exact ⟨isIntegral_one, by simpa using (house_intCast (K := K) 1).le⟩
  · refine ⟨isIntegral_zero, ?_⟩
    have h0 : house (0 : K) = 0 := by simpa using house_intCast (K := K) 0
    rw [h0]
    exact zero_le_one

-- Project 11 · P.M64803 · lines 54–64
theorem unit_sum_log_reduction : UnitSumLogReduction := by
  intro G C₃ C₇ Cₚ hMin hMk hGapCrit hSP hGapBound hSub n d t hn K _ _ hd x hs hNoVan hA T fI fF hF
  have hy : (fun j : Fin n => x j.succ) ≠ 0 := fun h =>
    ne_zero_of_noVanishingSubsum hn hNoVan (Fin.succ ⟨0, by omega⟩) (congrFun h ⟨0, by omega⟩)
  rcases subspace_log_defect_alternative G C₃ C₇ (fun _ _ _ => 0) Cₚ hMin hMk hGapCrit hSP hGapBound hn hd
      (unitSumForms n) (fun _ => 1) (fun _ => Nat.one_pos) unitSumForms_integralBounded (fun _ => by simp)
      T fI fF hF hy hA with ⟨r, -, hr⟩ | ⟨U, hU, hyU⟩ | h
  · exact absurd hr (unitSumForms_dotProduct_ne_zero hn hs hNoVan r)
  · exact absurd hNoVan (hSub n K U hU x hs hyU)
  · exact h

end UnitSumLogReduction

/-! ## Finite-Place Total Sum vs. Excess Sum (`P.M28215`) -/

section FinitePlaceTotalSumBound

variable {K : Type} [Field K] [NumberField K]

-- Project 11 · P.M28215 · lines 11–36
private theorem finitePlaceTotalSum_le_excess_plus_log_norm {N : ℕ} (T : Finset (FinitePlace K))
    (a : FinitePlace K → Fin N → ℕ) :
    ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) ≤
      finitePlaceExcessSum T a + Real.log (placeNormProduct T) := by
  have hNormNe : ∀ v : FinitePlace K, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ≠ 0 := fun v => by
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]
      exact v.maximalIdeal.ne_bot
    exact_mod_cast this
  unfold finitePlaceExcessSum placeNormProduct
  rw [Real.log_prod (s := T) (f := fun v => (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ))
    (fun v _ => hNormNe v), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have hl : 0 ≤ Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
    apply Real.log_nonneg
    have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by exact_mod_cast hNormNe v
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have e : ((∑ i, a v i : ℕ) : ℝ) ≤ (((∑ i, a v i) - 1 : ℕ) : ℝ) + 1 := by
    have : ∑ i, a v i ≤ (∑ i, a v i) - 1 + 1 := by omega
    exact_mod_cast this
  rw [← Finset.sum_mul, ← Nat.cast_sum]
  calc ((∑ i, a v i : ℕ) : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)
      ≤ ((((∑ i, a v i) - 1 : ℕ) : ℝ) + 1) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
        mul_le_mul_of_nonneg_right e hl
    _ = _ := by ring

end FinitePlaceTotalSumBound

/-! ## Log-Gap Height Reduction (`P.M28638`) -/

section LogGapHeightReduction

-- Project 11 · P.M28638 · lines 10–575
set_option maxHeartbeats 1600000 in
theorem log_gap_height_reduction : LogGapHeightReduction := by
  intro bound C₃ C₄ hH hM hE hCB hDAux hUProp hDual n R d s u hn K _ _ hd L h₁ hL hh₁ T fI fF hF a b x lam
    hMinBasis h S₀ hS₀ hb hV k hk hk1 hGapLe hG
  classical
  set X := fieldHeightOverhead K h₁ + S₀ with hX
  set gapConst : ℝ := (gapHeightConst bound C₃ C₄ n R d s u : ℝ) with hGapConstDef
  set auxBound := bound (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u with hAuxBoundDef
  have hd1 : (1 : ℝ) ≤ d := by
    rw [← hd]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr Module.finrank_pos.ne'
  have hd0 : (0 : ℝ) ≤ d := by linarith
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    rw [← Int.cast_abs]
    exact_mod_cast this
  have hT0 : 0 ≤ Real.log (placeNormProduct T) := by
    apply Real.log_nonneg
    unfold placeNormProduct
    calc (1 : ℝ) = ∏ v ∈ T, (1 : ℝ) := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun v _ => by
        have : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
          rw [Ne, Ideal.absNorm_eq_zero_iff]
          exact v.maximalIdeal.ne_bot
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hOv1 : 1 ≤ fieldHeightOverhead K h₁ := by simp only [fieldHeightOverhead]; linarith
  have hh₁X : h₁ ≤ X := by simp only [hX, fieldHeightOverhead]; linarith
  have hOvX : fieldHeightOverhead K h₁ ≤ X := by simp only [hX]; linarith
  have hS₀X : S₀ ≤ X := by simp only [hX]; linarith
  have hX1 : 1 ≤ X := by linarith
  have hC₃0 : (0 : ℝ) ≤ C₃ n R d := Nat.cast_nonneg _
  have hC₄0 : (0 : ℝ) ≤ C₄ n R d := Nat.cast_nonneg _
  have hAux0 : (0 : ℝ) ≤ auxBound := Nat.cast_nonneg _
  have hFac1 : (1 : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hGapConstLower : ((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + auxBound) ≤ gapConst := by
    have hsum : (auxBound : ℝ) ≤ ∑ j ∈ Finset.range n,
        (bound (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) :=
      Finset.single_le_sum
        (f := fun j => (bound (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr hk)
    have e1 : ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + R + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + auxBound)
        ≤ ((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + R + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * ((s : ℝ) + 1) * (1 + ∑ j ∈ Finset.range n,
            (bound (n.choose j) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ)) := by
          gcongr
      _ = gapConst := by
          simp only [hGapConstDef, gapHeightConst]
          push_cast
          ring
  have hC1 : (1 : ℝ) ≤ (C₃ n R d : ℝ) + C₄ n R d + 1 := by linarith
  have hP1 : 1 ≤ ((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) := by
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC1 h2) h3
  have hs1 : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hP2 : 1 ≤ ((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 (by linarith)
  have hFacAuxLe : ((n.factorial : ℝ) + 1) * auxBound ≤ gapConst := by
    refine le_trans ?_ hGapConstLower
    have e2 : 1 ≤ ((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
        ((s : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hP1 hs1
    calc ((n.factorial : ℝ) + 1) * auxBound ≤ ((n.factorial : ℝ) + 1) * (1 + auxBound) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((s : ℝ) + 1)) *
          (((n.factorial : ℝ) + 1) * (1 + auxBound)) := le_mul_of_one_le_left (by positivity) e2
      _ = _ := by ring
  have hPolyLe : ((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
      ((n.factorial : ℝ) + 1) ≤ gapConst := by
    refine le_trans ?_ hGapConstLower
    have e2 : 1 ≤ ((s : ℝ) + 1) * (1 + auxBound) := one_le_mul_of_one_le_of_one_le hs1 (by linarith)
    calc ((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)
        ≤ (((C₃ n R d : ℝ) + C₄ n R d + 1) * ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1)) * (((s : ℝ) + 1) * (1 + auxBound)) :=
          le_mul_of_one_le_right (by linarith) e2
      _ = _ := by ring
  have hFacCLe : 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + C₄ n R d + 1) ≤ gapConst := by
    refine le_trans ?_ hGapConstLower
    have t1 : 2 * (n.factorial : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) * ((n.factorial : ℝ) + 1) *
        (1 + auxBound) := by
      have a1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by linarith
      have a2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := one_le_pow₀ (by linarith)
      have a3 : (n.factorial : ℝ) ≤ n.factorial + 1 := by linarith
      have a4 : (1 : ℝ) ≤ 1 + auxBound := by linarith
      calc 2 * (n.factorial : ℝ) = 1 * 2 * n.factorial * 1 := by ring
        _ ≤ _ := by gcongr
    calc 2 * ((s : ℝ) + 1) * n.factorial * ((C₃ n R d : ℝ) + C₄ n R d + 1)
        = (((C₃ n R d : ℝ) + C₄ n R d + 1) * ((s : ℝ) + 1)) * (2 * n.factorial) := by ring
      _ ≤ (((C₃ n R d : ℝ) + C₄ n R d + 1) * ((s : ℝ) + 1)) * (((n : ℝ) + 2) ^ 2 * ((d : ℝ) + 1) *
          ((n.factorial : ℝ) + 1) * (1 + auxBound)) := mul_le_mul_of_nonneg_left t1 (by positivity)
      _ = _ := by ring
  have hGapConst1 : 1 ≤ gapConst := le_trans hP2 hPolyLe
  have hGX : gapConst * X ≤ h := hG
  have hXh : X ≤ h := le_trans (le_mul_of_one_le_left (by linarith) hGapConst1) hGX
  have hhPos : 0 < h := by linarith
  have hnPos : 0 < n := by omega
  have hmono : Monotone lam := BranchB2.successiveMinima_monotone hMinBasis
  have hx0 := (hMinBasis.2 ⟨0, hnPos⟩).1
  have hLam0Low := BranchB2.twisted_norm_lower_bound_of_integral hDAux hL hh₁ T fI fF hF.1 b (h + S₀) hb
    (x ⟨0, hnPos⟩) hx0.1 (hMinBasis.1.ne_zero _)
  rw [← (hMinBasis.2 ⟨0, hnPos⟩).2.1, hd] at hLam0Low
  have hExpLowPos : 0 < Real.exp (-(h + S₀)) *
      (((n.factorial : ℝ) * Real.exp (n * h₁)) ^ (d + 1))⁻¹ := by positivity
  have hLam0Pos : 0 < lam ⟨0, hnPos⟩ := lt_of_lt_of_le hExpLowPos hLam0Low
  have hLamPos : ∀ i, 0 < lam i := fun i =>
    lt_of_lt_of_le hLam0Pos (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  have hLogFac0 : 0 ≤ Real.log n.factorial := Real.log_nonneg hFac1
  have hLogLam0Low : -(h + S₀) - ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
      Real.log (lam ⟨0, hnPos⟩) := by
    have := Real.log_le_log hExpLowPos hLam0Low
    rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv, Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
    push_cast at this
    linarith
  have hLogLam0Le : ∀ i, Real.log (lam ⟨0, hnPos⟩) ≤ Real.log (lam i) := fun i =>
    Real.log_le_log hLam0Pos (hmono (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)))
  set sumLogLam := ∑ i, Real.log (lam i) with hSumLogLamDef
  have hMk := hM n R d K hd L h₁ hL hh₁ T fI fF hF a b x lam hMinBasis
  rw [Real.log_prod (s := Finset.univ) (f := lam) (fun i _ => (hLamPos i).ne')] at hMk
  have hVolUpper : (d : ℝ) * sumLogLam + adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b ≤
      C₃ n R d * fieldHeightOverhead K h₁ :=
    (abs_le.mp hMk).2
  have hSumLogUpper : sumLogLam ≤ R * h + S₀ + C₃ n R d * fieldHeightOverhead K h₁ := by
    have h2 : (C₃ n R d : ℝ) * fieldHeightOverhead K h₁ ≤ d * (C₃ n R d * fieldHeightOverhead K h₁) :=
      le_mul_of_one_le_left (mul_nonneg hC₃0 (by linarith)) hd1
    have : (d : ℝ) * sumLogLam ≤ d * (R * h + S₀ + C₃ n R d * fieldHeightOverhead K h₁) := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hkPred : k - 1 < n := by omega
  set gapLog := Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, hkPred⟩) with hGapLogDef
  have hGapLe' : Real.log (placeNormProduct T) / d + h / ((s : ℝ) + 1) ≤ gapLog := hGapLe
  have hGapDiv : h / ((s : ℝ) + 1) ≤ gapLog := by linarith [div_nonneg hT0 hd0]
  have hGap0 : 0 ≤ gapLog := le_trans (div_nonneg hhPos.le (by positivity)) hGapDiv
  obtain ⟨g, π, hgLat, hgTri, hgBnd⟩ := hE n R d K hd L h₁ hL hh₁ T fI fF hF a b x lam hMinBasis
  have hgUni : ∀ j, ∃ t : Fin n → K, (∀ i, j ≤ i → t i = 0) ∧ g j = x j + ∑ i, t i • x i :=
    fun j => by
      obtain ⟨t, -, htZero, htEq⟩ := hgTri j
      exact ⟨t, htZero, htEq⟩
  have hWedgeInv := BranchB2.wedge_unipotent_invariant hgUni k hk.le
  obtain ⟨ξ, y, hξNe, hξHt, hyLi, hξOrth, hyPluck⟩ :=
    hDual K n k hk g (BranchB2.linearIndependent_unipotent hMinBasis.1 hgUni)
  have hp1 : 1 ≤ n - k := by omega
  have hkp : k + (n - k) = n := by omega
  have hgint : ∀ j i, IsIntegral ℤ (g j i) := fun j i => (hgLat j).1 i
  have hyint : ∀ c i, IsIntegral ℤ (y c i) := fun c i => by
    obtain ⟨J, hJ, -, hyc⟩ := hyPluck c
    rw [hyc]
    exact BranchB2.isIntegral_det_of_entries _ fun _ _ => hgint _ _
  let y' : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) → 𝓞 K :=
    fun c i => ⟨y c i, hyint c i⟩
  have hLint : ∀ r j, IsIntegral ℤ (L r j) := fun r j => (hL r j).1
  have hDetInf : ∀ w, (BranchB2.shearMatrix2 L (fI w)).det ≠ 0 := fun w => BranchB2.det_ne_zero_of_independent_rows (hF.1 w)
  have hDetFin : ∀ v ∈ T, (BranchB2.shearMatrix2 L (fF v)).det ≠ 0 :=
    fun v hv => BranchB2.det_ne_zero_of_independent_rows (hF.2 v hv)
  let tailSet : Finset (Fin n) :=
    Finset.univ.image fun a : Fin (n - k) => (⟨k + a.val, by have := a.isLt; omega⟩ : Fin n)
  let cond : InfinitePlace K → Fin (n.choose (n - k)) → Prop := fun w I =>
    Finset.univ.image (fun a => (π w).symm (subsetEmb n (n - k) I a)) = tailSet
  let rat : ℝ := lam ⟨k - 1, hkPred⟩ / lam ⟨k, hk⟩
  let F : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => if cond w I then rat else 1
  let Bw : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I =>
    (n - k).factorial * Real.exp (C₄ n R d * fieldHeightOverhead K h₁) ^ (n - k) *
      (∏ j, Real.exp (b w (subsetEmb n (n - k) I j))) *
      ((∏ j, lam ((π w).symm (subsetEmb n (n - k) I j))) * F w I)
  have hRatPos : 0 < rat := div_pos (hLamPos _) (hLamPos _)
  have hRatLe1 : rat ≤ 1 := (div_le_one (hLamPos _)).mpr (hmono (Fin.mk_le_mk.mpr (Nat.sub_le k 1)))
  have hF0 : ∀ w I, 0 < F w I := fun w I => by
    simp only [F]
    split_ifs
    · exact hRatPos
    · exact one_pos
  have hBwPos : ∀ w I, 0 < Bw w I := fun w I => by
    have hP : 0 < ∏ j, lam ((π w).symm (subsetEmb n (n - k) I j)) :=
      Finset.prod_pos fun _ _ => hLamPos _
    exact mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => Real.exp_pos _))
      (mul_pos hP (hF0 w I))
  have hinj : ∀ (w : InfinitePlace K) (I : Fin (n.choose (n - k))),
      Function.Injective fun a => (π w).symm (subsetEmb n (n - k) I a) :=
    fun w I => (π w).symm.injective.comp (BranchB2.subset_enum_injective n (n - k) I)
  have hwy : ∀ w I c, w ((compoundMatrix (n - k) (BranchB2.shearMatrix2 L (fI w)) *ᵥ y c) I) ≤ Bw w I := by
    intro w I c
    obtain ⟨J, hJ, hJlt, hyc⟩ := hyPluck c
    rw [hyc, ← (hCB K n (n - k) (BranchB2.shearMatrix2 L (fI w)) (BranchB2.shearMatrix2 L (fI w))).2.2]
    have hDet := hDAux K w.1 (n - k)
      (Matrix.of fun a b' => (BranchB2.shearMatrix2 L (fI w) *ᵥ g (J.orderEmbOfFin hJ b')) (subsetEmb n (n - k) I a))
      (fun a => Real.exp (b w (subsetEmb n (n - k) I a)))
      (fun a => lam ((π w).symm (subsetEmb n (n - k) I a))) (fun b' => lam (J.orderEmbOfFin hJ b'))
      (Real.exp (C₄ n R d * fieldHeightOverhead K h₁))
      (Real.exp_pos _).le (fun _ => (Real.exp_pos _).le) (fun _ => (hLamPos _).le)
      (fun _ => (hLamPos _).le) (fun a b' => by
        have h1 := hgBnd w ((π w).symm (subsetEmb n (n - k) I a)) (J.orderEmbOfFin hJ b')
        rw [Equiv.apply_symm_apply, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h1
        refine le_of_le_of_eq h1 ?_
        ring)
    have hMinProd : min (∏ a, lam ((π w).symm (subsetEmb n (n - k) I a)))
        (∏ b', lam (J.orderEmbOfFin hJ b')) ≤
        (∏ a, lam ((π w).symm (subsetEmb n (n - k) I a))) * F w I := by
      by_cases hc : cond w I
      · simp only [F, rat, hc, ↓reduceIte]
        have e1 : ∏ i ∈ Finset.univ.image (fun a => (π w).symm (subsetEmb n (n - k) I a)), lam i =
            ∏ a, lam ((π w).symm (subsetEmb n (n - k) I a)) :=
          Finset.prod_image fun a _ b' _ hab => hinj w I hab
        have e2 : ∏ i ∈ tailSet, lam i = ∏ a : Fin (n - k), lam ⟨k + a.val, by have := a.isLt; omega⟩ :=
          Finset.prod_image fun a _ b' _ hab => Fin.ext (by simpa using hab)
        have hc' : Finset.univ.image (fun a => (π w).symm (subsetEmb n (n - k) I a)) = tailSet := hc
        have key := BranchB2.prod_shift_le_of_monotone hkp hk1 hp1 lam (fun i => (hLamPos i).le) hmono J hJ hJlt
        refine (min_le_right _ _).trans ?_
        rw [← e1, hc', e2, mul_div_assoc', le_div_iff₀ (hLamPos _)]
        exact le_of_le_of_eq key (mul_comm _ _)
      · simp only [F, hc, ↓reduceIte, mul_one]
        exact min_le_left _ _
    calc w (pluckerCoords (fun b' => BranchB2.shearMatrix2 L (fI w) *ᵥ g (J.orderEmbOfFin hJ b')) I)
        = w.1 (Matrix.of fun a b' =>
            (BranchB2.shearMatrix2 L (fI w) *ᵥ g (J.orderEmbOfFin hJ b')) (subsetEmb n (n - k) I a)).det := rfl
      _ ≤ _ := hDet
      _ ≤ Bw w I := by
        simp only [Bw]
        gcongr
  have hLogF0 : ∀ w I, Real.log (F w I) ≤ 0 := fun w I => by
    simp only [F]
    split_ifs
    · exact Real.log_nonpos hRatPos.le hRatLe1
    · simp
  have hLogBw : ∀ w I, Real.log (Bw w I) = Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁) + ∑ j, b w (subsetEmb n (n - k) I j) +
      ∑ j, Real.log (lam ((π w).symm (subsetEmb n (n - k) I j))) + Real.log (F w I) := fun w I => by
    have hf : ((n - k).factorial : ℝ) ≠ 0 := by positivity
    have he : Real.exp (C₄ n R d * fieldHeightOverhead K h₁) ^ (n - k) ≠ 0 := by positivity
    have hP1 : ∏ j, Real.exp (b w (subsetEmb n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => Real.exp_pos _).ne'
    have hP2 : ∏ j, lam ((π w).symm (subsetEmb n (n - k) I j)) ≠ 0 :=
      (Finset.prod_pos fun _ _ => hLamPos _).ne'
    simp only [Bw]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hf he) hP1) (mul_ne_zero hP2 (hF0 w I).ne'),
      Real.log_mul (mul_ne_zero hf he) hP1, Real.log_mul hf he, Real.log_mul hP2 (hF0 w I).ne',
      Real.log_pow, Real.log_exp,
      Real.log_prod (s := Finset.univ) (f := fun j => Real.exp (b w (subsetEmb n (n - k) I j)))
        (fun j _ => (Real.exp_pos _).ne'),
      Real.log_prod (s := Finset.univ) (f := fun j => lam ((π w).symm (subsetEmb n (n - k) I j)))
        (fun j _ => (hLamPos _).ne')]
    simp only [Real.log_exp]
    ring
  have hSumLogF : ∀ w, ∑ I, Real.log (F w I) ≤ -gapLog := fun w => by
    let S : Finset (Fin n) := tailSet.map (π w).toEmbedding
    have hTailCard : tailSet.card = n - k := by
      rw [Finset.card_image_of_injective _ (fun a b' hab => Fin.ext (by simpa using hab))]
      simp
    have hS : S.card = n - k := by simp only [S, Finset.card_map, hTailCard]
    have hr : subsetEmb n (n - k) (subsetCardEquiv n (n - k) ⟨S, hS⟩) = S.orderEmbOfFin hS := by
      simp [subsetEmb]
    have hc : cond w (subsetCardEquiv n (n - k) ⟨S, hS⟩) := by
      show Finset.univ.image
        (fun a => (π w).symm (subsetEmb n (n - k) (subsetCardEquiv n (n - k) ⟨S, hS⟩) a)) = tailSet
      have e1 : (Finset.univ.image (S.orderEmbOfFin hS)).image (π w).symm =
          Finset.univ.image (fun a => (π w).symm (S.orderEmbOfFin hS a)) := by
        rw [Finset.image_image]
        rfl
      rw [hr, ← e1, Finset.image_orderEmbOfFin_univ]
      simp only [S]
      rw [Finset.map_eq_image, Finset.image_image]
      simp
    obtain ⟨I₀, hI₀⟩ : ∃ I₀, cond w I₀ := ⟨_, hc⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ I₀)]
    have h1 : ∑ I ∈ Finset.univ.erase I₀, Real.log (F w I) ≤ 0 :=
      Finset.sum_nonpos fun I _ => hLogF0 w I
    have h2 : Real.log (F w I₀) = -gapLog := by
      simp only [F, hI₀, ↓reduceIte, rat, hGapLogDef]
      rw [← inv_div, Real.log_inv]
    linarith
  have hSubLogLam : ∀ w I, ∑ j, Real.log (lam ((π w).symm (subsetEmb n (n - k) I j))) ≤
      sumLogLam - k * Real.log (lam ⟨0, hnPos⟩) := fun w I => by
    let S' := Finset.univ.image fun j => (π w).symm (subsetEmb n (n - k) I j)
    have h1 : ∑ j, Real.log (lam ((π w).symm (subsetEmb n (n - k) I j))) =
        ∑ i ∈ S', Real.log (lam i) :=
      (Finset.sum_image (s := Finset.univ) (f := fun i => Real.log (lam i))
        fun a _ b' _ hab => hinj w I hab).symm
    have hcard : S'.card = n - k := by
      have := Finset.card_image_of_injective (Finset.univ : Finset (Fin (n - k))) (hinj w I)
      simpa using this
    have h2 : ∑ i ∈ S', Real.log (lam i) + ∑ i ∈ S'ᶜ, Real.log (lam i) = sumLogLam :=
      Finset.sum_add_sum_compl _ _
    have hc : S'ᶜ.card = k := by rw [Finset.card_compl, hcard, Fintype.card_fin]; omega
    have h3 : (k : ℝ) * Real.log (lam ⟨0, hnPos⟩) ≤ ∑ i ∈ S'ᶜ, Real.log (lam i) := by
      calc (k : ℝ) * Real.log (lam ⟨0, hnPos⟩) = ∑ i ∈ S'ᶜ, Real.log (lam ⟨0, hnPos⟩) := by
            rw [Finset.sum_const, hc, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun i _ => hLogLam0Le i
    linarith
  have hcast : ((n - k : ℕ) : ℝ) = n - k := by rw [Nat.cast_sub hk.le]
  have hSubB : ∀ w I, ∑ j, b w (subsetEmb n (n - k) I j) ≤ ((n : ℝ) - k) * (h + S₀) := fun w I => by
    calc ∑ j, b w (subsetEmb n (n - k) I j) ≤ ∑ j : Fin (n - k), (h + S₀) :=
          Finset.sum_le_sum fun j _ => hb w _
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcast]
  have hLogFacLe : Real.log n.factorial ≤ n.factorial := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < n.factorial)
    linarith
  have hLogSubFac : Real.log ((n - k).factorial) ≤ Real.log n.factorial :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.sub_le n k))
  have hkR : (k : ℝ) ≤ n := by exact_mod_cast hk.le
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hCs : (0 : ℝ) ≤ C₄ n R d * fieldHeightOverhead K h₁ := mul_nonneg hC₄0 (by linarith)
  have hC3Ov : (0 : ℝ) ≤ C₃ n R d * fieldHeightOverhead K h₁ := mul_nonneg hC₃0 (by linarith)
  have hMainDom : ((n : ℝ) + 1) * S₀ + Real.log n.factorial + n * (C₄ n R d * fieldHeightOverhead K h₁) +
      C₃ n R d * fieldHeightOverhead K h₁ + k * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤ h := by
    have r1 : (n : ℝ) * h₁ ≤ n * X := mul_le_mul_of_nonneg_left hh₁X (Nat.cast_nonneg _)
    have r2 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
    have r3 : Real.log n.factorial + n * h₁ ≤ (n.factorial + n) * X := by linarith
    have hA : 0 ≤ Real.log n.factorial + n * h₁ := by
      have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hh₁
      linarith
    have hkd : (k : ℝ) * ((d : ℝ) + 1) ≤ n * ((d : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hkR (by linarith)
    have hkdTerm : (k : ℝ) * ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁) ≤
        n * ((d : ℝ) + 1) * ((n.factorial + n) * X) :=
      le_trans (mul_le_mul_of_nonneg_right hkd hA) (mul_le_mul_of_nonneg_left r3 (by positivity))
    have hPoly := BranchB2.constants_poly_le n d (C₃ n R d) (C₄ n R d) (by omega)
    have hC4Term : (n : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁) ≤ n * (C₄ n R d * X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hOvX hC₄0) (Nat.cast_nonneg _)
    have hC3Term : (C₃ n R d : ℝ) * fieldHeightOverhead K h₁ ≤ C₃ n R d * X := mul_le_mul_of_nonneg_left hOvX hC₃0
    have hS0Term : ((n : ℝ) + 1) * S₀ ≤ ((n : ℝ) + 1) * X := mul_le_mul_of_nonneg_left hS₀X (by positivity)
    have hSumDom : (((n : ℝ) + 1) + n.factorial + n * C₄ n R d + C₃ n R d +
        n * ((d : ℝ) + 1) * (n.factorial + n)) * X ≤ gapConst * X :=
      mul_le_mul_of_nonneg_right (hPoly.trans hPolyLe) (by linarith)
    linarith
  have hJpos : 0 < ((n : ℝ) + R + 1) * h := mul_pos (by positivity) hhPos
  have hLogBwLe : ∀ w I, Real.log (Bw w I) ≤ ((n : ℝ) + R + 1) * h := fun w I => by
    rw [hLogBw]
    have e2 : ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁) ≤ n * (C₄ n R d * fieldHeightOverhead K h₁) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hCs
    have hNegLam : (k : ℝ) * (-(Real.log (lam ⟨0, hnPos⟩))) ≤
        k * ((h + S₀) + ((d : ℝ) + 1) * (Real.log n.factorial + n * h₁)) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0
    linarith [hSubB w I, hSubLogLam w I, hLogF0 w I]
  set J : ℝ := ((n : ℝ) + R + 1) * h with hJdef
  have hJne : J ≠ 0 := hJpos.ne'
  let c : InfinitePlace K → Fin (n.choose (n - k)) → ℝ := fun w I => Real.log (Bw w I) / J
  have hcExp : ∀ w I, Real.exp (c w I * J) = Bw w I := fun w I => by
    simp only [c]
    rw [div_mul_cancel₀ _ hJne, Real.exp_log (hBwPos w I)]
  have hc1 : ∀ w I, c w I ≤ 1 := fun w I => (div_le_one hJpos).mpr (hLogBwLe w I)
  have hper : ∀ w, ∑ I, Real.log (Bw w I) ≤
      (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁)) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ r, b w r +
      ((n - 1).choose (n - k - 1) : ℝ) * sumLogLam - gapLog := fun w => by
    rw [Finset.sum_congr rfl fun I _ => hLogBw w I]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have s1 := BranchB2.sum_over_all_subsets hp1 (b w)
    have hPermSum : ∑ r, Real.log (lam ((π w).symm r)) = sumLogLam :=
      Equiv.sum_comp (π w).symm fun i => Real.log (lam i)
    have s2 : ∑ I : Fin (n.choose (n - k)), ∑ j, Real.log (lam ((π w).symm (subsetEmb n (n - k) I j))) =
        ((n - 1).choose (n - k - 1) : ℝ) * sumLogLam := by
      rw [← hPermSum]
      exact BranchB2.sum_over_all_subsets hp1 fun r => Real.log (lam ((π w).symm r))
    have := hSumLogF w
    linarith
  have hMultSum : ∑ w : InfinitePlace K, (w.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hm0 : (0 : ℝ) ≤ ((n - 1).choose (n - k - 1) : ℝ) := Nat.cast_nonneg _
  let a' : FinitePlace K → Fin (n.choose (n - k)) → ℕ := fun v I => ∑ j, a v (subsetEmb n (n - k) I j)
  have hFinLogSum : ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) =
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finitePlaceNorm v) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hs : ∑ I : Fin (n.choose (n - k)), ∑ j, (a v (subsetEmb n (n - k) I j) : ℝ) =
        ((n - 1).choose (n - k - 1) : ℝ) * ∑ i, (a v i : ℝ) :=
      BranchB2.sum_over_all_subsets hp1 fun r => (a v r : ℝ)
    simp only [a', Nat.cast_sum, ← Finset.sum_mul, finitePlaceNorm]
    rw [hs]
    ring
  have hCsumJ : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J =
      ∑ w, (w.mult : ℝ) * ∑ I, Real.log (Bw w I) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [c]
    rw [mul_assoc, div_mul_cancel₀ _ hJne]
  have hInfBwSum : ∑ w, (w.mult : ℝ) * ∑ I, Real.log (Bw w I) ≤
      (d : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * sumLogLam - gapLog) +
      ((n - 1).choose (n - k - 1) : ℝ) * ∑ w, (w.mult : ℝ) * ∑ r, b w r := by
    have hC : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ I, Real.log (Bw w I) ≤
        (w.mult : ℝ) * ((n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
        ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁)) + ((n - 1).choose (n - k - 1) :
            ℝ) * sumLogLam - gapLog) +
        ((n - 1).choose (n - k - 1) : ℝ) * ((w.mult : ℝ) * ∑ r, b w r) := fun w => by
      have := mul_le_mul_of_nonneg_left (hper w) (Nat.cast_nonneg w.mult : (0 : ℝ) ≤ w.mult)
      linarith
    have hsum := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => hC w
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hMultSum] at hsum
    linarith [hsum]
  have hAdelicVolDef : adelicLogVolume (AdelicFrame.ofLinearForms L T fI fF) a b = (∑ w, (w.mult : ℝ) * ∑ r, b w r) -
      ∑ v ∈ T, ∑ i, (a v i : ℝ) * Real.log (finitePlaceNorm v) := rfl
  have hChooseFacTerm : (n.choose (n - k) : ℝ) * (Real.log ((n - k).factorial) +
      ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁)) ≤ n.factorial * (1 + C₄ n R d * fieldHeightOverhead K h₁) := by
    have e1 : (n.choose (n - k) * (n - k).factorial : ℝ) ≤ n.factorial := by
      exact_mod_cast BranchB2.choose_mul_factorial_le (Nat.sub_le n k)
    have e2 : Real.log ((n - k).factorial) ≤ (n - k).factorial := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (n - k).factorial)
      linarith
    have h1 : ((n - k : ℕ) : ℝ) ≤ (n - k).factorial := by exact_mod_cast Nat.self_le_factorial _
    have h2 : (0 : ℝ) ≤ (n.choose (n - k) : ℝ) := Nat.cast_nonneg _
    have h3 : (n.choose (n - k) : ℝ) * Real.log ((n - k).factorial) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left e2 h2) e1
    have h4 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) ≤ n.factorial :=
      le_trans (mul_le_mul_of_nonneg_left h1 h2) e1
    have h5 : (n.choose (n - k) : ℝ) * ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁) ≤
        n.factorial * (C₄ n R d * fieldHeightOverhead K h₁) := mul_le_mul_of_nonneg_right h4 hCs
    linarith
  have hChoosePredLe : ((n - 1).choose (n - k - 1) : ℝ) ≤ n.factorial := by
    have e1 : (n - 1).choose (n - k - 1) * (n - k - 1).factorial ≤ (n - 1).factorial :=
      BranchB2.choose_mul_factorial_le (by omega)
    have e2 : (n - 1).choose (n - k - 1) ≤ (n - 1).factorial :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)) e1
    have h1 : (n - 1).factorial ≤ n.factorial := Nat.factorial_le (Nat.sub_le n 1)
    exact_mod_cast e2.trans h1
  have hW : 2 * ((s : ℝ) + 1) * ((d : ℝ) * ((n.choose (n - k) : ℝ) *
      (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁))) +
      ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁)) ≤ d * h := by
    have e1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁) ≤
        d * (n.factorial * (((C₃ n R d : ℝ) + C₄ n R d + 1) * X)) := by
      have f1 := mul_le_mul_of_nonneg_left hChooseFacTerm hd0
      have f2 : ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁) ≤
          n.factorial * (C₃ n R d * fieldHeightOverhead K h₁) := mul_le_mul_of_nonneg_right hChoosePredLe hC3Ov
      have f3 : (n.factorial : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁) ≤
          d * (n.factorial * (C₃ n R d * fieldHeightOverhead K h₁)) :=
        le_mul_of_one_le_left (mul_nonneg (by positivity) hC3Ov) hd1
      have f4 : 1 + C₄ n R d * fieldHeightOverhead K h₁ + C₃ n R d * fieldHeightOverhead K h₁ ≤
          ((C₃ n R d : ℝ) + C₄ n R d + 1) * X := by
        linarith [mul_le_mul_of_nonneg_left hOvX hC₄0, mul_le_mul_of_nonneg_left hOvX hC₃0]
      have f5 : (d : ℝ) * (n.factorial * (1 + C₄ n R d * fieldHeightOverhead K h₁ + C₃ n R d * fieldHeightOverhead K h₁)) ≤
          d * (n.factorial * (((C₃ n R d : ℝ) + C₄ n R d + 1) * X)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left f4 (by positivity)) hd0
      linarith
    have e2 : 2 * ((s : ℝ) + 1) * (d * (n.factorial * (((C₃ n R d : ℝ) + C₄ n R d + 1) * X))) ≤
        d * (gapConst * X) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFacCLe (by linarith : (0 : ℝ) ≤ X)) hd0
      linarith
    have e3 : (d : ℝ) * (gapConst * X) ≤ d * h := mul_le_mul_of_nonneg_left hGX hd0
    have e0 : 0 ≤ 2 * ((s : ℝ) + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_left e1 e0]
  have htSub : ((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1 =
      2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1) := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    push_cast
    ring
  have hVolPre : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J -
      ∑ v ∈ T, ∑ I, (a' v I : ℝ) * Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
        Real.log (placeNormProduct T) ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    rw [hCsumJ, hFinLogSum, htSub]
    have hJt : (d : ℝ) * J / (2 * ((n : ℝ) + R + 1) * ((s : ℝ) + 1)) =
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [hJdef]
      have : ((n : ℝ) + R + 1) ≠ 0 := by positivity
      field_simp
    rw [hJt]
    have h2s : (0 : ℝ) < 2 * ((s : ℝ) + 1) := by positivity
    have g1 : (d : ℝ) * ((n.choose (n - k) : ℝ) *
        (Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * (C₄ n R d * fieldHeightOverhead K h₁))) +
        ((n - 1).choose (n - k - 1) : ℝ) * (C₃ n R d * fieldHeightOverhead K h₁) ≤
        d * h / (2 * ((s : ℝ) + 1)) := by
      rw [le_div_iff₀ h2s]
      linarith
    have g2 : (d : ℝ) * h / ((s : ℝ) + 1) + Real.log (placeNormProduct T) ≤ d * gapLog := by
      have e1 := mul_le_mul_of_nonneg_left hGapLe' hd0
      have e2 : (d : ℝ) * (Real.log (placeNormProduct T) / d) = Real.log (placeNormProduct T) := by
        field_simp
      rw [mul_add, e2, ← mul_div_assoc] at e1
      linarith
    have hHalf : (d : ℝ) * h / (2 * ((s : ℝ) + 1)) = (d : ℝ) * h / ((s : ℝ) + 1) / 2 := by
      field_simp
    have hMkScaled := mul_le_mul_of_nonneg_left hVolUpper hm0
    rw [hAdelicVolDef] at hMkScaled
    linarith [hInfBwSum, g1, g2, hHalf, hMkScaled]
  have hvol : (∑ w, ∑ I, (w.mult : ℝ) * c w I) * J - finitePlaceExcessSum T a' ≤
      -((d : ℝ) * J / (((2 * (n + R + 1) * (s + 1) - 1 : ℕ) : ℝ) + 1)) := by
    have := finitePlaceTotalSum_le_excess_plus_log_norm T a'
    linarith
  have hfin : ∀ v ∈ T, ∀ (I : Fin (n.choose (n - k))) (c' : Fin (n.choose (n - k) - 1)),
      v (evalIntegralForm (BranchB2.compoundIntegerFamily L hLint (n - k)) (finFunctionFinEquiv (fF v)) I
        fun j => ((y' c' j : 𝓞 K) : K)) ≤
      ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
    intro v hv I c'
    rw [BranchB2.compoundAction_eq_mulVec hCB L hLint (n - k) (fF v) (hDetFin v hv)]
    obtain ⟨J, hJ, -, hyc⟩ := hyPluck c'
    change v ((compoundMatrix (n - k) (BranchB2.shearMatrix2 L (fF v)) *ᵥ y c') I) ≤ _
    rw [hyc, ← (hCB K n (n - k) (BranchB2.shearMatrix2 L (fF v)) (BranchB2.shearMatrix2 L (fF v))).2.2]
    have hDet := hUProp K v.1 (fun p q => FinitePlace.add_le v p q) (n - k)
      (Matrix.of fun i b' => (BranchB2.shearMatrix2 L (fF v) *ᵥ g (J.orderEmbOfFin hJ b')) (subsetEmb n (n - k) I i))
      (fun i => finitePlaceNorm v ^ (-(a v (subsetEmb n (n - k) I i) : ℤ)))
      (fun i b' => (hgLat (J.orderEmbOfFin hJ b')).2 v hv _)
    calc v (pluckerCoords (fun b' => BranchB2.shearMatrix2 L (fF v) *ᵥ g (J.orderEmbOfFin hJ b')) I)
        = v.1 (Matrix.of fun i b' =>
            (BranchB2.shearMatrix2 L (fF v) *ᵥ g (J.orderEmbOfFin hJ b')) (subsetEmb n (n - k) I i)).det := rfl
      _ ≤ _ := hDet
      _ = ((Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ a' v I)⁻¹ := by
        simp only [finitePlaceNorm, _root_.zpow_neg, _root_.zpow_natCast, a']
        rw [Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  have hBoundJ : (bound (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) *
      integralMatrixOverhead (BranchB2.compoundIntegerFamily L hLint (n - k)) ≤ J := by
    have hSymm : (bound (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u : ℝ) = auxBound := by
      rw [Nat.choose_symm hk.le]
    rw [hSymm]
    have hB : matrixEntryHouse (BranchB2.compoundIntegerFamily L hLint (n - k)) ≤ (n - k).factorial * Real.exp ((n - k : ℕ) *
        h₁) :=
      BranchB2.compoundFamily_size_le hL hh₁ (n - k)
    have hB1 : 1 ≤ matrixEntryHouse (BranchB2.compoundIntegerFamily L hLint (n - k)) := le_max_left _ _
    have hLogHouse : Real.log (matrixEntryHouse (BranchB2.compoundIntegerFamily L hLint (n - k))) ≤
        Real.log ((n - k).factorial) + ((n - k : ℕ) : ℝ) * h₁ := by
      have := Real.log_le_log (by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at this
      exact this
    have hpn : ((n - k : ℕ) : ℝ) * h₁ ≤ n * X :=
      mul_le_mul (by exact_mod_cast Nat.sub_le n k) hh₁X hh₁ (Nat.cast_nonneg _)
    have hnFac : (n : ℝ) ≤ n.factorial := by exact_mod_cast Nat.self_le_factorial n
    have hOvBound : integralMatrixOverhead (BranchB2.compoundIntegerFamily L hLint (n - k)) ≤ 2 * ((n.factorial : ℝ) + 1) * X := by
      unfold integralMatrixOverhead
      have h1 : (n.factorial : ℝ) ≤ n.factorial * X := le_mul_of_one_le_right (by positivity) hX1
      have h2 : (n : ℝ) * X ≤ n.factorial * X := mul_le_mul_of_nonneg_right hnFac (by linarith)
      have h3 : 1 + Real.log |(discr K : ℝ)| ≤ X := by
        simp only [hX, fieldHeightOverhead]
        linarith
      linarith
    calc (auxBound : ℝ) * integralMatrixOverhead (BranchB2.compoundIntegerFamily L hLint (n - k)) ≤
          auxBound * (2 * ((n.factorial : ℝ) + 1) * X) :=
          mul_le_mul_of_nonneg_left hOvBound hAux0
      _ = 2 * (((n.factorial : ℝ) + 1) * auxBound) * X := by ring
      _ ≤ 2 * gapConst * X := by
          have := mul_le_mul_of_nonneg_right hFacAuxLe (show (0 : ℝ) ≤ X by linarith)
          linarith
      _ ≤ 2 * h := by linarith
      _ ≤ J := by
          rw [hJdef]
          have : (2 : ℝ) ≤ (n : ℝ) + R + 1 := by
            have : (2 : ℝ) ≤ n := by exact_mod_cast hn
            linarith
          exact mul_le_mul_of_nonneg_right this hhPos.le
  have hres := hH (n.choose (n - k)) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u
    (BranchB2.two_le_choose hk hk1)
    K hd (BranchB2.compoundIntegerFamily L hLint (n - k)) (BranchB2.compoundIntegerFamily_det_ne_zero L hLint (n - k)) T
    (fun w => finFunctionFinEquiv (fI w)) (fun v => finFunctionFinEquiv (fF v)) y' hyLi c a' J hc1
    (fun w I c' => by
      rw [hcExp, BranchB2.compoundAction_eq_mulVec hCB L hLint (n - k) (fI w) (hDetInf w)]
      exact hwy w I c')
    hfin hvol hBoundJ ξ hξNe hξOrth
  rw [hξHt, hWedgeInv] at hres
  exact hres

end LogGapHeightReduction

end EffectiveSubspaceReading
