/- Reading edition
P.M43175 · Proof of `CanonicalHeights2` for Cartan-matrix models

Combines P.M28496–P.M41664 to establish parity-block commutation, centralizer characterization,
a weighted trace identity, and the full `CanonicalHeights2` statement. Write
`E v := translationSum A ϖ s col v`, `𝔪 I := mul_supported A ϖ s col I`, and
`e i := Pi.single i 1`. Retained public names shared with downstream importers are decoded below.

1. Parity signs, projections and shift-matrix lemmas (source lines 9–58).
   · `mem_upper_iff2` (9), `totalVariationDistance_upper_eq` (10–13: rewrites the `±1` diagonal
     matrix `totalVariationDistance (Upper s I π)` as `diagonal (p ↦ -(-1) ^ (sumOutside I p.1 + π))`),
     and `parity_sign_mul_shift` (14–18: moving it past `E v` multiplies by `(-1) ^ sumOutside I v`).
   · `signDiagonal_mul_self` (21–23), `signDiagonal_conjTranspose` (24–26), and
     `mem_iff_of_commute_projection` (27–30).
   · `centralizer_of_commute_generators` (32–34) and `parity_projection_central` (35–36:
     `blockProjectionMatrix (Upper s I π)` centralizes `𝔪 I`).
   · `shift_entries_mem_field` (37–40: `E v` has entries in `E`), `shift_conjTranspose_eq_transpose`
     (41), and `weightDiagonal_mul_shift_transpose` (42–46:
     `diag(∏ η i ^ p.1 i) * (E v)ᵀ = (∏ η i ^ v i) • ((E v)ᵀ * diag(∏ η i ^ p.1 i))` for
     `∀ i, η i ≠ 0`).
   · `shift_commutator_weight` (47–50: `[E v, degree4 (p ↦ p.1 ⬝ᵥ μ)] = (v ⬝ᵥ μ) • E v`),
     `shift_unit_weight_change` (51–53), and `entry_root_of_unit_weight` (54–58).

2. Commuting matrices, root propagation and weighted traces (60–104).
   Under `WeightStringData A ϖ s col`:
   · `entries_of_commute_diagWeight` (63–66) and `eq_of_commute_all_diagWeights` (67–68: any matrix
     commuting with every simple `weightDiagonal3` is diagonal).
   · `height_bound_of_growth_and_placement` (69–85; retained name): if `IsConnected3 A I`, `μ` is
     nonzero at some `j ∈ I`, and `v ⬝ᵥ x = 0` for every root `v` in `I` with `v ⬝ᵥ μ ≠ 0`, then
     `x j = 0` for all `j ∈ I`. Proved by propagating `{i ∈ I | ∃ root v in I, v ⬝ᵥ μ ≠ 0 ∧
     (A *ᵥ v) i ≠ 0}` across `I` via simple reflections `v ↦ v + Pi.single i (-(A *ᵥ v) i)`.
   · `exists_const_smul_of_torsion_lifts` (86–103; retained name): if `IsConnected3 A I`,
     `diagonal d` centralizes `𝔪 I`, and `∑ p : s, (if wt A ϖ p i = 1 then d p else 0) = 0` for
     some `i ∈ I`, then `tr(X * X * diagonal d) = 0` for all `X ∈ 𝔪 I`. The radical
     `{X ∈ 𝔪 I | ∀ Z ∈ 𝔪 I, tr(X * (Z * diagonal d)) = 0}` is an ideal of `𝔪 I` containing the
     nonzero element `(E (e i))ᵀ`, so simplicity (`scaleChain` in P.M41664) forces it to equal `𝔪 I`.

3. Proof of `CanonicalHeights2` (106–190).
   `affineLineGrading` (retained name) checks the four clauses of `CanonicalHeights2`:
   · `Condition (𝔪 univ)` from `scaleChain w.con` (110).
   · Every `C` centralizing `𝔪 univ` is a scalar multiple of `1` (110, 112–118): commuting with
     all simple diagonals makes `C` diagonal, and commuting with simple shifts makes its diagonal
     constant by `indicator2`.
   · Any `C` commuting with all `X ∈ 𝔪 univ` that commute with `blockProjectionMatrix U` commutes
     with all simple diagonals, hence is diagonal and commutes with `blockProjectionMatrix U`
     (110–111).
   · Given `OddBlockData A 𝓜 I I' β`, `i`, and `π`, put `U := Upper s (I' i) π`:
     - Trace identity (119–134): for `o ∈ I' i` and `X ∈ 𝔪 (I' i)`, applies
       `exists_const_smul_of_torsion_lifts` to `d p = N * 1_{p ∈ U} - N'`, where
       `N = #{m ∈ s | wt A ϖ m o = 1}` and `N' = #{m ∈ s | Even (sumOutside (I' i) m + π) ∧
       wt A ϖ m o = 1}`.
     - `logT E h ν (𝔪 I) (𝔪 (I' i)) U` (135–190): verifies `IsAdmissibleConjugator`
       for `totalVariationDistance U` (137–146, 149–151), `scaleChain` (147), `level2` via
       `OddBlockData.level2` (152–155), `nd` via `comp` and `height_bound_of_growth_and_placement`
       (156–163), and `gen` via the order embedding `g := (I' i).orderEmbOfFin rfl` with
       `B = A.submatrix g g`, `e a = E (e (g a))`, `c a = -(η (g a) : ℂ)⁻¹`, and
       `exists_local_minimal_denominator` (164–190).
-/

import P.PureShimura.S.SpanLieClosureAndSimplicity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)} {i : Fin r}

theorem mem_upper_iff2 {π : ℤ} {p : s} : p ∈ Upper s I π ↔ Even (sumOutside I p.1 + π) := by simp [Upper]
theorem totalVariationDistance_upper_eq (π : ℤ) : totalVariationDistance (Upper s I π) = diagonal fun p : s => -(-1 : ℂ) ^ (sumOutside I p.1 + π) := congrArg _ (funext fun p => by
  simp only [mem_upper_iff2]
  split_ifs with h
  exacts [by rw [h.neg_one_zpow], by rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_neg]])
theorem parity_sign_mul_shift (π : ℤ) : totalVariationDistance (Upper s I π) * translationSum A ϖ s col v = (-1 : ℂ) ^ sumOutside I v • (translationSum A ϖ s col v * totalVariationDistance (Upper s I π)) := by
  rw [totalVariationDistance_upper_eq, ← Matrix.mul_smul, ← diagonal_smul]
  refine diagonal_mul_shift_comm fun p q e => ?_
  rw [Pi.smul_apply, e, complementSum_add, smul_eq_mul, mul_neg, ← zpow_add₀ (by norm_num)]
  exact congrArg _ (quintic_arith_bound ⟨-sumOutside I v, by ring⟩)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι)
theorem signDiagonal_mul_self : totalVariationDistance U * totalVariationDistance U = 1 := by
  rw [totalVariationDistance, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun p => by split_ifs <;> simp)
theorem signDiagonal_conjTranspose : (totalVariationDistance U)ᴴ = totalVariationDistance U := by
  rw [totalVariationDistance, diagonal_conjTranspose]
  exact congrArg _ (funext fun p => by simp [apply_ite star])
theorem mem_iff_of_commute_projection {C : weights5 ι} (h : blockProjectionMatrix U * C = C * blockProjectionMatrix U) {p q : ι} (n : C p q ≠ 0) : p ∈ U ↔ q ∈ U := by
  have := congrFun₂ h p q
  simp only [blockProjectionMatrix, diagonal_mul, mul_diagonal] at this
  grind
end
theorem centralizer_of_commute_generators {C : weights5 s} (a : ∀ v, firstRadius A I v → C * translationSum A ϖ s col v = translationSum A ϖ s col v * C)
    (b : ∀ i ∈ I, C * weightDiagonal3 A ϖ s (Pi.single i 1) = weightDiagonal3 A ϖ s (Pi.single i 1) * C) : fiberTranslationCentralizer (mul_supported A ϖ s col I) C := fun _ m =>
  sub_eq_zero.1 (commutator_mem_of_generators2 (W := ⊥) m (fun v h => sub_eq_zero.2 (a v h)) fun v h => sub_eq_zero.2 (b v h))
theorem parity_projection_central (π : ℤ) : fiberTranslationCentralizer (mul_supported A ϖ s col I) (blockProjectionMatrix (Upper s I π)) :=
  centralizer_of_commute_generators (fun _ h => diagonal_mul_shift_comm fun p q e => by simp only [mem_upper_iff2, e, complementSum_add, h.sumOutside, add_zero]) fun _ _ => hInvol _ _
theorem shift_entries_mem_field (E : IntermediateField ℚ ℂ) : IsIntegralMatrix2 E (translationSum A ϖ s col v) := fun p q => by
  rw [translationSum, of_apply]
  split_ifs
  exacts [zpow_mem (neg_mem (one_mem _)) _, zero_mem _]
theorem shift_conjTranspose_eq_transpose : (translationSum A ϖ s col v)ᴴ = (translationSum A ϖ s col v)ᵀ := Matrix.ext fun p q => by simp [translationSum, signMatrix, apply_ite star]
theorem weightDiagonal_mul_shift_transpose {η : Fin r → ℂ} (n : ∀ i, η i ≠ 0) : (diagonal fun p : s => ∏ i, η i ^ p.1 i) * (translationSum A ϖ s col v)ᵀ =
    (∏ i, η i ^ v i) • ((translationSum A ϖ s col v)ᵀ * diagonal fun p : s => ∏ i, η i ^ p.1 i) := by
  refine transpose_injective ?_
  rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.smul_mul, ← diagonal_smul]
  exact (diagonal_mul_shift_comm fun p q e => by simp [e, zpow_add₀ (n _), prod_mul_distrib, mul_comm]).symm
theorem shift_commutator_weight (μ : IntVector r) : translationSum A ϖ s col v * degree4 (fun p : s => p.1 ⬝ᵥ μ) - degree4 (fun p : s => p.1 ⬝ᵥ μ) * translationSum A ϖ s col v =
    (v ⬝ᵥ μ) • translationSum A ϖ s col v := by
  rw [← neg_sub, diagonal_commutator_shiftedX (c := -(v ⬝ᵥ μ)) fun p q e => by simp [e]]
  simp [← Int.cast_smul_eq_zsmul ℂ]
theorem shift_unit_weight_change {μ : IntVector r} (a : |v ⬝ᵥ μ| ≤ 1) (b : v ⬝ᵥ μ ≠ 0) : weightAt (fun p : s => p.1 ⬝ᵥ μ) (translationSum A ϖ s col v) := fun p q n => by
  simp only [(ite_ne_right_iff.1 n).1, add_dotProduct, add_sub_cancel_left]
  rw [← sq_abs, le_antisymm a (Int.one_le_abs b), one_pow]
theorem entry_root_of_unit_weight {μ : IntVector r} {Z : weights5 s} (m : Z ∈ mul_supported A ϖ s col I) (h : weightAt (fun p : s => p.1 ⬝ᵥ μ) Z) {p q : s} (n : Z p q ≠ 0) :
    (q.1 - p.1) ⬝ᵥ μ ≠ 0 ∧ q.1 - p.1 ≠ 0 ∧ firstRadius A I (q.1 - p.1) := by
  have a : (q.1 - p.1) ⬝ᵥ μ ≠ 0 := fun z => by simpa [← sub_dotProduct, z] using h p q n
  have b : q.1 - p.1 ≠ 0 := fun z => a (by rw [z, zero_dotProduct])
  exact ⟨a, b, ((rep m).1 p q n).resolve_left b⟩

namespace WeightStringData
variable (w : WeightStringData A ϖ s col)
include w
theorem entries_of_commute_diagWeight {C : weights5 s} (h : C * weightDiagonal3 A ϖ s (Pi.single i 1) = weightDiagonal3 A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) :
    wt A ϖ p i = wt A ϖ q i ∧ (A *ᵥ (q.1 - p.1)) i = 0 := by
  have := eq_of_commute_diag_entry_ne_zero h n
  exact ⟨by simpa using this, by simpa using (w.dyadicScale p q).symm.trans (sub_eq_zero.2 this)⟩
theorem eq_of_commute_all_diagWeights {C : weights5 s} (h : ∀ i, C * weightDiagonal3 A ϖ s (Pi.single i 1) = weightDiagonal3 A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) : q = p :=
  Subtype.ext (sub_eq_zero.1 (w.eq_zero_of_support_kernel2 (I := univ) (by simp) fun i _ => (w.entries_of_commute_diagWeight (h i) n).2))
theorem height_bound_of_growth_and_placement (c : IsConnected3 A I) {μ x : IntVector r} (a : ∃ j ∈ I, μ j ≠ 0) (h : ∀ v, firstRadius A I v → v ⬝ᵥ μ ≠ 0 → v ⬝ᵥ x = 0) : ∀ j ∈ I, x j = 0 := by
  classical
  have hSingleUpdate : ∀ i ∈ I, ∀ v, firstRadius A I v → firstRadius A I (v + Pi.single i (-(A *ᵥ v) i)) := fun i m v b => w.isRoot_add_single m b.2 (by rw [b.1]; ring)
  have k := (c.2 {i ∈ I | ∃ v, firstRadius A I v ∧ v ⬝ᵥ μ ≠ 0 ∧ (A *ᵥ v) i ≠ 0} (filter_subset _ _) (a.imp fun j b => mem_filter.2
    ⟨b.1, _, w.isAlgebraicOverCoords_single b.1, by simpa using b.2, by simp [w.two]⟩) fun i b j m z => by
      obtain ⟨b, v, b1, b2, hPairNeZero⟩ := mem_filter.1 b
      rw [← congrFun₂ w.sym i j, transpose_apply] at z
      refine mem_filter.2 ⟨m, ?_⟩
      by_cases e : μ i = 0
      · by_cases q : (A *ᵥ v) j = 0
        exacts [⟨_, hSingleUpdate i b v b1, by simpa [e] using b2, by simp [mulVec_add, q, z, hPairNeZero]⟩, ⟨v, b1, b2, q⟩]
      · exact ⟨_, w.isAlgebraicOverCoords_single b, by simpa using e, by simpa using z⟩).ge
  intro j m
  obtain ⟨-, v, b1, b2, hPairNeZero⟩ := mem_filter.1 (k m)
  by_cases e : μ j = 0
  · simpa [h v b1 b2, hPairNeZero] using h _ (hSingleUpdate j m v b1) (by simpa [e] using b2)
  · simpa using h _ (w.isAlgebraicOverCoords_single m) (by simpa using e)
theorem exists_const_smul_of_torsion_lifts (c : IsConnected3 A I) {d : s → ℂ} (h : fiberTranslationCentralizer (mul_supported A ϖ s col I) (diagonal d)) (a : i ∈ I)
    (z : ∑ p : s, (if wt A ϖ p i = 1 then d p else 0) = 0) : ∀ X ∈ mul_supported A ϖ s col I, (X * X * diagonal d).trace = 0 := by
  let W := mul_supported A ϖ s col I ⊓ ⨅ Z ∈ mul_supported A ϖ s col I, LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (Z * diagonal d))
  have hMemWIff : ∀ X, X ∈ W ↔ X ∈ mul_supported A ϖ s col I ∧ ∀ Z ∈ mul_supported A ϖ s col I, (X * (Z * diagonal d)).trace = 0 := by simp [W, mul_assoc]
  refine fun X m => mul_assoc X X _ ▸ ((hMemWIff X).1 ((((w.scaleChain c).min W inf_le_left fun Y b X m => ?_).resolve_left
    fun e => w.shift_single_ne_zero i (transpose_eq_zero.1 (e.le ((hMemWIff _).2 ⟨w.shift_transpose_mem_span (w.isAlgebraicOverCoords_single a), fun Z m => ?_⟩)))).ge m)).2 X m
  · refine (hMemWIff _).2 ⟨w.mulSupported_bracket_closed Y b X m.1, fun Z k => ?_⟩
    have := ((hMemWIff X).1 m).2 _ (w.mulSupported_bracket_closed Z k Y b)
    simp only [sub_mul, mul_sub, trace_sub, mul_assoc, trace_mul_comm Y, h Y b] at this ⊢
    exact this
  obtain ⟨t, e⟩ := (rep m).2.2 (Pi.single i 1) (by simp)
  have : ((translationSum A ϖ s col (Pi.single i 1))ᵀ * (Z * diagonal d)).trace =
      ((translationSum A ϖ s col (Pi.single i 1))ᵀ * (t • translationSum A ϖ s col (Pi.single i 1) * diagonal d)).trace := by
    simp only [← e, trace, Matrix.diag, mul_apply (M := _ᵀ), mul_diagonal, transpose_apply, w.shift_single_apply, of_apply, sub_eq_iff_eq_add']
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [this, Matrix.smul_mul, Matrix.mul_smul, ← h _ (shiftedX_mem_mulSupported (w.isAlgebraicOverCoords_single a)), trace_smul, trace_mul_comm, mul_assoc,
    (w.shift_mul_transpose_projections (w.isAlgebraicOverCoords_single a)).1]
  simp [blockProjectionMatrix, z, -univ_eq_attach]
end WeightStringData

theorem affineLineGrading : CanonicalHeights2 := by
  intro r A ϖ s col E η μ w hη hMu
  have hSimpleDiagMem := fun I i (a : i ∈ I) => diagWeight_mem_span (A := A) (ϖ := ϖ) (s := s) (col := col) (w.isAlgebraicOverCoords_single a).2
  have hEtaCastNeZero : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  refine ⟨w.scaleChain w.con, fun C h => ⟨C ⟨0, w.z.1⟩ ⟨0, w.z.1⟩, ?_⟩, fun U C h => mul_diagonal_eq_diagonal_mul fun p q n => by
    rw [w.eq_of_commute_all_diagWeights (fun i => h _ (hSimpleDiagMem _ i (mem_univ i)) (hInvol _ _)) n], fun I I' β t i π => ⟨?_, fun o a X m => ?_⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, C = diagonal d := ⟨_, (IsDiag.diagonal_diag fun p q n => by_contra fun z =>
      n (w.eq_of_commute_all_diagWeights (fun i => h _ (hSimpleDiagMem _ i (mem_univ i))) z).symm).symm⟩
    rw [smul_one_eq_diagonal, diagonal_apply_eq]
    refine congrArg _ (funext fun p => w.indicator2 (P := fun m => ∀ a, d ⟨m, a⟩ = d ⟨0, w.z.1⟩) (fun _ => rfl) (fun m a i _ k b => ?_) _ p.2 _)
    have := congrFun₂ (h _ (shiftedX_mem_mulSupported (w.isAlgebraicOverCoords_single (mem_univ i)))) ⟨m, a⟩ ⟨_, b⟩
    rw [diagonal_mul, mul_diagonal, w.shift_single_apply, if_pos rfl, mul_one, one_mul] at this
    exact this ▸ k a
  swap
  · have c : ∀ (P : IntVector r → Prop) [DecidablePred P], (#{m ∈ s | P m} : ℂ) = ∑ p : s, if P p then 1 else 0 := fun P _ => by
      rw [sum_coe_sort s fun m => if P m then (1 : ℂ) else 0, sum_boole]
    generalize e : (#{m ∈ s | wt A ϖ m o = 1} : ℂ) = N
    generalize e' : (#{m ∈ s | Even (sumOutside (I' i) m + π) ∧ wt A ϖ m o = 1} : ℂ) = N'
    have k : diagonal (fun p => N * (if p ∈ Upper s (I' i) π then 1 else 0) - N') = N • blockProjectionMatrix (Upper s (I' i) π) - N' • 1 := by
      rw [blockProjectionMatrix, ← diagonal_smul, smul_one_eq_diagonal, diagonal_sub]; rfl
    have := w.exists_const_smul_of_torsion_lifts (d := fun p => N * (if p ∈ Upper s (I' i) π then 1 else 0) - N') (t.sub i).2
      (fun X m => by rw [k]; simp [sub_mul, mul_sub, parity_projection_central π X m]) a (by
      refine Eq.trans ?_ (sub_eq_zero.2 (mul_comm N N'))
      nth_rw 2 [← e']
      nth_rw 3 [← e]
      rw [c, c, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [mem_upper_iff2]; grind) X m
    rw [k] at this
    simpa [mul_sub, sub_eq_zero, mul_comm] using this
  obtain ⟨le, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, nd⟩ := t.nd i
  have hSignEntries : IsIntegralMatrix2 E (totalVariationDistance (Upper s (I' i) π)) := fun p q => by
    rw [totalVariationDistance, diagonal_apply]
    split_ifs
    exacts [neg_mem (one_mem _), one_mem _, zero_mem _]
  have hDiagonalConj : ∀ d, totalVariationDistance (Upper s (I' i) π) * diagonal d * totalVariationDistance (Upper s (I' i) π) = diagonal d := fun d => by
    rw [show totalVariationDistance _ * diagonal d = _ from hInvol _ _, mul_assoc]
    exact (congrArg _ (signDiagonal_mul_self _)).trans (mul_one _)
  refine ⟨⟨⟨signDiagonal_mul_self _, hSignEntries, hSignEntries, by rw [signDiagonal_conjTranspose, hDiagonalConj]⟩, fun _ => hInvol _ _, fun X m => and_self_iff.2 (mulSupported_le (P := .comap
    (LinearMap.mulRight ℂ (totalVariationDistance (Upper s (I' i) π)) ∘ₗ LinearMap.mulLeft ℂ (totalVariationDistance (Upper s (I' i) π))) (mul_supported A ϖ s col I)) (fun v a => ?_)
      (fun j a => (congrArg (· ∈ mul_supported A ϖ s col I) (hDiagonalConj _)).mpr (hSimpleDiagMem _ j a)) m)⟩,
    ⟨w.scaleChain cn, mulSupported_le (fun v a => shiftedX_mem_mulSupported (a.mono le)) fun j a => hSimpleDiagMem _ j (le a), parity_projection_central π⟩, fun τ X m pp c => mem_of_shifted_mem m fun p q n => ?_,
    ⟨σ, fun W lw h Z m => ?_⟩, ?_⟩
  · show totalVariationDistance _ * translationSum A ϖ s col v * totalVariationDistance _ ∈ mul_supported A ϖ s col I
    rw [parity_sign_mul_shift, Matrix.smul_mul, mul_assoc, signDiagonal_mul_self, mul_one]
    exact Submodule.smul_mem _ _ (shiftedX_mem_mulSupported a)
  · obtain ⟨a1, a2, a3⟩ := entry_root_of_unit_weight m pp n
    have := mem_iff_of_commute_projection _ c n
    rw [mem_upper_iff2, mem_upper_iff2, ← sub_add_cancel q.1 p.1, complementSum_add] at this
    exact ⟨a2, shiftedX_mem_mulSupported (t.level2 i _ _ ⟨τ, rfl⟩ a3 a1 (by grind))⟩
  · convert comp (𝒟 := (fun v (p : s) => v ⬝ᵥ wt A ϖ p.1) '' {v | firstRadius A (I' i) v ∧ v ⬝ᵥ μ σ ≠ 0}) (Set.forall_mem_image.2 fun v a => ?_) m
      (fun p q => -((q.1 - p.1) ⬝ᵥ μ σ : ℤ)) fun p q p' q' n n' k => ?_ using 1
    · ext p q
      simp [degree4]; ring
    · have b := shift_unit_weight_change (A := A) (ϖ := ϖ) (s := s) (col := col) (hMu σ v (a.1.mono (subset_univ _))) a.2
      exact (congrArg (HasLocalProductExpansion · W) (w.shift_commutator_eq_diagWeight a.1)).mp ((h _ (shiftedX_mem_mulSupported a.1) b).monoElt (h _ (w.shift_transpose_mem_span a.1) fun p q n => by rw [← b q p n]; ring))
    · rw [nd _ _ ((rep (lw m)).1 p q n) ((rep (lw m)).1 p' q' n') fun j a => sub_eq_zero.1 (w.height_bound_of_growth_and_placement cn m0 (x := A *ᵥ _ - A *ᵥ _)
        (fun v b c => by rw [dotProduct_sub, ← w.dyadicScale, ← w.dyadicScale]; exact sub_eq_zero.2 (k _ ⟨v, ⟨b, c⟩, rfl⟩)) j a)]
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.isAlgebraicOverCoords_single (g1 a)
  refine ⟨_, A.submatrix g g, fun a => translationSum A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.shift_single_ne_zero _, shift_entries_mem_field E, ?_, fun τ => by rw [shift_commutator_weight, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.mulSupported_bracket_closed, fun a => w.exists_local_minimal_denominator.1.2 _ (g1 a)⟩,
    fun W h => w.exists_local_minimal_denominator.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [shift_conjTranspose_eq_transpose, weightDiagonal_mul_shift_transpose hEtaCastNeZero, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [hEtaCastNeZero]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.monoElt (re a) (re b).neg2 (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.shiftedX_transpose, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.shift_commutator_eq_diagWeight (re b), w.HasEqualityFactorization, w.expTwoPiIDeriv, Int.cast_smul_eq_zsmul]
    simp

end PureShimura2.LieFrameReduction
