/- Reading edition
P.M30260 · Constructing a bounded conjugator pair over `OddBlockData`

Proves `BoundedConjugatorPair` (from P.M28496) by multiplying the Cayley-type transforms of
P.M67296 over the strongly orthogonal roots `b ∈ β`, using parity-sign identities from P.M43175.

1. Cardinality and fourth-power helpers (source lines 10–43).
   · `card_upper_eq_card_even_filter` (10–12): `#(Upper s I π) = #{m ∈ s | Even (sumOutside I m + π)}`.
   · For a ring `R` with `K * K' = 1`, `S * T = T * S`, and `S, T` both swapping `K` and `K'`
     (`S * K = K' * S`, `S * K' = K * S`, and likewise for `T`; section variables, 13–15), each of
     the two lemmas below additionally assumes `[IsDedekindFiniteMonoid R]`:
     - `pow_four_commute` (17–30): assuming also `S * S = 1` and `T * T = 1`, if `S * Z = -(Z * S)`
       and `T * (K' * Z * K) = -(K' * Z * K * T)`, then `K ^ 4 * Z = Z * K ^ 4`.
     - `pow_four_mul` (31–36): if `S * Z = -Z` and `T * (K' * Z) = K' * Z`, then `K ^ 4 * Z = Z`
       (no `S * S = 1` or `T * T = 1` hypothesis is needed here).
   · `prod_neg_one_pow_eq_pow_sum` (39–43): `∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i`.

2. Proof of `BoundedConjugatorPair` (45–203).
   The main theorem retains the name `liftArgumentPerm` (45; shared with downstream importers; it
   is unrelated to permuting arguments). Given `OddBlockData A 𝓜 I I' β` and `π : Fin 2 → ℤ`:
   · Generators `Y b` (49–85). For `b ∈ β`, put `c b := (∏ i, η i ^ b i)⁻¹` and
     `Y b := E b - (c b : ℂ) • (E b)ᵀ`, where `E b = translationSum A ϖ s col b`. Since
     `0 < η i * (-1) ^ μ (.refl ℂ) i` and `b ⬝ᵥ μ (.refl ℂ) = 0`, we get `0 < c b` (51–55).
     Using `shift_mul_transpose_projections`, each `b ∈ β` satisfies `E b * ((E b)ᵀ * E b) = E b`
     (57–59), `(E b)ᵀ * (E b)ᵀ = 0` (60), `Y b * Y b = -(c b : ℂ) • degree4 (p ↦ (b ⬝ᵥ wt p) ^ 2)`
     (61–68), and `Y b * (Y b * Y b) = -(c b : ℂ) • Y b` (69–75). Because distinct `b, b' ∈ β`
     satisfy `b ⬝ᵥ A *ᵥ b' = 0`, `Y b` and `Y b'` commute (76–85).
   · Induction over `β` (88–132). Starting from `(1, 1)`, each inserted `b` invokes `gen`
     (P.M67296) to choose `u : ℚ` and multiplies `G` on the right by `levelStepCount (c b) u (Y b)`
     and `G'` on the left by `levelStepCount (c b) u (-Y b)`. This yields `(K, K')` with
     `K * K' = 1`, entries in the field `E`,
     `Kᴴ * diag h * K = diag h` (using `weightDiagonal_mul_shift_transpose`, 116–123), conjugation
     invariance on every `mul_supported A ϖ s col I₁` with `I ⊆ I₁` (124–125), intertwining with
     any `T` commuting or anticommuting with all `Y b` (126–127), and the fourth-power properties
     `K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b` (128–129) and
     `K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0` (130–132).
   · Admissibility and centralizer (134–151). Each `S_i := totalVariationDistance (Upper s (I' i) π')`
     anticommutes with every `Y b` (since `sumOutside (I' i) b` is odd), so `S_i` swaps `K` and `K'`
     (134–141). Since `b ⬝ᵥ μ σ = 0`, each `degree4 (p ↦ p.1 ⬝ᵥ μ σ)` commutes with all `Y b`, hence
     with `K`, and every centralizer of `mul_supported A ϖ s col I` commutes with all `Y b`, hence
     with `K` (144–151).
   · `TrivialAnticommutant` (152–172). `pow_four_commute` yields `K ^ 4 * Z = Z * K ^ 4`, so `Z`
     commutes with each `Y b`, hence with `K` and `(Y b) ^ 2`. If `Z p q ≠ 0`, `q.1 - p.1` is a
     root in `I` with `(q.1 - p.1) ⬝ᵥ μ σ ≠ 0`, so `q.1 - p.1 ≠ ∓b`; commutation with `(Y b) ^ 2`
     and positive definiteness of `A` force `b ⬝ᵥ A *ᵥ (q.1 - p.1) = 0` for all `b ∈ β`. Then
     `t.tr` picks `i` with `Even (sumOutside (I' i) (q.1 - p.1))`, contradicting `S_i * Z = -Z * S_i`
     at `(p, q)`.
   · `CoordStepRel` (173–203). Under `RealizationData`, `#(U 0) = #(U 1)` is `tb.cd` (173). Write
     each allowed `V i` as `Upper s (I' i) (π' i)` (174–176). By `tb.cr`, at most one `p ∈ V 0`
     outside `V 1` has `b ⬝ᵥ wt p = 0` for all `b ∈ β`. Let `p₀` be that point, or `0` if none
     exists (177–188). Applying `growthRate` (P.M67296) with `φ = LinearMap.proj p₀` and applying
     `pow_four_mul` to the constant-column matrix of `blockProjectionMatrix (V 0) *ᵥ x` gives
     `#(U 0) ≤ (blockProjectionMatrix (V 1) * K' * blockProjectionMatrix (V 0)).rank + 1` (189–203).
-/

import P.PureShimura.C.CanonicalHeightsForCartanModels
import P.PureShimura.C.CayleyTypeRationalUnipotents

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)}

theorem card_upper_eq_card_even_filter {π : ℤ} : #(Upper s I π) = #{m ∈ s | Even (sumOutside I m + π)} := by
  rw [card_filter, Upper, card_filter]
  exact sum_coe_sort s fun m => if Even (sumOutside I m + π) then 1 else 0
section
variable {R : Type} [Ring R] {K K' S T Z : R} (i : K * K' = 1) (a : S * K = K' * S ∧ S * K' = K * S) (b : T * K = K' * T ∧ T * K' = K * T)
  (c : S * T = T * S)
include i a b c
theorem pow_four_commute [IsDedekindFiniteMonoid R] (s : S * S = 1) (t : T * T = 1) (d : S * Z = -(Z * S))
    (e : T * (K' * Z * K) = -(K' * Z * K * T)) : K ^ 4 * Z = Z * K ^ 4 := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z * T = -(K' * K' * Z * K * K) := by
    linear_combination (norm := noncomm_ring) K' * e * T * K - K' * b.2 * Z * K * T * K - j * T * Z * K * T * K -
      T * Z * K * b.1 - T * Z * i * T - K' * K' * Z * K * t * K
  have g : S * (K' * K' * Z * K * K) = -(K * K * Z * K' * K' * S) := by
    linear_combination (norm := noncomm_ring) a.2 * K' * Z * K * K + K * a.2 * Z * K * K + K * K * d * K * K -
      K * K * Z * a.1 * K - K * K * Z * K' * a.1
  have h : K * K * Z * K' * K' = K' * K' * Z * K * K := by
    linear_combination (norm := noncomm_ring) g * S - S * f * S + c * Z * T * S + T * d * T * S - T * Z * c * S -
      T * Z * T * s - f - K * K * Z * K' * K' * s
  linear_combination (norm := noncomm_ring) K * K * h * K * K - K ^ 4 * Z * K' * j * K - K ^ 4 * Z * j +
    K * i * K' * Z * K ^ 4 + i * Z * K ^ 4
theorem pow_four_mul [IsDedekindFiniteMonoid R] (d : S * Z = -Z) (e : T * (K' * Z) = K' * Z) : K ^ 4 * Z = Z := by
  have j := mul_eq_one_comm.1 i
  have f : T * Z = K' * K' * Z := by linear_combination (norm := noncomm_ring) K' * e - K' * b.2 * Z - j * T * Z
  have h : K * K * Z = K' * K' * Z := by
    linear_combination (norm := noncomm_ring) S * f + a.2 * K' * Z + K * a.2 * Z + K * K * d - c * Z - T * d + f
  linear_combination (norm := noncomm_ring) K * K * h + K * i * K' * Z + i * Z
end

theorem prod_neg_one_pow_eq_pow_sum {ι : Type} (s : Finset ι) (a : ι → ℤ) : ∏ i ∈ s, (-1 : ℝ) ^ a i = (-1) ^ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s m ih => rw [prod_insert m, sum_insert m, ih, zpow_add₀ (by norm_num)]
set_option maxHeartbeats 1000000 in
theorem liftArgumentPerm : BoundedConjugatorPair := by
  intro r A ϖ s col E η μ w hη hMu I I' β π t
  classical
  have hEtaCastNeZero : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  let c : IntVector r → ℝ := fun b => (∏ i, η i ^ b i)⁻¹
  let Y := fun b => translationSum A ϖ s col b - (c b : ℂ) • (translationSum A ϖ s col b)ᵀ
  have c0 : ∀ b ∈ β, 0 < c b := fun b m => inv_pos.2 (by
    have := prod_pos (s := univ) fun i _ => zpow_pos (hη i).2 (b i)
    simp only [mul_zpow, prod_mul_distrib, ← _root_.zpow_mul] at this
    rwa [prod_neg_one_pow_eq_pow_sum, show ∑ i, _ = _ from (dotProduct_comm _ _).trans
      ((t.liftArgumentPerm b m).2.1 _ ⟨_, rfl⟩), zpow_zero, mul_one] at this)
  have x1 := fun b m => w.shift_mul_transpose_projections (t.liftArgumentPerm b m).1
  have hShiftedXMulGram : ∀ b ∈ β, translationSum A ϖ s col b * ((translationSum A ϖ s col b)ᵀ * translationSum A ϖ s col b) = translationSum A ϖ s col b := fun b m => by
    rw [← mul_assoc, (x1 b m).1, blockProjectionMatrix, diagonal_mul_shift_comm (d' := fun _ => 1) fun p q e => if_pos (by
      simpa using (w.up (t.liftArgumentPerm b m).1 p.2).1.1 (e ▸ q.2)), diagonal_one, mul_one]
  have hTransposeSqZero : ∀ b ∈ β, (translationSum A ϖ s col b)ᵀ * (translationSum A ϖ s col b)ᵀ = 0 := fun b m => by rw [← transpose_mul, (x1 b m).2.2, transpose_zero]
  have y2 : ∀ b ∈ β, Y b * Y b = -(c b : ℂ) • degree4 fun p : s => (b ⬝ᵥ wt A ϖ p) ^ 2 := fun b m => by
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, x1 b m, hTransposeSqZero b m, smul_zero, zero_sub, sub_zero, neg_smul]
    rw [← neg_add', ← smul_add, blockProjectionMatrix, blockProjectionMatrix, diagonal_add]
    refine congrArg (fun d => -((c b : ℂ) • diagonal d)) (funext fun p => ?_)
    obtain ⟨-, a, b⟩ := w.up (t.liftArgumentPerm b m).1 p.2
    simp only [mem_filter, mem_univ, true_and]
    generalize _ ⬝ᵥ wt A ϖ p.1 = x at a b
    interval_cases x <;> simp
  have hYCube : ∀ b ∈ β, Y b * (Y b * Y b) = -(c b : ℂ) • Y b := fun b m => by
    have a := (x1 b m).2.2
    have d := congrArg transpose (hShiftedXMulGram b m)
    simp only [transpose_mul, transpose_transpose, mul_assoc] at d
    simp only [Y, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, a, hShiftedXMulGram b m, hTransposeSqZero b m, d, ← mul_assoc (translationSum A ϖ s col b) (translationSum A ϖ s col b),
      ← mul_assoc (translationSum A ϖ s col b)ᵀ (translationSum A ϖ s col b)ᵀ, zero_mul, mul_zero]
    module
  have hYCommute : ∀ b ∈ β, ∀ b' ∈ β, b ≠ b' → Y b * Y b' = Y b' * Y b := fun b m b' m' n => by
    have k : ∀ u v, firstRadius A I u → firstRadius A I v → u ⬝ᵥ A *ᵥ v = 0 → Commute (translationSum A ϖ s col u) (translationSum A ϖ s col v) := fun u v a a' e =>
      sub_eq_zero.1 ((w.monoElt a a' (by omega)).trans (by simp [e]))
    have e := (t.liftArgumentPerm b m).2.2.2 b' m' n
    have a := (t.liftArgumentPerm b m).1
    have a' := (t.liftArgumentPerm b' m').1
    simp only [Y, w.shiftedX_transpose]
    exact ((k _ _ a a' e).sub_right (((k _ _ a a'.neg2 (by simp [mulVec_neg, e])).smul_right _).smul_right _)).sub_left
      ((((k _ _ a.neg2 a' (by simp [e])).sub_right (((k _ _ a.neg2 a'.neg2 (by simp [mulVec_neg, e])).smul_right _).smul_right
        _)).smul_left _).smul_left _)
  have hEntriesMul : ∀ {M N : weights5 s}, IsIntegralMatrix2 E M → IsIntegralMatrix2 E N → IsIntegralMatrix2 E (M * N) := fun a b p q => sum_mem fun k _ => mul_mem (a p k) (b k q)
  have hEntriesOne : IsIntegralMatrix2 E (1 : weights5 s) := fun p q => by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  obtain ⟨K, K', ⟨hKMulInv, hKAndInvSpec⟩, hKPreserves, hKIntertwine, hKPowComm, hKPowFix⟩ : ∃ K K' : weights5 s, (K * K' = 1 ∧ IsIntegralMatrix2 E K ∧ IsIntegralMatrix2 E K' ∧ Kᴴ * diagonal (fun p : s =>
      ∏ i, (η i : ℂ) ^ p.1 i) * K = diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) ∧
      (∀ I₁, I ⊆ I₁ → IsPlaneNorm (mul_supported A ϖ s col I₁) K K' ∧ IsPlaneNorm (mul_supported A ϖ s col I₁) K' K) ∧
      (∀ T, ((∀ b ∈ β, T * Y b = Y b * T) → T * K = K * T) ∧ ((∀ b ∈ β, T * Y b = -Y b * T) → T * K = K' * T)) ∧
      (∀ Z, K ^ 4 * Z = Z * K ^ 4 → ∀ b ∈ β, Y b * Z = Z * Y b) ∧ ∀ Z : weights5 s, K ^ 4 * Z = Z → K * Z = Z ∧ ∀ b ∈ β, Y b * Z = 0 := by
    have hBetaIsRoot := fun b m => (t.liftArgumentPerm b m).1
    clear y2
    replace x1 := fun b m => (x1 b m).2.2
    clear t
    induction β using Finset.induction with
    | empty => exact ⟨1, 1, ⟨by simp, hEntriesOne, hEntriesOne, by simp⟩, by simp [IsPlaneNorm], by simp⟩
    | insert b β n ih =>
      simp only [forall_mem_insert] at c0 x1 hShiftedXMulGram hTransposeSqZero hYCube hBetaIsRoot ⊢
      obtain ⟨G, G', ⟨hGMulInv, g1, g2, hGForm⟩, hGPreserves, hGIntertwine, hGPowComm, hGPowFix⟩ := ih c0.2 hShiftedXMulGram.2 hTransposeSqZero.2 hYCube.2
        (fun a m a' m' => hYCommute a (mem_insert_of_mem m) a' (mem_insert_of_mem m')) hBetaIsRoot.2 x1.2
      have cg : Commute (Y b) G := (hGIntertwine _).1 fun a m => hYCommute b (mem_insert_self _ _) a (mem_insert_of_mem m) fun e => n (e ▸ m)
      obtain ⟨u, u1, hUSpec⟩ := gen c0.1 hYCube.1 hGMulInv cg
      have i := levelStep_mul_neg_eq_one c0.1 hYCube.1 u
      have hCMem : (c b : ℂ) ∈ E := by simp only [c]; push_cast; exact inv_mem (prod_mem fun i _ => zpow_mem (hη i).1 _)
      have hUMem : (u : ℂ) ∈ E := SubfieldClass.ratCast_mem E u
      have hTransformEntries : ∀ Y : weights5 s, IsIntegralMatrix2 E Y → IsIntegralMatrix2 E (levelStepCount (c b) u Y) := fun Y a p q => add_mem (hEntriesOne p q) (mul_mem (div_mem
        (mul_mem (ofNat_mem E 2) hUMem) (add_mem (one_mem _) (mul_mem hCMem (pow_mem hUMem 2)))) (add_mem (a p q) (mul_mem hUMem (hEntriesMul a a p q))))
      have hYEntries : IsIntegralMatrix2 E (Y b) := fun p q => sub_mem (shift_entries_mem_field E p q) (mul_mem hCMem (shift_entries_mem_field E q p))
      have c1 : Commute G (levelStepCount (c b) u (Y b)) := conj_levelStep_of_semiconj u cg.symm
      have c2 : G' * levelStepCount (c b) u (-Y b) = levelStepCount (c b) u (-Y b) * G' := conj_levelStep_of_semiconj u (by
        rw [← mul_one (G' * _), ← hGMulInv, ← mul_assoc, mul_assoc G', cg.neg_left.eq, ← mul_assoc, mul_eq_one_comm.1 hGMulInv, one_mul])
      refine ⟨G * levelStepCount (c b) u (Y b), levelStepCount (c b) u (-Y b) * G', ⟨by rw [mul_assoc, ← mul_assoc _ _ G', i, one_mul, hGMulInv], hEntriesMul g1 (hTransformEntries _ hYEntries),
        hEntriesMul (hTransformEntries _ fun p q => neg_mem (hYEntries p q)) g2, ?_⟩, fun I₁ l => ?_, fun T => ⟨fun a => ?_, fun a => ?_⟩, fun Z e => ?_, fun Z e => ?_⟩
      · have a := weightDiagonal_mul_shift_transpose (A := A) (ϖ := ϖ) (s := s) (col := col) (v := b) hEtaCastNeZero
        have a' := congrArg transpose a
        rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose] at a'
        have z : ∏ i, (η i : ℂ) ^ b i ≠ 0 := prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hEtaCastNeZero i)
        rw [conjTranspose_mul, mul_assoc _ Gᴴ, mul_assoc, ← mul_assoc _ G, hGForm, ← mul_assoc,
          show (levelStepCount (c b) u (Y b))ᴴ = levelStepCount (c b) u (Y b)ᴴ by simp [levelStepCount], ← conj_levelStep_of_semiconj (Y := -Y b) u (by
            simp [Y, c, mul_sub, sub_mul, a, a', smul_smul, z, shift_conjTranspose_eq_transpose, show (translationSum A ϖ s col b)ᵀᴴ = translationSum A ϖ s col b by rw [← shift_conjTranspose_eq_transpose, conjTranspose_conjTranspose]]), mul_assoc,
          mul_eq_one_comm.1 i, mul_one]
      · have a := levelStep_preserves_submodule c0.1 (w.mulSupported_bracket_closed _ (shiftedX_mem_mulSupported (hBetaIsRoot.1.mono l))) (w.mulSupported_bracket_closed _ (w.shift_transpose_mem_span (hBetaIsRoot.1.mono l))) x1.1 hTransposeSqZero.1 hShiftedXMulGram.1 u
        exact ⟨(hGPreserves I₁ l).1.mul a.1, a.2.mul (hGPreserves I₁ l).2⟩
      · rw [← mul_assoc, (hGIntertwine T).1 a.2, mul_assoc, conj_levelStep_of_semiconj u a.1, mul_assoc]
      · rw [← mul_assoc, (hGIntertwine T).2 a.2, mul_assoc, conj_levelStep_of_semiconj u a.1, ← mul_assoc, c2]
      · refine ⟨u1 Z e, hGPowComm Z (((IsUnit.of_mul_eq_one _ i).pow 4).mul_right_cancel ?_)⟩
        rwa [mul_assoc, mul_assoc, (Commute.pow_right (conj_levelStep_of_semiconj u (u1 Z e).symm) 4).eq, ← mul_assoc, ← c1.mul_pow]
      · have a : levelStepCount (c b) u (Y b) * Z = Z := by simp [levelStepCount, add_mul, mul_assoc, hUSpec Z e]
        have := hGPowFix Z (by simpa only [c1.mul_pow, pow_succ (levelStepCount (c b) u (Y b)), pow_zero, one_mul, mul_assoc, a] using e)
        exact ⟨by rw [mul_assoc, a, this.1], hUSpec Z e, this.2⟩
  have hInvMulK := mul_eq_one_comm.1 hKMulInv
  have hIntertwineKInv : ∀ i π, totalVariationDistance (Upper s (I' i) π) * K = K' * totalVariationDistance (Upper s (I' i) π) ∧ totalVariationDistance (Upper s (I' i) π) * K' = K * totalVariationDistance (Upper s (I' i) π) := fun i π => by
    refine (fun a => ⟨a, ?_⟩) ((hKIntertwine _).2 fun b m => ?_)
    swap
    · rw [← one_mul (_ * K'), ← hKMulInv, mul_assoc, ← mul_assoc K', ← a, mul_assoc _ K, hKMulInv, mul_one]
    · have a := (t.liftArgumentPerm b m).2.2.1 i
      have a' : Odd (sumOutside (I' i) (-b)) := by simpa [sumOutside] using a
      simp only [Y, w.shiftedX_transpose, mul_sub, mul_smul_comm, parity_sign_mul_shift, a.neg_one_zpow, a'.neg_one_zpow, neg_mul, sub_mul, smul_mul_assoc]
      module
  have tt : ∀ U V : Finset s, totalVariationDistance U * totalVariationDistance V = totalVariationDistance V * totalVariationDistance U := fun _ _ => hInvol _ _
  have sq : ∀ b ∈ β, (-c b : ℂ) ≠ 0 := fun b m => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (c0 b m).ne')
  refine ⟨K, K', fun I₁ l => ⟨⟨hKMulInv, hKAndInvSpec⟩, fun σ => ((hKIntertwine _).1 fun b m => ?_).symm, fun X m => ⟨(hKPreserves I₁ l).1 X m, (hKPreserves I₁ l).2 X m⟩⟩,
    fun C h => (hKIntertwine C).1 fun b m => h _ (sub_mem (shiftedX_mem_mulSupported (t.liftArgumentPerm b m).1) (Submodule.smul_mem _ _ (w.shift_transpose_mem_span (t.liftArgumentPerm b m).1))),
    fun σ Z m pp a0 a1 => Matrix.ext fun p q => by_contra fun n => ?_, fun _ tb => ⟨?_, fun V hV => ?_⟩⟩
  · have k : ∀ b : IntVector r, b ⬝ᵥ μ σ = 0 → Commute (translationSum A ϖ s col b) (degree4 fun p : s => p.1 ⬝ᵥ μ σ) := fun b e =>
      sub_eq_zero.1 ((shift_commutator_weight _).trans (by rw [e, zero_smul]))
    have e := (t.liftArgumentPerm b m).2.1 _ ⟨σ, rfl⟩
    simp only [Y, w.shiftedX_transpose]
    exact ((k b e).sub_left (((k _ (by simp [e])).smul_left _).smul_left _)).symm
  · have e := hKPowComm Z (pow_four_commute hKMulInv (hIntertwineKInv 0 _) (hIntertwineKInv 1 _) (tt _ _) (signDiagonal_mul_self _) (signDiagonal_mul_self _) a0 a1)
    rw [mul_assoc K', (hKIntertwine Z).1 fun b m => (e b m).symm, ← mul_assoc K', hInvMulK, one_mul] at a1
    obtain ⟨r1, -, hDiffRoot⟩ := entry_root_of_unit_weight m pp n
    obtain ⟨i, v⟩ := t.tr _ _ ⟨σ, rfl⟩ hDiffRoot r1 fun b k => by
      have c1 : Z * (Y b * Y b) = Y b * Y b * Z := (Commute.mul_left (e b k) (e b k)).symm
      rw [y2 b k, mul_smul_comm, smul_mul_assoc] at c1
      have c2 := sq_eq_sq_iff_eq_or_eq_neg.1 (eq_of_commute_diag_entry_ne_zero (smul_right_injective _ (sq b k) c1) n)
      have z := (t.liftArgumentPerm b k).2.1 _ ⟨σ, rfl⟩
      have hDiffAddBPos := w.pos (q.1 - p.1 + b) fun e => r1 (by rw [eq_neg_of_add_eq_zero_left e, neg_dotProduct, z, neg_zero])
      have hDiffSubBPos := w.pos (q.1 - p.1 + -b) fun e => r1 (by rw [add_neg_eq_zero.1 e, z])
      rw [w.exists_lattice_matrix_factorization, hDiffRoot.1, (t.liftArgumentPerm b k).1.1] at hDiffAddBPos
      rw [w.exists_lattice_matrix_factorization, hDiffRoot.1, (t.liftArgumentPerm b k).1.neg2.1, mulVec_neg, dotProduct_neg] at hDiffSubBPos
      rw [w.dotProduct_mulVec_symm5, ← w.dyadicScale] at hDiffAddBPos hDiffSubBPos ⊢
      omega
    have := congrFun₂ (Fin.forall_fin_two (p := fun i => totalVariationDistance (Upper s (I' i) (π i)) * Z = -(Z * totalVariationDistance (Upper s (I' i) (π i)))).2 ⟨a0, a1⟩ i) p q
    simp only [totalVariationDistance, diagonal_mul, Matrix.neg_apply, mul_diagonal, mem_upper_iff2] at this
    rw [← sub_add_cancel q.1 p.1, complementSum_add] at this
    simp only [add_assoc, Int.even_add (m := sumOutside (I' i) (q.1 - p.1)), v, true_iff] at this
    refine n (?_ : Z p q = 0)
    split_ifs at this
    exacts [by linear_combination -this / 2, by linear_combination this / 2]
  · simpa only [card_upper_eq_card_even_filter] using tb.cd
  obtain ⟨π', e⟩ : ∃ π' : Fin 2 → ℤ, ∀ i, V i = Upper s (I' i) (π' i) := (Classical.skolem (p := fun i t => V i = Upper s (I' i) t)).1
    fun i => (hV i).elim (⟨_, ·⟩) fun e =>
    ⟨π i + 1, e.1.trans (Finset.ext fun p => by simp only [mem_compl, mem_upper_iff2]; grind)⟩
  obtain ⟨p₀, h₀⟩ : ∃ p₀ : s, ∀ p ∈ V 0, p ∉ V 1 → (∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0) → p = p₀ := by
    by_cases x : ∃ p ∈ V 0, p ∉ V 1 ∧ ∀ b ∈ β, b ⬝ᵥ wt A ϖ p = 0
    swap
    · exact ⟨⟨0, w.z.1⟩, fun p a b c => absurd ⟨p, a, b, c⟩ x⟩
    obtain ⟨q, a', b', c'⟩ := x
    refine ⟨q, fun p a b c => tb.cr.elim (fun ⟨hSubsetsEq, f1, f2⟩ => absurd ?_ b) fun f => Subtype.ext (f _ p.2 _ q.2
      (fun b m => ⟨c b m, c' b m⟩) (Fin.forall_fin_two.2 (by simp only [e, mem_upper_iff2] at a b a' b'; grind)))⟩
    have k : ∀ W : Finset s, ¬ (W = (Upper s (I' 0) (π 0))ᶜ ∧ #W = #(Upper s (I' 0) (π 0))) := fun W ⟨u, v⟩ => f2 (by
      rw [← card_upper_eq_card_even_filter, two_mul, ← Fintype.card_coe s, ← card_add_card_compl (Upper s (I' 0) (π 0)), ← u, v])
    have v1 := hV 1
    simp only [← hSubsetsEq, ← f1] at v1
    exact (((hV 0).resolve_right (k _)).trans (v1.resolve_right (k _)).symm).le a
  refine le_of_eq_of_le ?_ (growthRate _ _ (LinearMap.proj p₀) fun x a b => funext fun p => by_contra fun n => ?_)
  · rw [blockProjectionMatrix, rank_diagonal, Fintype.card_subtype]
    simpa [-univ_eq_attach] using ((hV 0).elim (congrArg card) And.right).symm
  have hZeroOutside : ∀ p ∉ V 0, (blockProjectionMatrix (V 0) *ᵥ x) p = 0 := fun p h => by simp [blockProjectionMatrix, mulVec_diagonal, h]
  generalize blockProjectionMatrix (V 0) *ᵥ x = x at a b n hZeroOutside
  have f1 : ∀ p ∈ V 1, ∀ q, (K' * of fun p (_ : s) => x p) p q = 0 := fun p h q => show (K' *ᵥ x) p = 0 by
    simpa [← mulVec_mulVec, blockProjectionMatrix, mulVec_diagonal, h] using congrFun a p
  obtain ⟨hKFix, g1⟩ := hKPowFix (of fun p _ => x p) (pow_four_mul hKMulInv (hIntertwineKInv 0 (π' 0)) (hIntertwineKInv 1 (π' 1)) (tt _ _) (Matrix.ext fun p q => by
    by_cases h : p ∈ V 0 <;> simp [← e, totalVariationDistance, h, hZeroOutside]) (Matrix.ext fun p q => by by_cases h : p ∈ V 1 <;> simp [← e, totalVariationDistance, h, f1]))
  rw [← hKFix, ← mul_assoc, hInvMulK, one_mul] at f1
  refine n (h₀ p (by_contra fun h => n (hZeroOutside p h)) (fun h => n (f1 p h p)) (fun b m => ?_) ▸ b)
  have := congrFun₂ ((mul_assoc (Y b) _ _).trans ((congrArg _ (g1 b m)).trans (mul_zero _))) p p
  rw [y2 b m, smul_mul_assoc, degree4, Matrix.smul_apply, diagonal_mul] at this
  exact_mod_cast pow_eq_zero_iff two_ne_zero |>.1 (Int.cast_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (sq b m))).resolve_right n))

end PureShimura2.LieFrameReduction
