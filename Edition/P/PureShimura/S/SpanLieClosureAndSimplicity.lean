/- Reading edition
P.M41664 · Bracket closure, simplicity and minimal generation of `mul_supported`

Uses the shift-matrix relations of P.M45373 to analyze `𝔪 I := mul_supported A ϖ s col I`,
writing `E v := translationSum A ϖ s col v`, `H u := weightDiagonal3 A ϖ s u`, and
`e i := Pi.single i 1`. Retained public names shared with downstream importers are noted below.

1. Diagonal isolation and commutator helpers (source lines 9–56).
   · `comp` (11–38): if a subspace `W` is `ad`-stable under `degree4 d` for every `d ∈ 𝒟`,
     `Z ∈ W`, and `c p q` agrees on all nonzero entries `(p, q), (p', q')` of `Z` sharing the
     differences `d p - d q` for all `d ∈ 𝒟`, then the entrywise product `c p q * Z p q` lies
     in `W`. Proved by strong induction on the number of nonzero entries of `Z`: applying
     `Z ↦ [degree4 d, Z] - (d p - d q) • Z` kills the `(p, q)` entry while remaining in `W`.
   · `commutatorComap` (39), `mem_commutatorComap_iff` (40), `commutator_swap_mem` (42), and
     `HasLocalProductExpansion.monoElt` (43–45; retained name for Jacobi closure of `ad`-stability).
   · `hInvol` (46; retained name: diagonal matrices commute), `eq_of_commute_diag_entry_ne_zero`
     (47–50), and `mul_diagonal_eq_diagonal_mul` (51–55).

2. Coordinate decomposition of `𝔪 I` (58–99).
   · `commutator_mem_of_generators2` (58–61) checks `Y * Z - Z * Y ∈ W` for `Z ∈ 𝔪 I` on the
     root-shift and simple-diagonal generators.
   · `rep` (62–88) proves by span induction that every `Z ∈ 𝔪 I` satisfies: (a) whenever
     `Z p q ≠ 0`, `q.1 - p.1` is `0` or a root in `I`; (b) `diagonal Z.diag` lies in the span of
     `weightDiagonal3 A ϖ s (Pi.single i 1)` for `i ∈ I`; and (c) for every `v ≠ 0`, the slice of
     `Z` supported on `q.1 - p.1 = v` is a scalar multiple of `translationSum A ϖ s col v`.
   · `mem_of_shifted_mem` (89–99) gives `Z ∈ P` if `Z ∈ 𝔪 I` has zero diagonal and `translationSum A ϖ s col (q.1 - p.1) ∈ P` whenever `Z p q ≠ 0`.

3. Bracket closure, simplicity and minimal generation (101–180).
   Under `WeightStringData A ϖ s col`:
   · `eq_zero_of_support_kernel2` (104–105): a vector supported in `I` with `(A *ᵥ v) i = 0` on
     `I` is `0`, by positive definiteness of `A`.
   · `dyadicScale` (106–107; retained name): `v ⬝ᵥ wt A ϖ p - v ⬝ᵥ wt A ϖ q = v ⬝ᵥ A *ᵥ (q.1 - p.1)`.
   · `heightSubmodule` (108–109; retained name): `ad` of any `weightDiagonal3 A ϖ s u` preserves
     `𝔪 I`.
   · `mulSupported_bracket_closed` (110–122): for roots `u, v` in `I`, either `-1 ≤ v ⬝ᵥ A *ᵥ u`
     (handled by `monoElt`) or positive definiteness forces `u = -v`, reducing `[E v, E u]` to a
     scalar multiple of `[E v, (E v)ᵀ] = weightDiagonal3 A ϖ s v ∈ 𝔪 I`.
   · `scaleChain` (124–166; retained name): proves `Condition (𝔪 I)` whenever `IsConnected3 A I`.
     Non-abelianness comes from `[H (e i), E (e i)] = 2 • E (e i) ≠ 0` (127–129). For a nonzero
     ideal `W ≤ 𝔪 I`, if any `Z ∈ W` has a nonzero entry with root difference `q.1 - p.1`, `comp`
     with the simple `weightDiagonal3` matrices isolates `E (q.1 - p.1) ∈ W` (133–147); bracketing
     yields a simple shift `E (e i) ∈ W`, and connectedness of `I` spreads membership to all simple
     diagonals and all root shifts, giving `W = 𝔪 I` (148–151). Otherwise every `Z ∈ W` is diagonal
     (155–159), so each `E (e i) * Z - Z * E (e i)` lies in `W` and is diagonal with zero diagonal,
     forcing `E (e i)` to commute with `Z`; then `tr(H (e i) * Z) = 0` for all `i ∈ I`, and `rep`
     gives `tr(Zᴴ * Z) = 0`, contradicting `Z ≠ 0` (160–166).
   · `exists_local_minimal_denominator` (167–179; retained name): proves `𝔪 I` is the least
     bracket-closed `ℂ`-subspace containing `E (e i)` and `(E (e i))ᵀ` for all `i ∈ I`, using
     `root_induction` from P.M45373.

P.M43175 and P.M67296 both import this module.
-/

import P.PureShimura.S.ShiftMatrixRootCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)} {i : Fin r}

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : Submodule ℂ (weights5 ι)} {X Z : weights5 ι}
theorem comp {𝒟 : Set (ι → ℤ)} (h : ∀ d ∈ 𝒟, HasLocalProductExpansion (degree4 d) W) (m : Z ∈ W) (c : ι → ι → ℂ) (k : ∀ p q p' q', Z p q ≠ 0 → Z p' q' ≠ 0 →
    (∀ d ∈ 𝒟, d p - d q = d p' - d q') → c p q = c p' q') : (of fun p q => c p q * Z p q) ∈ W := by
  classical
  induction e : #{x : ι × ι | Z x.1 x.2 ≠ 0} using Nat.strong_induction_on generalizing Z with | _ n ih => ?_
  by_cases a : ∃ p q p' q', Z p q ≠ 0 ∧ Z p' q' ≠ 0 ∧ c p q ≠ c p' q'
  · obtain ⟨p, q, p', q', a, a', b⟩ := a
    obtain ⟨d, d1, d2⟩ : ∃ d ∈ 𝒟, d p - d q ≠ d p' - d q' := by simpa using mt (k p q p' q' a a') b
    have t : ∀ p q, Z p q ≠ 0 → (of fun x y => c x y * ((((d x - d y - (d p - d q) : ℤ) : ℂ)) * Z x y)) ∈ W := fun p q a =>
      ih _ (e ▸ card_lt_card ⟨fun x => by simp, fun l => by simpa [a] using @l (p, q)⟩)
        (Z := of fun x y => ((d x - d y - (d p - d q) : ℤ) : ℂ) * Z x y) (by
          convert sub_mem (h d d1 Z m) (W.smul_mem ((d p - d q : ℤ) : ℂ) m) using 1
          ext x y
          simp [degree4]; ring) (fun _ _ _ _ u v => k _ _ _ _ (right_ne_zero_of_mul u) (right_ne_zero_of_mul v)) rfl
    refine (W.smul_mem_iff (Int.cast_ne_zero.2 (sub_ne_zero.2 d2) : ((_ : ℤ) : ℂ) ≠ 0)).1 ?_
    convert sub_mem (t p' q' a') (t p q a) using 1
    ext x y
    simp; ring
  push Not at a
  by_cases z : ∃ p q, Z p q ≠ 0
  · obtain ⟨p, q, z⟩ := z
    convert W.smul_mem (c p q) m using 1
    ext x y
    by_cases u : Z x y = 0
    exacts [by simp [u], congrArg (· * Z x y) (a x y p q u z)]
  · push Not at z
    convert W.zero_mem using 1
    ext x y
    simp [z]
def commutatorComap (X : weights5 ι) (W : Submodule ℂ (weights5 ι)) : Submodule ℂ (weights5 ι) := W.comap (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X)
theorem mem_commutatorComap_iff : Z ∈ commutatorComap X W ↔ X * Z - Z * X ∈ W := Iff.rfl
omit [DecidableEq ι] in
theorem commutator_swap_mem (h : X * Z - Z * X ∈ W) : Z * X - X * Z ∈ W := neg_sub (X * Z) _ ▸ neg_mem h
theorem HasLocalProductExpansion.monoElt {Y : weights5 ι} (a : HasLocalProductExpansion X W) (b : HasLocalProductExpansion Y W) : HasLocalProductExpansion (X * Y - Y * X) W := fun Z m => by
  convert sub_mem (a _ (b Z m)) (b _ (a Z m)) using 1
  noncomm_ring
theorem hInvol (d d' : ι → ℂ) : diagonal d * diagonal d' = diagonal d' * diagonal d := by simp [mul_comm]
theorem eq_of_commute_diag_entry_ne_zero {C : weights5 ι} {d : ι → ℤ} (h : C * degree4 d = degree4 d * C) {p q : ι} (n : C p q ≠ 0) : d p = d q := by
  have := congrFun₂ h p q
  simp only [degree4, mul_diagonal, diagonal_mul, mul_comm (C p q)] at this
  exact_mod_cast (mul_right_cancel₀ n this).symm
theorem mul_diagonal_eq_diagonal_mul {C : weights5 ι} {d d' : ι → ℂ} (h : ∀ p q, C p q ≠ 0 → d q = d' p) : C * diagonal d = diagonal d' * C :=
  Matrix.ext fun p q => by
    rw [mul_diagonal, diagonal_mul]
    by_cases z : C p q = 0
    exacts [by simp [z], h p q z ▸ mul_comm _ _]
end

theorem commutator_mem_of_generators2 {Y Z : weights5 s} {W : Submodule ℂ (weights5 s)} (m : Z ∈ mul_supported A ϖ s col I)
    (a : ∀ v, firstRadius A I v → Y * translationSum A ϖ s col v - translationSum A ϖ s col v * Y ∈ W)
    (b : ∀ i ∈ I, Y * weightDiagonal3 A ϖ s (Pi.single i 1) - weightDiagonal3 A ϖ s (Pi.single i 1) * Y ∈ W) : Y * Z - Z * Y ∈ W :=
  mem_commutatorComap_iff.1 (mulSupported_le (P := commutatorComap Y W) a b m)
theorem rep {Z : weights5 s} (h : Z ∈ mul_supported A ϖ s col I) : (∀ p q, Z p q ≠ 0 → q.1 - p.1 = 0 ∨ firstRadius A I (q.1 - p.1)) ∧
    diagonal Z.diag ∈ Submodule.span ℂ ((fun i => weightDiagonal3 A ϖ s (Pi.single i 1)) '' I) ∧
    ∀ v ≠ 0, ∃ c : ℂ, (of fun p q : s => (if q.1 - p.1 = v then 1 else 0) * Z p q) = c • translationSum A ϖ s col v := by
  induction h using Submodule.span_induction with
  | mem Z h =>
    rcases h with ⟨u, h, rfl⟩ | ⟨i, h, rfl⟩
    · have n : u ≠ 0 := fun z => by simpa [z] using h.1
      refine ⟨fun p q a => .inr ?_, ?_, fun v _ => ⟨if u = v then 1 else 0, Matrix.ext fun p q => ?_⟩⟩
      · rwa [(ite_ne_right_iff.1 a).1, add_sub_cancel_left]
      · rw [show (translationSum A ϖ s col u).diag = 0 from funext fun p => by simp [translationSum, n], diagonal_zero']
        exact zero_mem _
      · simp only [translationSum, of_apply, Matrix.smul_apply, ← sub_eq_iff_eq_add', smul_eq_mul]
        grind
    · refine ⟨fun p q a => .inl ?_, Submodule.subset_span ⟨i, h, by simp [diagWeight_single2]⟩, fun v n => ⟨0, Matrix.ext fun p q => ?_⟩⟩
      · rw [(ite_ne_right_iff.1 a).1, sub_self]
      · by_cases e : p = q <;> simp [e, n.symm]
  | zero => exact ⟨by simp, by simp, fun v _ => ⟨0, by ext; simp⟩⟩
  | add X Y _ _ a b =>
    refine ⟨fun p q n => (not_and_or.1 fun z => n (by simp [z])).elim (a.1 p q) (b.1 p q), ?_, fun v n => ?_⟩
    · exact Set.mem_of_eq_of_mem (diagonal_add _ _).symm (add_mem a.2.1 b.2.1)
    · obtain ⟨⟨c, e⟩, d, f⟩ := And.intro (a.2.2 v n) (b.2.2 v n)
      exact ⟨c + d, by rw [add_smul, ← e, ← f]; ext; exact mul_add _ _ _⟩
  | smul t X _ a =>
    refine ⟨fun p q n => a.1 p q (right_ne_zero_of_mul n), ?_, fun v n => ?_⟩
    · simpa [diagonal_smul] using Submodule.smul_mem _ t a.2.1
    · obtain ⟨c, e⟩ := a.2.2 v n
      exact ⟨t * c, by rw [mul_smul, ← e]; ext; exact mul_left_comm _ _ _⟩
theorem mem_of_shifted_mem {Z : weights5 s} {P : Submodule ℂ (weights5 s)} (h : Z ∈ mul_supported A ϖ s col I)
    (a : ∀ p q, Z p q ≠ 0 → q.1 - p.1 ≠ 0 ∧ translationSum A ϖ s col (q.1 - p.1) ∈ P) : Z ∈ P := by
  classical
  rw [show Z = ∑ v ∈ image (fun x : s × s => x.2.1 - x.1.1) {x | Z x.1 x.2 ≠ 0}, of fun p q : s =>
    (if q.1 - p.1 = v then 1 else 0) * Z p q from Matrix.ext fun p q => by
      simp only [Matrix.sum_apply, of_apply, ite_mul, one_mul, zero_mul, sum_ite_eq]
      exact (ite_eq_left_iff.2 fun n => by_contra fun z => n (mem_image.2 ⟨(p, q), by simpa [eq_comm] using z, rfl⟩)).symm]
  refine sum_mem fun v m => ?_
  obtain ⟨x, b, rfl⟩ := mem_image.1 m
  obtain ⟨c, e⟩ := (rep h).2.2 _ (a _ _ (mem_filter.1 b).2).1
  exact e ▸ P.smul_mem c (a _ _ (mem_filter.1 b).2).2

namespace WeightStringData
variable (w : WeightStringData A ϖ s col)
include w
theorem eq_zero_of_support_kernel2 (a : ∀ i ∉ I, v i = 0) (b : ∀ i ∈ I, (A *ᵥ v) i = 0) : v = 0 := by_contra fun n => (w.pos v n).ne'
  (sum_eq_zero fun i _ => by by_cases e : i ∈ I <;> simp [a, b, e])
theorem dyadicScale (p q : s) : v ⬝ᵥ wt A ϖ p - v ⬝ᵥ wt A ϖ q = v ⬝ᵥ A *ᵥ (q.1 - p.1) := by
  rw [← add_sub_cancel p.1 q.1, w.weight_add2, dotProduct_sub, sub_sub_cancel, add_sub_cancel_left]
theorem heightSubmodule (u : IntVector r) : HasLocalProductExpansion (weightDiagonal3 A ϖ s u) (mul_supported A ϖ s col I) := fun _ m => commutator_mem_of_generators2 m
  (fun _ a => w.HasEqualityFactorization ▸ Submodule.smul_mem _ _ (shiftedX_mem_mulSupported a)) fun _ _ => Set.mem_of_eq_of_mem (sub_eq_zero.2 (hInvol _ _)) (zero_mem _)
theorem mulSupported_bracket_closed : ∀ X ∈ mul_supported A ϖ s col I, HasLocalProductExpansion X (mul_supported A ϖ s col I) := fun X a Z b => commutator_mem_of_generators2 b (fun v c => commutator_swap_mem
  (commutator_mem_of_generators2 a (fun u d => (by
    by_cases e : -1 ≤ v ⬝ᵥ A *ᵥ u
    · rw [w.monoElt c d e]
      split_ifs with k
      exacts [Submodule.smul_mem _ _ (shiftedX_mem_mulSupported ⟨by rw [w.exists_lattice_matrix_factorization, c.1, d.1, k]; rfl, fun i n => by simp [c.2 i n, d.2 i n]⟩), by simp]
    obtain rfl : u = -v := eq_neg_of_add_eq_zero_right (by_contra fun n => by
      have := w.pos _ n
      rw [w.exists_lattice_matrix_factorization, c.1, d.1] at this
      omega)
    have := w.shift_commutator_eq_diagWeight c ▸ diagWeight_mem_span (col := col) c.2
    rwa [w.shiftedX_transpose, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Submodule.smul_mem_iff _ (left_ne_zero_of_mul_eq_one signFactor_mul_self)] at this))
    fun _ _ => commutator_swap_mem (w.heightSubmodule _ _ (shiftedX_mem_mulSupported c)))) fun _ _ => commutator_swap_mem (w.heightSubmodule _ _ a)
open scoped ComplexOrder in
theorem scaleChain (c : IsConnected3 A I) : Condition (mul_supported A ϖ s col I) := by
  classical
  refine ⟨w.mulSupported_bracket_closed, ?_, fun W le st => or_iff_not_imp_left.2 fun n => le_antisymm le ?_⟩
  · obtain ⟨i, a⟩ := card_pos.1 (two_pos.trans_le c.1)
    refine ⟨_, diagWeight_mem_span (w.isAlgebraicOverCoords_single a).2, fun k => smul_ne_zero ?_ (w.shift_single_ne_zero i) (w.HasEqualityFactorization.symm.trans (sub_eq_zero.2 (k _ (shiftedX_mem_mulSupported (w.isAlgebraicOverCoords_single a)))))⟩
    simp [w.two]
  have hDiagOfShift : ∀ v, firstRadius A I v → translationSum A ϖ s col v ∈ W → weightDiagonal3 A ϖ s v ∈ W := fun v a b => w.shift_commutator_eq_diagWeight a ▸ commutator_swap_mem (st _ (w.shift_transpose_mem_span a) _ b)
  have hShiftedOfPair : ∀ u v, firstRadius A I v → weightDiagonal3 A ϖ s u ∈ W → u ⬝ᵥ A *ᵥ v ≠ 0 → translationSum A ϖ s col v ∈ W := fun u v a b e =>
    (W.smul_mem_iff (Int.cast_ne_zero.2 e : ((_ : ℤ) : ℂ) ≠ 0)).1 (w.HasEqualityFactorization ▸ commutator_swap_mem (st _ (shiftedX_mem_mulSupported a) _ b))
  have hExistsSingle : ∀ Z ∈ W, ∀ p q, Z p q ≠ 0 → firstRadius A I (q.1 - p.1) → ∃ i ∈ I, translationSum A ϖ s col (Pi.single i 1) ∈ W := fun Z m p q z a => by
    obtain ⟨hSupportDiff, -, hRootSlice⟩ := rep (le m)
    obtain ⟨t, e⟩ := hRootSlice (q.1 - p.1) fun z => by simpa [z] using a.1
    have sp : ∀ p q, Z p q ≠ 0 → ∀ i ∉ I, (q.1 - p.1) i = 0 := fun p q z i n => (hSupportDiff p q z).elim (congrFun · i) (·.2 i n)
    have := comp (𝒟 := (fun i (p : s) => Pi.single i 1 ⬝ᵥ wt A ϖ p.1) '' I) (Set.forall_mem_image.2 fun i b =>
      st _ (diagWeight_mem_span (w.isAlgebraicOverCoords_single b).2)) m (fun x y => if y.1 - x.1 = q.1 - p.1 then 1 else 0) fun x y x' y' u u' k => by
        rw [sub_eq_zero.1 (w.eq_zero_of_support_kernel2 (v := y.1 - x.1 - (y'.1 - x'.1)) (fun i n => by rw [Pi.sub_apply, sp _ _ u i n, sp _ _ u' i n]; rfl)
          fun i b => by
            have := k _ ⟨i, b, rfl⟩
            simp only [w.dyadicScale] at this
            simpa [mulVec_sub _ (y.1 - x.1), sub_eq_zero] using this)]
    rw [e] at this
    obtain ⟨i, b, d⟩ := a.ex
    exact ⟨i, b, hShiftedOfPair _ _ (w.isAlgebraicOverCoords_single b) (hDiagOfShift _ a ((W.smul_mem_iff fun t0 => z (by simpa [t0] using congrFun₂ e p q)).1 this))
      (by rw [w.expTwoPiIDeriv, one_mul]; exact right_ne_zero_of_mul d.ne')⟩
  have hAllSingleMem := (c.2 {i ∈ I | translationSum A ϖ s col (Pi.single i 1) ∈ W} (filter_subset _ _) ?_ fun i a j b z => mem_filter.2
    ⟨b, hShiftedOfPair _ _ (w.isAlgebraicOverCoords_single b) (hDiagOfShift _ (w.isAlgebraicOverCoords_single (mem_filter.1 a).1) (mem_filter.1 a).2) (by simpa using z)⟩).ge
  · have hDiagSingleMem := fun i a => hDiagOfShift _ (w.isAlgebraicOverCoords_single a) (mem_filter.1 (@hAllSingleMem i a)).2
    exact mulSupported_le (fun v a => let ⟨i, b, d⟩ := a.ex; hShiftedOfPair _ _ a (hDiagSingleMem i b) (by simpa using right_ne_zero_of_mul d.ne')) hDiagSingleMem
  obtain ⟨Z, m, z⟩ := (Submodule.ne_bot_iff _).1 n
  by_contra ne
  replace hExistsSingle := fun Z m p q a b => ne ((hExistsSingle Z m p q a b).imp fun _ => mem_filter.2)
  have hDiagonal : ∀ Z ∈ W, Z = diagonal Z.diag := fun Z m => Matrix.ext fun p q => by
    by_cases e : p = q
    · simp [e]
    · exact (by_contra fun a => ((rep (le m)).1 p q a).elim (fun b => e (Subtype.ext (sub_eq_zero.1 b).symm))
        (hExistsSingle Z m p q a) : Z p q = 0).trans (diagonal_apply_ne _ e).symm
  refine z (trace_conjTranspose_mul_self_eq_zero_iff.1 (Submodule.span_le (p := LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ
    LinearMap.mulLeft ℂ Zᴴ)).2 (Set.forall_mem_image.2 fun i a => ?_) (Set.mem_of_eq_of_mem (hDiagonal Z m) (rep (le m)).2.1)))
  have e : translationSum A ϖ s col (Pi.single i 1) * Z = Z * translationSum A ϖ s col (Pi.single i 1) := sub_eq_zero.1 ((hDiagonal _ (st _ (shiftedX_mem_mulSupported (w.isAlgebraicOverCoords_single a)) Z m)).trans
    (by rw [hDiagonal Z m]; ext p q; simp [diagonal_apply, mul_comm]))
  have t : (weightDiagonal3 A ϖ s (Pi.single i 1) * Z).trace = 0 := by
    rw [← w.shift_commutator_eq_diagWeight (w.isAlgebraicOverCoords_single a), sub_mul, trace_sub, mul_assoc _ᵀ, e, mul_assoc, trace_mul_comm, mul_assoc, sub_self]
  simpa [← trace_conjTranspose, diagWeight_single2, Pi.star_def] using congrArg star t
theorem exists_local_minimal_denominator : IsLeast {W : Submodule ℂ (weights5 s) | (∀ X ∈ W, HasLocalProductExpansion X W) ∧ ∀ i ∈ I, translationSum A ϖ s col (Pi.single i 1) ∈ W ∧
    (translationSum A ϖ s col (Pi.single i 1))ᵀ ∈ W} (mul_supported A ϖ s col I) := by
  refine ⟨⟨w.mulSupported_bracket_closed, fun i a => ⟨shiftedX_mem_mulSupported (w.isAlgebraicOverCoords_single a), w.shift_transpose_mem_span (w.isAlgebraicOverCoords_single a)⟩⟩, fun W ⟨a, b⟩ => ?_⟩
  have n : ∀ u v, signFactor A col u v ≠ 0 := fun _ _ => left_ne_zero_of_mul_eq_one signFactor_mul_self
  have z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → translationSum A ϖ s col (Pi.single i c) ∈ W ∧ firstRadius A I (Pi.single i c) := by
    rintro i m _ (rfl | rfl)
    · exact ⟨(b i m).1, w.isAlgebraicOverCoords_single m⟩
    · rw [Pi.single_neg]
      exact ⟨(W.smul_mem_iff (n _ _)).1 (w.shiftedX_transpose ▸ (b i m).2), (w.isAlgebraicOverCoords_single m).neg2⟩
  refine mulSupported_le (fun v => w.root_induction (P := fun v => translationSum A ϖ s col v ∈ W) (fun i m c e => (z i m c e).1) fun i m c e v h k ih => ?_)
    fun i m => w.shift_commutator_eq_diagWeight (w.isAlgebraicOverCoords_single m) ▸ a _ (b i m).1 _ (b i m).2
  have := a _ ih _ (z i m c e).1
  rwa [w.monoElt h (z i m c e).2 (by rw [w.expTwoPiIDeriv, k]), w.expTwoPiIDeriv, if_pos k, W.smul_mem_iff (n _ _)] at this
end WeightStringData

end PureShimura2.LieFrameReduction
