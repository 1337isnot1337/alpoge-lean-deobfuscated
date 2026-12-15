/- Reading edition
P.M45373 · Root induction and Chevalley-type calculus for signed shift matrices

Builds the root and matrix-commutator toolkit on top of P.M28496. Write `E v` for the signed
shift matrix `translationSum A ϖ s col v` and `H u` for `weightDiagonal3 A ϖ s u` (source line 27),
the diagonal matrix `p ↦ (u ⬝ᵥ wt A ϖ p : ℂ)`.

1. Signs, roots and diagonal shifts (source lines 9–47).
   · `quintic_arith_bound` (9–10; retained name): `Even (a - b) → (-1 : ℂ) ^ a = (-1) ^ b`.
   · `neg_one_zpow_mul_self3` (11), the cocycle factor
     `signFactor A col v u := (-1) ^ ∑ i ∈ col, v i * (A *ᵥ u) i` (13), `signFactor_mul_self` (14),
     and `signMatrix_add` (15–16).
   · Root helpers `firstRadius.neg2`, `mono`, `ex` (every root in `I` has some `i ∈ I` with
     `0 < v i * (A *ᵥ v) i`) and `sumOutside` (17–23), plus `complementSum_add` (24).
   · Span membership `shiftedX_mem_mulSupported` (25), `diagWeight_single2` (28),
     `diagWeight_mem_span` (29–34), the elimination rule `mulSupported_le` (35–38), and diagonal
     commutation/commutator formulas `diagonal_mul_shift_comm` (39–43) and
     `diagonal_commutator_shiftedX` (44–47).

2. Bilinear identities and induction under `WeightStringData` (49–115).
   · `vecMul_eq_mulVec2` (52), `dotProduct_mulVec_symm5` (53), `weight_add2` (54),
     `expTwoPiIDeriv` (55; retained name for `v ⬝ᵥ A *ᵥ Pi.single i c = c * (A *ᵥ v) i`),
     `mulVec_single_apply_self` (56), `exists_lattice_matrix_factorization` (57–58; retained name
     for `(u + v) ⬝ᵥ A *ᵥ (u + v) = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ v) + v ⬝ᵥ A *ᵥ v`),
     `isRoot_add_single` (59–60), and `isAlgebraicOverCoords_single` (61; retained name for
     `i ∈ I → firstRadius A I (Pi.single i 1)`).
   · `indicator2` (62–71; retained name): upward induction on `s` from `0` along steps
     `m ↦ m + Pi.single i 1` with `wt A ϖ m i = 1`, taking a counterexample minimizing `∑ i, m i`
     and stepping down with `down2`.
   · `two_mul_dot_weight_eq` (72–80): deduces `2 * (m ⬝ᵥ ϖ) = m ⬝ᵥ A *ᵥ m` on `s`, hence
     `2 * (v ⬝ᵥ wt A ϖ m) = v ⬝ᵥ A *ᵥ v` whenever `m, m + v ∈ s`.
   · `root_induction` (81–99): strong induction on `∑ i, (v i).natAbs` for roots in `I`, reducing
     by `±Pi.single i 1` using `firstRadius.ex` and positive definiteness of `A`.
   · `dotProduct_wt_le_one_of_root` (100–112) and `up` (113–115): for every root `v` in `I` and
     `m ∈ s`, `m + v ∈ s ↔ v ⬝ᵥ wt A ϖ m = 1` and `-1 ≤ v ⬝ᵥ wt A ϖ m ≤ 1`.

3. Commutators, transposes and nonvanishing (116–205).
   · `signMatrix_add_shift` (116–118) and `commSign_swap` (119–134), which uses `sym`, `two` and
     the 2-coloring `col` to prove `signFactor A col u v = (-1) ^ (u ⬝ᵥ A *ᵥ v) * signFactor A col v u`.
   · `shiftedX_mul_shiftedX_apply` (135–142) and `monoElt` (143–154; retained name): for roots
     `u, v` in `I` with `-1 ≤ u ⬝ᵥ A *ᵥ v`, `[E u, E v]` equals `signFactor A col v u • E (u + v)`
     if `u ⬝ᵥ A *ᵥ v = -1` and `0` otherwise.
   · `shiftedX_transpose` (155–160): `(E v)ᵀ = signFactor A col (-v) v • E (-v)`.
   · `shift_mul_transpose_projections` (161–174): for a root `v` in `I`, `E v * (E v)ᵀ` and
     `(E v)ᵀ * E v` are the projections onto `{p | v ⬝ᵥ wt A ϖ p.1 = 1}` and `-1`, and `E v * E v = 0`.
   · `shift_commutator_eq_diagWeight` (175–181): `[E v, (E v)ᵀ] = H v`.
   · `HasEqualityFactorization` (182–183; retained name): `[H u, E v] = (u ⬝ᵥ A *ᵥ v : ℂ) • E v`.
   · `shift_transpose_mem_span` (184), `shift_single_apply` (185–189: simple shifts have entries
     `0` or `1`), `exists_mem_wt_apply_eq_one` (190–202: propagated from `ϖ ≠ 0` by `con`), and
     `shift_single_ne_zero` (203–205).

P.M41664 uses these relations to prove bracket closure, simplicity and minimal generation.
-/

import P.PureShimura.C.CartanModelLieAlgebraStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LieFrameReduction
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : IntVector r} {s : Finset (IntVector r)} {col I : Finset (Fin r)} {i : Fin r}

theorem quintic_arith_bound {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]
theorem neg_one_zpow_mul_self3 (a : ℤ) : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by rw [← mul_zpow]; simp
variable (A col) in
def signFactor (v u : IntVector r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (A *ᵥ u) i
theorem signFactor_mul_self : signFactor A col v u * signFactor A col v u = 1 := neg_one_zpow_mul_self3 _
theorem signMatrix_add : signMatrix A ϖ col (u + v) m = signMatrix A ϖ col u m * signMatrix A ϖ col v m := by
  simp only [signMatrix, Pi.add_apply, add_mul, sum_add_distrib, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
theorem firstRadius.neg2 (h : firstRadius A I v) : firstRadius A I (-v) := ⟨by simpa [mulVec_neg] using h.1, fun i a => by simp [h.2 i a]⟩
theorem firstRadius.mono {I' : Finset (Fin r)} (h : firstRadius A I v) (l : I ⊆ I') : firstRadius A I' v := ⟨h.1, fun i a => h.2 i fun b => a (l b)⟩
theorem firstRadius.ex (h : firstRadius A I v) : ∃ i ∈ I, 0 < v i * (A *ᵥ v) i := by
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (A *ᵥ v) i)
    (by rw [sum_const_zero]; exact two_pos.trans_eq h.1.symm)
  exact ⟨i, by_contra fun n => by simp [h.2 i n] at p, p⟩
theorem firstRadius.sumOutside (h : firstRadius A I v) : sumOutside I v = 0 := sum_eq_zero fun i a => h.2 i (mem_compl.1 a)
theorem complementSum_add : sumOutside I (u + v) = sumOutside I u + sumOutside I v := sum_add_distrib
theorem shiftedX_mem_mulSupported (h : firstRadius A I v) : translationSum A ϖ s col v ∈ mul_supported A ϖ s col I := Submodule.subset_span (.inl ⟨v, h, rfl⟩)
variable (A ϖ s) in
def weightDiagonal3 (v : IntVector r) : weights5 s := degree4 fun p => v ⬝ᵥ wt A ϖ p
theorem diagWeight_single2 : weightDiagonal3 A ϖ s (Pi.single i 1) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by simp [weightDiagonal3, degree4]
theorem diagWeight_mem_span (h : ∀ i ∉ I, v i = 0) : weightDiagonal3 A ϖ s v ∈ mul_supported A ϖ s col I := by
  rw [show weightDiagonal3 A ϖ s v = ∑ i, (v i : ℂ) • diagonal fun p : s => (wt A ϖ p i : ℂ) from Matrix.ext fun p q => by
    by_cases e : p = q <;> simp [weightDiagonal3, degree4, e, dotProduct, Matrix.sum_apply]]
  refine sum_mem fun i _ => ?_
  by_cases a : i ∈ I
  exacts [Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, a, rfl⟩)), by simp [h i a]]
theorem mulSupported_le {P : Submodule ℂ (weights5 s)} (a : ∀ v, firstRadius A I v → translationSum A ϖ s col v ∈ P) (b : ∀ i ∈ I, weightDiagonal3 A ϖ s (Pi.single i 1) ∈ P) :
    mul_supported A ϖ s col I ≤ P := Submodule.span_le.2 (by
  rintro _ (⟨v, h, rfl⟩ | ⟨i, h, rfl⟩)
  exacts [a v h, Set.mem_of_eq_of_mem diagWeight_single2.symm (b i h)])
theorem diagonal_mul_shift_comm {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d' q) :
    diagonal d * translationSum A ϖ s col v = translationSum A ϖ s col v * diagonal d' := Matrix.ext fun p q => by
  simp only [diagonal_mul, mul_diagonal, translationSum, of_apply]
  split_ifs with e
  exacts [h p q e ▸ mul_comm _ _, by simp]
theorem diagonal_commutator_shiftedX {d : s → ℤ} {c : ℤ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d q + c) :
    degree4 d * translationSum A ϖ s col v - translationSum A ϖ s col v * degree4 d = (c : ℂ) • translationSum A ϖ s col v := by
  rw [degree4, diagonal_mul_shift_comm (d' := fun q => d q + c) fun p q e => by rw [h p q e, Int.cast_add], ← mul_sub, diagonal_sub]
  simp [← smul_eq_mul_diagonal]

namespace WeightStringData
variable (w : WeightStringData A ϖ s col)
include w
theorem vecMul_eq_mulVec2 (v : IntVector r) : v ᵥ* A = A *ᵥ v := by rw [← mulVec_transpose, w.sym]
theorem dotProduct_mulVec_symm5 (u v : IntVector r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, w.vecMul_eq_mulVec2, dotProduct_comm]
theorem weight_add2 (m v : IntVector r) : wt A ϖ (m + v) = wt A ϖ m - A *ᵥ v := by rw [wt, wt, add_vecMul, w.vecMul_eq_mulVec2 v, sub_sub]
theorem expTwoPiIDeriv (v : IntVector r) (i : Fin r) (c : ℤ) : v ⬝ᵥ A *ᵥ Pi.single i c = c * (A *ᵥ v) i := by rw [w.dotProduct_mulVec_symm5, single_dotProduct]
theorem mulVec_single_apply_self (i : Fin r) (c : ℤ) : (A *ᵥ Pi.single i c) i = 2 * c := by simp [w.two]
theorem exists_lattice_matrix_factorization (u v : IntVector r) : (u + v) ⬝ᵥ A *ᵥ (u + v) = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ v) + v ⬝ᵥ A *ᵥ v := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, w.dotProduct_mulVec_symm5 v u]; ring
theorem isRoot_add_single (a : i ∈ I) {c : ℤ} (h : ∀ i ∉ I, v i = 0) (n : v ⬝ᵥ A *ᵥ v + 2 * (c * (A *ᵥ v) i) + c * (2 * c) = 2) :
    firstRadius A I (v + Pi.single i c) := ⟨by rwa [w.exists_lattice_matrix_factorization, w.expTwoPiIDeriv, w.expTwoPiIDeriv, w.mulVec_single_apply_self], fun j b => by simp [h j b, ne_of_mem_of_not_mem a b]⟩
theorem isAlgebraicOverCoords_single (a : i ∈ I) : firstRadius A I (Pi.single i 1) := by simpa using w.isRoot_add_single (v := 0) (c := 1) a (by simp) (by simp)
theorem indicator2 {P : IntVector r → Prop} (z : P 0) (h : ∀ m ∈ s, ∀ i, wt A ϖ m i = 1 → P m → P (m + Pi.single i 1)) : ∀ m ∈ s, P m := by
  classical
  by_contra! n
  obtain ⟨m, a, b⟩ := exists_min_image {m ∈ s | ¬ P m} (fun m => ∑ i, m i) (n.imp fun m => mem_filter.2)
  obtain ⟨a, c⟩ := mem_filter.1 a
  obtain ⟨i, e⟩ := w.down2 m a fun e => c (e ▸ z)
  have k := e ▸ w.hStepMem m a i
  have := b _ (mem_filter.2 ⟨k, fun q => c (by
    simpa [add_assoc, ← Pi.single_add] using h _ k i (by rw [w.weight_add2, Pi.sub_apply, w.mulVec_single_apply_self, e]; rfl) q)⟩)
  simp [sum_add_distrib] at this
theorem two_mul_dot_weight_eq (a : m ∈ s) (b : m + v ∈ s) : 2 * (v ⬝ᵥ wt A ϖ m) = v ⬝ᵥ A *ᵥ v := by
  have k := w.indicator2 (P := fun m => 2 * (m ⬝ᵥ ϖ) = m ⬝ᵥ A *ᵥ m) (by simp) fun m _ i e q => by
    rw [wt, w.vecMul_eq_mulVec2, Pi.sub_apply] at e
    rw [w.exists_lattice_matrix_factorization, w.expTwoPiIDeriv, w.expTwoPiIDeriv, w.mulVec_single_apply_self, add_dotProduct, single_dotProduct]
    omega
  have := k _ b
  rw [w.exists_lattice_matrix_factorization, add_dotProduct, w.dotProduct_mulVec_symm5 m v] at this
  rw [wt, w.vecMul_eq_mulVec2, dotProduct_sub]
  linarith [k _ a]
theorem root_induction {P : IntVector r → Prop} (z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → P (Pi.single i c)) (h : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 →
    ∀ v, firstRadius A I v → c * (A *ᵥ v) i = -1 → P v → P (v + Pi.single i c)) (a : firstRadius A I v) : P v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, b, p⟩ := a.ex
  obtain ⟨c, c1, c2, hNatAbsLt⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ 0 < c * (A *ᵥ v) i ∧ (v i + -c).natAbs < (v i).natAbs := by
    rcases mul_pos_iff.1 p with p | p
    exacts [⟨1, .inl rfl, by omega, by omega⟩, ⟨-1, .inr rfl, by omega, by omega⟩]
  have k : v = v + Pi.single i (-c) + Pi.single i c := by simp [add_assoc, ← Pi.single_add]
  rw [k]
  by_cases q : v + Pi.single i (-c) = 0
  · rw [q, zero_add]; exact z i b c c1
  have := w.pos _ q
  rw [w.exists_lattice_matrix_factorization, w.expTwoPiIDeriv, w.expTwoPiIDeriv, w.mulVec_single_apply_self, a.1] at this
  have t := w.isRoot_add_single (c := -c) b a.2 (by rw [a.1]; rcases c1 with rfl | rfl <;> omega)
  refine h i b c c1 _ t ?_ (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, by simpa using hNatAbsLt⟩) t rfl)
  · rw [mulVec_add, Pi.add_apply, w.mulVec_single_apply_self]
    rcases c1 with rfl | rfl <;> omega
  · by_cases q : j = i
    exacts [by simpa [q] using hNatAbsLt.le, by simp [q]]
theorem dotProduct_wt_le_one_of_root (h : firstRadius A I v) : ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s) := by
  have z : ∀ i c, c = 1 ∨ c = -1 → ∀ m ∈ s, c * wt A ϖ m i ≤ 1 ∧ (c * wt A ϖ m i = 1 → m + Pi.single i c ∈ s) := fun i c a m b => by
    have := abs_le.1 (w.rowSchedule m b i)
    exact ⟨by rcases a with rfl | rfl <;> omega, fun e => (by rcases a with rfl | rfl <;> omega : wt A ϖ m i = c) ▸ w.hStepMem m b i⟩
  refine w.root_induction (P := fun v => ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s))
    (fun i _ c a => by simpa only [single_dotProduct] using z i c a) (fun i _ c a v _ e ih m b => ?_) h
  rw [add_dotProduct, single_dotProduct]
  have k := ih m b
  rcases (z i c a m b).1.eq_or_lt with q | q
  · have := ih _ ((z i c a m b).2 q)
    rw [w.weight_add2, dotProduct_sub, w.expTwoPiIDeriv, add_right_comm, add_assoc] at this
    exact ⟨by omega, fun t => this.2 (by omega)⟩
  · exact ⟨by omega, fun t => add_assoc m _ _ ▸ (z i c a _ (k.2 (by omega))).2 (by rw [w.weight_add2, Pi.sub_apply, mul_sub]; omega)⟩
theorem up (h : firstRadius A I v) (a : m ∈ s) : (m + v ∈ s ↔ v ⬝ᵥ wt A ϖ m = 1) ∧ -1 ≤ v ⬝ᵥ wt A ϖ m ∧ v ⬝ᵥ wt A ϖ m ≤ 1 :=
  ⟨⟨fun b => by have := w.two_mul_dot_weight_eq a b; rw [h.1] at this; omega, (w.dotProduct_wt_le_one_of_root h m a).2⟩,
    by have := (w.dotProduct_wt_le_one_of_root h.neg2 m a).1; rw [neg_dotProduct] at this; omega, (w.dotProduct_wt_le_one_of_root h m a).1⟩
theorem signMatrix_add_shift : signMatrix A ϖ col v (m + u) = signMatrix A ϖ col v m * signFactor A col v u := by
  rw [signMatrix, signMatrix, signFactor, ← zpow_add₀ (by norm_num)]
  exact quintic_arith_bound ⟨-∑ i ∈ col, v i * (A *ᵥ u) i, by simp only [w.weight_add2, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring⟩
theorem commSign_swap : signFactor A col u v = (-1) ^ (u ⬝ᵥ A *ᵥ v) * signFactor A col v u := by
  rw [signFactor, signFactor, ← zpow_add₀ (by norm_num)]
  refine quintic_arith_bound ((congrArg Even (?_ : _ = ∑ i, ∑ j, u i * (A i j * v j) * ((if i ∈ col then 1 else 0) -
    (1 + if j ∈ col then 1 else 0)))).mpr (even_sum _ fun i _ => even_sum _ fun j _ => ?_))
  · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_one, mul_zero, mulVec, dotProduct, mul_sum,
      sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    congr 2
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← congrFun₂ w.sym j i, transpose_apply]; ring)
  by_cases e : i = j
  · rw [e, w.two]
    exact ((even_two.mul_right _).mul_left _).mul_right _
  by_cases z : A i j = 0
  · simp [z]
  · refine Even.mul_left ?_ _
    simp only [w.col i j e z]
    by_cases q : j ∈ col <;> simp [q]
theorem shiftedX_mul_shiftedX_apply (p q : s) : (translationSum A ϖ s col u * translationSum A ϖ s col v) p q =
    if p.1 + u ∈ s then signFactor A col v u * translationSum A ϖ s col (u + v) p q else 0 := by
  rw [mul_apply]
  split_ifs with a
  · rw [sum_eq_single ⟨_, a⟩ (fun k _ n => by simp [translationSum, mt Subtype.ext n]) (by simp)]
    simp only [translationSum, of_apply, if_true, add_assoc, w.signMatrix_add_shift, signMatrix_add]
    split_ifs <;> ring
  · exact sum_eq_zero fun k _ => by simp [translationSum, ne_of_mem_of_not_mem k.2 a]
theorem monoElt (a : firstRadius A I u) (b : firstRadius A I v) (c : -1 ≤ u ⬝ᵥ A *ᵥ v) : translationSum A ϖ s col u * translationSum A ϖ s col v - translationSum A ϖ s col v * translationSum A ϖ s col u =
    (if u ⬝ᵥ A *ᵥ v = -1 then signFactor A col v u else 0) • translationSum A ϖ s col (u + v) := Matrix.ext fun p q => by
  by_cases e : q.1 = p.1 + (u + v)
  · have := w.two_mul_dot_weight_eq p.2 (e ▸ q.2)
    obtain ⟨a1, a2, a3⟩ := w.up a p.2
    obtain ⟨hvMemIff, hvDotGe, hvDotLe⟩ := w.up b p.2
    rw [w.exists_lattice_matrix_factorization, a.1, b.1, add_dotProduct] at this
    simp only [Matrix.sub_apply, w.shiftedX_mul_shiftedX_apply, a1, hvMemIff, add_comm v u, w.commSign_swap (u := u) (v := v), Matrix.smul_apply, smul_eq_mul]
    obtain h | h : u ⬝ᵥ A *ᵥ v = -1 ∨ u ⬝ᵥ A *ᵥ v = 0 := by omega
    all_goals simp only [h]; split_ifs <;> first | omega | contradiction | simp
  · simp only [Matrix.sub_apply, w.shiftedX_mul_shiftedX_apply, add_comm v u]
    simp [translationSum, e]
theorem shiftedX_transpose : (translationSum A ϖ s col v)ᵀ = signFactor A col (-v) v • translationSum A ϖ s col (-v) := Matrix.ext fun p q => by
  simp only [translationSum, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, eq_add_neg_iff_add_eq, eq_comm (a := p.1)]
  split_ifs with e
  · rw [← e, w.signMatrix_add_shift, mul_left_comm, signFactor_mul_self, mul_one]
    exact quintic_arith_bound ⟨_, by simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, sub_neg_eq_add]; rfl⟩
  · simp
theorem shift_mul_transpose_projections (h : firstRadius A I v) : translationSum A ϖ s col v * (translationSum A ϖ s col v)ᵀ = blockProjectionMatrix {p | v ⬝ᵥ wt A ϖ p.1 = 1} ∧
    (translationSum A ϖ s col v)ᵀ * translationSum A ϖ s col v = blockProjectionMatrix {p | v ⬝ᵥ wt A ϖ p.1 = -1} ∧ translationSum A ϖ s col v * translationSum A ϖ s col v = 0 := by
  have z : translationSum A ϖ s col 0 = 1 := Matrix.ext fun p q => by simp [translationSum, signMatrix, one_apply, eq_comm]
  have k : signFactor A col v (-v) = signFactor A col (-v) v := by simp [signFactor, mulVec_neg]
  refine ⟨Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_⟩
  · by_cases e : p = q <;> simp [w.shiftedX_transpose, w.shiftedX_mul_shiftedX_apply, z, (w.up h q.2).1, blockProjectionMatrix, e, signFactor_mul_self]
  · by_cases e : p = q <;> simp [w.shiftedX_transpose, w.shiftedX_mul_shiftedX_apply, z, (w.up h.neg2 q.2).1, blockProjectionMatrix, e, signFactor_mul_self, k, neg_eq_iff_eq_neg]
  · have : q.1 ≠ p.1 + (v + v) := fun e => by
      have := w.two_mul_dot_weight_eq p.2 (e ▸ q.2)
      rw [w.exists_lattice_matrix_factorization, h.1, add_dotProduct] at this
      have := (w.up h p.2).2.2
      omega
    rw [w.shiftedX_mul_shiftedX_apply]
    simp [translationSum, this]
theorem shift_commutator_eq_diagWeight (h : firstRadius A I v) : translationSum A ϖ s col v * (translationSum A ϖ s col v)ᵀ - (translationSum A ϖ s col v)ᵀ * translationSum A ϖ s col v = weightDiagonal3 A ϖ s v := by
  rw [(w.shift_mul_transpose_projections h).1, (w.shift_mul_transpose_projections h).2.1, blockProjectionMatrix, blockProjectionMatrix, diagonal_sub]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨-, a, b⟩ := w.up h p.2
  simp only [mem_filter, mem_univ, true_and]
  generalize v ⬝ᵥ wt A ϖ p.1 = x at a b
  interval_cases x <;> simp
theorem HasEqualityFactorization : weightDiagonal3 A ϖ s u * translationSum A ϖ s col v - translationSum A ϖ s col v * weightDiagonal3 A ϖ s u = ((u ⬝ᵥ A *ᵥ v : ℤ) : ℂ) • translationSum A ϖ s col v :=
  diagonal_commutator_shiftedX fun p q e => by rw [e, w.weight_add2, dotProduct_sub, sub_add_cancel]
theorem shift_transpose_mem_span (h : firstRadius A I v) : (translationSum A ϖ s col v)ᵀ ∈ mul_supported A ϖ s col I := w.shiftedX_transpose ▸ Submodule.smul_mem _ _ (shiftedX_mem_mulSupported h.neg2)
theorem shift_single_apply (p q : s) : translationSum A ϖ s col (Pi.single i 1) p q = if q.1 = p.1 + Pi.single i 1 then 1 else 0 := by
  refine ite_congr rfl (fun e => ?_) fun _ => rfl
  have := (w.up (w.isAlgebraicOverCoords_single (mem_univ i)) p.2).1.1 (e ▸ q.2)
  rw [single_dotProduct, one_mul] at this
  rw [signMatrix, sum_eq_zero fun j _ => by by_cases q : j = i <;> simp [q, this], zpow_zero]
theorem exists_mem_wt_apply_eq_one (i : Fin r) : ∃ m ∈ s, wt A ϖ m i = 1 := by
  classical
  have := (w.con.2 {i | ∃ m ∈ s, wt A ϖ m i ≠ 0} (subset_univ _) ((Function.ne_iff.1 w.z.2).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, 0, w.z.1, by simpa [wt] using h⟩) fun i a j _ z => by
      obtain ⟨m, b, c⟩ := (mem_filter.1 a).2
      refine mem_filter.2 ⟨mem_univ _, by_contra fun n => ?_⟩
      push Not at n
      have := n _ (w.hStepMem m b i)
      simp [w.weight_add2, n m b, c, ← congrFun₂ w.sym j i, z] at this).ge (mem_univ i)
  obtain ⟨m, a, b⟩ := (mem_filter.1 this).2
  have := abs_le.1 (w.rowSchedule m a i)
  by_cases e : wt A ϖ m i = 1
  exacts [⟨m, a, e⟩, ⟨_, w.hStepMem m a i, by rw [w.weight_add2, Pi.sub_apply, w.mulVec_single_apply_self]; omega⟩]
theorem shift_single_ne_zero (i : Fin r) : translationSum A ϖ s col (Pi.single i 1) ≠ 0 := fun z => by
  obtain ⟨m, a, e⟩ := w.exists_mem_wt_apply_eq_one i
  exact one_ne_zero (((w.shift_single_apply _ _).trans (if_pos rfl)).symm.trans (congrFun₂ z ⟨m, a⟩ ⟨_, e ▸ w.hStepMem m a i⟩))
end WeightStringData

end PureShimura2.LieFrameReduction
