import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.NumberTheory.NumberField.House
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.WittVector.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Arith.NumberFieldHeights
import MordellPlaneCurves.Arith.WittModelSpecs
import RationalAbc.Auxiliary.Basic
import RationalAbc.Auxiliary.Calculus
import RationalAbc.Auxiliary.Vanishing
import RationalAbc.Certificates.Construction
import RationalAbc.Certificates.Lift
import RationalAbc.Membership.WeightTransfer
import RationalAbc.Membership.Weights
import RationalAbc.PrimeSelection
import RationalAbc.WeightedPoint.Vanishing
import RationalAbc.Weights.Coordinates

/-!
# Witt Embedding Bridge and Number-Field Prime Selection

Reading edition of project 11:
- `P.M41066` (lines 1–120): full-rank submatrix extraction (`exists_fullRank_submatrix` /
  `w120458`), rank lower bound from nonvanishing minor (`card_le_rank_of_submatrix_det_ne_zero` /
  `w243986`), complex determinant bound (`norm_det_le_factorial_mul_pow` / `w712301`), and
  rank-preserving integer norm multiplier (`exists_rank_preserving_norm` / `w699356`).
- `P.M88021` (lines 1–295): equivariant conjugation of five-variable relations (`map_fiveVarRelation`
  / `w667164`) and lifting single-place Witt auxiliary polynomials across `d` embeddings into
  `nullFiltration` (`product_witt_auxiliary` / `w874211` : `ProductWittAuxiliaryProp`).
- `P.M95459` (lines 1–73): parameter inequalities for `wittTotalWeightBound` and
  `wittPrimeCutoff`, number-field prime-selection bridge specs (`NumberFieldPrimeSelectionBound` /
  `w763284`, `SingleScaleUniformPrimeSelection` / `w109773`, `NumberFieldBridgeProp` / `w872128`),
  and reduction of `HomogeneousArithmeticHeightBound` (`w745676`) and
  `UniformHomogeneousArithmeticHeightBound` (`w151421`) using the two Witt witnesses,
  model reduction and prime selection. The uniform theorem also assumes `NumberFieldBridgeProp`.
  This homogeneous estimate multiplies by `J₀ + Q + 1`. The plane-curve argument in
  `P.M10611` lines 113–143 needs a separate additive `J₀` and multiplier `Q + 1`.

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial NumberField Module MvPolynomial
open RationalAbcReading
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
open RationalAbcReading.Membership
open RationalAbcReading.WeightedCount.Support
open RationalAbcReading.WeightedPoint

/-! ### Rank-Preserving Norm Multipliers (`P.M41066`) -/

section MatrixRankNorm

-- Project 11 · P.M41066 · lines 13–49

/-- Every matrix over a field `K` admits a square submatrix of size `B.rank` with injective row
indexing and nonvanishing determinant. (`w120458`) -/
theorem exists_fullRank_submatrix {K : Type} [Field K] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) K) :
    ∃ (a : Fin B.rank → Fin m) (c : Fin B.rank → Fin n),
      Function.Injective a ∧ (B.submatrix a c).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K B.row
  have : Fintype κ := Fintype.ofInjective a ha
  have hk : Fintype.card κ = B.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  set T : Matrix (Fin n) κ K := (B.submatrix a id).transpose
  have hTrank : T.rank = Fintype.card κ := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_row, ← finrank_span_eq_card hli]
    rfl
  obtain ⟨κ', c, hc, hspan', hli'⟩ := exists_linearIndependent' K T.row
  have : Fintype κ' := Fintype.ofInjective c hc
  have hk' : Fintype.card κ' = Fintype.card κ := by
    rw [← hTrank, Matrix.rank_eq_finrank_span_row, ← hspan', finrank_span_eq_card hli']
  let e : κ ≃ κ' := Fintype.equivOfCardEq hk'.symm
  have hS : (B.submatrix a (c ∘ e)).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp (hli'.comp e e.injective))).ne_zero
  let f : Fin B.rank ≃ κ := (Fintype.equivFinOfCardEq hk).symm
  refine ⟨a ∘ f, c ∘ e ∘ f, ha.comp f.injective, ?_⟩
  exact (Matrix.det_submatrix_equiv_self f (B.submatrix a (c ∘ e))).trans_ne hS

/-- If `D.submatrix a c` has nonzero determinant, then `Fintype.card κ ≤ D.rank`. (`w243986`) -/
theorem card_le_rank_of_submatrix_det_ne_zero {K : Type} [Field K] {m n κ : Type} [Fintype m]
    [Fintype n] [Fintype κ] [DecidableEq κ] (D : Matrix m n K) (a : κ → m) (c : κ → n)
    (h : (D.submatrix a c).det ≠ 0) :
    Fintype.card κ ≤ D.rank :=
  (Matrix.rank_of_det_ne_zero h).symm.le.trans (D.rank_submatrix_le a c)

/-- Hadamard/factorial determinant bound for complex matrices with bounded entries. (`w712301`) -/
theorem norm_det_le_factorial_mul_pow {κ : Type} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℂ)
    (c : ℝ) (h : ∀ i j, ‖M i j‖ ≤ c) :
    ‖M.det‖ ≤ (Fintype.card κ).factorial * c ^ Fintype.card κ := by
  simpa [nsmul_eq_mul] using
    Matrix.det_le (A := M) (abv := IsAbsoluteValue.toAbsoluteValue (norm : ℂ → ℝ)) (x := c) h

-- Project 11 · P.M41066 · lines 53–62
-- w711400
private theorem abs_algebraNorm_le_house_pow {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ finrank ℚ F := by
  have hcoe : ((Algebra.norm ℤ x : ℤ) : ℚ) = Algebra.norm ℚ (x : F) := Algebra.coe_norm_int x
  have habs : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : F))‖ := by
    rw [← hcoe]
    simp
  rw [habs, Algebra.norm_eq_prod_embeddings ℚ ℂ (x : F), norm_prod, ← AlgHom.card ℚ F ℂ,
    ← Finset.card_univ, ← Finset.prod_const]
  gcongr with σ
  exact norm_embedding_le_house _ σ.toRingHom

-- Project 11 · P.M41066 · lines 64–118
/-- For any `m × n` matrix `A` over `𝓞 F` with entry log-houses at most `l ≥ 0`, there is a
nonzero integer `E` of bounded height such that mapping `A` through any `φ : 𝓞 F →+* K` with
`(E : K) ≠ 0` preserves at least the generic rank of `A`. (`w699356`) -/
theorem exists_rank_preserving_norm :
    ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) (𝓞 F)) (l : ℝ), 0 ≤ l →
      (∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l) →
      ∃ E : ℤ, E ≠ 0 ∧ integerLogHeight E ≤ (d : ℝ) * (m + n) * (l + Real.log (m + n + 1)) ∧
        ∀ (K : Type) [Field K] (φ : 𝓞 F →+* K), (E : K) ≠ 0 →
          (A.map (algebraMap (𝓞 F) F)).rank ≤ (A.map φ).rank := by
  intro d F _ _ hd m n A l hl hA
  classical
  subst hd
  set B := A.map (algebraMap (𝓞 F) F)
  set r := B.rank
  obtain ⟨a, c, ha, hdetB⟩ := exists_fullRank_submatrix B
  set δ : 𝓞 F := (A.submatrix a c).det
  have hδ : δ ≠ 0 := by
    rintro h0
    apply hdetB
    rw [show B.submatrix a c = (algebraMap (𝓞 F) F).mapMatrix (A.submatrix a c) from rfl,
      ← RingHom.map_det]
    exact (congrArg _ h0).trans (map_zero _)
  refine ⟨Algebra.norm ℤ δ, Algebra.norm_ne_zero_iff.mpr hδ, ?_, fun K _ φ hE => ?_⟩
  · have hr : r ≤ m := by simpa using Fintype.card_le_of_injective a ha
    set Y : ℝ := (m + n + 1 : ℕ) * Real.exp l
    have hY : 1 ≤ Y :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.le_add_left 1 (m + n))
        (Real.one_le_exp hl)
    have hsub : ∀ i j, house (((A.submatrix a c) i j : 𝓞 F) : F) ≤ Real.exp l :=
      fun i j => le_exp_of_log_max_le (hA (a i) (c j))
    have hfac : (r.factorial : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) ^ r := by
      exact_mod_cast (Nat.factorial_le_pow r).trans (Nat.pow_le_pow_left (by omega) _)
    have hh : house (δ : F) ≤ Y ^ (m + n) :=
      calc house (δ : F) ≤ r.factorial * Real.exp l ^ r := by
            simpa using house_det_le _ _ (Real.exp_pos l).le hsub
        _ ≤ ((m + n + 1 : ℕ) : ℝ) ^ r * Real.exp l ^ r := by gcongr
        _ = Y ^ r := (mul_pow _ _ _).symm
        _ ≤ Y ^ (m + n) := pow_le_pow_right₀ hY (by omega)
    have hEbound : max 1 |((Algebra.norm ℤ δ : ℤ) : ℝ)| ≤ (Y ^ (m + n)) ^ finrank ℚ F :=
      max_le (one_le_pow₀ (one_le_pow₀ hY))
        ((abs_algebraNorm_le_house_pow δ).trans (pow_le_pow_left₀ (house_nonneg _) hh _))
    calc integerLogHeight (Algebra.norm ℤ δ) ≤ Real.log ((Y ^ (m + n)) ^ finrank ℚ F) :=
          Real.log_le_log (by positivity) hEbound
      _ = (finrank ℚ F : ℝ) * (m + n) * (l + Real.log (m + n + 1)) := by
          rw [Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (Real.exp_pos l).ne',
            Real.log_exp]
          push_cast
          ring
  · have hφδ : φ δ ≠ 0 := by
      obtain ⟨t, ht⟩ := dvd_algebraNorm δ
      intro h0
      apply hE
      rw [← map_intCast φ, ht, map_mul, h0, zero_mul]
    have hdetφ : ((A.map φ).submatrix a c).det ≠ 0 := by
      rwa [show (A.map φ).submatrix a c = φ.mapMatrix (A.submatrix a c) from rfl,
        ← RingHom.map_det]
    simpa using card_le_rank_of_submatrix_det_ne_zero _ a c hdetφ

end MatrixRankNorm

/-! ### Product Witt Auxiliary Lifting (`P.M88021`) -/

section ProductWittLifting

-- Project 11 · P.M88021 · lines 10–15
private abbrev productDepthTwo (d : ℕ) : Fin 5 × Fin d → ℕ := fun _ => 2

private def embedPlaceSlot (K : Type) [CommRing K] {d : ℕ} (i : Fin d) :
    WittCoordinatePolynomial K depthTwo →ₐ[K] WittCoordinatePolynomial K (productDepthTwo d) :=
  rename (Reindex.slotMap (fun l : Fin 5 => (l, i)) (depthIn := depthTwo)
    (dep := productDepthTwo d) fun _ => rfl)

-- Project 11 · P.M88021 · lines 17–104
section WeightSubmodules

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

private theorem weightAtMost_mono {x y : ℝ} (h : x ≤ y) :
    weightAtMost p dep K ω x ≤ weightAtMost p dep K ω y :=
  fun _ hQ => relax_weight_bound (fun _ => le_rfl) h hQ

omit [Fact p.Prime] in
private theorem one_mem_weightAtMost_zero :
    (1 : WittCoordinatePolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [support_one, Finset.mem_singleton] at ha
  subst ha
  simp [indexWeight]

private theorem pow_mem_weightAtMost {Q : WittCoordinatePolynomial K dep} {γ : ℝ}
    (hQ : Q ∈ weightAtMost p dep K ω γ) (k : ℕ) :
    Q ^ k ∈ weightAtMost p dep K ω ((k : ℕ) * γ) := by
  induction k with
  | zero => simpa using one_mem_weightAtMost_zero
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtMost ih hQ

private theorem weightAtMost_mul_le (x y : ℝ) :
    weightAtMost p dep K ω x * weightAtMost p dep K ω y ≤ weightAtMost p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => mul_mem_weightAtMost ha hb

private theorem mul_mem_submodule_mul_weightAtMost
    (A B : Submodule K (WittCoordinatePolynomial K dep)) {x y : ℝ}
    {P Q : WittCoordinatePolynomial K dep}
    (hP : P ∈ A * weightAtMost p dep K ω x) (hQ : Q ∈ B * weightAtMost p dep K ω y) :
    P * Q ∈ (A * B) * weightAtMost p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h
  exact mul_le_mul' le_rfl (weightAtMost_mul_le x y) h

private theorem mul_right_mem_submodule_mul_weightAtMost
    (M : Submodule K (WittCoordinatePolynomial K dep)) {x y : ℝ}
    {P Q : WittCoordinatePolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (hQ : Q ∈ weightAtMost p dep K ω y) :
    P * Q ∈ M * weightAtMost p dep K ω (x + y) := by
  have h := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h
  exact mul_le_mul' le_rfl (weightAtMost_mul_le x y) h

private theorem submodule_mul_weightAtMost_mono
    (M : Submodule K (WittCoordinatePolynomial K dep)) {x y : ℝ}
    {P : WittCoordinatePolynomial K dep}
    (hP : P ∈ M * weightAtMost p dep K ω x) (h : x ≤ y) :
    P ∈ M * weightAtMost p dep K ω y :=
  mul_le_mul' le_rfl (weightAtMost_mono h) hP

private theorem finset_prod_mem_weightAtMost {α : Type} (S : Finset α)
    (f : α → WittCoordinatePolynomial K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ weightAtMost p dep K ω (c i)) :
    ∏ i ∈ S, f i ∈ weightAtMost p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem_weightAtMost_zero
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact mul_mem_weightAtMost (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

omit [Fact p.Prime] in
private theorem scale_weight_mem_weightAtMost {c γ : ℝ} (hc : 0 ≤ c)
    {Q : WittCoordinatePolynomial K dep} (hQ : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K (fun l => c * ω l) (c * γ) := by
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  have e : indexWeight p (fun l => c * ω l) a = c * indexWeight p ω a := by
    simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hQ a ha) hc

private theorem finset_prod_mem_sup_ideal {α : Type}
    (M : Submodule K (WittCoordinatePolynomial K dep))
    (A : α → Submodule K (WittCoordinatePolynomial K dep))
    (y : α → WittCoordinatePolynomial K dep) {a b c e β : ℝ}
    (hea : e + a ≤ β) (hb : b ≤ β) (hcβ : c ≤ β)
    (hA : ∀ i, A i ≤ weightAtMost p dep K ω e)
    (hy : ∀ i, y i ∈ A i * weightAtMost p dep K ω a ⊔ M * weightAtMost p dep K ω b)
    (hc : ∀ i, y i ∈ weightAtMost p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ weightAtMost p dep K ω (S.card * e)) ∧
    ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * weightAtMost p dep K ω (S.card * a) ⊔
      M * weightAtMost p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    refine ⟨?_, Submodule.mem_sup_left ?_⟩
    · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact one_mem_weightAtMost_zero
    · simpa using Submodule.mul_mem_mul (Submodule.one_le.mp le_rfl)
        (one_mem_weightAtMost_zero (p := p) (ω := ω) (dep := dep) (K := K))
  | insert j S hj ih =>
    obtain ⟨ihA, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨Submodule.mul_le.2 fun x hx z hz =>
      weightAtMost_mono (by push_cast; linarith) (mul_mem_weightAtMost (hA j hx) (ihA hz)), ?_⟩
    obtain ⟨x1, hx1, x2, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨y1, hy1, y2, hy2, hyy⟩ := Submodule.mem_sup.1 (hy j)
    have hx1w : x1 ∈ weightAtMost p dep K ω (S.card * e + S.card * a) :=
      Submodule.mul_le.2 (fun u hu v hv => mul_mem_weightAtMost (ihA hu) hv) hx1
    have e1 : y j * (x1 + x2) = y1 * x1 + y2 * x1 + x2 * y j := by rw [← hyy]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact submodule_mul_weightAtMost_mono _
        (mul_mem_submodule_mul_weightAtMost _ _ hy1 hx1) (by push_cast; linarith)
    · exact submodule_mul_weightAtMost_mono _
        (mul_right_mem_submodule_mul_weightAtMost M hy2 hx1w)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left hea hn])
    · exact submodule_mul_weightAtMost_mono _
        (mul_right_mem_submodule_mul_weightAtMost M hx2 (hc j)) (by push_cast; nlinarith)

end WeightSubmodules

-- Project 11 · P.M88021 · lines 106–124
section RenameHelpers

variable {p : ℕ} {K : Type} [CommRing K] {ι κ : Type} {dep : ι → ℕ} {depthIn : κ → ℕ}
  {S : Type} [CommRing S] [Algebra K S]

private theorem evalWitt_comp_rename (φ : κ → ι) (h : ∀ k, depthIn k = dep (φ k))
    (z : WittFamily p ι S) :
    evalWitt K depthIn (fun k => z (φ k)) = (evalWitt K dep z).comp (rename (Reindex.slotMap φ h)) := by
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, rename_X, evalWitt_X, evalWitt_X]
  rfl

private theorem rename_mem_weightAtLeast (φ : κ → ι) (h : ∀ k, depthIn k = dep (φ k))
    {ω : ι → ℝ} {γ : ℝ} {Q : WittCoordinatePolynomial K depthIn}
    (hQ : Q ∈ weightAtLeast p depthIn K (fun k => ω (φ k)) γ) :
    rename (Reindex.slotMap φ h) Q ∈ weightAtLeast p dep K ω γ := by
  classical
  intro a ha
  obtain ⟨b, rfl, hb⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.1 ha)
  change γ ≤ indexWeight p ω _
  rw [Reindex.indexWeight_mapDomain]
  exact hQ (mem_support_iff.2 hb)

end RenameHelpers

-- Project 11 · P.M88021 · lines 126–242
section Conjugation

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {d : ℕ}

omit [Fact p.Prime] in
/-- Mapping a ring homomorphism `φ : R →+* S` commutes with `fiveVarRelation`. (`w667164`) -/
theorem map_fiveVarRelation {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (q : Fin 2) :
    fiveVarRelation (G.map (MvPolynomial.map φ)) (φ m0) q =
      MvPolynomial.map φ (fiveVarRelation G m0 q) := by
  fin_cases q
  · simp only [fiveVarRelation, evalFiveVarForm, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, MvPolynomial.map_X]
    congr 1
    apply MvPolynomial.ringHom_ext <;> intro x <;> simp
  · simp [fiveVarRelation]

private theorem wittVector_map_embed_comp_C (i : Fin d) :
    (WittVector.map (p := p) (embedPlaceSlot K i :
        WittCoordinatePolynomial K depthTwo →+*
          WittCoordinatePolynomial K (productDepthTwo d))).comp
      (WittVector.map (p := p) (C : K →+* WittCoordinatePolynomial K depthTwo)) =
      WittVector.map (p := p) (C : K →+* WittCoordinatePolynomial K (productDepthTwo d)) := by
  ext x j
  simp [WittVector.map_coeff, embedPlaceSlot]

variable {R : Type} [CommRing R]

private def singlePlaceRelations (σ : Fin d → (R →+* WittVector p K))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (i : Fin d) :
    WittFamily p (Fin 2) (WittCoordinatePolynomial K depthTwo) :=
  fun q => MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (wittVariables p depthTwo K)
    (fiveVarRelation (G.map (MvPolynomial.map (σ i))) (σ i m0) q)

private def productRelations (σ : Fin d → (R →+* WittVector p K))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) :
    WittFamily p (Fin 2 × Fin d) (WittCoordinatePolynomial K (productDepthTwo d)) :=
  fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
    (fun l => wittVariables p (productDepthTwo d) K (l, q.2))
    (fiveVarRelation G m0 q.1)

private theorem map_singlePlaceRelations (σ : Fin d → (R →+* WittVector p K))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (i : Fin d) :
    mapFamily (embedPlaceSlot K i :
        WittCoordinatePolynomial K depthTwo →+*
          WittCoordinatePolynomial K (productDepthTwo d))
      (singlePlaceRelations σ G m0 i) = fun j => productRelations σ G m0 (j, i) := by
  funext j
  simp only [mapFamily, singlePlaceRelations, productRelations]
  rw [map_fiveVarRelation, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂,
    ← RingHom.comp_assoc, wittVector_map_embed_comp_C]
  congr 1
  funext l
  exact map_rename_variables (p := p) (K := K) (φ := fun l : Fin 5 => (l, i))
    (depthIn := depthTwo) (dep := productDepthTwo d) (fun _ => rfl) l

omit [Fact p.Prime] in
private theorem evalWitt_embedPlaceSlot (w : WittFamily p (Fin 5 × Fin d) K) (i : Fin d)
    (P : WittCoordinatePolynomial K depthTwo) :
    evalWitt K (productDepthTwo d) w (embedPlaceSlot K i P) =
      evalWitt K depthTwo (fun l => w (l, i)) P :=
  (DFunLike.congr_fun (evalWitt_comp_rename (depthIn := depthTwo) (dep := productDepthTwo d)
    (fun l : Fin 5 => (l, i)) (fun _ => rfl) w) P).symm

omit [Fact p.Prime] in
private theorem embedPlaceSlot_mem_weightAtMost (i : Fin d) {ω : Fin 5 × Fin d → ℝ} {γ : ℝ}
    {Q : WittCoordinatePolynomial K depthTwo}
    (hQ : Q ∈ weightAtMost p depthTwo K (fun l => ω (l, i)) γ) :
    embedPlaceSlot K i Q ∈ weightAtMost p (productDepthTwo d) K ω γ :=
  rename_mem_weightAtMost (φ := fun l : Fin 5 => (l, i)) (depthIn := depthTwo)
    (dep := productDepthTwo d) (fun _ => rfl) hQ

private theorem embedPlaceSlot_liftForm_X (i : Fin d) (l : Fin 5) :
    embedPlaceSlot K i (liftForm p depthTwo K (X l)) =
      liftForm p (productDepthTwo d) K (X (l, i)) := by
  rw [liftForm, liftForm, MvPolynomial.aeval_X, MvPolynomial.aeval_X, map_pow]
  congr 1
  rw [← map_rename_variables (p := p) (K := K) (φ := fun l : Fin 5 => (l, i))
    (depthIn := depthTwo) (dep := productDepthTwo d) (fun _ => rfl) l, WittVector.map_coeff]
  rfl

private theorem map_relationSpace_embedPlaceSlot (σ : Fin d → (R →+* WittVector p K))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (i : Fin d) {k k' : ℕ} (hk : k ≤ k') :
    (relationSpace p K 2 k (singlePlaceRelations σ G m0 i)).map
        (embedPlaceSlot K i).toLinearMap ≤
      relationSpace p K 2 k' (productRelations σ G m0) := by
  intro Q hQ
  obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.1 hQ
  obtain ⟨A, hA, rfl⟩ := Submodule.mem_map.1 hP
  have hA' := Submodule.mem_inf.1 hA
  refine Submodule.mem_map.2 ⟨rename (Reindex.slotMap (fun j : Fin 2 => (j, i))
      (depthIn := fun _ : Fin 2 => 2) (dep := fun _ : Fin 2 × Fin d => 2) fun _ => rfl) A,
    Submodule.mem_inf.2 ⟨rename_mem_weightAtLeast (ω := 1) _ _ hA'.1,
      rename_mem_weightAtMost (ω := 1) _ (weightAtMost_mono (by exact_mod_cast hk) hA'.2)⟩, ?_⟩
  simp only [AlgHom.toLinearMap_apply]
  rw [map_evalWitt, map_singlePlaceRelations]
  exact (DFunLike.congr_fun (evalWitt_comp_rename (depthIn := fun _ : Fin 2 => 2)
    (dep := fun _ : Fin 2 × Fin d => 2) (fun j : Fin 2 => (j, i)) (fun _ => rfl)
    (productRelations σ G m0)) A).symm

private theorem embedPlaceSlot_mem_sup_ideal (σ : Fin d → (R →+* WittVector p K))
    (G : (MvPolynomial (Fin 2) R)[X]) (m0 : R) (n k mBound : ℕ) (hk : mBound ≤ k) (i : Fin d)
    {P : WittCoordinatePolynomial K depthTwo}
    (hP : P ∈ (Submodule.span K {liftForm p depthTwo K (X 0) ^ (n + 1)} ⊔
      relationSpace p K 2 mBound (singlePlaceRelations σ G m0 i)) *
        weightAtMost p depthTwo K 1 mBound) :
    embedPlaceSlot K i P ∈
      Submodule.span K {liftForm p (productDepthTwo d) K (X (0, i)) ^ (n + 1)} *
          weightAtMost p (productDepthTwo d) K 1 mBound ⊔
        relationSpace p K 2 k (productRelations σ G m0) *
          weightAtMost p (productDepthTwo d) K 1 mBound := by
  rw [← Submodule.sup_mul]
  have h1 : Submodule.span K {liftForm p depthTwo K (X 0) ^ (n + 1)} ⊔
      relationSpace p K 2 mBound (singlePlaceRelations σ G m0 i) ≤
      (Submodule.span K {liftForm p (productDepthTwo d) K (X (0, i)) ^ (n + 1)} ⊔
        relationSpace p K 2 k (productRelations σ G m0)).comap
          (embedPlaceSlot K i).toLinearMap := by
    refine sup_le ?_ ?_
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Submodule.mem_comap,
        AlgHom.toLinearMap_apply, map_pow, embedPlaceSlot_liftForm_X]
      exact Submodule.mem_sup_left (Submodule.subset_span rfl)
    · exact (Submodule.map_le_iff_le_comap.1
        (map_relationSpace_embedPlaceSlot σ G m0 i hk)).trans (Submodule.comap_mono le_sup_right)
  have h2 := Submodule.mem_map_of_mem (f := (embedPlaceSlot K i).toLinearMap) hP
  rw [Submodule.map_mul] at h2
  exact mul_le_mul' (Submodule.map_le_iff_le_comap.2 h1)
    (Submodule.map_le_iff_le_comap.2 fun v hv =>
      Submodule.mem_comap.2 (embedPlaceSlot_mem_weightAtMost (ω := 1) i hv)) h2

end Conjugation

-- Project 11 · P.M88021 · lines 244–293
/-- Given one auxiliary polynomial for each of the `d` embeddings, their product lies
in the required `d`-fold `nullFiltration` and evaluates to a nonzero value.
(`w874211`) -/
theorem product_witt_auxiliary : ProductWittAuxiliaryProp := by
  intro a N d k p _ R _ σ G m0 z τ0 hτ hk hP
  choose P hP1 hP2 hPideal hPnz using hP
  set mBound := wittTotalWeightBound a N
  set n := wittWeightedThreshold a N
  have hnm : n + 1 ≤ mBound := by simp only [mBound, n, wittTotalWeightBound]; omega
  have hdk : (d : ℝ) * mBound ≤ k :=
    mod_cast (Nat.mul_le_mul_right mBound (by omega : d ≤ 2 * d)).trans hk
  have h2dk : (d : ℝ) * (2 * mBound) ≤ k := by
    exact_mod_cast (show d * (2 * mBound) ≤ k by rw [← mul_assoc, mul_comm d 2]; exact hk)
  refine ⟨∏ i, embedPlaceSlot (PrimeFieldClosure p) i (P i), ?_, ?_⟩
  · have hdeg : ∏ i, embedPlaceSlot (PrimeFieldClosure p) i (P i) ∈
        weightAtMost p (productDepthTwo d) (PrimeFieldClosure p) 1 k :=
      weightAtMost_mono (by simpa using hdk)
        (finset_prod_mem_weightAtMost _ _ (fun _ => (mBound : ℝ))
          fun i _ => embedPlaceSlot_mem_weightAtMost (ω := 1) i (hP1 i))
    have hwt : ∏ i, embedPlaceSlot (PrimeFieldClosure p) i (P i) ∈
        weightAtMost p (productDepthTwo d) (PrimeFieldClosure p)
          (fun q => τ0 * fiveVarWeight a q.1) (d * n * τ0) := by
      refine weightAtMost_mono (le_of_eq ?_)
        (finset_prod_mem_weightAtMost _ _ (fun _ => τ0 * (n : ℝ)) fun i _ =>
          embedPlaceSlot_mem_weightAtMost (ω := fun q => τ0 * fiveVarWeight a q.1) i
            (scale_weight_mem_weightAtMost hτ (hP2 i)))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have hA : ∀ i : Fin d,
        Submodule.span (PrimeFieldClosure p)
            {liftForm p (productDepthTwo d) (PrimeFieldClosure p) (X (0, i)) ^ (n + 1)} ≤
          weightAtMost p (productDepthTwo d) (PrimeFieldClosure p) 1 ((n + 1 : ℕ) : ℝ) := by
      intro i
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have hx : liftForm p (productDepthTwo d) (PrimeFieldClosure p) (X (0, i)) ∈
          weightAtMost p (productDepthTwo d) (PrimeFieldClosure p) 1 ((1 : ℕ) : ℝ) :=
        exactWeight_implies_upper_bound
          (homogeneous_lift_exactWeight (fun _ => by norm_num) (isHomogeneous_X _ _))
      simpa using pow_mem_weightAtMost hx (n + 1)
    have hy := fun i : Fin d => embedPlaceSlot_mem_sup_ideal σ G m0 n k mBound
      ((Nat.le_mul_of_pos_left mBound (by have := i.pos; omega : 0 < 2 * d)).trans hk) i
      (hPideal i)
    have hβ : ((n + 1 : ℕ) : ℝ) + mBound ≤ 2 * mBound := by
      have : ((n + 1 : ℕ) : ℝ) ≤ mBound := by exact_mod_cast hnm
      linarith
    have key := (finset_prod_mem_sup_ideal _ _ _ hβ (by linarith) (by linarith) hA hy
      (fun i => embedPlaceSlot_mem_weightAtMost (ω := 1) i (hP1 i)) Finset.univ).2
    rw [Finset.card_univ, Fintype.card_fin, Submodule.prod_span_singleton, Finset.prod_pow] at key
    have hideal : ∏ i, embedPlaceSlot (PrimeFieldClosure p) i (P i) ∈
        (Submodule.span (PrimeFieldClosure p)
            {(∏ i : Fin d,
              liftForm p (productDepthTwo d) (PrimeFieldClosure p) (X (0, i))) ^ (n + 1)} ⊔
          relationSpace p (PrimeFieldClosure p) 2 k (productRelations σ G m0)) *
          weightAtMost p (productDepthTwo d) (PrimeFieldClosure p) 1 k := by
      refine SetLike.le_def.1 (sup_le ?_ ?_) key
      exacts [mul_le_mul' le_sup_left (weightAtMost_mono hdk),
        mul_le_mul' le_sup_right (weightAtMost_mono h2dk)]
    simp only [nullFiltration, bot_sup_eq, sup_bot_eq]
    exact Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hdeg, hwt⟩,
      (Submodule.mem_iInf _).2 fun _ => hideal⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [evalWitt_embedPlaceSlot]
      exact hPnz i

end ProductWittLifting

/-! ### Prime-Selection Bridge Specifications and Number-Field Height Reduction (`P.M95459`) -/

section PrimeSelectionBridge

-- Project 11 · P.M40876 · lines 49–53
/-- Homogeneous arithmetic height bound `ht t ≤ A * (1 + H(G) + ht α + ht β + H(lam) +
log |discr F|)` for solutions of `ModelData a N G α β lam`. (`w745676`) -/
def HomogeneousArithmeticHeightBound (a N d : ℕ) (A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (BivariatePoly F)[X]) (α β : F) (lam : BivariatePoly F), ModelData a N G α β lam →
      ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
        absoluteLogHeight t ≤
          A * (1 + bivariatePolyHeight G + absoluteLogHeight α + absoluteLogHeight β +
            mvPolyHeight lam + Real.log |(discr F : ℝ)|)

-- Project 11 · P.M40876 · line 57
/-- Uniform `ℕ`-valued family of homogeneous arithmetic height bounds. (`w151421`) -/
def UniformHomogeneousArithmeticHeightBound (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ a N d, HomogeneousArithmeticHeightBound a N d (c a N d)

-- Project 11 · P.M56484 · lines 103–119
/-- Number-field prime selection bound over degree-`d` fields `F` with `d` Witt embeddings
`σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))`. (`w763284`) -/
def NumberFieldPrimeSelectionBound (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ]
    (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    (J₀ : ℝ) ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      MvPolynomial.eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime)
      (σ : Fin d → (𝓞 F →+* WittVector p (PrimeFieldClosure p))),
      ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeFieldClosure p))) ∧
      ∀ G ∈ nullFiltration (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit)
          p (PrimeFieldClosure p) n k
          (fun q => MvPolynomial.eval₂ ((WittVector.map MvPolynomial.C).comp (σ q.2))
            (fun l => wittVariables p (fun _ : ι × Fin d => n) (PrimeFieldClosure p) (l, q.2))
            (ρ q.1))
          (fun q => τ q.1) γ
          (fun j _ => (∏ i, liftForm p _ _ (MvPolynomial.X (u j, i))) ^ g j) s,
        evalWitt (PrimeFieldClosure p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

-- Project 11 · P.M98778 · lines 11–13
/-- Single-parameter uniform `PrimeSelection terminalVanishing` bound at `(B k, B k)`. (`w109773`) -/
def SingleScaleUniformPrimeSelection (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k →
    PrimeSelection terminalVanishing ι κ φ n s k (B k) (B k)

-- Project 11 · P.M23309 · lines 9–13
/-- Transfer specification from `PrimeSelection terminalVanishing` at cutoff `nfBound k` to
`NumberFieldPrimeSelectionBound` at cutoff `k` with relaxed coefficient bound `(Q + 1) *
nfBound k`. (`w872128`) -/
def NumberFieldBridgeProp (nfBound : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ nfBound k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ),
    Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    PrimeSelection terminalVanishing (ι × Fin d) (κ × Fin d) Unit n s (nfBound k) J₀ Q →
    NumberFieldPrimeSelectionBound d ι κ n s k J₀ ((Q + 1) * nfBound k)

-- Project 11 · P.M95459 · lines 9–29
/-- `5 ≤ wittTotalWeightBound a N`. (`w117629`) -/
theorem five_le_wittTotalWeightBound (a N : ℕ) : 5 ≤ wittTotalWeightBound a N :=
  Nat.le_add_left 5 _

/-- `wittWeightedThreshold a N + 1 ≤ wittTotalWeightBound a N`. (`w669024`) -/
theorem wittWeightedThreshold_succ_le_wittTotalWeightBound (a N : ℕ) :
    wittWeightedThreshold a N + 1 ≤ wittTotalWeightBound a N := by
  unfold wittTotalWeightBound
  generalize 100 * a ^ 2 * N ^ 4 = X
  omega

/-- `wittTotalWeightBound a N ≤ wittPrimeCutoff a N d`. (`w101412`) -/
theorem wittTotalWeightBound_le_wittPrimeCutoff (a N d : ℕ) :
    wittTotalWeightBound a N ≤ wittPrimeCutoff a N d := by
  unfold wittPrimeCutoff
  nlinarith [Nat.zero_le (wittTotalWeightBound a N)]

/-- `2 * d * wittTotalWeightBound a N ≤ wittPrimeCutoff a N d`. (`w056491`) -/
theorem two_mul_mul_wittTotalWeightBound_le_wittPrimeCutoff (a N d : ℕ) :
    2 * d * wittTotalWeightBound a N ≤ wittPrimeCutoff a N d := by
  unfold wittPrimeCutoff
  nlinarith [Nat.zero_le (wittTotalWeightBound a N)]

/-- `5 * d ≤ wittPrimeCutoff a N d`. (`w407240`) -/
theorem five_mul_le_wittPrimeCutoff (a N d : ℕ) : 5 * d ≤ wittPrimeCutoff a N d := by
  have := five_le_wittTotalWeightBound a N
  unfold wittPrimeCutoff
  nlinarith

/-- `5 ≤ wittPrimeCutoff a N d`. (`w319583`) -/
theorem five_le_wittPrimeCutoff (a N d : ℕ) : 5 ≤ wittPrimeCutoff a N d :=
  le_trans (five_le_wittTotalWeightBound a N) (wittTotalWeightBound_le_wittPrimeCutoff a N d)

-- Project 11 · P.M95459 · lines 31–48
/-- Pointwise reduction from `NumberFieldModelReductionProp`, `SinglePlaceWittAuxiliaryProp`,
`ProductWittAuxiliaryProp`, and `NumberFieldPrimeSelectionBound` to
`HomogeneousArithmeticHeightBound`. (`w108470`) -/
theorem homogeneousArithmeticHeightBound_of_numberFieldPrimeSelection
    {cBound : ℕ → ℕ → ℕ → ℕ}
    (hF : NumberFieldModelReductionProp cBound)
    (hA : SinglePlaceWittAuxiliaryProp)
    (hP : ProductWittAuxiliaryProp)
    {a N d J₀ Q : ℕ}
    (hO : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 (wittPrimeCutoff a N d) J₀ Q) :
    HomogeneousArithmeticHeightBound a N d ((cBound a N d * (J₀ + Q + 1) : ℕ) : ℝ) := by
  intro F _ _ hd G α β lam hD s t hst
  by_contra hlt
  have hlt' := lt_of_not_ge hlt
  obtain ⟨J, G₀, m0, z, τ0, M, hJ0, hJQ, hτ0, hz, hρ, hnx, hγ, hM0, hMk, hp⟩ :=
    hF a N d J₀ Q F hd G α β lam hD s t hst hlt'
  obtain ⟨p, hpp, σ, hMp, hkp, -, hvan⟩ := hO F hd J z (fiveVarRelation G₀ m0) (fun _ => 0)
    (fun _ => wittWeightedThreshold a N + 1) (fun l => τ0 * fiveVarWeight a l)
    (fun _ => d * wittWeightedThreshold a N * τ0) M hJ0 hJQ hz hρ
    (fun j _ => ⟨le_trans (wittWeightedThreshold_succ_le_wittTotalWeightBound a N)
      (wittTotalWeightBound_le_wittPrimeCutoff a N d), hnx, by positivity, hγ⟩)
    hM0 hMk
  have hk : wittTotalWeightBound a N < p :=
    lt_of_le_of_lt (wittTotalWeightBound_le_wittPrimeCutoff a N d) hkp
  obtain ⟨Pprod, hmem, hnz⟩ := hP a N d (wittPrimeCutoff a N d) p σ G₀ m0 z τ0 hτ0
    (two_mul_mul_wittTotalWeightBound_le_wittPrimeCutoff a N d) fun i => by
      obtain ⟨α', β', lam', hform, hfm, hres01, hresz, hz0, hm0, hrel⟩ := hp p (σ i) hMp hkp
      exact hA a N p hk (G₀.map (MvPolynomial.map (σ i))) (σ i m0) (fun l => σ i (z l))
        α' β' lam' hform hfm hres01 hresz hz0 hm0 hrel
  exact hnz (hvan Pprod hmem)

-- Project 11 · P.M95459 · lines 53–71
/-- Explicit multiplicative height factor obtained by composing `cBound`, `B`, and `nfBound` at
`wittPrimeCutoff a N d`. (`w272355`) -/
def wittArithmeticFactor (B nfBound : ℕ → ℕ) (cBound : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cBound a N d *
    (B (nfBound (wittPrimeCutoff a N d)) +
      (B (nfBound (wittPrimeCutoff a N d)) + 1) * nfBound (wittPrimeCutoff a N d) + 1)

/-- Uniform reduction from `SingleScaleUniformPrimeSelection` and `NumberFieldBridgeProp` to
`UniformHomogeneousArithmeticHeightBound`. (`w706350`) -/
theorem uniformHomogeneousArithmeticHeightBound_of_primeSelection
    {B nfBound : ℕ → ℕ} {cBound : ℕ → ℕ → ℕ → ℕ}
    (hB : SingleScaleUniformPrimeSelection B)
    (hO : NumberFieldBridgeProp nfBound)
    (hF : NumberFieldModelReductionProp cBound)
    (hA : SinglePlaceWittAuxiliaryProp)
    (hP : ProductWittAuxiliaryProp) :
    UniformHomogeneousArithmeticHeightBound (wittArithmeticFactor B nfBound cBound) := by
  intro a N d
  have h5 := five_le_wittPrimeCutoff a N d
  have h5d := five_mul_le_wittPrimeCutoff a N d
  generalize hk : wittPrimeCutoff a N d = k at h5 h5d
  have hs := hO.1 k
  have hk_le : k ≤ nfBound k := le_trans (by nlinarith) hs
  have hc : NumberFieldPrimeSelectionBound d (Fin 5) (Fin 2) 2 1 k
      (B (nfBound k)) ((B (nfBound k) + 1) * nfBound k) :=
    hO.2 d (Fin 5) (Fin 2) 2 1 k _ _ (by rw [Fintype.card_fin]; omega)
      (by rw [Fintype.card_fin]; omega) (by omega) (by norm_num) (by omega) (by omega)
      (hB _ _ _ _ _ _ (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
        (by rw [Fintype.card_unit]; omega) (by norm_num) (by omega) (by omega))
  subst hk
  exact homogeneousArithmeticHeightBound_of_numberFieldPrimeSelection hF hA hP hc

end PrimeSelectionBridge

end MordellPlaneCurvesReading.Arith
