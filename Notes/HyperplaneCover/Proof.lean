import Statements.EffectiveSubspace

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace HyperplaneCover

open EffectiveSubspace EffectiveSubspace.Arithmetic.Roth.Subspace NumberField

/-- For nonzero vectors, `affineHeight = logHeight / [K : ℚ]`. -/
def VectorHeightIdentity : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (x : Fin n → K), x ≠ 0 →
    affineHeight x = Height.logHeight x / (Module.finrank ℚ K : ℝ)

variable {K : Type} [Field K] [NumberField K] {r R : ℕ}

/-- The hypotheses of the `Statement` on `x`, for the exponent parameter `n`. -/
def Admissible (n : ℕ) (L : Fin R → Fin r → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin r → Fin R) (fF : FinitePlace K → Fin r → Fin R)
    (x : Fin r → K) : Prop :=
  x ≠ 0 ∧
  leftHandSide L T fI fF x ≤
      Real.exp (-(r + 1 / ((n : ℝ) + 1)) * Module.finrank ℚ K * affineHeight x) ∧
  singleBound r R (Module.finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x

/-- The same hypotheses with an arbitrary exponent `ε` and threshold index `n`. -/
def AdmissibleEps (ε : ℝ) (n : ℕ) (L : Fin R → Fin r → K) (T : Finset (FinitePlace K))
    (fI : InfinitePlace K → Fin r → Fin R) (fF : FinitePlace K → Fin r → Fin R)
    (x : Fin r → K) : Prop :=
  x ≠ 0 ∧
  leftHandSide L T fI fF x ≤ Real.exp (-(r + ε) * Module.finrank ℚ K * affineHeight x) ∧
  singleBound r R (Module.finrank ℚ K) n * (1 + listHeight L + Real.log |(discr K : ℝ)| +
      ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) < affineHeight x

/-- Height bound from the `Statement`, rescaled by the degree `[K : ℚ]`. -/
def ratioBound (L : Fin R → Fin r → K) : ℝ :=
  (4 ^ r * (r + 1) ^ 2 * (1 + listHeight L) : ℝ) * Module.finrank ℚ K

/-- Nonzero vectors all of whose coordinates have log height at most `B`. -/
def normals (B : ℝ) : Set (Fin r → K) :=
  {z | z ≠ 0 ∧ ∀ i, Height.logHeight₁ (z i) ≤ B}

theorem mem_normals {B : ℝ} {z : Fin r → K} :
    z ∈ normals B ↔ z ≠ 0 ∧ ∀ i, Height.logHeight₁ (z i) ≤ B :=
  Iff.rfl

/-- By Northcott applied to each coordinate, there are only finitely many such vectors. -/
theorem normals_finite (B : ℝ) : (normals (K := K) (r := r) B).Finite := by
  apply (Set.Finite.pi fun _ : Fin r => NumberField.finite_setOfPred_logHeight₁_le K B).subset
  intro z hz
  exact Set.mem_univ_pi.2 fun i => (mem_normals.1 hz).2 i

omit [NumberField K] in
theorem exists_coord_ne_zero {y : Fin r → K} (hy : y ≠ 0) : ∃ j, y j ≠ 0 := by
  by_contra h
  push Not at h
  exact hy (funext h)

/-- A coordinate ratio is no higher than the whole vector. -/
theorem logHeight₁_ratio_le (y : Fin r → K) (i j : Fin r) :
    Height.logHeight₁ (y i / y j) ≤ Height.logHeight y := by
  -- `![y i, y j]` is `y` restricted to the coordinates `i, j`
  have hcomp : y ∘ ![i, j] = ![y i, y j] := by
    funext k
    fin_cases k <;> rfl
  rw [Height.logHeight₁_div_eq_logHeight, ← hcomp]
  exact Height.logHeight_comp_le ![i, j] y

/-- Rescale a nonzero normal of bounded height so that one coordinate is `1`. -/
theorem exists_normal_mem (hH : VectorHeightIdentity) {B : ℝ} (x y : Fin r → K)
    (hy0 : y ≠ 0) (hyx : y ⬝ᵥ x = 0) (hyH : affineHeight y ≤ B) :
    ∃ z ∈ normals (B * Module.finrank ℚ K), z ⬝ᵥ x = 0 := by
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  -- undo the normalization by the degree
  have hy : Height.logHeight y ≤ B * Module.finrank ℚ K := by
    rw [hH K r y hy0] at hyH
    exact (div_le_iff₀ hd).1 hyH
  obtain ⟨j, hj⟩ := exists_coord_ne_zero hy0
  refine ⟨(y j)⁻¹ • y, mem_normals.2 ⟨?_, fun i => ?_⟩, ?_⟩
  · -- the `j`-th coordinate of the rescaled vector is `1`
    intro h
    simpa [hj] using congrFun h j
  · -- each coordinate is the ratio `y i / y j`
    rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div]
    exact (logHeight₁_ratio_le y i j).trans hy
  · -- rescaling preserves orthogonality
    rw [smul_dotProduct, hyx, smul_zero]

/-- One finite set of nonzero normals covers every admissible `x`, for every `n`. -/
theorem cover (ef : Statement) (hH : VectorHeightIdentity) (L : Fin R → Fin r → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) :
    ∃ S : Set (Fin r → K), S.Finite ∧ (∀ z ∈ S, z ≠ 0) ∧
      ∀ (n : ℕ) (x : Fin r → K), Admissible n L T fI fF x → ∃ z ∈ S, z ⬝ᵥ x = 0 := by
  refine ⟨normals (ratioBound L), normals_finite _, fun z hz => (mem_normals.1 hz).1, ?_⟩
  rintro n x ⟨hx, hle, hlt⟩
  -- the `Statement` supplies a nonzero normal of bounded height
  obtain ⟨y, hy0, hyx, hyH⟩ := ef r R n K L T fI fF hr hF x hx hle hlt
  exact exists_normal_mem hH x y hy0 hyx hyH

/-- Nonzero vectors have nonnegative height: compare with the ratio `x i / x i = 1`. -/
theorem logHeight_nonneg_of_ne_zero (x : Fin r → K) (hx : x ≠ 0) :
    0 ≤ Height.logHeight x := by
  have h := exists_coord_ne_zero hx
  obtain ⟨i, hi⟩ := h
  have ratio := logHeight₁_ratio_le x i i
  rw [div_self hi] at ratio
  simpa using ratio

/-- A larger exponent `ε ≥ 1 / (n + 1)` only strengthens the smallness hypothesis. -/
theorem admissible_of_eps (hH : VectorHeightIdentity) {L : Fin R → Fin r → K}
    {T : Finset (FinitePlace K)} {fI : InfinitePlace K → Fin r → Fin R}
    {fF : FinitePlace K → Fin r → Fin R} {ε : ℝ} {n : ℕ} (hn : 1 / ((n : ℝ) + 1) ≤ ε)
    {x : Fin r → K} (h : AdmissibleEps ε n L T fI fF x) : Admissible n L T fI fF x := by
  obtain ⟨hx, hle, hlt⟩ := h
  refine ⟨hx, hle.trans (Real.exp_le_exp.2 ?_), hlt⟩
  -- `[K : ℚ] * affineHeight x = logHeight x ≥ 0`
  have hh : 0 ≤ (Module.finrank ℚ K : ℝ) * affineHeight x := by
    rw [hH K r x hx]
    exact mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (logHeight_nonneg_of_ne_zero x hx) (Nat.cast_nonneg _))
  nlinarith only [mul_le_mul_of_nonneg_right hn hh]

/-- For every `ε > 0` the same finite set covers all `ε`-admissible `x` above a threshold. -/
theorem cover_eps (ef : Statement) (hH : VectorHeightIdentity) (L : Fin R → Fin r → K)
    (T : Finset (FinitePlace K)) (fI : InfinitePlace K → Fin r → Fin R)
    (fF : FinitePlace K → Fin r → Fin R) (hr : 2 ≤ r) (hF : Frames L T fI fF) :
    ∃ S : Set (Fin r → K), S.Finite ∧ (∀ z ∈ S, z ≠ 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ x : Fin r → K,
        AdmissibleEps ε n L T fI fF x → ∃ z ∈ S, z ⬝ᵥ x = 0 := by
  obtain ⟨S, hS, hS0, hcov⟩ := cover ef hH L T fI fF hr hF
  refine ⟨S, hS, hS0, fun ε hε => ?_⟩
  -- choose `n` with `1 / (n + 1) < ε`
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨n, fun x hx => hcov n x (admissible_of_eps hH hn.le hx)⟩

end HyperplaneCover
