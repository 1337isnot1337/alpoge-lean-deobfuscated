import RationalAbc.LocalEstimate.JetCancellation

/-!
# Controlling finite evaluations by the diagonal length

For finite nodes of common radius R, fix a query s and choose t
outside the nodes and distinct from s. Match w(t) by a short u(t).
Adding (X − s)u/(s − t) kills the value at t and preserves it at s.
Divide by X − t. Multiplying the new value at s by s − t recovers
w(s), now in the image at the shorter length.

This is a direct alternative to the length comparison in P.M49581
lines 252–292 for finite queries over an algebraically closed field.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open Polynomial TensorProduct RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame

open JetSteps
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}
  {k : ℕ} {b : Fin k → K} {N : Finset (OnePoint K)}
  {z : OnePoint K → LatticeFiltration (M.Sub Unit)} {R e f : ℕ}
  (hb : Function.Injective b) (cover : ∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v)

private theorem image_of_value {A : M.Sub (Fin e)} {w} (h : w ∈ polynomials A)
    {s : K} {x : M.W} (val : HasValue s w x) :
    x ∈ slotSubspace (A.map (evaluation (s, 1) e)) := by
  obtain ⟨y, hy, rfl⟩ := h
  rw [val.unique (vectorPolynomial_value s e y)]
  exact ⟨y, hy, rfl⟩

include hb cover in
private theorem match_away {t : K} (ht : ∀ j, t ≠ b j) (le : e ≤ f)
    {y : Fin (f + 1) → M.W} (hy : y ∈ (coefficientFamily N R z e (f + 1)).1) :
    ∃ u ∈ polynomials (coefficientFamily N R z e e),
      HasValue t u (matrixAction M.W (evaluation (t, 1) (f + 1)) y ()) := by
  let d := N.card * R
  let D := denominator N id R
  let m := min e (2 * d + 1)
  have hD : D.eval t ≠ 0 := by
    unfold D
    rw [jet_denominator hb cover]
    exact nonzero_away _ ht
  have bound : m + D.natDegree ≤ e + 2 * d :=
    Nat.add_le_add (min_le_left _ _) (denominator_degree hb cover R)
  have h := (family_test hb cover).1 hy
  rw [add_right_comm f 1] at h
  have small : m ≤ f + 2 * d := by unfold m; omega
  obtain ⟨u, hu, v, hv, eq⟩ := divide_shifts t small h
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨r, _, rfl⟩ := hv
  have val := value_polynomial_smul D (vectorPolynomial_value t _ y)
  unfold D at val
  rw [eq] at val
  have out := val.unique (value_add (vectorPolynomial_value t _ x)
    (value_parameter_smul (value_regular (vectorPolynomial_value t _ r))))
  rw [add_zero] at out
  have inc : vectorPolynomial K m x ∈ polynomials (coefficientFamily N R z e e) := by
    have len : m + (1 : K[X]).natDegree ≤ e := by rw [natDegree_one, add_zero]; exact min_le_left _ _
    let x' := matrixAction M.W (multiply (1 : K[X]) m e) x
    have copy : vectorPolynomial K e x' = vectorPolynomial K m x := by
      unfold x'
      rw [vectorPolynomial_multiply len, map_one, one_smul]
    rw [← copy, mem_polynomials, family_test hb cover, copy]
    exact polynomial_multiply bound (polynomial_of_monomials shift_mem bound) (mem_polynomials.2 hx)
  have hmem := image_of_value inc (vectorPolynomial_value t _ x)
  rw [← out] at hmem
  obtain ⟨u, hu, equal⟩ := (Submodule.smul_mem_iff _ hD).1 hmem
  exact ⟨_, mem_polynomials.2 hu, (show _ = _ from congrFun equal ()) ▸ vectorPolynomial_value t e u⟩

variable [IsAlgClosed K] (levels : ∀ j, IntegralLevels (z (b j)) R)
include hb cover levels

private theorem drop_length (le : e ≤ f) (s : K) :
    (coefficientFamily N R z e (f + 1)).map (evaluation (s, 1) (f + 1)) ≤
      (coefficientFamily N R z e f).map (evaluation (s, 1) f) := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht⟩ := ((Set.finite_range b).insert s).exists_notMem
  have hts : t ≠ s := fun h => ht (.inl h)
  obtain ⟨u, hu, ut⟩ := match_away hb cover (t := t) (fun j h => ht (.inr ⟨j, h.symm⟩)) le hy
  obtain ⟨r, hr, rfl⟩ := hu
  let q : K[X] := C ((s - t)⁻¹) * (X - C s)
  have hs : q.eval s = 0 := by simp [q]
  have hit : q.eval t = -1 := by
    simp only [q, eval_mul, eval_C, eval_sub, eval_X]
    rw [← neg_sub s t, mul_neg, inv_mul_cancel₀ (sub_ne_zero.2 hts.symm)]
  have bound : e + q.natDegree ≤ f + 1 := by
    apply Nat.add_le_add le
    exact natDegree_mul_le.trans (by rw [natDegree_C, natDegree_X_sub_C])
  have closed : AdmitsMultiples (coefficientFamily N R z e) := coefficient_multiples z e (denominator_degree hb cover R)
  let a := coefficientFamily N R z e
  have sum : vectorPolynomial K (f + 1) y + embedPolynomial q • vectorPolynomial K e r ∈
      polynomials (a (f + 1)) :=
    add_mem (mem_polynomials.2 hy) (polynomial_multiply bound (closed bound) (mem_polynomials.2 hr))
  have vt := value_add (vectorPolynomial_value t _ y) (value_polynomial_smul q ut)
  have vs := value_add (vectorPolynomial_value s _ y) (value_polynomial_smul q (vectorPolynomial_value s _ r))
  rw [hit, neg_one_smul, add_neg_cancel] at vt
  rw [hs, zero_smul, add_zero] at vs
  obtain ⟨w, hw, eq⟩ := vt
  rw [tmul_zero, zero_add] at eq
  obtain ⟨v, hv, eqv⟩ := sum
  obtain ⟨x, rfl, mul⟩ := cancel_parameter (s := t) hw v (eqv.trans eq).symm
  rw [eq] at vs
  have comparable := value_polynomial_smul (X - C t) (vectorPolynomial_value s f x)
  rw [embed_parameter, eval_sub, eval_X, eval_C] at comparable
  have equal := vs.unique comparable
  have hx : x ∈ (a f).1 := family_cancel hb cover levels e t f (Sub.mem_comap2.2 (mul.symm ▸ hv))
  have image : matrixAction M.W (evaluation (s, 1) (f + 1)) y () ∈
      slotSubspace ((a f).map (evaluation (s, 1) f)) := by
    rw [equal]
    exact Submodule.smul_mem _ _ (image_of_value (mem_polynomials.2 hx) (vectorPolynomial_value s _ x))
  exact image

theorem family_read (e : ℕ) (s : K) (f : ℕ) :
    (coefficientFamily N R z e f).map (evaluation (s, 1) f) ≤
      (coefficientFamily N R z e e).map (evaluation (s, 1) e) := by
  rcases le_total f e with le | le
  · rintro _ ⟨x, hx, rfl⟩
    have bound : f + (1 : K[X]).natDegree ≤ e := by simpa using le
    have closed : AdmitsMultiples (coefficientFamily N R z e) := coefficient_multiples z e (denominator_degree hb cover R)
    have mem := polynomial_multiply bound (closed bound) (mem_polynomials.2 hx)
    rw [map_one, one_smul] at mem
    exact image_of_value mem (vectorPolynomial_value s f x)
  induction f, le using Nat.le_induction with
  | base => exact le_rfl
  | succ f le ih => exact (drop_length hb cover levels le s).trans ih

omit hb cover levels in
theorem jet_saturation (M : ValuedSpace.{0} K) : JetSaturation M := by
  intro N R z finite int e
  have coe (i : Fin N.card) : ∃ u : K, (u : OnePoint K) = N.equivFin.symm i :=
    OnePoint.ne_infty_iff_exists.1 (finite _ (N.equivFin.symm i).2)
  choose b eq using coe
  have hb : Function.Injective b := by
    intro i j h
    apply N.equivFin.symm.injective
    exact Subtype.ext (by rw [← eq, ← eq, h])
  have cover : ∀ v, v ∈ N ↔ ∃ j, (b j : OnePoint K) = v := by
    intro v
    constructor
    · intro hv
      exact ⟨N.equivFin ⟨v, hv⟩, by rw [eq, Equiv.symm_apply_apply]⟩
    rintro ⟨i, rfl⟩
    rw [eq]
    exact (N.equivFin.symm i).2
  have levels (j : Fin N.card) : IntegralLevels (z (b j)) R :=
    int _ ((cover _).2 ⟨j, rfl⟩)
  exact ⟨family_cancel hb cover levels e, family_read hb cover levels e⟩

omit hb cover levels in
/-- P.M76080 lines 114–129 for finite nodes of common radius over an
algebraically closed field. The saturation laws follow from the preceding proof. -/
theorem jet_section_formula (M : ValuedSpace.{0} K) : JetSectionFormula M :=
  jetSectionFormula_of_saturation (jet_saturation M)

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation.GapFrame
