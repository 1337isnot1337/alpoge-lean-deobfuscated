/- Reading edition
Proves composition and triangularity facts for binomial shift matrices, preserves
nondegeneracy under invertible block transforms, and shows cone points are invariant under
binomial shifts and conjugate twists.
-/

module
public import P.Zeta.C.ControlledConeApproximationSetup
public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.R.ReversedTableTriangularTransport
public import P.ZeroEstimates.R.ResidueConeCombinationLaws
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.DigitLifting.BinomialShiftInvariance

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone

theorem binomialMatrix_add {R : Type} [CommRing R] {r : ℕ} (a b : R) (v : Fin (r + 1) → R) :
    ProjectiveLineShells.binomialMatrix a (fun i => ProjectiveLineShells.binomialMatrix b v i) = ProjectiveLineShells.binomialMatrix (a + b) v := by
  show (ProjectiveLineShells.pascalShiftMatrix r a).mulVec ((ProjectiveLineShells.pascalShiftMatrix r b).mulVec v) = (ProjectiveLineShells.pascalShiftMatrix r (a + b)).mulVec v
  rw [Matrix.mulVec_mulVec, ProjectiveLineShells.pascalShiftMatrix_mul]

theorem binomial_matrix_zero2 {R : Type} [CommRing R] {r : ℕ} (v : Fin (r + 1) → R) : ProjectiveLineShells.binomialMatrix 0 v = v := by
  rw [ProjectiveLineShells.binomialMatrix, ProjectiveLineShells.pascalShiftMatrix_zero, Matrix.one_mulVec]

theorem lowerTriangular_mulVec_add {R : Type} [CommRing R] {r : ℕ} (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hM : ∀ i j, i < j → M i j = 0) (F c : Fin (r + 1) → R) (i : Fin (r + 1)) :
    M.mulVec (F + c) i = M i i * F i + ((∑ j, if j < i then M i j * F j else 0) + ∑ j, M i j * c j) := by
  have key : ∀ j, M i j * F j = (if j < i then M i j * F j else 0) + if i = j then M i j * F j else 0 := by
    intro j
    rcases lt_trichotomy j i with h | rfl | h
    · simp [h, h.ne']
    · simp
    · simp [hM i j h, not_lt.mpr h.le, h.ne]
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  ring

def shiftEquivLeft (r : ℕ) (ν Λ : Type) : (Fin (r + 1) × ν) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun x := ((x.1.2, x.2), x.1.1)
  invFun b := ((b.2, b.1.1), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def shiftEquivRight (r : ℕ) (ν Λ : Type) : (ν × Fin (r + 1)) × Λ ≃ (ν × Λ) × Fin (r + 1) where
  toFun y := ((y.1.1, y.2), y.1.2)
  invFun b := ((b.1.1, b.2), b.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem nondegenerate_blockMulVec {R : Type} [CommRing R] [Fintype R] {r : ℕ} {σ σ' B : Type} [Fintype σ] [Fintype σ']
    [DecidableEq σ] [DecidableEq σ'] (e : σ ≃ B × Fin (r + 1)) (e' : σ' ≃ B × Fin (r + 1))
    (N : B → Matrix (Fin (r + 1)) (Fin (r + 1)) R) (hN : ∀ b, IsUnit (N b).det) {G : SampleDomain → σ → R}
    (hG : Uniform2 G) :
    Uniform2 fun ω (y : σ') => (N (e' y).1).mulVec (fun i => G ω (e.symm ((e' y).1, i))) (e' y).2 := by
  let f : (σ → R) →+ (σ' → R) :=
    { toFun := fun g y => (N (e' y).1).mulVec (fun i => g (e.symm ((e' y).1, i))) (e' y).2
      map_zero' := by
        funext y
        change (N (e' y).1).mulVec (0 : Fin (r + 1) → R) (e' y).2 = 0
        rw [Matrix.mulVec_zero]
        rfl
      map_add' := fun g g' => by
        funext y
        change (N (e' y).1).mulVec ((fun i => g (e.symm ((e' y).1, i))) + fun i => g' (e.symm ((e' y).1, i)))
          (e' y).2 = _
        rw [Matrix.mulVec_add]
        rfl }
  have hf : Function.Surjective f := fun g => by
    refine ⟨fun x => ((N (e x).1)⁻¹.mulVec fun i => g (e'.symm ((e x).1, i))) (e x).2, ?_⟩
    funext y
    change (N (e' y).1).mulVec (fun i => ((N (e (e.symm ((e' y).1, i))).1)⁻¹.mulVec
      fun k => g (e'.symm ((e (e.symm ((e' y).1, i))).1, k))) (e (e.symm ((e' y).1, i))).2) (e' y).2 = g y
    simp only [Equiv.apply_symm_apply]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (hN _), Matrix.one_mulVec]
    simp
  exact hG.comp (uniform_fibers_surjective_add_hom f hf)

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

theorem binomialShift_triangular (S : Scheme2 D) {n r : ℕ} {a : ProjectiveLineShells.ProfileFamily r} (ha : ProjectiveLineShells.IsDecreasingTable n a) (hf : ProjectiveLineShells.isModuliDominated p a)
    (t : ZMod (p ^ n)) (ht : IsUnit t) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) :
    ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), (∀ i j, i < j → M i j = 0) ∧
      (∀ i, IsUnit (M i i)) ∧
      ZeroEstimates.Cone.coneSum2 S n a (fun ω => ProjectiveLineShells.binomialMatrix t (Z ω)) =
        ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) fun ω => M.mulVec (Z ω) := by
  obtain ⟨T, hTPos, hOneLeT, hT⟩ := exists_lower_triangular_rev_transport S ha hf (s := ((t.val : ℕ) : ℤ)) (s' := 0) (by simpa using ht) hDataZ
  refine ⟨T, hTPos, hOneLeT, ?_⟩
  simp only [ProjectiveLineShells.finiteShellPoint, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_zero, binomial_matrix_zero2] at hT
  exact hT

theorem conePoint_blockSum (S : Scheme2 D) {n r : ℕ} {σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] [DecidableEq B]
    (e : σ ≃ B × Fin (r + 1)) {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ x, ZeroEstimates.IsDecreasingProfile n (a x))
    {E : SampleDomain → σ → ZMod (p ^ n)} (hE : Uniform2 E) :
    ZeroEstimates.Cone.coneSum2 S n a E = coneSum Finset.univ fun b =>
      ZeroEstimates.Cone.coneSum2 S n (fun i => a (e.symm (b, i))) fun ω i => E ω (e.symm (b, i)) := by
  obtain ⟨ℒ, hfl, hmem, -, -⟩ := S.exists_common_flat_orthogonal_cone (n := n) (E := fun x ω => E ω x) hE
  unfold ZeroEstimates.Cone.coneSum2
  rw [← Finset.map_univ_equiv e.symm, DigitPartitionGeometry.cone_sum_map hfl, ← Finset.univ_product_univ,
    ZeroEstimates.Cone.ProfileLayerDecomposition.finset_box_sum_product hfl]
  all_goals first
    | rfl
    | (intro q; exact hmem _ _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone _ (ha _)))
    | (intro q _; exact hmem _ _ (ZeroEstimates.Cone.layered_digit_sum_mem_cone _ (ha _)))

end ZetaTheory.GridApproximation.DigitLifting.BinomialShiftInvariance

namespace ZetaTheory.GridApproximation.DigitLifting

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone BinomialShiftInvariance

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem conePoint_conjugate_twist (w : Setup2 L) {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} {ν Θ : Type} [Fintype ν]
    [DecidableEq ν] [Fintype Θ] (A : ν → Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hA : ∀ κ, ProjectiveLineShells.IsDecreasingTable n (A κ))
    (hACondition2 : ∀ κ, ProjectiveLineShells.isModuliDominated (P : ℕ) (A κ)) (s : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) (τ : L ≃ₐ[ℚ] L)
    (hs : ∀ τ', τ' ≠ τ → IsUnit (s τ - s τ'))
    (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → SampleDomain → ZMod ((P : ℕ) ^ n)) (T : SampleDomain → Θ)
    (ψ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n))
    (hPairNondegenerate5 : Uniform2 (pair2 (fun o i => F i o) T)) :
    ∃ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
        ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      binomialConePoint w P n A (fun _ => s τ)
          (fun y o => ProjectiveLineShells.binomialMatrix (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        w.toBase5.coneSum2 P n (fun x => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
          (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F x o + φ x (T o) fun j => F j o) := by
  classical
  haveI := (w.toBase5.core P).dense
  obtain ⟨G, hGSpec⟩ : ∃ G : SampleDomain → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n),
      G = fun o j => F j o + ψ j (T o) := ⟨_, rfl⟩
  have hG : Uniform2 G := by
    obtain ⟨hF, -, hFAux⟩ := nondegenerate_pair_iff.mp hPairNondegenerate5
    have h := (Indep.shearMatrix hF hFAux fun t => Equiv.addRight fun j => ψ j t).1
    have e : (fun ω => (Equiv.addRight fun j => ψ j (T ω)) fun i => F i ω) = G := by
      funext ω j
      simp [hGSpec]
    exact (congrArg Uniform2 e).mp h
  have hMatrixExists : ∀ b : ν × (L ≃ₐ[ℚ] L), ∃ M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)),
      (∀ i j, i < j → M i j = 0) ∧ (∀ i, IsUnit (M i i)) ∧
      ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n (A b.1) (fun ω => ProjectiveLineShells.binomialMatrix (s τ - s b.2) fun i => G ω ((i, b.1), b.2)) =
        ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n (fun i => A b.1 (if b.2 = τ then i else Fin.rev i))
          fun ω => M.mulVec fun i => G ω ((i, b.1), b.2) := by
    intro b
    have hDataZ : Uniform2 fun ω (i : Fin (r + 1)) => G ω ((i, b.1), b.2) := by
      let f : ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →+ (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :=
        { toFun := fun g i => g ((i, b.1), b.2), map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hf : Function.Surjective f := fun g => ⟨fun j => g j.1.1, rfl⟩
      exact hG.comp (uniform_fibers_surjective_add_hom f hf)
    by_cases hb : b.2 = τ
    · refine ⟨1, fun i j hij => Matrix.one_apply_ne hij.ne, fun i => by simp, ?_⟩
      simp only [hb, sub_self, ↓reduceIte, binomial_matrix_zero2, Matrix.one_mulVec]
    · obtain ⟨M, h0, h1, hM⟩ := binomialShift_triangular (w.toBase5.sys P h7) (hA b.1) (hACondition2 b.1) (s τ - s b.2) (hs b.2 hb) hDataZ
      refine ⟨M, h0, h1, ?_⟩
      simpa only [hb, ↓reduceIte, Function.comp_def] using hM
  choose M hLowerTriangular hM1 hMatrixEval using hMatrixExists
  have hDetUnit : ∀ b, IsUnit (M b).det := fun b => by
    rw [Matrix.det_of_isLowerTriangular _ fun ⦃i j⦄ hij => hLowerTriangular b i j hij]
    exact IsUnit.prod_univ_iff.mpr (hM1 b)
  have hGFormula : ∀ ω (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)),
      (M (shiftEquivLeft r ν _ x).1).mulVec (fun i => G ω ((shiftEquivLeft r ν _).symm ((shiftEquivLeft r ν _ x).1, i)))
          (shiftEquivLeft r ν _ x).2 =
        ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x ω +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) ω else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T ω)) := by
    rintro ω ⟨⟨i, κ⟩, τ'⟩
    have hGDecomp : (fun i' => G ω ((i', κ), τ')) = (fun i' => F ((i', κ), τ') ω) + fun i' => ψ ((i', κ), τ') (T ω) := by
      funext i'
      simp [hGSpec]
    show (M (κ, τ')).mulVec (fun i' => G ω ((i', κ), τ')) i =
      ((hM1 (κ, τ') i).unit : ZMod ((P : ℕ) ^ n)) * F ((i, κ), τ') ω +
        ((∑ j, if j < i then M (κ, τ') i j * F ((j, κ), τ') ω else 0) + ∑ j, M (κ, τ') i j * ψ ((j, κ), τ') (T ω))
    rw [hGDecomp, lowerTriangular_mulVec_add _ (hLowerTriangular _), IsUnit.unit_spec]
  have hV : Uniform2 fun o (y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      ProjectiveLineShells.binomialMatrix (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2 :=
    nondegenerate_blockMulVec (shiftEquivLeft r ν _) (shiftEquivRight r ν _) (fun b => ProjectiveLineShells.pascalShiftMatrix r (s τ - s b.2))
      (fun b => Matrix.isUnit_det_of_right_inverse (B := ProjectiveLineShells.pascalShiftMatrix r (-(s τ - s b.2)))
        (by rw [ProjectiveLineShells.pascalShiftMatrix_mul, add_neg_cancel, ProjectiveLineShells.pascalShiftMatrix_zero])) hG
  have hW : Uniform2 fun o (x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) =>
      ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
        ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
          ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o)) :=
    (congrArg Uniform2 (funext fun o => funext fun x => hGFormula o x)).mp
      (nondegenerate_blockMulVec (shiftEquivLeft r ν _) (shiftEquivLeft r ν _) M hDetUnit hG)
  have key : ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
        (fun o y => ProjectiveLineShells.binomialMatrix (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) =
      ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n
        (fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) => A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1))
        (fun o x => ((hM1 (x.1.2, x.2) x.1.1).unit : ZMod ((P : ℕ) ^ n)) * F x o +
          ((∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * F ((j, x.1.2), x.2) o else 0) +
            ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) (T o))) := by
    rw [conePoint_blockSum (a := fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2) _ (shiftEquivRight r ν _)
        (fun y => hA y.1.1 y.1.2) hV,
      conePoint_blockSum (a := fun x : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) =>
        A x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1)) _ (shiftEquivLeft r ν _) (fun x => hA _ _) hW]
    congr 1
    funext ⟨κ, τ'⟩
    refine (hMatrixEval (κ, τ')).trans
      (congrArg (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n _) (funext fun ω => funext fun i => ?_))
    exact hGFormula ω ((i, κ), τ')
  refine ⟨fun x => (hM1 (x.1.2, x.2) x.1.1).unit, fun x t Y =>
    (∑ j, if j < x.1.1 then M (x.1.2, x.2) x.1.1 j * Y ((j, x.1.2), x.2) else 0) +
      ∑ j, M (x.1.2, x.2) x.1.1 j * ψ ((j, x.1.2), x.2) t, ?_, ?_⟩
  · intro x t Y Y' hY
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ => ?_)
    split_ifs with hj
    · rw [hY ((j, x.1.2), x.2) hj]
    · rfl
  · have e1 : binomialConePoint w P n A (fun _ => s τ)
        (fun y o => ProjectiveLineShells.binomialMatrix (-s y.2) (fun i => F ((i, y.1.1), y.2) o + ψ ((i, y.1.1), y.2) (T o)) y.1.2) =
        (w.toBase5.core P).shiftIncrement (ZeroEstimates.Cone.coneSum2 (w.toBase5.sys P h7) n
          (fun y : (ν × Fin (r + 1)) × (L ≃ₐ[ℚ] L) => A y.1.1 y.1.2)
          fun o y => ProjectiveLineShells.binomialMatrix (s τ - s y.2) (fun i => G o ((i, y.1.1), y.2)) y.1.2) := by
      unfold binomialConePoint
      rw [ZeroEstimates.Setup2.conePoint_eq_core_shift w.toBase5 P h7]
      congr 2
      funext o y
      rw [hGSpec, sub_eq_add_neg, ← binomialMatrix_add]
    rw [e1, ZeroEstimates.Setup2.conePoint_eq_core_shift w.toBase5 P h7]
    exact congrArg _ key

end ZetaTheory.GridApproximation.DigitLifting
