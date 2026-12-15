/- Reading edition
Uses translations of transcendence bases to prove algebraicity of finite invariant sets
and derives algebraicity of elliptic torsion coordinates under analytic uniformization
hypotheses.
-/

module
public import P.Consequences.F.FiniteTorsionViaUniformizationPart2
public import P.Consequences.A.AffinePointMapAddMonoidHomPart2

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine MvPolynomial

section Stable

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private theorem algebraic_independent_add_nat {ι : Type} {v : ι → E}
    (hWitness : AlgebraicIndependent K v) (n : ℕ) : AlgebraicIndependent K fun i ↦ v i + n := by
  let shift (m : K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K := aeval fun i ↦ X i + C m
  have hinv : Function.LeftInverse (shift (-n)) (shift n) := fun p ↦ by
    rw [← AlgHom.comp_apply, show (shift (-n)).comp (shift n) = AlgHom.id K _ from
      algHom_ext fun i ↦ by simp [shift]]
    rfl
  rw [algebraicIndependent_iff_injective_aeval] at hWitness ⊢
  have : aeval (fun i ↦ v i + n) = (aeval v).comp (shift n) :=
    algHom_ext fun i ↦ by simp [shift]
  rw [this]
  exact hWitness.comp hinv.injective

private theorem exists_endomorphism_shift_basis [IsAlgClosed E] {B : Set E}
    (hB : IsTranscendenceBasis K ((↑) : B → E)) (n : ℕ) :
    ∃ f : E →ₐ[K] E, ∀ b ∈ B, f b = b + n := by
  have := hB.isAlgebraic_field
  let L := IntermediateField.adjoin K (Set.range ((↑) : B → E))
  let g : L →ₐ[K] E := (IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial B K))
      (algebraicIndependent_iff_injective_aeval.1
        (algebraic_independent_add_nat hB.1 n))).comp hB.1.aevalEquivField.symm.toAlgHom
  obtain ⟨f, hf⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (L := L) (M := E) (E := E) g
  refine ⟨f, fun b hb ↦ ?_⟩
  have hbL : (⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ : L) =
      hB.1.aevalEquivField
        (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) (X ⟨b, hb⟩)) :=
    Subtype.ext (by rw [hB.1.aevalEquivField_algebraMap_apply_coe, aeval_X])
  have hfb : f b = g ⟨b, IntermediateField.subset_adjoin K _ ⟨⟨b, hb⟩, rfl⟩⟩ := by
    rw [← hf]
    rfl
  rw [hfb, hbL]
  simp [g, IsFractionRing.lift_algebraMap]

private theorem is_algebraic_of_finite_stable_set [IsAlgClosed E] [CharZero E] {S : Set E}
    (hS : S.Finite) (hStable5 : ∀ f : E →ₐ[K] E, ∀ x ∈ S, f x ∈ S) {x : E} (hx : x ∈ S) :
    IsAlgebraic K x := by
  by_contra hxt
  have hind : AlgebraicIndepOn K id {x} :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set E))).2 hxt
  obtain ⟨B, hxB, hB⟩ := exists_isTranscendenceBasis_superset hind
  have hmem (n : ℕ) : x + n ∈ S := by
    obtain ⟨f, hf⟩ := exists_endomorphism_shift_basis hB n
    simpa [hf x (hxB rfl)] using hStable5 f x hx
  exact Set.infinite_of_injective_forall_mem (fun m n h ↦ by simpa using h) hmem hS

end Stable

section AuxiliaryLemmas6

variable {R : Type} [CommRing R] {V : WeierstrassCurve R}

private noncomputable def affineX : V.toAffine.Point → R
  | 0 => 0
  | .some x _ _ => x

private noncomputable def affineY : V.toAffine.Point → R
  | 0 => 0
  | .some _ y _ => y

end AuxiliaryLemmas6

private theorem torsion_coords_algebraic_of_finite {F : Type} [Field F] [Algebra F ℂ]
    (W : WeierstrassCurve F) {n : ℕ}
    (hT : {P : (W.baseChange ℂ).toAffine.Point | n • P = 0}.Finite) {x y : ℂ}
    (h : (W.baseChange ℂ).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h : (W.baseChange ℂ).toAffine.Point) = 0) :
    IsAlgebraic F x ∧ IsAlgebraic F y := by
  set T := {P : (W.baseChange ℂ).toAffine.Point | n • P = 0}
  have hS : (affineX '' T ∪ affineY '' T).Finite := (hT.image _).union (hT.image _)
  have hStable5 : ∀ f : ℂ →ₐ[F] ℂ, ∀ z ∈ affineX '' T ∪ affineY '' T,
      f z ∈ affineX '' T ∪ affineY '' T := by
    intro f z hz
    have hTorsionPt (P : (W.baseChange ℂ).toAffine.Point) (hP : P ∈ T) :
        Point.map (W' := W) f P ∈ T := by
      change n • Point.map (W' := W) f P = 0
      rw [← map_nsmul, show n • P = 0 from hP, map_zero]
    rcases hz with ⟨P, hPMem20, rfl⟩ | ⟨P, hPMem20, rfl⟩
    · refine Or.inl ⟨_, hTorsionPt P hPMem20, ?_⟩
      cases P with
      | zero => exact (map_zero f).symm
      | some => rfl
    · refine Or.inr ⟨_, hTorsionPt P hPMem20, ?_⟩
      cases P with
      | zero => exact (map_zero f).symm
      | some => rfl
  have hPMem20 : (Point.some x y h : (W.baseChange ℂ).toAffine.Point) ∈ T := hP
  exact ⟨is_algebraic_of_finite_stable_set hS hStable5 (Or.inl ⟨_, hPMem20, rfl⟩),
    is_algebraic_of_finite_stable_set hS hStable5 (Or.inr ⟨_, hPMem20, rfl⟩)⟩

theorem torsion_coords_algebraic_over_rat (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) {F : Type}
    [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {n : ℕ}
    (hn : 0 < n) {x y : ℂ} (h : (W.map σ).toAffine.Nonsingular x y)
    (hP : n • (Point.some x y h : (W.map σ).toAffine.Point) = 0) :
    IsAlgebraic ℚ x ∧ IsAlgebraic ℚ y := by
  let _ : Algebra F ℂ := σ.toAlgebra
  obtain ⟨L, hL⟩ := hU (W.map σ) (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero σ).2 hΔ)
  have hT := torsion_points_finite hF hL hn
  obtain ⟨hx, hy⟩ := torsion_coords_algebraic_of_finite (F := F) W hT h hP
  exact ⟨hx.restrictScalars ℚ, hy.restrictScalars ℚ⟩

end ArithmeticResults
