/- Reading edition
Develops height bounds for algebraic theta values and combines compatible period
representations with invariant theta systems to construct projective charts on an
isomorphic abelian variety.
-/

import P.AdditionalResults.A.AbcAndEffectiveNumberFieldVariants
import P.Arithmetic.H.HeightInvarianceAndConjugateBounds
import P.Periods.S.SymplecticBidualityAndThetaSeparation
import P.Periods.A.AbelianVarietyRigidityFromCoordinates
import P.Periods.E.ExplicitArithmeticAndThetaBoundFunctions
import P.Periods.H.HeightBoundsForThetaRelations
import P.Periods.P.PeriodMatricesAndGaloisDescent

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open Matrix Height

def IsFiniteInf (B : ℝ) (z : ℂ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure PeriodRepresentation (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : RealCoordinatePair (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  siegelProof : IsPeriodMatrix Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = integerToRealPair l
  exponent : ∀ l, map (k • integerToRealPair l) = 0
  conjugate : ∀ σ : Γ, ∃ F, IsThetaForm Ω 1 F ∧
    (∀ l, map l = 0 → twisted_translate 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 →
      action σ (map a) = map (U a) ∧
      σ.1 (theta7 Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (expPiI (16 * symplecticPairing3 a b)) = expPiI (16 * symplecticPairing3
          (U a) (U b))

namespace PeriodRepresentation

variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : PeriodRepresentation g k C Γ)

def IsLatticeTheta (F : RealCoordinatePair (Fin g) → ℂ) : Prop :=
  IsThetaForm X.Ω 1 F ∧ ∀ l, X.map l = 0 → twisted_translate 1 (16 • l) F = F

def IntertwinesGalois (σ : Γ) (F F' : RealCoordinatePair (Fin g) → ℂ) : Prop :=
  ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def val_translate (b : BoundedCoordinatePair (Fin g) (16 * k)) : RealCoordinatePair (Fin g) → ℂ :=
  if IsDualDerivationFamily X.map.ker ((16 : ℝ) • boundedToRealPair b) then twisted_translate 1 (boundedToRealPair b)
    (theta7 X.Ω) else 0

structure IsSplitAlong (M B : ℕ) (ω : ℂ) : Prop where
  low : IsFiniteInf B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure HasBoundedTorsionValues (M B : ℕ) (F : RealCoordinatePair (Fin g) → ℂ) : Prop where
  hAlgebraic2 : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → IsFiniteInf B (F x)

structure InvariantHomogeneousSystem {ι : Type} (ψ : ι → RealCoordinatePair (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.IsLatticeTheta (ψ i)
  isLatticeTheta_conjugate_self : ∀ σ i, X.IntertwinesGalois σ (ψ i) (ψ i)
  coeffs_eq_zero : ∀ b, X.val_translate b ∈ Submodule.span ℂ (Set.range ψ)

structure importedIsModel {ι : Type} [Fintype ι] (ψ : ι → RealCoordinatePair (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : IsProjectiveLatticeEmbedding f Λ
  mem_iff : ∀ a, periodMap X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (periodMap X.Ω a) = c • fun i => ψ i (16 • a)

end PeriodRepresentation

def UniformizationData.IsAffinePairCover {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g k : ℕ}
    (F : UniformizationData A e g)
    (X : PeriodRepresentation g k (Points4 A (e.comp (algebraMap K AlgebraicClosureRat))) (pointwiseFixingSubgroup2 (e '' K))) :
      Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ periodMap X.Ω a)) ∧
    ∀ σ P, (X.action σ P).toSchemeHom = CategoryTheory.CategoryStruct.comp
      (specMap4 (σ.1 : ℂ →+* ℂ)) P.toSchemeHom

end PeriodLatticeRealization

end

namespace PeriodLatticeRealization

open Height Module

variable {B B' : ℝ} {z w : ℂ}

open StatementData ArithmeticCore.GoodReduction2 in
private theorem log_height_one_le_iff_ht_le {K : Type} [Field K] [NumberField K] {x : K} :
    logHeight₁ x ≤ B * finrank ℚ K ↔ ht x ≤ B :=
  (div_le_iff₀ (by exact_mod_cast finrank_pos)).symm

private theorem compositum_place_compat {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (i : K →+* ℂ)
    (j : L →+* ℂ) :
      ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (φ : K →+* M) (ψ : L →+* M),
      (∀ x, k (φ x) = i x) ∧ ∀ y, k (ψ y) = j y := by
  have := i.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  have := j.toRatAlgHom.equivFieldRange.toLinearEquiv.finiteDimensional
  let M : IntermediateField ℚ ℂ := i.toRatAlgHom.fieldRange ⊔ j.toRatAlgHom.fieldRange
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  exact ⟨M, inferInstance, {}, algebraMap M ℂ,
    i.codRestrict M fun x => (le_sup_left : _ ≤ M) ⟨x, rfl⟩, j.codRestrict M fun y =>
      (le_sup_right : _ ≤ M) ⟨y, rfl⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem IsFiniteInf.exists_jointly_surjective_system (h : IsFiniteInf B z) (h' : IsFiniteInf B' w) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (k : M →+* ℂ) (x y : M), k x = z ∧ k y = w ∧
      logHeight₁ x ≤ B * finrank ℚ M ∧ logHeight₁ y ≤ B' * finrank ℚ M := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  obtain ⟨L, _, _, j, y, rfl, hy⟩ := h'
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := compositum_place_compat i j
  rw [log_height_one_le_iff_ht_le] at hx hy
  exact ⟨M, _, ‹_›, k, φ x, ψ y, hφ x, hψ y,
    log_height_one_le_iff_ht_le.2 ((ArithmeticCore.GoodReduction2.ht_map3 φ x).trans_le hx),
    log_height_one_le_iff_ht_le.2 ((ArithmeticCore.GoodReduction2.ht_map3 ψ y).trans_le hy)⟩

theorem IsFiniteInf.mono (h : IsFiniteInf B z) (hB : B ≤ B') : IsFiniteInf B' z := by
  obtain ⟨K, _, _, i, x, e, hx⟩ := h
  exact ⟨K, _, ‹_›, i, x, e, hx.trans (mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _))⟩

theorem IsFiniteInf.map (h : IsFiniteInf B z) (σ : RingAut ℂ) : IsFiniteInf B (σ z) := by
  obtain ⟨K, _, _, i, x, rfl, hx⟩ := h
  exact ⟨K, _, ‹_›, (σ : ℂ →+* ℂ).comp i, x, rfl, hx⟩

theorem IsFiniteInf.algebraic_over_x_of_curve_generators (h : IsFiniteInf B z) : IsAlgebraic ℚ z := by
  obtain ⟨K, _, _, i, x, rfl, -⟩ := h
  exact (Algebra.IsAlgebraic.isAlgebraic x).algHom i.toRatAlgHom

theorem IsFiniteInf.log_height_one_le_log_height {K : Type} [Field K] [NumberField K] {i : K →+* ℂ} {x : K}
    (h : IsFiniteInf B (i x)) :
    logHeight₁ x ≤ B * finrank ℚ K := by
  obtain ⟨L, _, _, j, y, e, hy⟩ := h
  obtain ⟨M, _, _, k, φ, ψ, hφ, hψ⟩ := compositum_place_compat i j
  have hxy : φ x = ψ y := k.injective (by rw [hφ, hψ, e])
  rw [log_height_one_le_iff_ht_le] at hy ⊢
  rwa [← ArithmeticCore.GoodReduction2.ht_map3 φ, hxy, ArithmeticCore.GoodReduction2.ht_map3]

theorem IsFiniteInf.mul (h : IsFiniteInf B z) (h' : IsFiniteInf B' w) : IsFiniteInf (B + B') (z * w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.exists_jointly_surjective_system h'
  exact ⟨M, _, ‹_›, k, x * y, map_mul k x y, by linarith [logHeight₁_mul_le x y]⟩

theorem IsFiniteInf.add (h : IsFiniteInf B z) (h' : IsFiniteInf B' w) : IsFiniteInf (B + B' + 1) (z + w) := by
  obtain ⟨M, _, _, k, x, y, rfl, rfl, hx, hy⟩ := h.exists_jointly_surjective_system h'
  refine ⟨M, _, ‹_›, k, x + y, map_add k x y, ?_⟩
  have e := logHeight₁_add_le x y
  rw [NumberField.totalWeight_eq_finrank] at e
  have l : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem height_bound_nat_cast (t : ℕ) : IsFiniteInf t t := by
  exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, t, map_natCast _ t,
    log_height_one_le_iff_ht_le.2 (ArithmeticCore.GoodReduction2.ht_natCast_le5 t)⟩

theorem IsFiniteInf.abelianProd {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, IsFiniteInf B (z j)) : IsFiniteInf (d * B) (∏ j, z j) := by
  induction d with
  | zero => exact ⟨ℚ, _, inferInstance, algebraMap ℚ ℂ, 1, by simp, by simp⟩
  | succ d k =>
    rw [Fin.prod_univ_succ]
    exact ((h 0).mul (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

private theorem IsFiniteInf.sum2 {d : ℕ} {z : Fin d → ℂ} (h : ∀ j, IsFiniteInf B (z j)) :
    IsFiniteInf (d * (B + 1)) (∑ j, z j) := by
  induction d with
  | zero => simpa using height_bound_nat_cast 0
  | succ d k =>
    rw [Fin.sum_univ_succ]
    exact ((h 0).add (k fun j => h j.succ)).mono (le_of_eq (by push_cast; ring))

theorem IsFiniteInf.trace {B B' r i : ℕ} {ω z : Fin r → ℂ} (hr : r ≤ B) (hi : i ≤ B) (h : ∀ j,
    IsFiniteInf B (ω j))
    (h' : ∀ j, IsFiniteInf B' (z j)) : IsFiniteInf (power_sum_membership_of_lifts B B') (∑ j, ω j ^ i * z j) := by
  have pos {C : ℕ} : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have term (j : Fin r) : IsFiniteInf (B * B + B') (ω j ^ i * z j) := by
    have p := IsFiniteInf.abelianProd (d := i) fun _ => h j
    rw [Fin.prod_const] at p
    exact (p.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) pos)).mul (h' j)
  refine (IsFiniteInf.sum2 term).mono ?_
  rw [power_sum_membership_of_lifts]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hr) (by positivity)

theorem log_height_le_of_coord_bounds {K ι : Type} [Field K] [NumberField K] [Fintype ι] {i : K →+* ℂ}
    {x : ι → K}
    (h : ∀ l, IsFiniteInf B (i (x l))) : logHeight x ≤ Fintype.card ι * (B * finrank ℚ K) := by
  have join := LocalPoleEquationProperties.log_height_uncurry_le_sum2 (fun l => ![x l, 1]) fun _ => ⟨1, rfl⟩
  refine ((logHeight_comp_le (fun l : ι => (l, (0 : Fin 2))) _).trans join).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun l _ =>
    (logHeight₁_eq_logHeight _).symm.trans_le (h l).log_height_one_le_log_height

end PeriodLatticeRealization

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup
namespace PeriodLatticeRealization

open CategoryTheory

variable {K : AlgebraicIntermediateField2} [NumberField K] {A A' : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g k : ℕ}
    {ι : Type}

section
open Matrix

omit [NumberField K] in
theorem UniformizationData.exists_integral_nonzero_equiv (F : UniformizationData A e g) (F' : UniformizationData A' e g)
    (T : Matrix (Fin g) (Fin g) ℂ) (kernel : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
    ∃ a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, T * F.period = F'.period * a.map ((↑) : ℤ → ℂ) := by
  choose c hc using fun l : symplecticIndex g =>
    (F'.kernel _).1 (kernel _ ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩))
  refine ⟨of fun i l => c l i, ?_⟩
  ext i l
  simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i

theorem IsComplexStructure.projector_eq_one_of_le_neg_radius {P : Matrix (Fin g) (symplecticIndex g) ℂ} {j : Matrix (symplecticIndex g) (symplecticIndex g) ℝ}
    (p : IsComplexStructure P j)
    {c : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} (h : P * c.map ((↑) : ℤ → ℂ) = P) : c = 1 := by
  ext i l
  have := p.2.1 (a₁ := fun i => (c i l : ℝ)) (a₂ := fun i =>
    ((1 : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) i l : ℝ))
    (funext fun r => by
      simpa [mulVec, dotProduct, one_apply, mul_apply, apply_ite] using congrFun₂ h r l)
  exact_mod_cast congrFun this i

omit [NumberField K] in
theorem UniformizationData.is_of_fin_add_order_torsion (F : UniformizationData A e g) (N : ℕ+) (m : symplecticIndex g → ℤ) :
    IsOfFinAddOrder (F.torsion fun i => m i / N) := by
  have inj : Function.Injective (Points4.mapPoints A e rfl : GeometricPoints2 A →+ _) :=
    map_points_injective_of_fields (LevelBounds.toVariety4 A) e rfl
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, N.pos, inj ?_⟩
  rw [map_zero, ← F.torsion.map_nsmul, F.map_torsion, F.kernel]
  exact ⟨m, congrArg _ (funext fun i => by simp [mul_div_cancel₀])⟩

theorem TateIsogenyStatement.isomorphic_of_equivariant_period_equiv (h : TateIsogenyStatement) (F : UniformizationData A e g) (F' : UniformizationData A' e g)
    (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (kernel : ∀ z, F'.exp (T z) = 0 ↔ F.exp z = 0)
    (action : ∀ (s : absoluteFixingGroup2 K) (P : GeometricPoints2 A) (P' : GeometricPoints2 A') z w,
      IsOfFinAddOrder P → Points4.mapPoints A e rfl P = F.exp z →
      Points4.mapPoints A' e rfl P' = F'.exp (T z) →
        Points4.mapPoints A e rfl (s • P) = F.exp w →
        Points4.mapPoints A' e rfl (s • P') = F'.exp (T w)) :
    Isomorphic2 A A' := by
  obtain ⟨a, ha⟩ := F.exists_integral_nonzero_equiv F' (LinearMap.toMatrix' T.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel z).2 hz
  obtain ⟨b, hb⟩ := F'.exists_integral_nonzero_equiv F (LinearMap.toMatrix' T.symm.toLinearMap) fun z hz => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (kernel _).1 ((congrArg F'.exp (T.apply_symm_apply z)).trans hz)
  have unit : IsUnit a := by
    refine IsUnit.of_mul_eq_one_right b (F.periodCompat.projector_eq_one_of_le_neg_radius ?_)
    rw [show (b * a).map ((↑) : ℤ → ℂ) = b.map (↑) * a.map (↑) from Matrix.map_mul
      (f := Int.castRingHom ℂ),
      ← Matrix.mul_assoc, ← hb, Matrix.mul_assoc, ← ha, ← Matrix.mul_assoc,
        ← LinearMap.toMatrix'_comp]
    simp
  have linear := (intertwiner_iff_period_matrix_map F.periodCompat F'.periodCompat).2 ⟨_, ha⟩
  obtain ⟨φ, -, hφ⟩ := F.exists_hom_of_complex_intertwiner F' linear
  have value : ∀ q, Points4.mapPoints A' e rfl (φ (F.torsion q)) = F'.exp
    (T (F.period *ᵥ fun i => (q i : ℂ))) := fun q => by
    have : T (F.period *ᵥ fun i => (q i : ℂ)) =
        LinearMap.toMatrix' T.toLinearMap *ᵥ F.period *ᵥ fun i => (q i : ℂ) :=
          (LinearMap.toMatrix'_mulVec _ _).symm
    rw [hφ, F'.map_torsion, this, mulVec_mulVec, ha, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct]
  have inj : Function.Injective (Points4.mapPoints A' e rfl : GeometricPoints2 A' →+ _) :=
    map_points_injective_of_fields (LevelBounds.toVariety4 A') e rfl
  obtain ⟨f, ψ, hf, -⟩ := (h K A A' e g F F' a linear).2 unit fun s =>
    (UniformizationData.galois_compat_iff_torsion_action hφ hφ s).2 fun N m => by
      choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
        (m i : ZMod N)) i)
      have hs := (F.hGaloisAction s N m n).2 (funext hn).symm
      refine inj ?_
      rw [hs, value]
      exact action s _ _ _ _ (F.is_of_fin_add_order_torsion N m) (F.map_torsion _) (value _)
        (hs ▸ F.map_torsion _)
  exact ⟨f, ψ, hf⟩

end

section
open AlgebraicGeometry

theorem eval_pullback_eq_eval_comp {R : Type} [CommRing R] {X Y : Scheme} (P : Spec (.of R) ⟶ X)
    (f : X ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : evalSection P (f ⁻¹ᵁ U) (f.app U s) = evalSection (P ≫ f) U s := by
  unfold evalSection
  by_cases h : ⊤ ≤ P ⁻¹ᵁ f ⁻¹ᵁ U
  · rw [dite_eq_left h, dite_eq_left (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h), Scheme.Hom.comp_appLE]
    rfl
  · rw [dite_eq_right h, dite_eq_right (show ¬ ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from h)]

variable {F : Type} [Field F] {X Y : Over (Spec (.of F))} (c : importedCharts Y ι) (f : X ≅ Y)

instance : IsIso f.hom.left := ((Over.forget _).mapIso f).isIso_hom

noncomputable def importedCharts.comap2 : importedCharts X ι where
  domain j := f.hom.left ⁻¹ᵁ c.domain j
  ratio j i := f.hom.left.app _ (c.ratio j i)
  affine j := (c.affine j).preimage f.hom.left
  cover := by rw [← Scheme.Hom.preimage_iSup, c.cover, Scheme.Hom.preimage_top]
  ratio_self2 j := by rw [c.ratio_self2, map_one]
  inf_eq i j := by rw [← Scheme.preimage_basicOpen, ← c.inf_eq, Scheme.Hom.preimage_inf]
  ratio_mul R _ P i j l hi hj := by
    rw [eval_pullback_eq_eval_comp, eval_pullback_eq_eval_comp, eval_pullback_eq_eval_comp]
    exact c.ratio_mul R (P ≫ f.hom.left) i j l hi hj
  generate j s := by
    obtain ⟨s, rfl⟩ := (ConcreteCategory.bijective_of_isIso (f.hom.left.app (c.domain j))).2 s
    obtain ⟨p, hp⟩ := c.generate j s
    refine ⟨p, fun R _ e P hP => ?_⟩
    simp only [eval_pullback_eq_eval_comp]
    exact hp R e (P ≫ f.hom) hP

theorem importedCharts.has_chart_coordinates_comap_iff {R : Type} [CommRing R] (P : Spec (.of R) ⟶ X.left) (x : ι →
    R) :
    (c.comap2 f).HasChartCoordinates P x ↔ c.HasChartCoordinates (P ≫ f.hom.left) x := by
  simp only [importedCharts.HasChartCoordinates, importedCharts.comap2, eval_pullback_eq_eval_comp]
  rfl

end

omit [NumberField K] in
theorem HasBoundedProjectivePresentation.of_isomorphic {H : ℕ} {p : K → Prop} (h : HasBoundedProjectivePresentation H p A')
    (i : Isomorphic2 A A') :
    HasBoundedProjectivePresentation H p A := by
  obtain ⟨f, φ, hφ⟩ := i
  obtain ⟨m, hm, d, hd, c, o, S, origin, ho, hS, points⟩ := h
  have mor : ∀ P : GeometricPoints2 A, (φ P).toSchemeHom = P.toSchemeHom ≫ f.hom.left :=
    fun P => congrArg CommaMorphism.left (hφ P)
  refine ⟨m, hm, d, hd, c.comap2 f, o, S, ?_, ho, hS, fun y => Iff.trans ⟨?_, ?_⟩ (points y)⟩
  · rw [c.has_chart_coordinates_comap_iff, ← mor, map_zero]
    exact origin
  · rintro ⟨P, hP⟩
    exact ⟨φ P, mor P ▸ (c.has_chart_coordinates_comap_iff f _ y).1 hP⟩
  · rintro ⟨P, hP⟩
    refine ⟨Additive.ofMul (P.toOverHom ≫ f.inv), (c.has_chart_coordinates_comap_iff f _ y).2 ?_⟩
    have : P.toSchemeHom = ((P.toOverHom ≫ f.inv) ≫ f.hom).left := by
      rw [Category.assoc, f.inv_hom_id, Category.comp_id]
      rfl
    rw [this] at hP
    exact hP

end PeriodLatticeRealization

end

section

open ArithBounds ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup ArithBounds.importedTwoVarietyStatement ArithBounds.ThetaAlgebraization ArithBounds.CoordinateBoundParameters
namespace PeriodLatticeRealization

open CategoryTheory AlgebraicGeometry

variable {K : AlgebraicIntermediateField2} [NumberField K] {A A' : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g k : ℕ}
    {ι : Type}

section
variable [Fintype ι] {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} {X : PeriodRepresentation g k C Γ}
  {ψ : ι → RealCoordinatePair (Fin g) → ℂ} {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

theorem PeriodRepresentation.importedIsModel.tor (h : X.importedIsModel ψ f Λ)
    (hAlgebraic2 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
      ProjectiveLatticeUniformization e Λ f := by
  obtain ⟨P, hP⟩ := X.siegelProof.exists_period_map_equiv
  refine ⟨h.embeds.1, h.embeds.2, h.embeds.4, h.embeds.3, h.embeds.5, fun z n n₀ m => ?_⟩
  obtain ⟨a, rfl⟩ := P.surjective z
  rw [← map_nsmul, hP, h.mem_iff] at m
  obtain ⟨c, -, hc⟩ := h.value a
  choose y hy using fun i => importedTwoVarietyStatement.exists_preimage_of_is_algebraic e
    (hAlgebraic2 i n (16 • a) n₀ (by rw [smul_comm, map_nsmul, m, smul_zero]))
  exact ⟨c, y, hP ▸ hc.trans (congrArg _ (funext fun i => (hy i).symm))⟩

theorem PeriodRepresentation.importedIsModel.quadratic_packing_normal_form (h : X.importedIsModel ψ f Λ) (s : X.InvariantHomogeneousSystem ψ) {σ : Γ} {n : ℕ}
    (n₀ : n ≠ 0) {a a' : RealCoordinatePair (Fin g)}
    (ha : X.map (n • a) = 0) (e : X.action σ (X.map a) = X.map a') :
      thetaConjugate f σ.1 (periodMap X.Ω a) (periodMap X.Ω a') := by
  obtain ⟨P, hP⟩ := X.siegelProof.exists_period_map_equiv
  obtain ⟨b, rfl⟩ : ∃ b, n • b = a :=
    ⟨(n : ℝ)⁻¹ • a, by rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]⟩
  obtain ⟨b', hb⟩ := X.surjective (X.action σ (X.map b))
  obtain ⟨c, -, hc⟩ := h.value (n • b)
  obtain ⟨c', c₀, hc'⟩ := h.value (n • b')
  obtain ⟨d, hd⟩ := (h.embeds.fibre (periodMap X.Ω (n • b')) (periodMap X.Ω a')).2 (by
    rw [← hP, ← map_sub, hP, h.mem_iff, map_sub, ← e, map_nsmul, hb, map_nsmul, map_nsmul,
      sub_self])
  refine ⟨σ.1 c * c'⁻¹ * d, funext fun i => ?_⟩
  rw [mul_smul, ← hd, hc, hc', smul_smul _ c', inv_mul_cancel_right₀ c₀, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul,
    map_mul, ← mul_smul, ← mul_smul, s.isLatticeTheta_conjugate_self σ i n b b' n₀ (by
      rwa [sq, mul_smul]) hb.symm, smul_eq_mul]

theorem PeriodRepresentation.importedIsModel.exists_theta_conjugation (h : X.importedIsModel ψ f Λ) (s : X.InvariantHomogeneousSystem ψ)
    (tor : ProjectiveLatticeUniformization e Λ f) (σ : Γ) :
    ∃ φ, isThetaConjugation (Λ := Λ) f σ.1 φ := by
  obtain ⟨P, hP⟩ := X.siegelProof.exists_period_map_equiv
  obtain ⟨γ, hγ⟩ := exists_aut_relating_embeddings e (σ.1.toRingHom.comp e)
  have pre : ∀ (n : ℕ) a', n • P a' ∈ Λ → ∃ a, X.map (n • a) = 0 ∧
    X.action σ (X.map a) = X.map a' := fun n a' m => by
    obtain ⟨a, ha⟩ := X.surjective (X.action σ⁻¹ (X.map a'))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨a, by rw [map_nsmul, ha, ← map_nsmul, ← map_nsmul, m, map_zero], by
      rw [ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩
  refine LevelBounds.exists_theta_conjugation2 tor (fun x => (hγ x).symm) (fun z n n₀ m =>
    ?_) fun w w' n n₀ m m' => ?_
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', ha⟩ := X.surjective (X.action σ (X.map a))
    rw [← map_nsmul, hP, h.mem_iff] at m
    exact ⟨_, hP ▸ h.quadratic_packing_normal_form s n₀ m ha.symm⟩
  · obtain ⟨a', rfl⟩ := P.surjective w
    obtain ⟨b', rfl⟩ := P.surjective w'
    obtain ⟨a, ha, ha'⟩ := pre n a' m
    obtain ⟨b, hb, hb'⟩ := pre n b' m'
    refine ⟨P a, P b, ?_⟩
    rw [← map_add, ← map_add, hP]
    exact ⟨h.quadratic_packing_normal_form s n₀ ha ha', h.quadratic_packing_normal_form s n₀ hb hb', h.quadratic_packing_normal_form s n₀
      (by rw [smul_add, map_add, ha, hb, add_zero]) (by rw [map_add, map_add, ha', hb', map_add])⟩

end

theorem exists_nearby_uniform_residue [Fintype ι] (frames : AdelicRepresentationExists) (linear : TateIsogenyStatement)
    {F : UniformizationData A e g}
    {X : PeriodRepresentation g k _ _} (cover : F.IsAffinePairCover X) {ψ : ι → RealCoordinatePair (Fin g) →
      ℂ} {f Λ} (s : X.InvariantHomogeneousSystem ψ) (h : X.importedIsModel ψ f Λ)
    (hAlgebraic2 : ∀ i (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (ψ i x)) :
    ∃ (A' : AbelianVariety5 K) (c : importedCharts A'.X ι), Isomorphic2 A A' ∧
      (∀ y : ι → AlgebraicClosureRat, (e ∘ y = fun i => ψ i 0) →
        c.HasChartCoordinates (0 : GeometricPoints2 A').toSchemeHom y) ∧
      ∀ y : ι → AlgebraicClosureRat, (∃ P : GeometricPoints2 A', c.HasChartCoordinates P.toSchemeHom y) ↔ y ≠ 0 ∧ ∃ z,
        ∃ a : ℂ, e ∘ y = a • f z := by
  have tor := h.tor (e := e) hAlgebraic2
  obtain ⟨B, c, u, hu⟩ := tor.exists_charts_of_invariant_system K fun σ hσ =>
    h.exists_theta_conjugation s tor ⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact hσ x hx⟩
  obtain rfl : dimension6 ⟨B.X, B.grp, B.proper, B.integral⟩ = g :=
    (hu.dimension_eq_complex_finrank tor).trans (by simp)
  obtain ⟨F'⟩ := ((frames K).2 ⟨B.X, B.grp, B.proper, B.integral⟩ e).1
  obtain ⟨T, hT⟩ :=
    hu.exists_linear_equiv_from_exp tor (w := F'.exp) ⟨F'.expCompat.1, F'.expCompat.2, F'.expCompat.3, F'.expCompat.4⟩
  obtain ⟨⟨N, N₀, hN⟩, act⟩ := cover
  obtain ⟨P, hP⟩ := X.siegelProof.exists_period_map_equiv
  let L := N.toLinearEquiv' (N.invertibleOfIsUnitDet N₀.isUnit)
  have rep : ∀ z, ∃ a, F.exp z = X.map a ∧ F'.exp (L.symm.trans T.symm.toLinearEquiv z) = u
    (periodMap X.Ω a) := fun z => by
    obtain ⟨z, rfl⟩ := L.surjective z
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP]
    exact ⟨a, (hN a).symm, (hT _).trans (congrArg u (by simp))⟩
  have desc : ∀ (y : ι → AlgebraicClosureRat) z (a : ℂ), a ≠ 0 → e ∘ y = a • f z →
      ∃ Q : AlgebraicPoints2 B, c.HasProjectiveCoords Q.toSchemeHom y ∧ Points2.mapPoints B e rfl Q = u z :=
        fun y z a a₀ hy => by
    obtain ⟨Q, hQ, hQ'⟩ :=
      ProjectiveCoordinateCover.HasProjectiveCoords.exists_factor_of_surjective c (algebraMap K AlgebraicClosureRat) e (P := (u z).toOverHom)
      ((hu.co z).coordinates_iff_unit_smul.2 ⟨Units.mk0 a a₀, hy⟩)
    exact ⟨Q, hQ, Points2.ext hQ'⟩
  refine ⟨⟨B.X, B.grp, B.proper, B.integral⟩, ⟨c.U, c.t, c.hSegment, c.cover, c.one, c.inf, c.mul,
    c.gen⟩,
    linear.isomorphic_of_equivariant_period_equiv F F' (L.symm.trans T.symm.toLinearEquiv) (fun z =>
      ?_) fun γ Q Q' z w fin hQ hQ' hw => ?_,
    fun y hy => ?_, fun y => ⟨fun ⟨Q, hQ⟩ => ?_, fun ⟨y₀, z, a, hy⟩ => ?_⟩⟩
  · obtain ⟨a, ha, ha'⟩ := rep z
    rw [ha, ha', ← h.mem_iff]
    exact SetLike.ext_iff.1 hu.ker _
  · obtain ⟨a, ha, ha'⟩ := rep z
    obtain ⟨b, hb, hb'⟩ := rep w
    obtain ⟨σ, hσ⟩ := exists_complex_aut_lifting_aut e γ.1
    obtain ⟨n, n₀, hn⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 fin
    rw [hb']
    refine (hu.galois_point_iff_theta_conjugate (g := γ) hσ (hQ'.trans ha') _).2 (h.quadratic_packing_normal_form s
      (σ := ⟨σ, by rintro _ ⟨x, hx, rfl⟩; rw [hσ, γ.2 x hx]⟩) n₀.ne'
      (by rw [map_nsmul, ← ha, ← hQ, ← map_nsmul, hn, map_zero]) (Points4.ext ?_))
    rw [act, ← ha, ← hb, ← hQ, ← hw]
    change specMap4 (σ : ℂ →+* ℂ) ≫ specMap4 e ≫ Q.toSchemeHom = specMap4 e ≫ specMap4
      (γ.1 : AlgebraicClosureRat →+* AlgebraicClosureRat) ≫ Q.toSchemeHom
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (specMap4 · ≫ Q.toSchemeHom) (RingHom.ext hσ)
  · obtain ⟨a, a₀, ha⟩ := h.value 0
    rw [← hP, map_zero, smul_zero, ← hy, ← inv_smul_eq_iff₀ a₀] at ha
    obtain ⟨Q, hQ, hQ'⟩ := desc y 0 _ (inv_ne_zero a₀) ha.symm
    obtain rfl : Q = 0 :=
      geometric_point_embedding_injective B e (hQ'.trans ((map_zero u).trans (map_zero _).symm))
    exact hQ
  · obtain ⟨z, hz⟩ := hu.surj (Points2.mapPoints B e rfl Q)
    obtain ⟨a, ha⟩ := (hz ▸ hu.co z).coordinates_iff_unit_smul.1 (ProjectiveCoordinateCover.HasProjectiveCoords.map c e hQ)
    exact ⟨hQ.elim fun j k => Function.ne_iff.2 ⟨j, k.2.1.ne_zero⟩, z, a, ha⟩
  · exact (desc y z a (fun k => y₀ (funext fun i => by
      simpa [k] using congrFun hy i)) hy).imp fun _ k => k.1

end PeriodLatticeRealization

end
