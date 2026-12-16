/- Reading edition
Extends finite reduction covers to congruence levels and transfers projective field degree
estimates from levels divisible by three to level three.
-/

import P.SpecialPoints.Z.ZilberPinkSpecialClosureStatements
import P.PureShimura.P.PartnerSubalgebraMembership
import P.PureShimura.I.InverseGaloisMatchingProperties

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.F.LevelReduction
open PureShimura2 PureShimura2.L PureShimura2.Datum2 Matrix Module IntermediateField
open Siegel2 (NonzeroScalarProportional)
open LinearGroup.CoordinateAgreement (ratio_eq_of_proportional2)

theorem integralChangeOfBasis_smul {D : Datum2} {P s : IntGL D.n} {c : ℝ} {y} (a : IsAut2 D.L D.y₀ s) (h : D.IntegralChangeOfBasis P c y) : D.IntegralChangeOfBasis (s * P) c (act2 s y) := by
  have e : (hgZero2 ℝ s)ᵀ * D.twistedKillingForm (act2 s y) * hgZero2 ℝ s = D.twistedKillingForm y := by
    have : ad D.L ℝ (act2 s y) * hgZero2 ℝ s = hgZero2 ℝ s * ad D.L ℝ y := (cast_matrix_intertwines_ad a y).symm
    rw [twistedKillingForm, twistedKillingForm, mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (hgZero2 ℝ s), add_mul, smul_mul_assoc, sq, mul_assoc (ad _ _ _), this,
      ← mul_assoc (ad _ _ _), this, mul_assoc (hgZero2 ℝ s), ← mul_smul_comm, one_mul, ← mul_one_add, ← mul_assoc, cast_matrix_preserves_killing a, sq]
  refine ⟨a.2.le ⟨y, h.1, rfl⟩, h.2.imp fun χ k => ?_⟩
  rw [← e] at k
  change Siegel2.LaurentPoly c ((hgZero2 ℝ (s * P))ᵀ * _ * hgZero2 ℝ (s * P)) χ
  rw [cast_integral_matrix_mul, transpose_mul]
  simpa only [mul_assoc] using k
open Classical in
theorem reduction_cover_of_coset_reps (lv : PureShimura2.F.CanonicalHeights2) {D : Datum2} {M M' : ℕ} {PP T : Finset (IntGL D.n)} {c : ℝ} (h : fundamentalDomainReach D M' PP c)
    (t : ∀ γ ∈ D.level2 M', ∃ s ∈ T, s * γ ∈ D.level2 M) : fundamentalDomainReach D M (Finset.image₂ (· * ·) T PP) c := fun y m => by
  obtain ⟨γ, a, P, b, r⟩ := h y m
  obtain ⟨s, u, v⟩ := t γ a
  have := mul_mem (LinearGroup.roundedWeight_le_scaled (one_dvd _) v) (inv_mem (LinearGroup.roundedWeight_le_scaled (one_dvd _) a))
  rw [mul_inv_cancel_right] at this
  exact ⟨_, v, _, Finset.mem_image₂_of_mem u b, PrimeFiltrationFamily.arithmeticAction_mul_apply s γ y ▸ integralChangeOfBasis_smul (((lv D 1).1 s).1 this).1 r⟩
theorem exists_level_reduction_cover (lv : PureShimura2.F.CanonicalHeights2) (red : AdaptedPolynomialBasis) (idx : HasLocalProductExpansion.ComponentBoundsTransfer) : FundamentalDomainCoverExists := fun D M M0 => by
  classical
  obtain ⟨c, PP, c0, h⟩ := red D
  have := ((idx D).1 M M0).2
  have := Fintype.ofFinite (D.level2 1 ⧸ (D.level2 M).subgroupOf (D.level2 1))
  exact ⟨c, _, c0, reduction_cover_of_coset_reps lv (T := Finset.univ.image fun q : D.level2 1 ⧸ (D.level2 M).subgroupOf (D.level2 1) => q.out⁻¹.1) h fun γ a =>
    let δ : D.level2 1 := ⟨γ, LinearGroup.roundedWeight_le_scaled (one_dvd _) a⟩
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk δ)),
      (Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := (D.level2 M).subgroupOf (D.level2 1)) δ))) :)⟩⟩

theorem projective_degree_iff_ratios_in_field {κ : Type} {d : ℕ} {x : κ → ℂ} : Siegel2.F.BoundedAlgebraicDegree ⊥ d x ↔
    ∃ k : IntermediateField ℚ ℂ, FiniteDimensional ℚ k ∧ finrank ℚ k ≤ d ∧ ∀ i j, x i / x j ∈ k := by
  have e : ∀ (F : Subfield ℂ) a b, finrank ℚ (F.toIntermediateField (K := ℚ) a) =
      finrank (⊥ : Subfield ℂ) (F.toIntermediateField (K := (⊥ : Subfield ℂ)) b) := fun F a b => Algebra.finrank_eq_of_equiv_equiv
    (.ofBijective (Rat.castHom (⊥ : Subfield ℂ)) ⟨RingHom.injective _, fun x => by
      obtain ⟨q, hq⟩ := (bot_le (a := (Rat.castHom ℂ).fieldRange)) x.2
      exact ⟨q, Subtype.ext (by simpa using hq)⟩⟩) (.refl _) (Subsingleton.elim _ _)
  constructor
  · rintro ⟨L, f, l, h⟩
    have : _ = finrank (⊥ : Subfield ℂ) L := e L.toSubfield (fun q => SubfieldClass.ratCast_mem _ q) L.algebraMap_mem
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.trans_le l, fun i j => h j i⟩
  · rintro ⟨k, f, l, h⟩
    have : finrank ℚ k = _ := e k.toSubfield k.algebraMap_mem fun x => (bot_le (a := k.toSubfield)) x.2
    exact ⟨_, Module.finite_of_finrank_pos (this ▸ Module.finrank_pos), this.symm.trans_le l, fun i j => h j i⟩

theorem level_three_projective_degree_bound (f1 : ThetaMatrixArithmetic.pairedRowProduct) {D : Datum2} (C : D.ThetaFamilyData) {M d : ℕ} (M0 : 0 < M) (hCubeMul : 3 ∣ M) {p} (m : p ∈ D.X) (h : Siegel2.F.BoundedAlgebraicDegree ⊥ d (C.θ M p)) :
    Siegel2.F.BoundedAlgebraicDegree ⊥ (finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ * d) (C.θ 3 p) := by
  obtain ⟨k, f, l, h⟩ := projective_degree_iff_ratios_in_field.1 h
  obtain ⟨B, z⟩ := C.base M M0 hCubeMul
  obtain ⟨B', z'⟩ := C.base 3 three_pos dvd_rfl
  have := adjoin.finiteDimensional z.isIntegral
  have := adjoin.finiteDimensional z'.isIntegral
  obtain ⟨k', f', -, l', h'⟩ := f1 (ℚ⟮C.ζ M⟯ ⊔ ℚ⟮C.ζ 3⟯ ⊔ k) _ (fun i : _ × _ => C.θ 3 p i.1 / C.θ 3 p i.2) {_} fun σ s => by
    obtain ⟨e1, e2⟩ := C.ex M σ M0 hCubeMul (s _ (SetLike.le_def.1 (le_sup_of_le_left le_sup_left) (mem_adjoin_simple_self _ _)))
    obtain ⟨y, u, a, b⟩ := e1 p m
    obtain ⟨-, m', t, t0, e⟩ := e2 p y u a b
    obtain ⟨j, hThetaNe⟩ := Function.ne_iff.1 (B.model.ne p m)
    replace hThetaNe : C.θ M p j ≠ 0 := hThetaNe
    obtain ⟨γ, g, e'⟩ := (B.sep p m y m').1 ⟨t * (σ (C.θ M p j) / C.θ M p j), mul_ne_zero t0 (div_ne_zero (σ.map_ne_zero_iff.2 hThetaNe) hThetaNe),
      e.trans (funext fun i => by
        rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, div_mul_comm, ← s _ (le_sup_right (b := k) (h i j)),
          ← map_mul, div_mul_cancel₀ _ hThetaNe])⟩
    exact Finset.mem_singleton.2 (funext fun i => (map_div₀ σ _ _).trans ((ratio_eq_of_proportional2 ((C.ex 3 σ three_pos dvd_rfl (s _ (SetLike.le_def.1
      (le_sup_of_le_left le_sup_right) (mem_adjoin_simple_self _ _)))).2 p y u a (C.wf _ _ _ _ a).2.2.1).2.2 i.1 i.2).symm.trans
        (ratio_eq_of_proportional2 ((B'.sep p m y m').2 ⟨γ, LinearGroup.roundedWeight_le_scaled hCubeMul g, e'⟩) i.1 i.2)))
  exact projective_degree_iff_ratios_in_field.2 ⟨k', f', (l'.trans_eq (mul_one _)).trans ((finrank_sup_le _ _).trans (Nat.mul_le_mul (finrank_sup_le _ _) l)),
    fun i j => h' (i, j)⟩

theorem level_bound_of_level_three_bound (f1 : ThetaMatrixArithmetic.pairedRowProduct) (t0 : SpecialClosureSpec) {D : Datum2} (C : D.ThetaFamilyData) {M c k e b : ℕ} (M0 : 0 < M) (hCubeMul : 3 ∣ M)
    (h : ∀ d, ∀ p ∈ D.X, Siegel2.F.BoundedAlgebraicDegree ⊥ d (C.θ 3 p) → ∃ N ≤ c * d ^ k, D.HasSpecialLevel (D.pointSpecialClosure p) N)
    (he : finrank ℚ ℚ⟮C.ζ M⟯ * finrank ℚ ℚ⟮C.ζ 3⟯ ≤ e) (hb : c * e ^ k + k ≤ b) : polyTorsionLevelBound D M (C.θ M) b := fun d p m a => by
  obtain ⟨N, l, x⟩ := h _ p m (level_three_projective_degree_bound f1 C M0 hCubeMul m a)
  obtain ⟨L, f, d0, -⟩ := a
  refine ⟨N, l.trans ?_, (((t0 D M _ _ _ M0 hCubeMul (C.base M M0 hCubeMul).1).2 p m).2.2 N).2
    ((((t0 D 3 _ _ _ three_pos dvd_rfl (C.base 3 three_pos dvd_rfl).1).2 p m).2.2 N).1 x)⟩
  rw [mul_pow, ← mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left c (Nat.pow_le_pow_left he k)).trans (le_of_add_le_left hb))
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le d0) (le_of_add_le_right hb))
theorem assemble_level_degree_bounds (f1 : ThetaMatrixArithmetic.pairedRowProduct) (t0 : SpecialClosureSpec) : sourceTorsionLevel := fun S hS D _ M0 hCubeMul =>
  let ⟨_, _, h⟩ := hS D
  ⟨_, fun _ => level_bound_of_level_three_bound f1 t0 (S.C D) M0 hCubeMul h le_rfl⟩

end PureShimuraBounds2.F.LevelReduction
