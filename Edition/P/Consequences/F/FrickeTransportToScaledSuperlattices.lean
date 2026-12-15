/- Reading edition
Constructs a superlattice of index |u|² times the absolute matrix determinant and
expresses transformed Fricke values using its Weierstrass function.
-/

module
public import P.Consequences.A.AffineMatrixLatticeMultipliers
public import P.Consequences.P.PeriodLatticeRescalingLaws
public import P.Consequences.F.FinitePeriodLatticeCosetRepresentatives
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

noncomputable def latticeFrickeFunction (k : Fin 3) (Λ : PeriodPair) (z : ℂ) : ℂ :=
  match k with
  | 0 => 12 * Λ.g₂ * (216 * Λ.g₃) * Λ.weierstrassP z / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728)
  | 1 => (12 * Λ.g₂) ^ 2 * Λ.weierstrassP z ^ 2 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728)
  | 2 => 216 * Λ.g₃ * Λ.weierstrassP z ^ 3 / (((12 * Λ.g₂) ^ 3 - (216 * Λ.g₃) ^ 2) / 1728)

theorem fricke_eq_lattice_fricke (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) :
    frickeFunction k p v τ = latticeFrickeFunction k (periodPairOf τ) (torsionPoint p v τ) := by
  fin_cases k <;> rfl

private lemma lattice_fricke_add_period (k : Fin 3) (L : PeriodPair) (z : ℂ) {l : ℂ}
    (hl : l ∈ L.lattice) : latticeFrickeFunction k L (z + l) = latticeFrickeFunction k L z := by
  have h := L.weierstrassP_add_coe z ⟨l, hl⟩
  fin_cases k <;> simp only [latticeFrickeFunction] <;> rw [h]

private lemma div_eq_of_common_twelfth_power_factor {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

private lemma lattice_fricke_scale (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (hg₂ : L'.g₂ = c ^ 4 * L.g₂) (hg₃ : L'.g₃ = c ^ 6 * L.g₃)
    (hP : ∀ z, L'.weierstrassP z = c ^ 2 * L.weierstrassP (c * z)) (z : ℂ) :
    latticeFrickeFunction k L' z = latticeFrickeFunction k L (c * z) := by
  fin_cases k <;> simp only [latticeFrickeFunction] <;> rw [hg₂, hg₃, hP] <;>
    exact div_eq_of_common_twelfth_power_factor hc (by ring) (by ring)

private lemma int_lattice_combo_eq_zero {τ : ℍ} {m n : ℤ} (h : (m : ℂ) + n * τ = 0) :
    m = 0 ∧ n = 0 := by
  have hMapAux4 := congrArg Complex.im h
  simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, coe_im,
    coe_re, zero_mul, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at hMapAux4
  have hn : n = 0 := by
    rcases hMapAux4 with h' | h'
    · exact_mod_cast h'
    · exact absurd h' τ.im_pos.ne'
  subst hn
  refine ⟨by simpa using h, rfl⟩

private lemma mem_period_lattice_iff {τ : ℍ} {x : ℂ} :
    x ∈ (periodPairOf τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [periodPairOf]

private lemma automorphy_factor_ne_zero3 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : IsMobiusTransform X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  obtain ⟨hc, hd⟩ := int_lattice_combo_eq_zero (τ := τ₁) (m := X 1 1) (n := X 1 0)
    (by rw [← h]; ring)
  have hDetAux4 := hX.1
  rw [Matrix.det_fin_two, hc, hd] at hDetAux4
  simp at hDetAux4

private lemma det_quotient_eq_first_column3 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : IsMobiusTransform X τ₁ τ₂) : detAutomorphyQuotient X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [detAutomorphyQuotient, div_eq_iff (automorphy_factor_ne_zero3 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma det_quotient_mul_tau3 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ}
    (hX : IsMobiusTransform X τ₁ τ₂) : detAutomorphyQuotient X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [detAutomorphyQuotient, div_mul_eq_mul_div, div_eq_iff (automorphy_factor_ne_zero3 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

private lemma torsion_smul_sub_mul_mem_lattice (p : ℕ) [Fact p.Prime] (u : ℤ) (w : Fin 2 → ZMod p)
    (τ : ℍ) : torsionPoint p ((u : ZMod p) • w) τ - u * torsionPoint p w τ ∈
      (periodPairOf τ).lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  have h : ∀ i, ((u * (w i).val : ℤ) : ZMod p) = ((((u : ZMod p) • w) i).val : ℤ) := fun i ↦ by
    simp
  obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h 0)
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h 1)
  have hk₀' := congrArg (Int.cast : ℤ → ℂ) hk₀
  have hCastK := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' hCastK
  refine mem_period_lattice_iff.2 ⟨k₀, -k₁, ?_⟩
  rw [torsionPoint, torsionPoint, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination -hk₀' + (τ : ℂ) * hCastK

private lemma coset_card_add_one_eq_index {L L' : PeriodPair} {s : Finset ℂ}
    (hs : NonzeroLatticeCosetRepresentatives L L' s) (N : Submodule ℤ (Fin 2 → ℤ)) (φ : (Fin 2 → ℤ) →+ ℂ)
    (hφ : ∀ z, z ∈ L'.lattice ↔ ∃ w, φ w = z) (hN : ∀ w, φ w ∈ L.lattice ↔ w ∈ N) :
    s.card + 1 = Nat.card ((Fin 2 → ℤ) ⧸ N) := by
  obtain ⟨hle, hmem, hinj, hcov⟩ := hs
  set q := QuotientAddGroup.mk' L.lattice.toAddSubgroup
  set ψ := q.comp φ
  have hKer : ψ.ker = N.toAddSubgroup := by
    ext w
    simp only [AddMonoidHom.mem_ker, ψ, AddMonoidHom.comp_apply, q, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq_zero_iff, Submodule.mem_toAddSubgroup]
    exact hN w
  have hrange : (ψ.range : Set (ℂ ⧸ L.lattice.toAddSubgroup)) =
      ((Finset.image q (insert 0 s) : Finset (ℂ ⧸ L.lattice.toAddSubgroup)) :
        Set (ℂ ⧸ L.lattice.toAddSubgroup)) := by
    ext y
    simp only [AddMonoidHom.coe_range, Set.mem_range, Finset.coe_image, Finset.coe_insert,
      Set.mem_image, Set.mem_insert_iff, Finset.mem_coe]
    constructor
    · rintro ⟨w, rfl⟩
      rcases hcov (φ w) ((hφ _).2 ⟨w, rfl⟩) with hL | ⟨t, ht, htBound4⟩
      · refine ⟨0, Or.inl rfl, ?_⟩
        simp only [ψ, q, AddMonoidHom.comp_apply, map_zero, eq_comm (a := (0 : _ ⧸ _)),
          QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact hL
      · refine ⟨t, Or.inr ht, ?_⟩
        simp only [ψ, q, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
        rw [neg_add_eq_sub, Submodule.mem_toAddSubgroup]
        exact htBound4
    · rintro ⟨t, ht | ht, rfl⟩
      · exact ⟨0, by simp [ψ, ht]⟩
      · obtain ⟨w, hw⟩ := (hφ t).1 (hmem t ht).1
        exact ⟨w, by simp [ψ, hw]⟩
  have hInjOn : Set.InjOn q (insert 0 (s : Set ℂ)) := by
    intro a ha b hb hab
    simp only [q, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq, Submodule.mem_toAddSubgroup,
      neg_add_eq_sub] at hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd (by simpa using hab) (hmem b hb).2
    · exact absurd (by simpa using L.lattice.neg_mem hab) (hmem a ha).2
    · exact (hinj b hb a ha hab).symm
  have h0 : (0 : ℂ) ∉ s := fun h ↦ (hmem 0 h).2 L.lattice.zero_mem
  calc s.card + 1 = (insert 0 s).card := (Finset.card_insert_of_notMem h0).symm
    _ = ((insert 0 s).image q).card := (Finset.card_image_of_injOn (by simpa using hInjOn)).symm
    _ = Nat.card ψ.range := by
      rw [← SetLike.coe_sort_coe, hrange, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    _ = Nat.card ((Fin 2 → ℤ) ⧸ ψ.ker) :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv.symm
    _ = Nat.card ((Fin 2 → ℤ) ⧸ N) := by rw [hKer]; rfl

private lemma card_matrix_cokernel_eq_abs_det {A : Matrix (Fin 2) (Fin 2) ℤ} (hA : A.det ≠ 0) :
    Nat.card ((Fin 2 → ℤ) ⧸ LinearMap.range (toLin' A)) = A.det.natAbs := by
  have hinj : Function.Injective (toLin' A) := by
    refine (injective_iff_map_eq_zero _).mpr fun v hWitness ↦ ?_
    rw [toLin'_apply] at hWitness
    have h := congrArg (A.adjugate *ᵥ ·) hWitness
    simp only [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hA
  rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ hinj)]
  have : (LinearMap.range (toLin' A)).subtype ∘ₗ AddMonoidHom.toIntLinearMap
      ((LinearEquiv.ofInjective _ hinj : (Fin 2 → ℤ) ≃ₗ[ℤ] LinearMap.range (toLin' A)) :
        (Fin 2 → ℤ) →+ LinearMap.range (toLin' A)) = toLin' A := by
    ext v : 1
    rfl
  rw [this, LinearMap.det_toLin']

theorem exists_scaled_fricke_superlattice {τ₁ τ₂ : ℍ} {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : IsMobiusTransform X τ₁ τ₂)
    {u : ℤ} (hu : u ≠ 0) (p : ℕ) [Fact p.Prime] :
    ∃ (Λ : PeriodPair) (s : Finset ℂ), NonzeroLatticeCosetRepresentatives (periodPairOf τ₁) Λ s ∧
      s.card + 1 = u.natAbs ^ 2 * X.det.natAbs ∧
      (∀ z, z ∈ Λ.lattice ↔ (u : ℂ) * detAutomorphyQuotient X τ₁ * z ∈ (periodPairOf τ₂).lattice) ∧
      ∀ k v, frickeFunction k p ((u : ZMod p) • (X.map ((↑) : ℤ → ZMod p) *ᵥ v)) τ₂ =
        latticeFrickeFunction k Λ (torsionPoint p v τ₁) := by
  set μ := detAutomorphyQuotient X τ₁
  set c : ℂ := (u : ℂ) * μ with hcEq
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  have hc : c ≠ 0 := mul_ne_zero hu' (det_automorphy_quotient_ne_zero hX)
  obtain ⟨Λ, hΛ, hg₂, hg₃, hP⟩ := exists_rescaled_period_pair (periodPairOf τ₂) hc
  have hle : (periodPairOf τ₁).lattice ≤ Λ.lattice := fun z hz ↦ by
    rw [hΛ, hcEq, mul_assoc, ← zsmul_eq_mul]
    exact zsmul_mem (det_quotient_mem_multipliers hX z hz) u
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps hle
  refine ⟨Λ, s, hs, ?_, hΛ, fun k v ↦ ?_⟩
  · set A : Matrix (Fin 2) (Fin 2) ℤ := u • !![X 0 0, -X 0 1; -X 1 0, X 1 1] with hA
    have hDetAux5 : A.det = u ^ 2 * X.det := by
      rw [hA, det_smul, det_fin_two_of, det_fin_two, Fintype.card_fin]
      ring
    let φ : (Fin 2 → ℤ) →+ ℂ := AddMonoidHom.mk' (fun w ↦ ((w 0 : ℂ) + w 1 * τ₂) / c)
      (fun a b ↦ by simp only [Pi.add_apply, Int.cast_add]; ring)
    have hφ : ∀ z, z ∈ Λ.lattice ↔ ∃ w, φ w = z := fun z ↦ by
      rw [hΛ, mem_period_lattice_iff]
      constructor
      · rintro ⟨m, n, h⟩
        refine ⟨![m, n], ?_⟩
        simp only [φ, AddMonoidHom.mk'_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [div_eq_iff hc, h, mul_comm]
      · rintro ⟨w, rfl⟩
        refine ⟨w 0, w 1, ?_⟩
        simp only [φ, AddMonoidHom.mk'_apply]
        field_simp
    have hN : ∀ w, φ w ∈ (periodPairOf τ₁).lattice ↔ w ∈ LinearMap.range (toLin' A) := fun w ↦ by
      rw [mem_period_lattice_iff, LinearMap.mem_range]
      simp only [φ, AddMonoidHom.mk'_apply, toLin'_apply]
      have e₁ : μ = _ := det_quotient_eq_first_column3 hX
      have e₂ : μ * τ₁ = _ := det_quotient_mul_tau3 hX
      constructor
      · rintro ⟨a, b, h⟩
        rw [eq_div_iff hc] at h
        obtain ⟨h0, h1⟩ := int_lattice_combo_eq_zero (τ := τ₂)
          (m := u * (a * X 0 0 - b * X 0 1) - w 0) (n := u * (-a * X 1 0 + b * X 1 1) - w 1) (by
            push_cast
            linear_combination h - (u * a : ℂ) * e₁ - (u * b : ℂ) * e₂)
        refine ⟨![a, b], funext fun i ↦ ?_⟩
        fin_cases i <;> simp [hA, mulVec, dotProduct, Fin.sum_univ_two] <;> linarith
      · rintro ⟨v, rfl⟩
        refine ⟨v 0, v 1, ?_⟩
        rw [eq_div_iff hc]
        simp [hA, mulVec, dotProduct, Fin.sum_univ_two, hcEq]
        linear_combination ((u * v 0) : ℂ) * e₁ + (u * v 1 : ℂ) * e₂
    rw [coset_card_add_one_eq_index hs _ φ hφ hN, card_matrix_cokernel_eq_abs_det (by
        rw [hDetAux5]; exact mul_ne_zero (pow_ne_zero _ hu) hX.1.ne'), hDetAux5, Int.natAbs_mul,
      Int.natAbs_pow]
  · rw [lattice_fricke_scale k hc hg₂ hg₃ (fun z ↦ (hP z).1), fricke_eq_lattice_fricke]
    set w := X.map ((↑) : ℤ → ZMod p) *ᵥ v
    have hl : c * torsionPoint p v τ₁ - torsionPoint p ((u : ZMod p) • w) τ₂ ∈
        (periodPairOf τ₂).lattice := by
      have h1 := det_quotient_torsion_congr hX p v
      have h2 := torsion_smul_sub_mul_mem_lattice p u w τ₂
      have h3 := sub_mem (zsmul_mem h1 u) h2
      rw [zsmul_eq_mul] at h3
      convert h3 using 1
      rw [hcEq]
      ring
    rw [← lattice_fricke_add_period k _ _ hl]
    congr 1
    ring

end ArithmeticResults.DegreeTheory
