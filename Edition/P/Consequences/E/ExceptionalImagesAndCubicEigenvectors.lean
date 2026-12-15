/- Reading edition
For primes p ≡ 1 modulo 3 and projective image orders 12, 24 or 60, constructs at most 59
torsion points whose lines cover the specified Galois actions.
-/

module
public import P.Consequences.E.ExceptionalPrimeHeightRadicalReductions

@[expose] public section

namespace ArithmeticResults.TorsionImageBounds

open StatementData IsDedekindDomain NumberField Real Module Matrix WeierstrassCurve
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem galois_action_compose (W : WeierstrassCurve F)
    (σ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    galoisAction W (σ * τ) P = galoisAction W σ (galoisAction W τ P) := by
  change Affine.Point.map _ P = Affine.Point.map _ (Affine.Point.map _ P)
  rw [Affine.Point.map_map]
  rfl

omit [NumberField F] in
theorem galois_action_cube_matrix (W : WeierstrassCurve F) (p : ℕ)
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, galoisAction W τ (e v) = e (g.1 *ᵥ v)) (v : Fin 2 → ZMod p) :
    galoisAction W (τ ^ 3) (e v) = e ((g ^ 3).1 *ᵥ v) := by
  simp only [pow_succ, pow_zero, one_mul, galois_action_compose, hg, Units.val_mul, ← mulVec_mulVec]

theorem matrix_cube_upper_right {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 0 1 = g 0 1 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem matrix_cube_lower_left {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) :
    (g ^ 3) 1 0 = g 1 0 * (g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0) := by
  simp only [pow_succ, pow_zero, one_mul, mul_apply, Fin.sum_univ_two]
  ring

theorem exists_eigenvector_of_cube_diagonal {K : Type} [Field K] (ω : K) (hω : ω ^ 2 + ω + 1 = 0)
    (g : Matrix (Fin 2) (Fin 2) K) (hCubeTopRight : (g ^ 3) 0 1 = 0) (hCubeBottomLeft : (g ^ 3) 1 0 = 0) :
    ∃ v : Fin 2 → K, v ≠ 0 ∧ ∃ c : K, g *ᵥ v = c • v := by
  rw [matrix_cube_upper_right] at hCubeTopRight
  rw [matrix_cube_lower_left] at hCubeBottomLeft
  by_cases hq : g 0 0 ^ 2 + g 0 0 * g 1 1 + g 1 1 ^ 2 + g 0 1 * g 1 0 = 0
  · set c := (g 0 0 + g 1 1) * (1 + ω)
    have hDetZero : (g - c • (1 : Matrix (Fin 2) (Fin 2) K)).det = 0 := by
      rw [det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, one_apply_eq,
        one_apply_ne (by decide : (0 : Fin 2) ≠ 1), one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_eq_mul, mul_one, mul_zero, sub_zero, c]
      linear_combination (-1 : K) * hq + (g 0 0 + g 1 1) ^ 2 * hω
    obtain ⟨v, hWitness, hvNe22⟩ := exists_mulVec_eq_zero_iff.mpr hDetZero
    refine ⟨v, hWitness, c, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hvNe22
    exact hvNe22
  · have hb : g 0 1 = 0 := by
      rcases mul_eq_zero.mp hCubeTopRight with h | h
      · exact h
      · exact absurd h hq
    have hc : g 1 0 = 0 := by
      rcases mul_eq_zero.mp hCubeBottomLeft with h | h
      · exact h
      · exact absurd h hq
    refine ⟨![1, 0], by simp, g 0 0, ?_⟩
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, hb, hc]

theorem exists_root_cyclotomic_three (p : ℕ) [Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3
  refine ⟨(u : ZMod p), ?_⟩
  have h1 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have hNonzero : (u : ZMod p) ≠ 1 := by
    intro h
    have hu1 : u = 1 := Units.ext h
    rw [hu1, orderOf_one] at hu
    norm_num at hu
  have hmul : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hmul with h | h
  · exact absurd (sub_eq_zero.mp h) hNonzero
  · exact h

omit [NumberField F] in
theorem cube_diagonal_of_xRep_fixed (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : GL (Fin 2) (ZMod p))
    (hg : ∀ v, galoisAction W τ (e v) = e (g.1 *ᵥ v))
    (hx : ∀ R : GeometricPoints W, p • R = 0 → (galoisAction W (τ ^ 3) R).xRep = R.xRep) :
    (g.1 ^ 3) 0 1 = 0 ∧ (g.1 ^ 3) 1 0 = 0 := by
  have key : ∀ v, (g ^ 3).1 *ᵥ v = v ∨ (g ^ 3).1 *ᵥ v = -v := by
    intro v
    have hpSmulZero : p • e v = 0 := by
      have hWitness : p • v = 0 := by
        ext i
        simp
      rw [← map_nsmul, hWitness, map_zero]
    have hxv := hx (e v) hpSmulZero
    rw [galois_action_cube_matrix W p e τ g hg v, Affine.Point.xRep_eq_xRep_iff, ← map_neg] at hxv
    rcases hxv with h | h
    · exact Or.inl (he.1 h)
    · exact Or.inr (he.1 h)
  have h1 := key ![0, 1]
  have h2 := key ![1, 0]
  rw [Units.val_pow_eq_pow_val] at h1 h2
  constructor
  · rcases h1 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 0
  · rcases h2 with h | h
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
    · simpa [mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1

def eigenvectorSet {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) : Set (Fin 2 → ZMod p) :=
  {v | v ≠ 0 ∧ ∃ c : ZMod p, A *ᵥ v = c • v}

theorem eigenvectorSet_mul_scalar {p : ℕ} [Fact p.Prime] (A : Matrix (Fin 2) (Fin 2) (ZMod p))
    (μ : ZMod p) (hμ : μ ≠ 0) : eigenvectorSet (A * scalar (Fin 2) μ) = eigenvectorSet A := by
  have hA : ∀ v, (A * scalar (Fin 2) μ) *ᵥ v = μ • (A *ᵥ v) := by
    intro v
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, scalar_apply, mul_apply,
      diagonal_apply] <;> ring
  ext v
  simp only [eigenvectorSet, Set.mem_ofPred_eq, hA]
  constructor
  · rintro ⟨hWitness, c, h⟩
    refine ⟨hWitness, μ⁻¹ * c, ?_⟩
    calc A *ᵥ v = μ⁻¹ • (μ • (A *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hμ, one_smul]
      _ = (μ⁻¹ * c) • v := by rw [h, smul_smul]
  · rintro ⟨hWitness, c, h⟩
    exact ⟨hWitness, μ * c, by rw [h, smul_smul]⟩

noncomputable def chooseEigenvector {p : ℕ} (A : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Fin 2 → ZMod p :=
  if h : (eigenvectorSet A).Nonempty then h.some else 0

theorem chooseEigenvector_mem {p : ℕ} {A : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : (eigenvectorSet A).Nonempty) : chooseEigenvector A ∈ eigenvectorSet A := by
  simp only [chooseEigenvector, h, ↓reduceDIte]
  exact h.some_mem

omit [NumberField F] in
theorem galois_mem_zmultiples_of_eigenvector (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (g : GL (Fin 2) (ZMod p)) (hg : ∀ v, galoisAction W τ (e v) = e (g.1 *ᵥ v))
    (v : Fin 2 → ZMod p) (c : ZMod p) (hWitness : g.1 *ᵥ v = c • v) :
    galoisAction W τ (e v) ∈ AddSubgroup.zmultiples (e v) := by
  rw [hg, hWitness]
  have hc : c • v = c.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [hc, map_nsmul]
  exact (AddSubgroup.zmultiples (e v)).nsmul_mem (AddSubgroup.mem_zmultiples _) _

omit [NumberField F] in
theorem addOrderOf_torsion_basis_apply (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e) (v : Fin 2 → ZMod p)
    (hWitness : v ≠ 0) : addOrderOf (e v) = p := by
  refine addOrderOf_eq_prime ?_ ?_
  · have hpSmulZero : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, hpSmulZero, map_zero]
  · intro h
    apply hWitness
    apply he.1
    rw [h, map_zero]

omit [NumberField F] in
theorem exists_small_cubic_torsion_cover (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp3 : p % 3 = 1) (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (G : Subgroup (GL (Fin 2) (ZMod p)))
    (hG : ∀ σ, ∃ g ∈ G, ∀ v, galoisAction W σ (e v) = e (g.1 *ᵥ v))
    (hidx : (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ)) :
    ∃ s : Finset (GeometricPoints W), s.card ≤ 59 ∧ (∀ T ∈ s, addOrderOf T = p) ∧
      ∀ τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
        (∀ R : GeometricPoints W, p • R = 0 → (galoisAction W (τ ^ 3) R).xRep = R.xRep) →
        (∃ R : GeometricPoints W, p • R = 0 ∧ (galoisAction W τ R).xRep ≠ R.xRep) →
          ∃ T ∈ s, galoisAction W τ T ∈ AddSubgroup.zmultiples T := by
  classical
  obtain ⟨ω, hω⟩ := exists_root_cyclotomic_three p hp3
  set K := (Subgroup.center (GL (Fin 2) (ZMod p))).subgroupOf G with hK
  let : Fintype (↥G ⧸ K) := Fintype.ofFinite _
  have hcard : Fintype.card (↥G ⧸ K) ≤ 60 := by
    rw [← Nat.card_eq_fintype_card]
    have hrel : Nat.card (↥G ⧸ K) = (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G := rfl
    rw [hrel]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hidx
    omega
  set s0 : Finset (GeometricPoints W) :=
    ((Finset.univ.erase (1 : ↥G ⧸ K)).filter
      (fun q => (eigenvectorSet ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty)).image
      (fun q => e (chooseEigenvector ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1)) with hs0
  have hS0Cover : ∀ T ∈ s0, ∃ v ∈ eigenvectorSet (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) , T = e v := by
    intro T hT
    rw [hs0, Finset.mem_image] at hT
    obtain ⟨q, hq, rfl⟩ := hT
    rw [Finset.mem_filter] at hq
    have hm := chooseEigenvector_mem hq.2
    exact ⟨_, ⟨hm.1, 1, by simp⟩, rfl⟩
  set s : Finset (GeometricPoints W) := if s0.Nonempty then s0 else {e ![1, 0]} with hs
  have hEigen : ∀ T ∈ s, ∃ v ∈ eigenvectorSet (1 : Matrix (Fin 2) (Fin 2) (ZMod p)), T = e v := by
    intro T hT
    rw [hs] at hT
    split_ifs at hT with h
    · exact hS0Cover T hT
    · rw [Finset.mem_singleton] at hT
      exact ⟨![1, 0], ⟨by simp, 1, by simp⟩, hT⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [hs]
    split_ifs
    · calc s0.card ≤ _ := Finset.card_image_le
        _ ≤ (Finset.univ.erase (1 : ↥G ⧸ K)).card := Finset.card_filter_le _ _
        _ = Fintype.card (↥G ⧸ K) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        _ ≤ 59 := by omega
    · simp
  · intro T hT
    obtain ⟨v, hWitness, rfl⟩ := hEigen T hT
    exact addOrderOf_torsion_basis_apply W p e he v hWitness.1
  · intro τ hx _
    obtain ⟨g, hgMem, hg⟩ := hG τ
    obtain ⟨hCubeTopRight, hCubeBottomLeft⟩ := cube_diagonal_of_xRep_fixed W p e he τ g hg hx
    obtain ⟨v, hvNe22, c, hvc⟩ := exists_eigenvector_of_cube_diagonal ω hω g.1 hCubeTopRight hCubeBottomLeft
    by_cases hz : g ∈ Subgroup.center (GL (Fin 2) (ZMod p))
    · obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hz
      have hEigenvec : ∀ w, g.1 *ᵥ w = μ • w := by
        intro w
        rw [← hμ]
        ext i
        fin_cases i <;> simp [mulVec, dotProduct, scalar_apply, diagonal_apply]
      have hNonzero : s.Nonempty := by
        rw [hs]
        split_ifs with h
        · exact h
        · exact Finset.singleton_nonempty _
      obtain ⟨T, hT⟩ := hNonzero
      obtain ⟨w, -, rfl⟩ := hEigen T hT
      exact ⟨e w, hT, galois_mem_zmultiples_of_eigenvector W p e τ g hg w μ (hEigenvec w)⟩
    · set g' : ↥G := ⟨g, hgMem⟩
      set q : ↥G ⧸ K := (g' : ↥G ⧸ K)
      have hqNeOne : q ≠ 1 := by
        intro h
        apply hz
        have hmem : g' ∈ K := (QuotientGroup.eq_one_iff g').mp h
        rw [hK, Subgroup.mem_subgroupOf] at hmem
        exact hmem
      obtain ⟨z, hOutEq⟩ := QuotientGroup.mk_out_eq_mul K g'
      have hzCenter : ((z : ↥G) : GL (Fin 2) (ZMod p)) ∈ Subgroup.center (GL (Fin 2) (ZMod p)) := by
        exact Subgroup.mem_subgroupOf.mp z.2
      obtain ⟨μ, hμ⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hzCenter
      have hμ0 : μ ≠ 0 := by
        intro h0
        apply Units.ne_zero ((z : ↥G) : GL (Fin 2) (ZMod p))
        rw [← hμ, h0, map_zero]
      have hEigenEq : eigenvectorSet ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1 = eigenvectorSet g.1 := by
        rw [hOutEq, Subgroup.coe_mul, Units.val_mul, ← hμ]
        exact eigenvectorSet_mul_scalar g.1 μ hμ0
      have hNonzero : (eigenvectorSet ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1).Nonempty := by
        rw [hEigenEq]
        exact ⟨v, hvNe22, c, hvc⟩
      have hMemS0 : e (chooseEigenvector ((q.out : ↥G) : GL (Fin 2) (ZMod p)).1) ∈ s0 := by
        rw [hs0, Finset.mem_image]
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hqNeOne, Finset.mem_univ _⟩, hNonzero⟩, rfl⟩
      have hsn : s = s0 := by
        simp only [hs, show s0.Nonempty from ⟨_, hMemS0⟩, ↓reduceIte]
      have hm := chooseEigenvector_mem hNonzero
      rw [hEigenEq] at hm
      obtain ⟨-, c', hc'⟩ := hm
      refine ⟨_, hsn ▸ hMemS0, ?_⟩
      exact galois_mem_zmultiples_of_eigenvector W p e τ g hg _ c' hc'

end ArithmeticResults.TorsionImageBounds
