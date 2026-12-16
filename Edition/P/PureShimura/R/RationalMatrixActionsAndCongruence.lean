/- Reading edition
Develops integer and rational matrix casts, denominators and congruences, together with
closure properties of admissible basis changes and congruence subgroup actions on the
domain. It also shows proportionality of theta vectors and constructs commensurator coset
representatives.
-/

import P.PureShimura.T.ThetaHeightBoundStatementInterfaces
import P.PureShimura.I.InverseGaloisMatchingProperties
import P.PureShimura.L.LieDomainTransportUnderIsomorphism

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.Z.logT
open Matrix PureShimura2.Datum2 PureShimura2.H PureShimura2.L PureShimura2.LinearGroup
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (embed2)
variable {n M q : ℕ} {D : Datum2} {α β δ S : SquareMatrix D.n ℚ} {γ : IntGL D.n} {x y : Vec2 D.n ℝ}

abbrev height_mul2 (n : ℕ) : SquareMatrix n ℤ →+* SquareMatrix n ℚ := (Int.castRingHom ℚ).mapMatrix
abbrev intMatrixSubring (n : ℕ) : Subring (SquareMatrix n ℚ) := (height_mul2 n).range
theorem intCast_injective3 : Function.Injective (height_mul2 n) := Matrix.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
theorem congr_iff_exists_integral_diff {A B : SquareMatrix n ℤ} : sameValueAt M A B ↔ ∃ S ∈ intMatrixSubring n, height_mul2 n A = height_mul2 n B + M • S := by
  refine ⟨fun h => ?_, fun ⟨_, ⟨S, s⟩, e⟩ i j => ?_⟩
  · choose S hS using h
    have : A = B + M • of S := Matrix.ext fun i j => (eq_add_of_sub_eq' (hS i j)).trans (congrArg _ (nsmul_eq_mul _ _).symm)
    exact ⟨_, ⟨of S, rfl⟩, by rw [this, map_add, map_nsmul]⟩
  · obtain rfl : A = B + M • S := intCast_injective3 (by rw [e, map_add, map_nsmul, s])
    exact ⟨S i j, by rw [add_sub_cancel_left]; exact nsmul_eq_mul _ _⟩
theorem smul_mem_integral_of_den_dvd {A : SquareMatrix n ℚ} (h : ∀ i j, (A i j).den ∣ q) : q • A ∈ intMatrixSubring n := by
  choose c hc using h
  refine ⟨of fun i j => (A i j).num * c i j, Matrix.ext fun i j => ?_⟩
  change (((A i j).num * c i j : ℤ) : ℚ) = q • A i j
  rw [nsmul_eq_mul, hc i j]
  push_cast
  rw [← Rat.den_mul_eq_num]; ring
theorem den_dvd_of_smul_mem_integral {A : SquareMatrix n ℚ} (p : 0 < q) (h : q • A ∈ intMatrixSubring n) (i j) : (A i j).den ∣ q := by
  obtain ⟨B, e⟩ := h
  have : A i j = Rat.divInt (B i j) q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (Nat.cast_ne_zero.2 p.ne'), mul_comm, ← nsmul_eq_mul]
    exact (congrFun₂ e i j).symm
  rw [this]
  exact Int.natCast_dvd_natCast.1 (Rat.den_dvd _ _)
theorem eq_of_nat_smul_eq {A B : SquareMatrix n ℚ} (p : 0 < q) (h : q • A = q • B) : A = B :=
  (evaluation_eq_and_mem_of_height_bounds p).1 (by rwa [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul])
theorem isUnit_det_of_basisChange (h : D.EquivariantBasisChanges D α) : IsUnit α.det := Ne.isUnit fun z =>
  ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 (basis_change_bijective_surjective h).1.2)).ne_zero
    (((Rat.castHom ℝ).map_det _).symm.trans (by rw [z, map_zero]))
theorem basisChange_of_unit_det (u : IsUnit α.det) (h : harm D.L α) (m : ∀ y ∈ D.X, realMatrix α *ᵥ y ∈ D.X) : D.EquivariantBasisChanges D α :=
  ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 u)).trans (Fintype.card_fin _), rfl, h, m⟩
theorem action_mul4 (α β : SquareMatrix D.n ℚ) (y : Vec2 D.n ℝ) : modularAction D (α * β) y = modularAction D α (modularAction D β y) :=
  (congrArg (· *ᵥ y) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec _ _ _).symm
theorem modularAction_one2 (y : Vec2 D.n ℝ) : modularAction D 1 y = y := (congrArg (· *ᵥ y) realMatrix_one).trans (one_mulVec y)
theorem realMatrix_evalPolynomial_eq_cast (γ : IntGL D.n) : realMatrix (castMap2 γ) = hgZero2 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem actOn_intCast_eq_arithmeticAction (γ : IntGL D.n) (y : Vec2 D.n ℝ) : modularAction D (castMap2 γ) y = act2 γ y := congrArg (· *ᵥ y) (realMatrix_evalPolynomial_eq_cast γ)
theorem mapsTo2 (h : D.EquivariantBasisChanges D α) (m : y ∈ D.X) : modularAction D α y ∈ D.X := h.2.2.2 y m
theorem basisChange_one : D.EquivariantBasisChanges D 1 := basisChange_of_unit_det (by simp) (fun x => by simp) fun y m => Set.mem_of_eq_of_mem (modularAction_one2 y) m
theorem basisChange_mul (h : D.EquivariantBasisChanges D α) (h' : D.EquivariantBasisChanges D β) : D.EquivariantBasisChanges D (α * β) :=
  basisChange_of_unit_det (by rw [det_mul]; exact (isUnit_det_of_basisChange h).mul (isUnit_det_of_basisChange h')) (harm.mul h.2.2.1 h'.2.2.1) fun y m => by
    change modularAction D _ y ∈ _
    rw [action_mul4]; exact mapsTo2 h (mapsTo2 h' m)
theorem basisChange_inv (h : D.EquivariantBasisChanges D α) : D.EquivariantBasisChanges D α⁻¹ :=
  basisChange_of_unit_det (isUnit_nonsing_inv_det _ (isUnit_det_of_basisChange h)) (harm.inv2 h.2.2.1 (mul_nonsing_inv _ (isUnit_det_of_basisChange h))) fun y m => by
    obtain ⟨z, a, rfl⟩ := (basis_change_bijective_surjective h).2 m
    change modularAction D _ (modularAction D α z) ∈ _
    rwa [← action_mul4, nonsing_inv_mul _ (isUnit_det_of_basisChange h), modularAction_one2]
theorem transpose_killing_conj_eq (h : D.EquivariantBasisChanges D α) : αᵀ * killingMatrix2 D.L ℚ * α = killingMatrix2 D.L ℚ := harm.killingMatrix2 h.2.2.1 (mul_nonsing_inv _ (isUnit_det_of_basisChange h))
theorem exists_mem_congruence_eq_one_add_smul (h : D.EquivariantBasisChanges D δ) (s : S ∈ intMatrixSubring D.n) (e : δ = 1 + M • S) : ∃ γ ∈ D.level2 M, castMap2 γ = δ := by
  obtain ⟨B, rfl⟩ : δ ∈ intMatrixSubring D.n := by rw [e]; exact add_mem (one_mem _) (nsmul_mem s _)
  have k := congrArg det (transpose_killing_conj_eq h)
  rw [det_mul, det_mul, det_transpose, mul_right_comm, mul_eq_right₀ (killing_det_ne_zero D.mem), ← RingHom.map_det, ← map_mul] at k
  have k' : B.det * B.det = 1 := Int.cast_injective (α := ℚ) (k.trans Int.cast_one.symm)
  obtain ⟨γ, rfl⟩ := (isUnit_iff_isUnit_det B).2 ⟨⟨_, _, k', k'⟩, rfl⟩
  have mp : ∀ y : Vec2 D.n ℤ, height_mul2 _ (ad D.L ℤ y) = ad D.L ℚ (matrixCentralizer y) := fun y =>
    Matrix.ext fun _ _ => by simp [ad, matrixCentralizer, Matrix.sum_apply, -zsmul_eq_mul]
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => intCast_injective3 ?_, ?_⟩, congr_iff_exists_integral_diff.2 ⟨S, s, by rwa [map_one]⟩⟩, rfl⟩
  · rw [map_mul, map_mul, mp, mp, int_cast_mulVec_rat]
    exact h.2.2.1 _
  · rw [← funext (actOn_intCast_eq_arithmeticAction γ)]
    exact (Set.image_subset_iff.2 h.2.2.2).antisymm (basis_change_bijective_surjective h).2
theorem basisChange_of_mem_congruence (h : γ ∈ D.level2 M) : D.EquivariantBasisChanges D (castMap2 γ) := (canonical_heights_holds3 D M).2 γ (((canonical_heights_holds3 D M).1 γ).1 h).1
theorem congr_one_of_mem_congruence (h : γ ∈ D.level2 M) : sameValueAt M γ.1 1 := (((canonical_heights_holds3 D M).1 γ).1 h).2
theorem mem_congruence_of_congr {N : ℕ} (h : γ ∈ D.level2 N) (c : sameValueAt M γ.1 1) : γ ∈ D.level2 M :=
  Subgroup.subset_closure ⟨(((canonical_heights_holds3 D N).1 γ).1 h).1, c⟩
theorem action_mem_domain2 (h : γ ∈ D.level2 M) (m : y ∈ D.X) : act2 γ y ∈ D.X := actOn_intCast_eq_arithmeticAction γ y ▸ mapsTo2 (basisChange_of_mem_congruence h) m
theorem exists_integral_of_congr_one {A : SquareMatrix n ℤ} (h : sameValueAt M A 1) : ∃ S ∈ intMatrixSubring n, height_mul2 n A = 1 + M • S := by simpa only [map_one] using congr_iff_exists_integral_diff.1 h
theorem exists_integral_conjugate (h : D.EquivariantBasisChanges D α) (a : q • α ∈ intMatrixSubring D.n) (a' : q • α⁻¹ ∈ intMatrixSubring D.n) (d : 3 * q ^ 2 ∣ M) {A : SquareMatrix D.n ℤ} (c : sameValueAt M A 1) :
    ∃ S ∈ intMatrixSubring D.n, α * height_mul2 _ A * α⁻¹ = 1 + 3 • S := by
  obtain ⟨S, s, e⟩ := exists_integral_of_congr_one c
  obtain ⟨k, rfl⟩ := d
  refine ⟨_, nsmul_mem (mul_mem (mul_mem a s) a') k, ?_⟩
  rw [e, mul_add, add_mul, mul_one, mul_nonsing_inv _ (isUnit_det_of_basisChange h)]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 2
  ring

theorem boundedMeasurable_holds : stabilizes := fun D q q0 => by
  obtain ⟨d, A, -, d0, hA, -⟩ := exists_common_denominator_matrix (killingMatrix2 D.L ℚ)⁻¹ (killingMatrix2 D.L ℚ)⁻¹
  have hDQPos := Nat.mul_pos d0 q0
  have hScaledPairMem : ∀ α, HasBoundedDenominator D q α → (d * q) • α ∈ intMatrixSubring D.n ∧ (d * q) • α⁻¹ ∈ intMatrixSubring D.n := fun α h => by
    obtain ⟨B, e⟩ := smul_mem_integral_of_den_dvd h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (smul_mem_integral_of_den_dvd h.2) d, A * Bᵀ * killingMatrix2 D.L ℤ, ?_⟩
    rw [map_mul, map_mul, show height_mul2 _ A = d • (killingMatrix2 D.L ℚ)⁻¹ from hA.trans (Nat.cast_smul_eq_nsmul _ _ _),
      show height_mul2 _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show height_mul2 _ (killingMatrix2 D.L ℤ) = killingMatrix2 D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (killingMatrix2 D.L ℚ)⁻¹ * αᵀ * killingMatrix2 D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, transpose_killing_conj_eq h.1, nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : HasBoundedDenominator D q 1 := ⟨basisChange_one, den_dvd_of_smul_mem_integral q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at hDQPos hScaledPairMem
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (hScaledPairMem α h).1
  choose r r1 r2 using fun t : SquareMatrix D.n (ZMod (3 * Q ^ 2)) => show ∃ β, HasBoundedDenominator D q β ∧ ∀ α, HasBoundedDenominator D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, HasBoundedDenominator D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  obtain ⟨a, ⟨e⟩⟩ := Finite.exists_equiv_fin (SquareMatrix D.n (ZMod (3 * Q ^ 2)))
  have hConsCondition : ∀ i, HasBoundedDenominator D q ((Fin.cons 1 (r ∘ e.symm) : Fin (a + 1) → SquareMatrix D.n ℚ) i) := Fin.cases o fun i => r1 _
  refine ⟨a, 3 * Q ^ 2, Fin.cons 1 (r ∘ e.symm), by positivity, rfl, fun M M0 m => ⟨M0, ⟨Q, m, fun i =>
    ⟨⟨(hConsCondition i).1, den_dvd_of_smul_mem_integral hDQPos (hScaledPairMem _ (hConsCondition i)).1⟩, basisChange_inv (hConsCondition i).1, den_dvd_of_smul_mem_integral hDQPos (hScaledPairMem _ (hConsCondition i)).2⟩⟩, fun i γ g => ?_⟩, fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := exists_integral_conjugate (hConsCondition i).1 (hScaledPairMem _ (hConsCondition i)).1 (hScaledPairMem _ (hConsCondition i)).2 m (congr_one_of_mem_congruence g)
    obtain ⟨δ, b1, b2⟩ := exists_mem_congruence_eq_one_add_smul (basisChange_mul (basisChange_mul (hConsCondition i).1 (basisChange_of_mem_congruence g)) (basisChange_inv (hConsCondition i).1)) s c
    exact ⟨δ, b1, by rw [b2, nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange (hConsCondition i).1)]⟩
  · obtain ⟨S, s, c⟩ := congr_iff_exists_integral_diff.1 (congr_iff_reduce_eq2.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, Function.comp_apply, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := eq_of_nat_smul_eq hDQPos (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, b1, b2⟩ := exists_mem_congruence_eq_one_add_smul (M := 3) (basisChange_mul h.1 (basisChange_inv b.1)) (mul_mem s (hScaledPairMem β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (isUnit_det_of_basisChange b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    exact ⟨δ, b1, by rw [b2, nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange b.1)]⟩

theorem ratio_eq_of_proportional2 {κ : Type} {u v : κ → ℂ} (h : NonzeroScalarProportional u v) (a b : κ) : v b / v a = u b / u a := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem ne_zero_iff_of_proportional3 {κ : Type} {u v : κ → ℂ} (h : NonzeroScalarProportional u v) (a : κ) : v a ≠ 0 ↔ u a ≠ 0 := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_ne_zero_iff_left s0
theorem proportional_of_div_eq {κ : Type} {u v : κ → ℂ} {a : κ} (u0 : u a ≠ 0) (v0 : v a ≠ 0) (h : ∀ b, v b / v a = u b / u a) : NonzeroScalarProportional u v :=
  ⟨v a / u a, div_ne_zero v0 u0, funext fun b => ((div_eq_iff v0).1 (h b)).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)⟩
theorem theta_proportional_under_congruence {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯} (h : D.Base M θ 𝒯) (g : γ ∈ D.level2 M) (m : y ∈ D.X) :
    NonzeroScalarProportional (θ y) (θ (act2 γ y)) := (h.sep _ m _ (action_mem_domain2 g m)).2 ⟨γ, g, rfl⟩
theorem residue_zero_iff_exists_nsmul {a : ℕ} {𝒜 : Fin a → SquareMatrix D.n ℚ} (h : GradingRep M 𝒜) : 3 ∣ M := h.2.1.elim fun _ k => (dvd_mul_right _ _).trans k.1
theorem first_index_card_le_two_pow_T (C : D.ThetaFamilyData) : D.Base 3 (C.θ 3) (C.𝒯 3) := (C.base 3 three_pos dvd_rfl).1

theorem is_galois_of_algebraic_alg_closed (hk : ProjectiveHeightLaws) (pc : hasSizeBound) : GaloisActionOnDomainPoints := by
  rintro D C M a 𝒜 σ x x' u L hLProp hLAux m c c₀ (j | ⟨i, s, t⟩)
  · exact (map_div₀ σ _ _).trans (ratio_eq_of_proportional2 ((C.ex M σ L.1 (residue_zero_iff_exists_nsmul L) hLAux).2 _ _ _ m c).2.2 c₀ j).symm
  obtain ⟨M0, ⟨q, ⟨k, hM⟩, hq⟩, -⟩ := L
  obtain ⟨⟨I, a1⟩, I', a2⟩ := hq i
  change σ (C.θ 3 (modularAction D (𝒜 i) x) t / C.θ 3 (modularAction D (𝒜 i) x) s) = C.θ 3 (modularAction D (𝒜 i) x') t / C.θ 3 (modularAction D (𝒜 i) x') s
  generalize 𝒜 i = α at I I' a1 a2
  have w := C.wf _ _ _ _ m
  obtain ⟨z, v, m', c'⟩ := (C.ex 3 σ three_pos dvd_rfl hLProp).1 _ (mapsTo2 I w.1)
  obtain ⟨β, J, ⟨d, A, B, d0, hA, hB, l⟩, rfl, -⟩ := hk D D (correspondenceOfDatum C) (correspondenceOfDatum C) σ α x x' z u v (pc D D C C) I m m'
  obtain ⟨u', -, e⟩ := C.inv _ _ _ _ m
  have hDMPos := Nat.mul_pos d0 M0
  have c1 : sameValueAt M (u' (d * M)) 1 := by
    have := sameValueAt_mul2 (congr_refl2 (A := u' (d * M))) (sameValueAt_trans (sameValueAt_symm (w.2.2.2.1 _ _ hDMPos (dvd_mul_left M d))) c)
    rw [mul_one] at this
    exact sameValueAt_trans (sameValueAt_symm this) (sameValueAt_of_dvd (dvd_mul_left _ _) (e _ hDMPos))
  obtain ⟨S, s1, e1⟩ := exists_integral_conjugate I (smul_mem_integral_of_den_dvd a1) (smul_mem_integral_of_den_dvd a2) ⟨k, hM⟩ c1
  obtain ⟨V, s2, e2⟩ := exists_integral_of_congr_one (sameValueAt_trans (sameValueAt_symm ((C.wf _ _ _ _ m').2.2.2.1 3 _ hDMPos
    (((dvd_mul_right _ _).trans ⟨k, hM⟩).mul_left d))) c')
  obtain ⟨R', hRPrimeProp, hRPrimeSpec⟩ := exists_integral_of_congr_one (congr_one_mul_comm (e _ hDMPos))
  obtain ⟨R, hRProp, hRSpec⟩ := congr_iff_exists_integral_diff.1 (l _ hDMPos)
  have hB' : height_mul2 _ B = d • β := hB.trans (Nat.cast_smul_eq_nsmul _ _ _)
  rw [map_mul] at hRPrimeSpec
  rw [map_mul, map_mul, show height_mul2 _ A = d • α from hA.trans (Nat.cast_smul_eq_nsmul _ _ _), hB', mul_smul_comm,
    smul_mul_assoc, mul_smul, ← smul_add] at hRSpec
  have hBetaDecomp : β = height_mul2 _ (v (d * M)) * α * height_mul2 _ (u' (d * M)) - M • (R * height_mul2 _ (u' (d * M)) + height_mul2 _ B * R') := by
    rw [eq_of_nat_smul_eq d0 hRSpec, add_mul, mul_assoc β, hRPrimeSpec, hB', mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨δ, b1, b2⟩ := exists_mem_congruence_eq_one_add_smul (M := 3) (basisChange_mul J I') (sub_mem (add_mem s2 (mul_mem ⟨v (d * M), rfl⟩ s1)) (nsmul_mem (mul_mem
      (add_mem (mul_mem hRProp ⟨u' (d * M), rfl⟩) (mul_mem ⟨B, rfl⟩ hRPrimeProp)) (smul_mem_integral_of_den_dvd a2)) (q * k))) (by
    refine (congrArg (· * α⁻¹) hBetaDecomp).trans ?_
    generalize R * height_mul2 _ (u' (d * M)) + height_mul2 _ B * R' = W
    beta_reduce
    rw [sub_mul, mul_assoc _ α, mul_assoc _ (α * _), e1, mul_add, mul_one]
    simp only [smul_mul_assoc, mul_smul_comm]
    generalize height_mul2 _ (v (d * M)) * S = W'
    rw [e2, hM]
    module)
  have p := theta_proportional_under_congruence (first_index_card_le_two_pow_T C) b1 (mapsTo2 I w.2.1)
  rw [← actOn_intCast_eq_arithmeticAction, b2, ← action_mul4, nonsing_inv_mul_cancel_right _ _ (isUnit_det_of_basisChange I)] at p
  exact (map_div₀ σ _ _).trans ((ratio_eq_of_proportional2 ((C.ex 3 σ three_pos dvd_rfl hLProp).2 _ _ _ m' c').2.2 s t).symm.trans (ratio_eq_of_proportional2 p s t))

end PureShimura2.Z.logT
