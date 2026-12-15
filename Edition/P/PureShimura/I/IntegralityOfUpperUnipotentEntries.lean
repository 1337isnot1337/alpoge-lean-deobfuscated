/- Reading edition
Proves integrality of upper unipotent entries by strong induction on coweight height using
integral Cartan elements, then combines torus commutation and coweight conjugation to
obtain a twisted centralizer denominator bound.
-/

import P.PureShimura.L.LeviDecompositionAndUniformizerCosets
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

theorem height_strong_induction (ν : Fin l → ℤ) {P : Fin n → Prop} (h : ∀ a, (∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → P s) → P a) (a) : P a := by
  by_contra f
  obtain ⟨b, p, q⟩ := Set.exists_min_image {a | ¬P a} (fun a => H.wt a ⬝ᵥ ν) (Set.toFinite _) ⟨a, f⟩
  exact p (h b fun s r => by_contra fun z => r.not_ge (q s z))
theorem mul_apply_mem_of_triangular (hY : g ∈ TaggedSlotIndex H R (affineLineGrading Λ ν 0)) (e : ∀ a b, g a b ∈ A) {a b} (h : ∀ s, H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν → g' s b ∈ A) :
    (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]
  refine sum_mem fun s _ => ?_
  by_cases f : H.wt s ⬝ᵥ ν < H.wt a ⬝ᵥ ν
  · exact mul_mem (e _ _) (h s f)
  · rw [hY a s fun z => f (by have := z.2; rw [sub_dotProduct] at this; omega), zero_mul]; exact zero_mem _
theorem one_entry_mem2 (a b) : (1 : SquareMatrix n R) a b ∈ A := by rw [one_apply]; split_ifs; exacts [one_mem _, zero_mem _]
theorem upper_entry_mem_of_not_mem_grading (γ : TaggedIndex H R) (h : g ∈ Upper H Λ ⊤ ν) {a b} (f : H.wt a - H.wt b ∉ affineLineGrading Λ ν 0) : g a b ∈ A := by
  rw [sub_eq_zero.1 (show g a b - (1 : SquareMatrix n R) a b = 0 from ((mem_upper_iff_homogeneous γ).1 h).2 a b f)]; exact one_entry_mem2 a b
theorem ad_entry_mem {y : Vec2 n R} (h : ∀ i, y i ∈ A) (a b) : ad H.L R y a b ∈ A := by
  rw [PureShimura2.ad, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (h i) (intCast_mem A _)
theorem ad_map_ringHom {R' : Type} [CommRing R'] (φ : R →+* R') (y : Vec2 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' fun i => φ (y i) := by
  ext a b; simp [PureShimura2.ad, Matrix.sum_apply]
theorem degree_single11 (k) : degree4 H (Pi.single k (1 : R)) = diagonal fun a => (H.wt a k : R) := by simp [degree4]
theorem exists_cartan_diag_ad (γ : TaggedIndex H R) (k) : ∃ z : Vec2 n R, (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, hz⟩ := γ.tripleUltrafilter (ad_degree_commutator (Pi.single k 1))
  exact ⟨z, fun i e => γ.apply_eq_zero_of_ad_mem (S := {0}) (y := z) (hz ▸ degree_mem_weightZero _) e, by rw [← hz, degree_single11]⟩
theorem exists_integral_cartan_diag_ad (γ' : TaggedIndex H A) (k) :
    ∃ z : Vec2 n R, (∀ i, z i ∈ A) ∧ (∀ i, H.wt i ≠ 0 → z i = 0) ∧ ad H.L R z = diagonal fun a => (H.wt a k : R) := by
  obtain ⟨z, hOneLeZ2, hz⟩ := exists_cartan_diag_ad γ' k
  refine ⟨fun i => A.subtype (z i), fun i => (z i).2, fun i e => congrArg Subtype.val (hOneLeZ2 i e), ?_⟩
  rw [← ad_map_ringHom, hz, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  simp only [map_intCast]
theorem AdmissibleRing.upper_entry_mem_of_zero_col (γ' : AdmissibleRing H A) (hu : g ∈ Upper H Λ ⊤ ν) (h : ∀ a b, H.wt b = 0 → g a b ∈ A) (a b) : g a b ∈ A := by
  have γ := (γ'.map A.subtype).toTaggedIndex
  obtain ⟨p, q⟩ := (mem_upper_iff_homogeneous γ).1 hu
  refine height_strong_induction (H := H) ν (P := fun a => g a b ∈ A) (fun a ih => ?_) a
  by_cases f : H.wt a - H.wt b = 0
  · exact upper_entry_mem_of_not_mem_grading γ hu fun z => ne_zero_of_mem_level z f
  obtain ⟨k, hk⟩ := Function.ne_iff.1 f
  obtain ⟨r, r1, r2⟩ := exists_right_inv_of_isUnit (γ'.sep a b k hk)
  obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero, hz⟩ := exists_integral_cartan_diag_ad γ'.toTaggedIndex k
  have hMulVecSum : ∀ i, ((g - 1) *ᵥ z) i = ∑ s, (g - 1) i s * z s := fun _ => rfl
  have theta_mem_projective_cone : ∀ i, H.wt i ∉ affineLineGrading Λ ν 0 → ((g - 1) *ᵥ z) i = 0 := fun i e => by
    rw [hMulVecSum]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [q i s (by rwa [c, sub_zero]), zero_mul]
    · rw [dvd_of_hat_eq_zero s c, mul_zero]
  have y2 : ∀ i, ((g - 1) *ᵥ z) i ∈ A := fun i => by
    rw [hMulVecSum]
    refine sum_mem fun s _ => ?_
    by_cases c : H.wt s = 0
    · rw [Matrix.sub_apply]; exact mul_mem (sub_mem (h i s c) (one_entry_mem2 i s)) (hOneLeZ2 s)
    · rw [dvd_of_hat_eq_zero s c, mul_zero]; exact zero_mem _
  have y := mul_apply_mem_of_triangular (ad_mem_graded_of_support theta_mem_projective_cone) (ad_entry_mem y2) ih
  rw [sub_mulVec, one_mulVec, ad_sub, sub_mul, ← p, hz, Matrix.sub_apply, mul_diagonal, diagonal_mul] at y
  rw [SubringClass.coe_intCast, Int.cast_sub] at r2
  convert neg_mem (mul_mem r1 y) using 1
  linear_combination (-g a b) * r2
theorem torus_commute (h : g ∈ T H A) (h' : g' ∈ T H A) : g * g' = g' * g := by
  obtain ⟨u, -, rfl⟩ := mem_torus_iff.1 h
  obtain ⟨v, -, rfl⟩ := mem_torus_iff.1 h'
  rw [torusElement_mul, torusElement_mul, mul_comm]
theorem AdmissibleRing.conj_tensorPow_mem (γ' : AdmissibleRing H A) {δ : Rˣ} (hd : δ.1 ∈ A) {e : Fin l → Rˣ} (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ A, b * (torusElement2 H e i i - 1) = δ)
    (hg : g ∈ Upper H Λ ⊤ ν) (hz : g' ∈ Upper H Λ A ν) (f : torusElement2 H e * g = g' * g * torusElement2 H e) : H.scale2 ν δ * g * H.scale2 (-ν) δ ∈ Upper H Λ A ν := by
  have γ := (γ'.map A.subtype).toTaggedIndex
  obtain ⟨v, v1, v2⟩ := torus_mul_unipotent_eq (torusElt_mem_torus2 ν δ) hg
  have pi := tensorPow_mul_neg (H := H) ν δ
  rw [v2, mul_assoc, pi, mul_one]
  have q := ((mem_upper_iff_homogeneous γ).1 (upper_mem_top hz)).2
  obtain ⟨Y, theta_mem_projective_cone, y2, hTensorIntertwines⟩ : ∃ Y ∈ TaggedSlotIndex H R (affineLineGrading Λ ν 0), (∀ a b, Y a b ∈ A) ∧ H.scale2 ν δ * g' = (1 + δ.1 • Y) * H.scale2 ν δ := by
    refine ⟨of fun a b => (δ ^ ((H.wt a - H.wt b) ⬝ᵥ ν - 1)).1 * (g' - 1) a b, fun a b c => by rw [of_apply, q a b c, mul_zero],
      fun a b => ?_, ?_⟩
    · rw [of_apply]
      by_cases c : H.wt a - H.wt b ∈ affineLineGrading Λ ν 0
      · exact mul_mem (uniformizer_zpow_mem hd (by have := c.2; omega)) (sub_mem (G_entries_mem γ'.two (upper_le_G hz) a b) (one_entry_mem2 a b))
      · rw [q a b c, mul_zero]; exact zero_mem _
    · rw [add_mul, one_mul, ← sub_eq_iff_eq_add', ← mul_sub_one]
      ext a b
      rw [WeightedLieData.scale2, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply, smul_eq_mul,
        show H.wt a ⬝ᵥ ν = 1 + ((H.wt a - H.wt b) ⬝ᵥ ν - 1) + H.wt b ⬝ᵥ ν by rw [sub_dotProduct]; ring, _root_.zpow_add, _root_.zpow_add,
        _root_.zpow_one, Units.val_mul, Units.val_mul]
      ring
  have c := torus_commute (torusElt_mem_torus2 (H := H) ν δ) (torusElement_mem_torus e)
  have k : torusElement2 H e * v = (1 + δ.1 • Y) * v * torusElement2 H e := by
    rw [← mul_one (torusElement2 H e * v), ← pi, ← mul_assoc, mul_assoc _ v, ← v2, ← mul_assoc, ← c, mul_assoc _ _ g, f, ← mul_assoc, ← mul_assoc,
      hTensorIntertwines, mul_assoc _ _ g, v2, ← mul_assoc, mul_assoc _ _ (torusElement2 H e), c, ← mul_assoc, mul_assoc _ (H.scale2 ν δ), pi, mul_one]
  refine upper_mem_of_entries_mem γ γ'.toTaggedIndex v1 (γ'.upper_entry_mem_of_zero_col v1 fun a b hb => height_strong_induction (H := H) ν (P := fun a => v a b ∈ A) (fun a ih => ?_) a)
  by_cases s : H.wt a - H.wt b ∈ affineLineGrading Λ ν 0
  · rw [hb, sub_zero] at s
    obtain ⟨r, r1, r2⟩ := h a (ne_zero_of_mem_level s) s.1
    have := partitionEntropy k a b
    rw [torusElement2, diagonal_apply_eq] at r2
    rw [torusElement2, diagonal_mul, mul_diagonal, hb, selectCoordinateBlock_zero, Units.val_one, mul_one, add_mul, one_mul, smul_mul_assoc, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] at this
    convert mul_mem r1 (mul_apply_mem_of_triangular theta_mem_projective_cone y2 ih) using 1
    exact δ.isUnit.mul_left_cancel (by linear_combination r * this - v a b * r2)
  · exact upper_entry_mem_of_not_mem_grading γ v1 s

theorem twisted_centralizer_denominator_bound : TwistedCentralizerDenominatorBound := fun n l H σ => by
  obtain ⟨c, hc⟩ := exists_factorial_threshold σ
  obtain ⟨c1, h1⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  refine ⟨c + c1 + 1, by omega, fun Λ K _ O ok d hd η hη h g hg k hk f => ?_⟩
  have γ' := hc _ (by omega) _ ok.scaleParameter
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  by_cases d0 : d = 0
  · exact ⟨1, one_mem _, fun i j => by simp [d0]⟩
  obtain ⟨δ, rfl⟩ := isUnit_iff_ne_zero.2 d0
  obtain ⟨u, a1, t, a2, kFactor, a3, rfl⟩ := γ'.exists_decomp4 (ones_coweight_regular σ) hg
  obtain ⟨t', hInvTMem, hInvTMulT⟩ := T_le_units a2
  obtain ⟨u1, hNewUMem, hInvTMulU⟩ := torus_mul_unipotent_eq hInvTMem a1
  obtain ⟨v, hVMem, hVRelation⟩ := exists_inv_mem γ hNewUMem
  obtain ⟨k', hKPrimeMem, hKPrimeRelation⟩ := G_le_units γ a3
  obtain ⟨conjugatedU, c2, hConjugationEq⟩ := torus_mul_unipotent_eq hη hNewUMem
  have e1 : t' * (u * t * kFactor) = u1 * kFactor := by rw [← mul_assoc, ← mul_assoc, hInvTMulU, mul_assoc u1, mul_eq_one_comm.1 hInvTMulT, mul_one]
  have e2 : v * conjugatedU * η = kFactor * k * k' := by
    rw [mul_assoc, ← hConjugationEq, ← mul_one u1, ← hKPrimeRelation, ← mul_assoc u1, ← e1, ← mul_assoc η, ← mul_assoc η, torus_commute hη hInvTMem, mul_assoc t', f,
      ← mul_assoc t', e1, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 hVRelation, one_mul]
  obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := exists_inv_mem γ (γ'.upper_torus_integral_split (mul_mem hVMem c2) hη (e2 ▸ G_entries_mem γ'.two (mul_mem (mul_mem a3 hk) hKPrimeMem))).1
  obtain ⟨e, -, rfl⟩ := mem_torus_iff.1 hη
  have p1 := γ'.conj_tensorPow_mem hd h hVMem hOneLeZ2 (by
    rw [← mul_one (z * v * _), ← hVRelation, ← mul_assoc, mul_assoc _ _ u1, hConjugationEq, ← mul_assoc, mul_assoc z, mul_eq_one_comm.1 dvd_of_hat_eq_zero, one_mul])
  obtain ⟨v', p2, hVPrimeRelation⟩ := exists_inv_mem γ p1
  have pi := tensorPow_mul_neg (H := H) 1 δ
  have hTensorProductEq : H.scale2 1 δ * t' * (u * t * kFactor) = v' * H.scale2 1 δ * kFactor := by
    rw [mul_assoc, e1, ← mul_assoc, ← one_mul (H.scale2 1 δ * u1), ← mul_eq_one_comm.1 hVPrimeRelation, mul_assoc v', mul_assoc _ (H.scale2 (-1) δ),
      ← mul_assoc (H.scale2 (-1) δ), mul_eq_one_comm.1 pi, one_mul, mul_assoc _ v, mul_eq_one_comm.1 hVRelation, mul_one]
  have q : ∀ {A B : SquareMatrix n K} (ν), (∀ a, (H.wt a ⬝ᵥ ν).natAbs ≤ c1) → A ∈ G H Λ O.toSubring → B ∈ G H Λ O.toSubring → ∀ i j,
      δ.1 ^ (c + c1 + 1) * (A * H.scale2 ν δ * B) i j ∈ O := fun ν r a b i j => by
    have := mul_apply_mem (mul_apply_mem (G_entries_mem γ'.two a) (g' := δ.1 ^ (c + c1 + 1) • H.scale2 ν δ) fun s t => by
      rw [Matrix.smul_apply, WeightedLieData.scale2, diagonal_apply, smul_eq_mul]
      split_ifs
      · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← _root_.zpow_natCast, ← _root_.zpow_add]
        exact uniformizer_zpow_mem hd (by have := r s; omega)
      · rw [mul_zero]; exact zero_mem _) (G_entries_mem γ'.two b) i j
    rwa [mul_smul_comm, smul_mul_assoc] at this
  refine ⟨_, mul_mem (torusElt_mem_torus2 1 δ) hInvTMem, fun i j => ?_⟩
  rw [hTensorProductEq, inv_eq_right_inv (mul_inv_pair (mul_inv_pair (mul_eq_one_comm.1 hVPrimeRelation) pi) hKPrimeRelation), ← mul_assoc k']
  exact ⟨q 1 h1 (upper_le_G p2) a3 i j, q (-1) (fun a => by rw [dotProduct_neg, Int.natAbs_neg]; exact h1 a) hKPrimeMem (upper_le_G p1) i j⟩

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
