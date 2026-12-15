/- Reading edition
Shows normalized torsion products are invariant under changing cyclic generators and
equivariant under Galois action, then derives two base field witnesses.
-/

module
public import P.Consequences.S.SplitCartanThetaAndHeightCriteria

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve

private lemma zmultiples_symm_of_prime_order {G : Type} [AddCommGroup G] {p : ℕ} (hp : p.Prime) {A C : G}
    (hA : addOrderOf A = p) (hC : addOrderOf C = p) (h : A ∈ AddSubgroup.zmultiples C) :
    C ∈ AddSubgroup.zmultiples A := by
  obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp h
  have hm : ¬ (p : ℤ) ∣ m := by
    intro hd
    have h0 : m • C = 0 := by
      rw [← hC] at hd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hd
    rw [h0, addOrderOf_zero] at hA
    exact hp.one_lt.ne hA
  have hcop : IsCoprime (p : ℤ) m :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hm
  obtain ⟨u, v, huv⟩ := hcop
  have hCp : (p : ℤ) • C = 0 := by rw [natCast_zsmul, ← hC, addOrderOf_nsmul_eq_zero]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨v, ?_⟩
  calc v • m • C = (u * p + v * m) • C := by
        rw [add_smul, mul_smul, hCp, smul_zero, zero_add, mul_smul]
    _ = C := by rw [huv, one_smul]

private lemma mem_image_iff_nonzero_zmultiple {G : Type} [AddCommGroup G] [DecidableEq G] {p : ℕ}
    (hp : p.Prime) {P : G} (hP : addOrderOf P = p) (x : G) :
    x ∈ (Finset.Ico 1 p).image (· • P) ↔ x ∈ AddSubgroup.zmultiples P ∧ x ≠ 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    rw [Finset.mem_Ico] at hk
    refine ⟨AddSubgroup.nsmul_mem_zmultiples P k, fun h0 => ?_⟩
    have hd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [hP] at hd
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  · rintro ⟨hx, h0⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have h1 := Int.emod_nonneg m hp0.ne'
    have h2 := Int.emod_lt_of_pos m hp0
    have hCongr3 : ((m % p).toNat : ℕ) • P = m • P := by
      rw [← natCast_zsmul, Int.toNat_of_nonneg h1, ← hP, mod_addOrderOf_zsmul]
    refine Finset.mem_image.mpr ⟨(m % p).toNat, ?_, hCongr3⟩
    rw [Finset.mem_Ico]
    refine ⟨?_, by omega⟩
    by_contra hc
    have hz : (m % p).toNat = 0 := by omega
    rw [hz, zero_smul] at hCongr3
    exact h0 hCongr3.symm

open Classical in
private lemma cyclic_product_eq_of_generator {K : Type} [Field K] (W : WeierstrassCurve K) {p : ℕ}
    (hp : p.Prime) {P Q : W.toAffine.Point} (hP : addOrderOf P = p) (hQ : addOrderOf Q = p)
    (h : Q ∈ AddSubgroup.zmultiples P) : normalizedTorsionProduct W p Q = normalizedTorsionProduct W p P := by
  classical
  have hFirstMoment : AddSubgroup.zmultiples Q = AddSubgroup.zmultiples P :=
    le_antisymm (AddSubgroup.zmultiples_le_of_mem h)
      (AddSubgroup.zmultiples_le_of_mem (zmultiples_symm_of_prime_order hp hQ hP h))
  have himage : (Finset.Ico 1 p).image (· • Q) = (Finset.Ico 1 p).image (· • P) := by
    ext x
    rw [mem_image_iff_nonzero_zmultiple hp hQ, mem_image_iff_nonzero_zmultiple hp hP, hFirstMoment]
  have hinj : ∀ R : W.toAffine.Point, addOrderOf R = p →
      Set.InjOn (· • R) (Finset.Ico 1 p : Set ℕ) := by
    intro R hR k hk l hl hCeil
    rw [Finset.coe_Ico, Set.mem_Ico] at hk hl
    exact nsmul_injOn_Iio_addOrderOf (x := R) (by rw [hR]; exact hk.2) (by rw [hR]; exact hl.2) hCeil
  unfold normalizedTorsionProduct
  congr 2
  rw [← Finset.prod_image (f := fun R => importedTwoCubic W (R.xRep 0)) (hinj Q hQ),
    ← Finset.prod_image (f := fun R => importedTwoCubic W (R.xRep 0)) (hinj P hP), himage]

variable {F : Type} [Field F]

open Classical in
private lemma xRep_galoisAction2 (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    (galoisAction W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero => exact (map_one σ).symm
  | some h => simp [galoisAction, Affine.Point.map_some]

private lemma galois_two_cubic_eval (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (x : AlgebraicClosure F) :
    σ (importedTwoCubic (W.baseChange (AlgebraicClosure F)) x) =
      importedTwoCubic (W.baseChange (AlgebraicClosure F)) (σ x) := by
  simp [importedTwoCubic, WeierstrassCurve.baseChange, map_ofNat]

private lemma galois_discriminant_fixed (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    σ (W.baseChange (AlgebraicClosure F)).Δ = (W.baseChange (AlgebraicClosure F)).Δ := by
  simp [WeierstrassCurve.baseChange]

open Classical in
private lemma galois_cyclic_torsion_product (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (p : ℕ) (P : GeometricPoints W) :
    σ (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p P) =
      normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (galoisAction W σ P) := by
  unfold normalizedTorsionProduct
  rw [map_div₀, map_pow, map_pow, map_prod, galois_discriminant_fixed]
  congr 2
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [galois_two_cubic_eval, ← xRep_galoisAction2, map_nsmul]

open Classical in
private lemma galoisAction_injective (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) : Function.Injective (galoisAction W σ) :=
  Affine.Point.map_injective _

open Classical in
theorem torsion_product_pair_descent : TorsionProductSymmetricDescent := by
  intro F _ _ W p T _ hp _ hT
  obtain ⟨hValEq, hT1, hRewrite2⟩ := hT
  have key : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (normalizedTorsionProduct _ p (T 0) + normalizedTorsionProduct _ p (T 1)) =
          normalizedTorsionProduct _ p (T 0) + normalizedTorsionProduct _ p (T 1) ∧
        σ (normalizedTorsionProduct _ p (T 0) * normalizedTorsionProduct _ p (T 1)) =
          normalizedTorsionProduct _ p (T 0) * normalizedTorsionProduct _ p (T 1) := by
    intro σ
    obtain ⟨hInvJNonneg, hj0⟩ := hRewrite2 σ 0
    obtain ⟨hFirstCond, hj1⟩ := hRewrite2 σ 1
    have hOrderBound4 : ∀ i, addOrderOf (galoisAction W σ (T i)) = p := fun i => by
      rw [addOrderOf_injective (galoisAction W σ) (galoisAction_injective W σ), hValEq]
    have h0 : σ (normalizedTorsionProduct _ p (T 0)) = normalizedTorsionProduct _ p (T hInvJNonneg) := by
      rw [galois_cyclic_torsion_product]
      exact cyclic_product_eq_of_generator _ hp (hValEq hInvJNonneg) (hOrderBound4 0) hj0
    have h1 : σ (normalizedTorsionProduct _ p (T 1)) = normalizedTorsionProduct _ p (T hFirstCond) := by
      rw [galois_cyclic_torsion_product]
      exact cyclic_product_eq_of_generator _ hp (hValEq hFirstCond) (hOrderBound4 1) hj1
    have hNonzero : hInvJNonneg ≠ hFirstCond := by
      rintro rfl
      apply hT1
      have hA := zmultiples_symm_of_prime_order hp (hOrderBound4 0) (hValEq hInvJNonneg) hj0
      have hB : galoisAction W σ (T 1) ∈ AddSubgroup.zmultiples (galoisAction W σ (T 0)) :=
        AddSubgroup.zmultiples_le_of_mem hA hj1
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp hB
      rw [← map_zsmul] at hm
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, galoisAction_injective W σ hm⟩
    have hcases : (hInvJNonneg = 0 ∧ hFirstCond = 1) ∨ (hInvJNonneg = 1 ∧ hFirstCond = 0) := by
      fin_cases hInvJNonneg <;> fin_cases hFirstCond <;> simp_all
    rw [map_add, map_mul, h0, h1]
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, mul_comm _ _⟩
  obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).1
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun σ => (key σ).2
  exact ⟨x, y, hx, hy⟩

end ArithmeticResults
