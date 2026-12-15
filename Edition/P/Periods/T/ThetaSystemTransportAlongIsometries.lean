/- Reading edition
States how an arithmetic theta system transfers along a finite family of rational
symplectic isometries compatible with period vectors, producing conjugation-compatible
theta sections on a smaller lattice.
-/

import P.Periods.S.SemilinearGaloisActionOnThetaSections
import P.AdditionalResults.E.ExtendedProjectImportCollection

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Jacobian2 Matrix

variable {g h k : ℕ} {Γ : Subgroup (RingAut ℂ)}

theorem ArithmeticThetaSystem.comap7 (X : ArithmeticThetaSystem g k Γ) {W : Matrix (Fin h) (Fin h) ℂ} (hW : CellAssignment W) {ι : Type} [Fintype ι]
    {φ : ι → RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin g)} (linear : ∀ i, ∃ N : Matrix (Fin g) (Fin h) ℂ, ∀ a,
      remaining_condition X.Ω (withTensor (φ i a)) = N *ᵥ remaining_condition W (withTensor a)) (isometry : ∀ a b, ∑ i, hyPolar (φ i a) (φ i b) = hyPolar a b)
    {L : AddSubgroup (RatCharSpace (Fin h))} {l : ℕ} (l₀ : l ≠ 0) (up : ∀ a ∈ L, ∀ i, l • φ i a ∈ X.lattice) (σ : Γ)
    {u : AddMonoid.End (RatCharSpace (Fin h) ⧸ L)} (hCompat63 : ∀ a a' : RatCharSpace (Fin h), u a = a' → ∀ i,
      X.action σ (l • φ i a : RatCharSpace (Fin g)) = (l • φ i a' : RatCharSpace (Fin g))) :
    (∀ a b, ∃ n ≠ 0, ∀ a' b', HasLabelSymmetry u n a a' → HasLabelSymmetry u n b b' → σ.1 (ex (hyPolar a b : ℚ)) = ex (hyPolar a' b' : ℚ)) ∧
      ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', IsLatticeSection W L (r ^ 2) F ∧ IsLatticeSection W L (r ^ 2) F' ∧ ConjugateOnRationalClasses σ.1 u F F' := by
  have power (f : ι → ℂ) : ex (∑ i, f i) = ∏ i, ex (f i) := by
    rw [ex, Finset.mul_sum, Complex.exp_sum]
    rfl
  have hScaleStep (n : ι → ℕ) (n₀ : ∀ i, n i ≠ 0) (s : ℕ) {a a'} (m : HasLabelSymmetry u ((∏ i, n i) * l) a a') (i) :
      HasLabelSymmetry (X.action σ) (n i) (s • φ i a) (s • φ i a') := by
    have z := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => n₀ i
    refine HasLabelSymmetry.of_dvd3 z (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) ?_
    have e (x) : ((∏ i, n i : ℕ) : ℚ)⁻¹ • s • φ i x = s • l • φ i ((((∏ i, n i) * l : ℕ) : ℚ)⁻¹ • x) := by
      rw [smul_comm, map_smul, ← Nat.cast_smul_eq_nsmul ℚ l, smul_smul (l : ℚ), Nat.cast_mul, _root_.mul_inv_rev,
        mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 l₀)]
    rw [HasLabelSymmetry, e, e, QuotientAddGroup.mk_nsmul, map_nsmul, hCompat63 _ _ m, QuotientAddGroup.mk_nsmul _ _ s]
  refine ⟨fun a b => ?_, ?_⟩
  · choose n n₀ hn using fun i => X.pairing σ (φ i a) (φ i b)
    refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' b' ha hb => ?_⟩
    rw [← isometry, ← isometry a', Rat.cast_sum, Rat.cast_sum, power, power, map_prod]
    exact Finset.prod_congr rfl fun i _ => hn i _ _ (by simpa using hScaleStep n n₀ 1 ha i) (by simpa using hScaleStep n n₀ 1 hb i)
  obtain ⟨r, r₀, F, F₀, F', hF, hF', c⟩ := X.conjugate σ
  obtain ⟨t, ht⟩ := not_forall.1 (mt (eq_zero_of_vanish_on_rational_points X.siegelProof hF.1) F₀)
  obtain ⟨m, m₀, hm⟩ : ∃ m : ℕ, m ≠ 0 ∧ m • t ∈ X.lattice := (RationalLattice.exists_int_matrix_multiple t).elim fun m hm =>
    ⟨k * m, mul_ne_zero X.ne_zero hm.1, mul_smul k m t ▸ X.exponent _ hm.2⟩
  obtain ⟨t', move⟩ := X.exists_labelSymmetry σ (mul_ne_zero two_ne_zero m₀) t
  have hm' : m • t' ∈ X.lattice := by
    have := HasLabelSymmetry.of_dvd3 (mul_ne_zero two_ne_zero m₀) (one_dvd _) move
    simp only [HasLabelSymmetry, Nat.cast_one, inv_one, one_smul] at this
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul] at hm ⊢
    rw [← this, ← map_nsmul, hm, map_zero]
  choose T hT using fun i => exists_continuous_real_extension ((m * l) • φ i)
  choose A hA using linear
  have s (x y) : ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y :=
    denseRange_withTensor.induction_on₂ (p := fun x y => ∑ i, (r ^ 2 : ℕ) * sym (T i x) (T i y) = ((r * (m * l)) ^ 2 : ℕ) * sym x y)
      (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
        simp only [hT, sym_withTensor]
        rw [← isometry, Rat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [ratSymp_eq_bilinear, LinearMap.smul_apply, map_nsmul]
        simp only [nsmul_eq_mul]
        push_cast
        ring) x y
  have form {G x} (hG : IsLatticeSection X.Ω X.lattice (r ^ 2) G) (hx : m • x ∈ X.lattice) :
      IsLatticeSection W L ((r * (m * l)) ^ 2) fun a => ∏ i, translateWitt (r ^ 2 : ℕ) (withTensor x) G (T i a) := by
    have small := IsLatticeSection.val_translate (L := X.lattice.map (nsmulAddMonoidHom m)) (t := x) X.siegelProof
      ⟨hG.1, fun _ ⟨y, hy, e⟩ => e ▸ hG.2 _ (nsmul_mem hy m)⟩ fun _ ⟨y, hy, e⟩ => by
        obtain ⟨z, hz⟩ := LatticeResidues.symplectic_pairing_integral (X.le hx) (X.le hy)
        refine ⟨(r ^ 2 : ℕ) * z, ?_⟩
        simp only [← e, Int.cast_mul, Int.cast_natCast, ← hz, ratSymp_eq_bilinear, nsmulAddMonoidHom_apply, map_nsmul,
          LinearMap.smul_apply]
    refine ⟨IsHolomorphicAtIdentity.abelianProd hW (l := fun _ => (r ^ 2 : ℕ)) (fun _ => X.siegelProof) (fun _ => small.1) (fun i => (T i).toLinearMap)
      (fun i => (m * l) • A i) (fun i x => denseRange_withTensor.induction_on (p := fun x => remaining_condition X.Ω (T i x) =
        ((m * l) • A i) *ᵥ remaining_condition W x) x (isClosed_eq (by unfold remaining_condition hcLe2; fun_prop) (by unfold remaining_condition hcLe2; fun_prop))
          fun a => ?_) s, fun w hw => funext fun x => ?_⟩
    · obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
      rw [hT, smul_mulVec, ← hA, ← hP, ← map_nsmul]
      exact congrArg P (map_nsmul (AddMonoidHom.mk' withTensor withTensor_add) _ _)
    rw [translateWitt, ← Complex.ofReal_mul, ← s, Complex.ofReal_sum, power, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_add, hT, Complex.ofReal_mul]
    exact congrFun (small.2 _ ⟨_, up w hw i, (mul_smul m l _).symm⟩) _
  refine ⟨_, mul_ne_zero r₀ (mul_ne_zero m₀ l₀), _, Function.ne_iff.2 ⟨0, Finset.prod_ne_zero_iff.2 fun i _ =>
    mul_ne_zero (ex_ne_zero2 _) (by rwa [map_zero, zero_add])⟩, _, form hF hm, form hF' hm', fun a => ?_⟩
  choose n n₀ hn using fun i => conjugate_translate_of_section hF' c m₀ hm move ((m * l) • φ i a)
  refine ⟨(∏ i, n i) * l, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => n₀ i) l₀, fun a' ha => ?_⟩
  simp only [map_prod, hT]
  exact Finset.prod_congr rfl fun i _ => hn i _ (hScaleStep n n₀ _ ha i)

end PeriodLatticeRealization
