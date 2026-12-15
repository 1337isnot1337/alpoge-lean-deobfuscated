/- Reading edition
Shows integral ring endomorphisms of Noetherian domains are injective and that
Frobenius-type relations give integrality, toward proving surjectivity of
Frobenius-twisted maps on algebraic groups.
-/

import P.PureShimura.E.EffectiveArithmeticInputStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E
open Matrix

namespace FrobeniusTwistIntegrality
theorem ker_eq_bot_of_integral_endo {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] (φ : A →+* A) (h : φ.IsIntegral) :
    RingHom.ker φ = ⊥ := by
  have h1 : ∀ n, (φ ^ n).IsIntegral := fun n => by
    induction n with
    | zero => exact RingHom.isIntegral_of_surjective _ Function.surjective_id
    | succ n ih => rw [pow_succ']; exact ih.trans _ _ h
  have h2 : ∀ n, RingHom.ker (φ ^ (n + 1)) = (RingHom.ker φ).comap (φ ^ n) := fun n => by rw [pow_succ']; rfl
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.2 (inferInstance : IsNoetherian A A)
    ⟨fun n => RingHom.ker (φ ^ n), monotone_nat_of_le_succ fun n => (h2 n).symm ▸ Ideal.comap_mono (f := φ ^ n) bot_le⟩
  refine eq_bot_iff.2 fun x hx => by_contra fun h0 => ?_
  obtain ⟨P, hMulBound6, BinaryPolynomial2⟩ := h1 n x
  exact (Ideal.comap_lt_comap_of_root_mem_sdiff (f := φ ^ n) (I := ⊥) bot_le ⟨hx, h0⟩
    (haveI := Ideal.Quotient.nontrivial_iff.2 (Ideal.comap_ne_top (φ ^ n) bot_ne_top); (hMulBound6.map _).ne_zero) BinaryPolynomial2).ne
    ((hn (n + 1) n.le_succ).trans (h2 n))
theorem exists_point_of_maximal {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A] (Q : Ideal A)
    (hQ : Q.IsMaximal) : ∃ χ : A →ₐ[k] k, ∀ a, χ a = 0 ↔ a ∈ Q := by
  letI := Ideal.Quotient.field Q
  haveI := finite_of_finite_type_of_isJacobsonRing k (A ⧸ Q)
  let e := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ Q)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k Q), fun a => (map_eq_zero_iff _ e.symm.injective).trans
    Ideal.Quotient.eq_zero_iff_mem⟩
theorem isIntegralElem_of_frobenius_relation {A ι : Type} [CommRing A] [IsDomain A] [Fintype ι] (φ : A →+* A) {p : ℕ} (hp : 2 ≤ p) (x : ι → A)
    (c : ι → ι → A) (h : ∀ i, x i ^ p = ∑ j, x j * φ (c j i)) (i : ι) : φ.IsIntegralElem (x i) := by
  let f := algebraMap A (FractionRing A)
  have h1 : f (x i) ∈ (integralClosure (Subring.closure (Set.range (f.comp φ))) (FractionRing A)).toSubring := by
    rw [← iInf_valuationSubring_superset]
    refine Subring.mem_iInf.2 fun V => (V.1.valuation_le_one_iff _).1 ?_
    obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun j => V.1.valuation (f (x j))) ⟨i, Finset.mem_univ i⟩
    refine (hm i (Finset.mem_univ i)).trans (not_lt.1 fun e => (pow_lt_pow_right₀ e hp).not_ge ?_)
    rw [← map_pow, ← map_pow, h, map_sum, pow_one]
    refine V.1.valuation.map_sum_le fun j hj => ?_
    rw [map_mul, map_mul]
    exact (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 (V.2 ⟨_, rfl⟩))).trans (hm j hj)
  rw [← RingHom.coe_range, Subring.closure_eq] at h1
  obtain ⟨P, hMulBound6, BinaryPolynomial2⟩ := h1
  obtain ⟨P', e1, -, e2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := (f.comp φ).rangeRestrict)
    ((Polynomial.mem_lifts P).2 (Polynomial.map_surjective _ (f.comp φ).rangeRestrict_surjective P)) hMulBound6
  refine ⟨P', e2, IsFractionRing.injective A (FractionRing A) ?_⟩
  rw [Polynomial.hom_eval₂, map_zero, ← BinaryPolynomial2, ← e1, Polynomial.eval₂_map]
  rfl
end FrobeniusTwistIntegrality

open MvPolynomial FrobeniusTwistIntegrality in
theorem frobeniusTwistedSurjectivity_bound : FrobeniusTwistedSurjectivity := by
  intro k _ _ p hp _ n H 𝔭 hPrimeIdeal hH hF a ha
  let π := Ideal.Quotient.mkₐ k 𝔭
  let x : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) k ⧸ 𝔭) := of fun i j => π (X (i, j))
  have ev : ∀ (ψ : MvPolynomial (Fin n × Fin n) k →ₐ[k] k) f, eval (fun i => ψ (X i)) f = ψ f := fun ψ f =>
    DFunLike.congr_fun (aeval_unique ψ).symm f
  have pt : ∀ χ : _ →ₐ[k] k, ∃ g ∈ H, g.1 = x.map χ := fun χ => (hH _).2 fun f hf =>
    (ev (χ.comp π) f).trans ((congrArg χ (Ideal.Quotient.eq_zero_iff_mem.2 hf)).trans (map_zero χ))
  have hd : IsUnit x.det := by_contra fun e => by
    obtain ⟨Q, hQMax3, hQOver⟩ := exists_max_ideal_of_mem_nonunits e
    obtain ⟨χ, hχ⟩ := exists_point_of_maximal (k := k) Q hQMax3
    obtain ⟨g, -, e⟩ := pt χ
    exact g.det_ne_zero (by rw [e]; exact (χ.map_det x).symm.trans ((hχ _).2 hQOver))
  obtain ⟨y, hy⟩ : ∃ y, x.map (· ^ p) = x * y := ⟨_, (mul_nonsing_inv_cancel_left x _ hd).symm⟩
  have hχ : ∀ χ : _ →ₐ[k] k, (x.map χ).map (· ^ p) = x.map χ * y.map χ := fun χ => by
    rw [← Matrix.map_mul, ← hy]
    exact Matrix.ext fun i j => (map_pow χ _ _).symm
  let φ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => y i.1 i.2) fun f hf => by
    refine Ideal.mem_bot.1 ((IsJacobsonRing.out inferInstance Ideal.isRadical_bot).le (Ideal.mem_sInf.2 fun {Q} hQ => ?_))
    obtain ⟨χ, h1⟩ := exists_point_of_maximal (k := k) Q hQ.2
    obtain ⟨g, g1, g2⟩ := pt χ
    obtain ⟨g', hgPrimeMem, hgPrimeSpec⟩ := hF g g1
    have := (hH (y.map χ)).1 ⟨g⁻¹ * g', H.mul_mem (H.inv_mem g1) hgPrimeMem, by
      rw [Units.val_mul, hgPrimeSpec, g2, hχ, ← g2, Units.inv_mul_cancel_left]⟩ f hf
    rw [← h1, ← this, ← AlgHom.comp_apply, ← ev]
    simp only [AlgHom.comp_apply, aeval_X, map_apply]
  have hφ : ∀ i j, φ (x i j) = y i j := fun i j => aeval_X _ (i, j)
  have hi : φ.toRingHom.IsIntegral := fun z => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective k 𝔭 z
    induction f using MvPolynomial.induction_on with
    | C c => exact ((φ.commutes c).trans (π.commutes c).symm) ▸ φ.toRingHom.isIntegralElem_map
    | add f g hf hg => rw [map_add]; exact hf.add _ hg
    | mul_X f i hf =>
      rw [map_mul]
      exact hf.mul _ (isIntegralElem_of_frobenius_relation φ.toRingHom hp.out.two_le (x i.1) x (fun j =>
        (congrFun (congrFun hy i.1) j).trans (mul_apply.trans
          (Finset.sum_congr rfl fun l _ => congrArg (x i.1 l * ·) (hφ l j).symm))) i.2)
  let ψ := Ideal.Quotient.liftₐ 𝔭 (aeval fun i => a.1 i.1 i.2) ((hH _).1 ⟨a, ha, rfl⟩)
  obtain ⟨Q, hQMax3, hQOver⟩ := @Ideal.exists_ideal_over_maximal_of_isIntegral _ _ _ _ φ.toRingHom.toAlgebra
    (@Algebra.IsIntegral.mk _ _ _ _ φ.toRingHom.toAlgebra hi) (RingHom.ker ψ)
    (RingHom.ker_isMaximal_of_surjective ψ fun c => ⟨_, ψ.commutes c⟩) ((ker_eq_bot_of_integral_endo _ hi).le.trans bot_le)
  obtain ⟨χ, h1⟩ := exists_point_of_maximal (k := k) Q hQMax3
  obtain ⟨g, g1, g2⟩ := pt χ
  refine ⟨g, g1, ?_⟩
  rw [g2, hχ]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  have h2 : χ (φ (x i j - algebraMap k _ (a.1 i j))) = 0 := (h1 _).2 (hQOver.ge (RingHom.mem_ker.2 (by
    rw [map_sub, ψ.commutes, show ψ (x i j) = a.1 i j from aeval_X _ (i, j)]
    exact sub_self _)))
  rwa [map_sub, map_sub, hφ, φ.commutes, χ.commutes, sub_eq_zero] at h2

end PureShimura2.E
