/- Reading edition
Proves that two Frobenius pairs in the smaller extension with the same prime ideal have lift
fibres of equal cardinality in the larger Galois extension. The bijection multiplies the
Galois component by a chosen inertia lift at each prime above the shared ideal. Pairs with
different prime ideals are not covered.
-/

module

public import P.Zeta.S.SurjectivityOfInertiaRestriction
public import P.Zeta.F.FrobeniusCongruenceAndInertiaCoset

@[expose] public section

namespace ZetaTheory.LocalFactors.TowerLift

open NumberField IsDedekindDomain

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]

theorem ncard_liftFiber_eq [IsGalois K L] [IsGalois K M]
    (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) {y y' : Ideal (𝓞 L) × Gal(L/K)}
    (hy : y ∈ frobeniusPrimePairs (L := L) v j) (hy' : y' ∈ frobeniusPrimePairs (L := L) v j) (h1 : y.1 = y'.1) :
    (frobPairFiber M v j y).ncard = (frobPairFiber M v j y').ncard := by
  classical
  obtain ⟨hP, -, hFrobCongr⟩ := hy
  obtain ⟨-, -, hGalEq⟩ := hy'
  set i : Gal(L/K) := y.2⁻¹ * y'.2 with hiDef
  have hi : i ∈ y.1.inertia Gal(L/K) := by
    haveI := hP
    exact (frob_congr_iff_inv_mul_mem_inertia hFrobCongr).1 (by rw [h1]; exact hGalEq)
  let ℓ : Ideal (𝓞 M) → Gal(M/K) := fun Q =>
    if hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 then
      haveI := hQ.1
      Classical.choose (exists_inertia_lift_restrictNormal Q i (by rw [hQ.2]; exact hi))
    else 1
  have hℓ : ∀ Q : Ideal (𝓞 M), Q.IsPrime → Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 →
      ℓ Q ∈ Q.inertia Gal(M/K) ∧ restrictGaloisHom L (ℓ Q) = i := by
    intro Q hQp hQComap
    have hQ : Q.IsPrime ∧ Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := ⟨hQp, hQComap⟩
    simp only [ℓ, dif_pos hQ]
    haveI := hQp
    exact Classical.choose_spec (exists_inertia_lift_restrictNormal Q i (by rw [hQ.2]; exact hi))
  apply Set.ncard_congr (fun x _ => (x.1, x.2 * ℓ x.1))
  · rintro ⟨Q, g⟩ ⟨⟨hQp, hQOverV, hg⟩, hres⟩
    have hQComap : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := congrArg Prod.fst hres
    have hgr : restrictGaloisHom L g = y.2 := congrArg Prod.snd hres
    obtain ⟨hInertiaMem, hri⟩ := hℓ Q hQp hQComap
    haveI := hQp
    refine ⟨⟨hQp, hQOverV, ?_⟩, ?_⟩
    · exact (frob_congr_iff_inv_mul_mem_inertia hg).2 (by rwa [inv_mul_cancel_left])
    · refine Prod.ext ?_ ?_
      · exact hQComap.trans h1
      · change restrictGaloisHom L (g * ℓ Q) = y'.2
        rw [map_mul, hgr, hri, hiDef, mul_inv_cancel_left]
  · rintro ⟨Q, g⟩ ⟨Q', g'⟩ _ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simp only [Prod.mk.injEq, true_and]
    exact mul_right_cancel h2
  · rintro ⟨Q, g'⟩ ⟨⟨hQp, hQOverV, hg'⟩, hres⟩
    have hQComap : Q.comap (algebraMap (𝓞 L) (𝓞 M)) = y.1 := (congrArg Prod.fst hres).trans h1.symm
    have hgr : restrictGaloisHom L g' = y'.2 := congrArg Prod.snd hres
    obtain ⟨hInertiaMem, hri⟩ := hℓ Q hQp hQComap
    haveI := hQp
    refine ⟨(Q, g' * (ℓ Q)⁻¹), ⟨⟨hQp, hQOverV, ?_⟩, ?_⟩, ?_⟩
    · exact (frob_congr_iff_inv_mul_mem_inertia hg').2 (by rw [inv_mul_cancel_left]; exact inv_mem hInertiaMem)
    · refine Prod.ext ?_ ?_
      · exact hQComap
      · change restrictGaloisHom L (g' * (ℓ Q)⁻¹) = y.2
        rw [map_mul, map_inv, hgr, hri, hiDef]
        group
    · change (Q, g' * (ℓ Q)⁻¹ * ℓ Q) = (Q, g')
      rw [inv_mul_cancel_right]

end ZetaTheory.LocalFactors.TowerLift
