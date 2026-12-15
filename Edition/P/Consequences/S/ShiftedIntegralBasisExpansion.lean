/- Reading edition
Makes a curve model monic, bounds resultant degrees, and finds a small integer shift e so
that elements integral over the shifted parameter expand in powers of the scaled
generator.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

namespace MonicModelReduction

section Resultant
variable {F : Type} [Field F]

private theorem nat_degree_det_le2 {k B : ℕ} (M : Matrix (Fin k) (Fin k) F[X])
    (hM : ∀ i j, (M i j).natDegree ≤ B) : M.det.natDegree ≤ k * B := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le (s := Finset.univ) (f := fun i => M (σ i) i)).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin k, B := Finset.sum_le_sum fun i _ => hM _ _
    _ = k * B := by simp

private theorem nat_degree_resultant_le3 {f g : F[X][X]} {B : ℕ} (hf : ∀ i, (f.coeff i).natDegree ≤ B)
    (hg : ∀ i, (g.coeff i).natDegree ≤ B) :
    (f.resultant g).natDegree ≤ (f.natDegree + g.natDegree) * B := by
  unfold Polynomial.resultant
  refine nat_degree_det_le2 _ fun i j => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  · simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

private theorem nat_degree_coeff_derivative_le2 {f : F[X][X]} {B : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ B) (i : ℕ) : ((derivative f).coeff i).natDegree ≤ B := by
  rw [coeff_derivative]
  have h1 : ((i : F[X]) + 1).natDegree = 0 := by rw [← Nat.cast_add_one, natDegree_natCast]
  exact natDegree_mul_le.trans (by rw [h1, add_zero]; exact hf _)

private theorem exists_small_nat_nonroot [CharZero F] {r : F[X]} (hr : r ≠ 0) :
    ∃ e : ℕ, e ≤ r.natDegree ∧ r.eval (e : F) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.range (r.natDegree + 1)).image (fun m : ℕ => (m : F)) ⊆ r.roots.toFinset := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hr]
    exact h m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' r))
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at this
  omega

private theorem resultant_derivative_ne_zero_of_separable {L : Type} [Field L] {φ : F[X] →+* L}
    (hφ : Function.Injective φ) {Q : F[X][X]} (hs : (Q.map φ).Separable) :
    Q.resultant (derivative Q) ≠ 0 := by
  intro h
  have h2 := resultant_ne_zero (Q.map φ) (derivative (Q.map φ)) hs
  rw [derivative_map, natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map, h, map_zero] at h2
  exact h2 rfl

end Resultant

section Model
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def monicTransform (P₀ : F[X][X]) : F[X][X] :=
  X ^ P₀.natDegree + ∑ i ∈ Finset.range P₀.natDegree,
    C (P₀.coeff i * P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)) * X ^ i

private theorem monicTransform_monic_natDegree (P₀ : F[X][X]) :
    (monicTransform P₀).Monic ∧ (monicTransform P₀).natDegree = P₀.natDegree := by
  have hlt : (∑ i ∈ Finset.range P₀.natDegree, C (P₀.coeff i *
      P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)) * X ^ i).degree < (P₀.natDegree : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi => ?_
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast Finset.mem_range.mp hi)
  have hm : (monicTransform P₀).Monic := monic_X_pow_add (by simpa using hlt)
  refine ⟨hm, ?_⟩
  unfold monicTransform
  rw [natDegree_add_eq_left_of_degree_lt (by simpa using hlt), natDegree_X_pow]

private theorem monicTransform_root {t₀ y₀ : K} {P₀ : F[X][X]} (hn : 0 < P₀.natDegree)
    (hEvalZero86 : P₀.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom y₀ = 0) :
    (monicTransform P₀).eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom
      (aeval t₀ P₀.leadingCoeff * y₀) = 0 := by
  have key : (monicTransform P₀).eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom
      (aeval t₀ P₀.leadingCoeff * y₀) = aeval t₀ P₀.leadingCoeff ^ (P₀.natDegree - 1) *
        P₀.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom y₀ := by
    rw [eval₂_eq_sum_range (p := P₀), Finset.sum_range_succ, mul_add, add_comm]
    simp only [monicTransform, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coeff_natDegree]
    congr 1
    · obtain ⟨m, hm⟩ : ∃ m, P₀.natDegree = m + 1 := ⟨P₀.natDegree - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel]
      ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have h : aeval t₀ P₀.leadingCoeff ^ (P₀.natDegree - 1) =
          aeval t₀ P₀.leadingCoeff ^ (P₀.natDegree - 1 - i) * aeval t₀ P₀.leadingCoeff ^ i := by
        rw [← pow_add]
        congr 1
        omega
      rw [map_mul, map_pow, h]
      ring
  rw [key, hEvalZero86, mul_zero]

private theorem monicTransform_coeff_natDegree_le {P₀ : F[X][X]} {g : ℕ} (hIndexWeightEq : DegreeLe2 P₀ g)
    (i : ℕ) :
    ((monicTransform P₀).coeff i).natDegree ≤ g * g := by
  simp only [monicTransform, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow,
    Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with h1 h2
  · omega
  · simp
  · rw [zero_add]
    have h3 : (P₀.leadingCoeff ^ (P₀.natDegree - 1 - i)).natDegree ≤ (P₀.natDegree - 1 - i) * g :=
      natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hIndexWeightEq.2 _))
    have h4 := hIndexWeightEq.2 i
    have h5 : P₀.natDegree - 1 - i + 1 ≤ g := by have := hIndexWeightEq.1; omega
    refine natDegree_mul_le.trans ?_
    nlinarith
  · simp

end Model

section Local
open IntermediateField.algebraAdjoinAdjoin
variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]

omit [CharZero F] in
private theorem adjoin_sub_const_eq (t₀ : K) (e : F) : F⟮t₀ - algebraMap F K e⟯ = F⟮t₀⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact sub_mem (mem_adjoin_simple_self F t₀) (IntermediateField.algebraMap_mem _ e)
  · rw [adjoin_simple_le_iff]
    have h : (t₀ - algebraMap F K e) + algebraMap F K e ∈ F⟮t₀ - algebraMap F K e⟯ :=
      add_mem (mem_adjoin_simple_self F _) (IntermediateField.algebraMap_mem _ e)
    simpa using h

omit [CharZero F] in
private theorem minpoly_eq_of_monic_model {t₀ z : K} {L : IntermediateField F K} (hL : L = F⟮t₀⟯) {Q : F[X][X]}
    (hQ : Q.Monic) (hn : 0 < Q.natDegree) (ψ : F[X] →+* L) (hψ : ∀ p, (ψ p : K) = aeval t₀ p)
    (hEvalZero86 : Q.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z = 0)
    (hIndexWeightEq : Q.natDegree = finrank F⟮t₀⟯ K) (htop : F⟮t₀, z⟯ = ⊤) :
    IsIntegral L z ∧ L⟮z⟯ = ⊤ ∧ minpoly L z = Q.map ψ := by
  have hfin : finrank L K = Q.natDegree := by rw [hIndexWeightEq, hL]
  have : FiniteDimensional L K := Module.finite_of_finrank_pos (by rw [hfin]; exact hn)
  have hz : IsIntegral L z := IsIntegral.of_finite L z
  have hcomp : (algebraMap L K).comp ψ = (aeval t₀ : F[X] →ₐ[F] K).toRingHom :=
    RingHom.ext fun p => hψ p
  have htZeroMem2 : t₀ ∈ L := by rw [hL]; exact mem_adjoin_simple_self F t₀
  have hAevalPsi : aeval z (Q.map ψ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact hEvalZero86
  have hAdjoinTop30 : L⟮z⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ F⟮t₀, z⟯ := by rw [htop]; trivial
    have hle : F⟮t₀, z⟯ ≤ (L⟮z⟯).restrictScalars F := by
      rw [adjoin_le_iff]
      intro w hw
      rcases hw with h | h
      · rw [h]
        exact IntermediateField.algebraMap_mem (L⟮z⟯) (⟨t₀, htZeroMem2⟩ : L)
      · rw [Set.mem_singleton_iff.mp h]
        exact mem_adjoin_simple_self L z
    exact hle hx
  refine ⟨hz, hAdjoinTop30, (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hz) (hQ.map ψ)
    (minpoly.dvd _ z hAevalPsi) ?_).symm⟩
  rw [hQ.natDegree_map, ← adjoin.finrank hz, hAdjoinTop30, IntermediateField.finrank_top', hfin]

private theorem integral_expansion_of_resultant_ne_zero {Q : F[X][X]} (hQ : Q.Monic) (hn : 0 < Q.natDegree) {t₀ z : K}
    {e : F} (ht : Transcendental F t₀) (hEvalZero86 : Q.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z = 0)
    (hIndexWeightEq : Q.natDegree = finrank F⟮t₀⟯ K) (htop : F⟮t₀, z⟯ = ⊤)
    (hres : (Q.resultant (derivative Q)).eval e ≠ 0) (f : K)
    (hf : IsIntegral (Algebra.adjoin F {t₀ - algebraMap F K e}) f) :
    ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧ aeval (t₀ - algebraMap F K e) q * f =
      ∑ j ∈ Finset.range Q.natDegree, aeval (t₀ - algebraMap F K e) (c j) * z ^ j := by
  set s := t₀ - algebraMap F K e with hsDef2
  have htEq : t₀ = s + algebraMap F K e := by rw [hsDef2]; ring
  have hs : Transcendental F s := fun h => ht (by rw [htEq]; exact h.add (isAlgebraic_algebraMap e))
  have htMem : t₀ ∈ Algebra.adjoin F {s} := by
    rw [htEq]
    exact add_mem (Algebra.self_mem_adjoin_singleton F s) (Subalgebra.algebraMap_mem _ e)
  let φ : F[X] →+* Algebra.adjoin F {s} := (aeval (⟨t₀, htMem⟩ : Algebra.adjoin F {s})).toRingHom
  have hφ : ∀ p : F[X], ((φ p : Algebra.adjoin F {s}) : K) = aeval t₀ p := fun p =>
    (aeval_algHom_apply (Algebra.adjoin F {s}).val (⟨t₀, htMem⟩ : Algebra.adjoin F {s}) p).symm
  have hcomp : (algebraMap (Algebra.adjoin F {s}) K).comp φ = (aeval t₀ : F[X] →ₐ[F] K).toRingHom :=
    RingHom.ext fun p => hφ p
  have hQR : (Q.map φ).Monic := hQ.map φ
  have hAevalPhi : aeval z (Q.map φ) = 0 := by
    rw [aeval_def, eval₂_map, hcomp]
    exact hEvalZero86
  have hzIntegral : IsIntegral (Algebra.adjoin F {s}) z := ⟨Q.map φ, hQR, hAevalPhi⟩
  have : IsIntegrallyClosed (Algebra.adjoin F {s}) :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental F s hs).toRingEquiv
  have hadj : F⟮s⟯ = F⟮t₀⟯ := adjoin_sub_const_eq t₀ e
  let ψ : F[X] →+* F⟮s⟯ := (algebraMap (Algebra.adjoin F {s}) F⟮s⟯).comp φ
  have hψ : ∀ p, (ψ p : K) = aeval t₀ p := fun p => hφ p
  obtain ⟨hIntegralZ, hAdjoinTop30, hBelowFind⟩ := minpoly_eq_of_monic_model hadj hQ hn ψ hψ hEvalZero86 hIndexWeightEq htop
  have : FiniteDimensional F⟮s⟯ K := Module.finite_of_finrank_pos (by rw [hadj, ← hIndexWeightEq]; exact hn)
  have hAdjoinTop23 : Algebra.adjoin F⟮s⟯ {z} = ⊤ := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hIntegralZ.isAlgebraic, hAdjoinTop30,
      IntermediateField.top_toSubalgebra]
  let pb := PowerBasis.ofAdjoinEqTop' hIntegralZ hAdjoinTop23
  have hgen : pb.gen = z := PowerBasis.ofAdjoinEqTop'_gen _ _
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin F⟮s⟯ (R := Algebra.adjoin F {s}) (B := pb)
    (by rw [hgen]; exact hzIntegral) hf
  rw [hgen] at hmem
  have hD := Algebra.discr_powerBasis_eq_norm F⟮s⟯ pb
  rw [hgen, hBelowFind] at hD
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Algebra.discr F⟮s⟯ pb.basis =
      (-1) ^ k * Algebra.norm F⟮s⟯ (aeval z (Q.map ψ).derivative) := ⟨_, hD⟩
  have hFinrankEq : finrank F⟮s⟯ K = Q.natDegree := by rw [hadj, ← hIndexWeightEq]
  obtain ⟨A, B, -, -, hAB⟩ :=
    exists_mul_add_mul_eq_C_resultant Q (derivative Q) le_rfl le_rfl (Or.inl hn.ne')
  have hwB : (derivative Q).eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z *
      B.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z = aeval t₀ (Q.resultant (derivative Q)) := by
    have h := congrArg (eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z) hAB
    rw [eval₂_add, eval₂_mul, eval₂_mul, hEvalZero86, zero_mul, zero_add, eval₂_C] at h
    exact h
  have hCompAeval : (algebraMap F⟮s⟯ K).comp ψ = (aeval t₀ : F[X] →ₐ[F] K).toRingHom :=
    RingHom.ext fun p => hψ p
  have hw : aeval z (Q.map ψ).derivative =
      (derivative Q).eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z := by
    rw [derivative_map, aeval_def, eval₂_map, hCompAeval]
  have hEvalIntegral : IsIntegral (Algebra.adjoin F {s}) (B.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z) := by
    have h : B.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z = aeval z (B.map φ) := by
      rw [aeval_def, eval₂_map, hcomp]
    rw [h]
    exact adjoin_le_integralClosure hzIntegral (aeval_mem_adjoin_singleton _ _)
  have hNormIntegral := Algebra.isIntegral_norm (K := F⟮s⟯) hEvalIntegral
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hNormIntegral
  have hnorm : Algebra.norm F⟮s⟯ (aeval z (Q.map ψ).derivative) *
      Algebra.norm F⟮s⟯ (B.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z) =
        ψ (Q.resultant (derivative Q)) ^ Q.natDegree := by
    rw [← map_mul, hw, hwB, ← hψ]
    have h := Algebra.norm_algebraMap (S := K) (ψ (Q.resultant (derivative Q)))
    rw [hFinrankEq] at h
    exact h
  have hNormEq : Algebra.norm F⟮s⟯ (B.eval₂ (aeval t₀ : F[X] →ₐ[F] K).toRingHom z) *
      Algebra.discr F⟮s⟯ pb.basis = (-1) ^ k * ψ (Q.resultant (derivative Q)) ^ Q.natDegree := by
    rw [hk, ← hnorm]
    ring
  let q : F[X] := (-1) ^ k * ((Q.resultant (derivative Q)).comp (X + C e)) ^ Q.natDegree
  have hEvalResultant : aeval s ((Q.resultant (derivative Q)).comp (X + C e)) =
      aeval t₀ (Q.resultant (derivative Q)) := by
    rw [aeval_comp, map_add, aeval_X, aeval_C, ← htEq]
  have hqEvalNe : q.eval 0 ≠ 0 := by
    have h : q.eval 0 = (-1) ^ k * ((Q.resultant (derivative Q)).eval e) ^ Q.natDegree := by
      simp [q, eval_comp]
    rw [h]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hres)
  have hSmulMem := Subalgebra.smul_mem _ hmem m
  have heq : m • (Algebra.discr F⟮s⟯ pb.basis • f) = aeval s q * f := by
    rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply (Algebra.adjoin F {s})
      F⟮s⟯ K m, hm, ← mul_assoc, ← map_mul, hNormEq]
    have h : algebraMap F⟮s⟯ K (ψ (Q.resultant (derivative Q))) =
        aeval t₀ (Q.resultant (derivative Q)) := hψ _
    simp only [q, map_mul, map_pow, map_neg, map_one, h, hEvalResultant]
  rw [heq] at hSmulMem
  obtain ⟨p, hp⟩ := (Algebra.adjoin_singleton_eq_range_aeval (Algebra.adjoin F {s}) z).le hSmulMem
  have hp2 : aeval z p = aeval s q * f := hp
  have hp' : aeval z (p %ₘ Q.map φ) = aeval z p := by
    rw [modByMonic_eq_sub_mul_div p (Q.map φ), map_sub, map_mul, hAevalPhi, zero_mul, sub_zero]
  have hModDeg : (p %ₘ Q.map φ).natDegree < Q.natDegree := by
    have h := natDegree_modByMonic_lt p hQR (by
      intro h
      have h' := congrArg natDegree h
      rw [hQ.natDegree_map, natDegree_one] at h'
      omega)
    rwa [hQ.natDegree_map] at h
  have hc : ∀ j, ∃ c : F[X], aeval s c = (((p %ₘ Q.map φ).coeff j : Algebra.adjoin F {s}) : K) := by
    intro j
    obtain ⟨c, hc⟩ := (Algebra.adjoin_singleton_eq_range_aeval F s).le ((p %ₘ Q.map φ).coeff j).2
    exact ⟨c, hc⟩
  choose c hc using hc
  refine ⟨q, c, hqEvalNe, ?_⟩
  rw [← hp2, ← hp', aeval_eq_sum_range' hModDeg]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc j, Algebra.smul_def]
  rfl

omit [CharZero F] in
private theorem adjoin_scaled_generator_eq_top {P₀ : F[X][X]} {t₀ y₀ : K} (hP₀ : importedIsModel P₀ t₀ y₀) :
    F⟮t₀, aeval t₀ P₀.leadingCoeff * y₀⟯ = ⊤ := by
  have hP0 : P₀ ≠ 0 := fun h => by
    have := hP₀.natDegree_pos
    simp [h] at this
  have hα : aeval t₀ P₀.leadingCoeff ≠ 0 := fun h =>
    hP₀.transcendental ⟨_, leadingCoeff_ne_zero.mpr hP0, h⟩
  rw [eq_top_iff, ← hP₀.adjoin_eq, adjoin_le_iff]
  have ht₀ : t₀ ∈ F⟮t₀, aeval t₀ P₀.leadingCoeff * y₀⟯ := subset_adjoin F _ (by simp)
  have hz : aeval t₀ P₀.leadingCoeff * y₀ ∈ F⟮t₀, aeval t₀ P₀.leadingCoeff * y₀⟯ :=
    subset_adjoin F _ (by simp)
  have hα' : aeval t₀ P₀.leadingCoeff ∈ F⟮t₀, aeval t₀ P₀.leadingCoeff * y₀⟯ :=
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht₀) :
      Algebra.adjoin F {t₀} ≤ (F⟮t₀, aeval t₀ P₀.leadingCoeff * y₀⟯).toSubalgebra)
      (aeval_mem_adjoin_singleton F t₀)
  intro w hw
  rcases hw with h | h
  · rw [h]
    exact ht₀
  · rw [Set.mem_singleton_iff.mp h]
    have hy : y₀ = aeval t₀ P₀.leadingCoeff * y₀ / aeval t₀ P₀.leadingCoeff := by field_simp
    have h' := div_mem hz hα'
    rwa [← hy] at h'

private theorem cubic_bound_le_double_iterate (G : ℕ → ℕ) (hG : Good G) (g : ℕ) :
    (g + g) * (g * g) ≤ G^[2] g := by
  have h3 : (g + g) * (g * g) ≤ (g + 2) ^ (g + 2) := by
    rcases Nat.lt_or_ge g 2 with hg | hg
    · interval_cases g <;> norm_num
    · calc (g + g) * (g * g) ≤ (g + 2) ^ 2 * (g + 2) ^ 2 :=
          Nat.mul_le_mul (by nlinarith) (by nlinarith)
        _ = (g + 2) ^ 4 := by ring
        _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : g ≤ G g :=
    (Nat.le_add_right g 2).trans ((Nat.le_self_pow (by omega) (g + 2)).trans (hG.2 g))
  have h2 : G g ≤ G (G g) := hG.1 h1
  exact h3.trans ((hG.2 g).trans h2)

theorem exists_good_shift_integral_expansion (G : ℕ → ℕ) (hG : Good G) {P₀ : F[X][X]} {t₀ y₀ : K} {g : ℕ}
    (hP₀ : importedIsModel P₀ t₀ y₀) (hIndexWeightEq : DegreeLe2 P₀ g) :
    ∃ e : ℕ, e ≤ G^[2] g ∧ ∀ f : K, IsIntegral (Algebra.adjoin F {t₀ - algebraMap F K e}) f →
      ∃ (q : F[X]) (c : ℕ → F[X]), q.eval 0 ≠ 0 ∧ aeval (t₀ - algebraMap F K e) q * f =
        ∑ j ∈ Finset.range P₀.natDegree, aeval (t₀ - algebraMap F K e) (c j) *
          (aeval t₀ P₀.leadingCoeff * y₀) ^ j := by
  obtain ⟨hQ, hDegEq⟩ := monicTransform_monic_natDegree P₀
  have hn : 0 < (monicTransform P₀).natDegree := hDegEq ▸ hP₀.natDegree_pos
  have hEvalZero86 := monicTransform_root (t₀ := t₀) hP₀.natDegree_pos hP₀.root
  have hDegFinrank : (monicTransform P₀).natDegree = finrank F⟮t₀⟯ K := hDegEq.trans hP₀.natDegree_eq
  have htop := adjoin_scaled_generator_eq_top hP₀
  let ψ : F[X] →+* F⟮t₀⟯ := (aeval (AdjoinSimple.gen F t₀)).toRingHom
  have hψ : ∀ p, (ψ p : K) = aeval t₀ p := fun p =>
    (aeval_algHom_apply (F⟮t₀⟯).val (AdjoinSimple.gen F t₀) p).symm
  obtain ⟨hz, -, hBelowFind⟩ := minpoly_eq_of_monic_model rfl hQ hn ψ hψ hEvalZero86 hDegFinrank htop
  have hinj : Function.Injective ψ := fun p p' h =>
    transcendental_iff_injective.mp hP₀.transcendental (by rw [← hψ, ← hψ, h])
  have hsep : ((monicTransform P₀).map ψ).Separable := hBelowFind ▸ (minpoly.irreducible hz).separable
  have hres := resultant_derivative_ne_zero_of_separable hinj hsep
  obtain ⟨e, he, heGood⟩ := exists_small_nat_nonroot hres
  refine ⟨e, ?_, fun f hf => ?_⟩
  · have hc := monicTransform_coeff_natDegree_le hIndexWeightEq
    have hb := nat_degree_resultant_le3 hc (nat_degree_coeff_derivative_le2 hc)
    have hd : (monicTransform P₀).natDegree + (derivative (monicTransform P₀)).natDegree ≤ g + g := by
      have := natDegree_derivative_le (monicTransform P₀)
      have := hIndexWeightEq.1
      omega
    exact he.trans (hb.trans ((Nat.mul_le_mul_right _ hd).trans (cubic_bound_le_double_iterate G hG g)))
  · obtain ⟨q, c, hq, h⟩ := integral_expansion_of_resultant_ne_zero hQ hn hP₀.transcendental hEvalZero86 hDegFinrank htop heGood f hf
    exact ⟨q, c, hq, by rw [h, hDegEq]⟩

end Local

end MonicModelReduction

end ArithmeticResults.Curves2
