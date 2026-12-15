/- Reading edition
Uses a localized criterion for belonging to the torus to recover integrality of torus
parameters and their inverses from integral projective coordinates after fixing finitely
many constants.
-/

module
public import P.Consequences.F.FiniteTestsForIntegralChartCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace projModelIntegralDivision
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem exists_torus_rep_after_localization {T : ProjectiveGroupFunctor ρ} {t : ℕ} (E : TorusExtension T t) {B : Type} [CommRing B]
    [Algebra k B] (P : E.CoordinateFamily B)
    (hReduce24 : ∀ b : B, (∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), E.proj (E.map ψ P) = 0 →
      ψ b = 0) → b = 0)
    (h : B) [Nontrivial (Localization.Away h)] {j : Fin (r + 1)} {z : Fin (r + 1) → Localization.Away h}
    (hz : T.FieldInequalityAt (E.proj (E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P)) j z) :
    ∃ v : Fin t → (Localization.Away h)ˣ,
      E.map (IsScalarTower.toAlgHom k B (Localization.Away h)) P = E.embed16 (.ofMul v) := by
  set ι := IsScalarTower.toAlgHom k B (Localization.Away h)
  have hLocalize : ∀ (L : Type) [Field L] [Algebra k L] (ψ : Localization.Away h →ₐ[k] L),
      E.proj (E.map (ψ.comp ι) P) = 0 → T.FieldInequalityAt (0 : T.CoordinateFamily L) j fun l => ψ (z l) := by
    intro L _ _ ψ hψ
    have h1 := T.mapsTo3 ψ hz
    rwa [← E.proj_map, E.map_map, hψ] at h1
  have hlift : ∀ (L : Type) [Field L] [Algebra k L] (ψ : B →ₐ[k] L), ψ h ≠ 0 →
      ∃ ψ' : Localization.Away h →ₐ[k] L, ψ'.comp ι = ψ := by
    intro L _ _ ψ hh
    exact ⟨IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (f := ψ) (isUnit_iff_ne_zero.2 hh),
      AlgHom.ext fun b => by simp [ι, IsLocalization.Away.lift_eq]⟩
  have hHNeZero : h ≠ 0 := by
    intro h0
    have : (0 : B) ∈ Submonoid.powers h := ⟨1, by simp [h0]⟩
    exact not_subsingleton _ (IsLocalization.subsingleton (S := Localization.Away h) this)
  obtain ⟨L, _, _, ψ, hψ, hPsiProp⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (ψ : B →ₐ[k] L),
      E.proj (E.map ψ P) = 0 ∧ ψ h ≠ 0 :=
    by_contra fun hno => hHNeZero (hReduce24 h fun L _ _ ψ hψ => by_contra fun hNo =>
      hno ⟨L, inferInstance, inferInstance, ψ, hψ, hNo⟩)
  obtain ⟨ψ', hψ'⟩ := hlift L ψ hPsiProp
  have hPsi := hLocalize L ψ' (by rw [hψ']; exact hψ)
  have hj : T.degreeBound30 j := T.chartOf2 hPsi
  obtain ⟨j₀, e, he⟩ := T.cover (0 : T.CoordinateFamily k)
  have hNonzero63 : e j ≠ 0 := by
    intro hNonzero63
    have hRatio25 := T.mapsTo3 (Algebra.ofId k L) he
    rw [map_zero] at hRatio25
    have h2 := congrFun (T.compatible3 hRatio25 hPsi) j₀
    have h3 := (T.pointLift hRatio25).1
    simp only [Algebra.ofId_apply, hNonzero63, map_zero, Pi.smul_apply, smul_eq_mul, zero_mul] at h2 h3
    rw [h2] at h3
    exact zero_ne_one h3
  have hSmul : T.FieldInequalityAt (0 : T.CoordinateFamily k) j ((e j)⁻¹ • e) := T.smul hj he (inv_mul_cancel₀ hNonzero63)
  have hzEq : ∀ l, z l = algebraMap k _ (((e j)⁻¹ • e) l) := by
    intro l
    obtain ⟨⟨a, ⟨_, N, rfl⟩⟩, ha⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers h) (z l - algebraMap k _ (((e j)⁻¹ • e) l))
    dsimp only at ha
    have hAH : a * h = 0 := hReduce24 _ fun L _ _ ψ hψ => by
      by_cases hPsiProp : ψ h = 0
      · rw [map_mul, hPsiProp, mul_zero]
      obtain ⟨ψ', hψ'⟩ := hlift L ψ hPsiProp
      have hRatio25 := T.mapsTo3 (Algebra.ofId k L) hSmul
      rw [map_zero] at hRatio25
      have h2 := congrFun (T.compatible3 (hLocalize L ψ' (by rw [hψ']; exact hψ)) hRatio25) l
      rw [(T.pointLift hz).1, map_one, one_smul] at h2
      have h3 : ψ' (IsLocalization.mk' (Localization.Away h) a (⟨h ^ N, N, rfl⟩ : Submonoid.powers h)) = 0 := by
        rw [ha, map_sub, h2, AlgHom.commutes, Algebra.ofId_apply, sub_self]
      have h4 := congrArg ψ' (IsLocalization.mk'_spec (Localization.Away h) a
        (⟨h ^ N, N, rfl⟩ : Submonoid.powers h))
      rw [map_mul, h3, zero_mul] at h4
      rw [map_mul, ← hψ', AlgHom.comp_apply]
      change ψ' (algebraMap B _ a) * _ = 0
      rw [← h4, zero_mul]
    rw [← sub_eq_zero, ← ha, IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨h, Submonoid.mem_powers h⟩, by rw [mul_comm]; exact hAH⟩
  have hTz : T.FieldInequalityAt (0 : T.CoordinateFamily (Localization.Away h)) j z := by
    have h1 := T.mapsTo3 (Algebra.ofId k (Localization.Away h)) hSmul
    rw [map_zero] at h1
    rwa [show z = fun l => Algebra.ofId k _ (((e j)⁻¹ • e) l) from funext fun l => by
      rw [hzEq l, Algebra.ofId_apply]]
  obtain ⟨v, hWitness⟩ := (E.exact _).1 (T.ext hz hTz)
  exact ⟨Additive.toMul v, hWitness.symm⟩

theorem torus_units_of_integral_coords {T : ProjectiveGroupFunctor ρ} {t : ℕ} (E : TorusExtension T t) {r' : ℕ} {ι' : Type}
    {ρ' : ι' → MvPolynomial (Fin (r' + 1)) k} (T' : ProjectiveGroupFunctor ρ')
    (φ : ∀ (R : Type) [CommRing R] [Algebra k R], E.CoordinateFamily R ≃+ T'.CoordinateFamily R)
    (hφ : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : E.CoordinateFamily R),
      φ S (E.map f P) = T'.map f (φ R P)) :
    ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (o : Fin (r' + 1)) (y : Fin (r' + 1) → L),
      T'.FieldInequalityAt (φ L (E.embed16 (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O := by
  classical
  suffices H : ∀ o, ∃ T₀ : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
      (∀ c ∈ T₀, algebraMap k L c ∈ O) → ∀ (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.FieldInequalityAt (φ L (E.embed16 (.ofMul u))) o y → (∀ l, y l ∈ O) → ∀ i, (u i : L) ∈ O ∧ (u i : L)⁻¹ ∈ O by
    choose T₀ hT₀ using H
    exact ⟨Finset.univ.biUnion T₀, fun L _ _ O hO u o y hy hyIntegral5 => hT₀ o L O
      (fun c hc => hO c (Finset.mem_biUnion.2 ⟨o, Finset.mem_univ _, hc⟩)) u y hy hyIntegral5⟩
  intro o
  by_cases ho : T'.degreeBound30 o
  swap
  · exact ⟨∅, fun L _ _ O _ u y hy => absurd (T'.chartOf2 hy) ho⟩
  obtain ⟨J, hJIff⟩ : ∃ J : Ideal (MvPolynomial (Fin (r' + 1)) k), ∀ p, p ∈ J ↔
      ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
        T'.FieldInequalityAt (φ L (E.embed16 (.ofMul u))) o y → aeval y p = 0 :=
    ⟨{ carrier := {p | ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
          T'.FieldInequalityAt (φ L (E.embed16 (.ofMul u))) o y → aeval y p = 0}
       add_mem' := fun ha hb L _ _ u y hy => by rw [map_add, ha L u y hy, hb L u y hy, add_zero]
       zero_mem' := fun L _ _ u y hy => map_zero _
       smul_mem' := fun c p hp L _ _ u y hy => by rw [smul_eq_mul, map_mul, hp L u y hy, mul_zero] },
      fun _ => Iff.rfl⟩
  let π : MvPolynomial (Fin (r' + 1)) k →ₐ[k] MvPolynomial (Fin (r' + 1)) k ⧸ J := Ideal.Quotient.mkₐ k J
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective k J
  have hAevalEq8 : ∀ p, aeval (fun l => π (X l)) p = π p := fun p => (DFunLike.congr_fun (aeval_unique π) p).symm
  have hPiZero : ∀ p, π p = 0 ↔ ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.FieldInequalityAt (φ L (E.embed16 (.ofMul u))) o y → aeval y p = 0 := fun p => by
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, hJIff]
  obtain ⟨PB, hPB⟩ := T'.exists_point_of_chart_solution (x := fun l => π (X l)) ho
    (by
      rw [← sub_eq_zero, ← map_one π, ← map_sub, hPiZero]
      intro L _ _ u y hy
      simp [(T'.pointLift hy).1])
    (fun i => by
      rw [hAevalEq8, hPiZero]
      intro L _ _ u y hy
      exact (T'.pointLift hy).2 i)
  set P := (φ _).symm PB
  have hψ : ∀ (L : Type) [Field L] [Algebra k L] (u : Fin t → Lˣ) (y : Fin (r' + 1) → L),
      T'.FieldInequalityAt (φ L (E.embed16 (.ofMul u))) o y →
      ∃ ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L, (∀ p, ψ (π p) = aeval y p) ∧
        E.map ψ P = E.embed16 (.ofMul u) := by
    intro L _ _ u y hy
    let ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L :=
      Ideal.Quotient.liftₐ J (aeval y) fun p hp => (hJIff p).1 hp L u y hy
    have hPsi4 : ∀ p, ψ (π p) = aeval y p := fun p =>
      DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp J (aeval y) fun p hp => (hJIff p).1 hp L u y hy) p
    refine ⟨ψ, hPsi4, (φ L).injective ?_⟩
    rw [hφ, show φ _ P = PB from (φ _).apply_symm_apply PB]
    have h1 := T'.mapsTo3 ψ hPB
    rw [show (fun l => ψ (π (X l))) = y from funext fun l => by rw [hPsi4, aeval_X]] at h1
    exact T'.ext h1 hy
  have hReduce24 : ∀ b : MvPolynomial (Fin (r' + 1)) k ⧸ J, (∀ (L : Type) [Field L] [Algebra k L]
      (ψ : (MvPolynomial (Fin (r' + 1)) k ⧸ J) →ₐ[k] L), E.proj (E.map ψ P) = 0 → ψ b = 0) → b = 0 := by
    intro b hb
    obtain ⟨p, rfl⟩ := hπ b
    rw [hPiZero]
    intro L _ _ u y hy
    obtain ⟨ψ, hPsi4, hEvalSucc⟩ := hψ L u y hy
    rw [← hPsi4]
    exact hb L ψ (by rw [hEvalSucc]; exact (E.exact _).2 ⟨_, rfl⟩)
  obtain ⟨n, c, h, j, hch, hz⟩ := exists_embedInterval_eq T (E.proj P)
  choose z hz using hz
  have hWitness : ∀ i, ∃ v : Fin t → (Localization.Away (h i))ˣ, Nontrivial (Localization.Away (h i)) →
      E.map (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) P = E.embed16 (.ofMul v) := by
    intro i
    by_cases hn : Nontrivial (Localization.Away (h i))
    · haveI := hn
      obtain ⟨v, hWitness⟩ := exists_torus_rep_after_localization E P hReduce24 (h i) (by rw [E.proj_map]; exact hz i)
      exact ⟨v, fun _ => hWitness⟩
    · exact ⟨fun _ => 1, fun h' => absurd h' hn⟩
  choose v hWitness using hWitness
  choose a ha using fun i m => exists_numerator_for_valuation_membership (C := Localization.Away (h i)) (h i) ((v i m : Localization.Away (h i)))
  choose a' ha' using fun i m => exists_numerator_for_valuation_membership (C := Localization.Away (h i)) (h i)
    (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i))
  obtain ⟨T₀, hT₀⟩ := exists_finite_integrality_test2 π hπ (Finset.univ.image c ∪ Finset.univ.image h ∪
    Finset.univ.biUnion fun i => Finset.univ.image (a i) ∪ Finset.univ.image (a' i))
  refine ⟨T₀, fun L _ _ O hO u y hy hyIntegral5 m => ?_⟩
  obtain ⟨ψ, hPsi4, hEvalSucc⟩ := hψ L u y hy
  have hF := hT₀ L O hO ψ (fun l => by rw [hPsi4, aeval_X]; exact hyIntegral5 l)
  have hc : ∀ i, ψ (c i) ∈ O := fun i => hF _ (by simp)
  have hh : ∀ i, ψ (h i) ∈ O := fun i => hF _ (by simp)
  have hai : ∀ i m, ψ (a i m) ∈ O ∧ ψ (a' i m) ∈ O := fun i m =>
    ⟨hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)),
     hF _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩))⟩
  obtain ⟨i, hiMem, hiSpec⟩ := exists_unit_of_sum_mul_eq_one O hc hh (by simpa using congrArg ψ hch)
  let ψ' : Localization.Away (h i) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (S := Localization.Away (h i)) (h i) (f := ψ) (isUnit_iff_ne_zero.2 hiMem)
  have hcomp : ∀ b, ψ' (algebraMap _ (Localization.Away (h i)) b) = ψ b := fun b => by
    simp [ψ', IsLocalization.Away.lift_eq]
  haveI : Nontrivial (Localization.Away (h i)) := ψ'.toRingHom.domain_nontrivial
  have hu : E.embed16 (.ofMul u) = E.map ψ' (E.embed16 (.ofMul (v i))) := by
    rw [← hWitness i ‹_›, E.map_map, ← hEvalSucc,
      show ψ'.comp (IsScalarTower.toAlgHom k _ (Localization.Away (h i))) = ψ from AlgHom.ext fun b => hcomp b]
  rw [E.torusElementMap] at hu
  have hum := congrFun (Additive.ofMul.injective (E.torusElementInjective hu)) m
  have hv1 : ψ' (v i m : Localization.Away (h i)) ∈ O := ha i m L O ψ'.toRingHom
    (by simpa [hcomp] using (hai i m).1) (by simpa [hcomp] using hiSpec)
  have hInvMem : ψ' (((v i m)⁻¹ : (Localization.Away (h i))ˣ) : Localization.Away (h i)) ∈ O :=
    ha' i m L O ψ'.toRingHom (by simpa [hcomp] using (hai i m).2) (by simpa [hcomp] using hiSpec)
  refine ⟨?_, ?_⟩
  · rw [hum]
    exact hv1
  · rw [← Units.val_inv_eq_inv_val, hum, Units.coe_map_inv]
    exact hInvMem

end projModelIntegralDivision
end ArithmeticResults.LogCotangent2
