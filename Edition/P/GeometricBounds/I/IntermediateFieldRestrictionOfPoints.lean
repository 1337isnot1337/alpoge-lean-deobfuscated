/- Reading edition
Restricts a partial valuation point to an intermediate field, shows integer polynomial
evaluations stay in subrings, and assembles these facts with growth bounds into a
specialization estimate.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.GeometricBounds.D.DualDerivationBasisExistence
import P.GeometricBounds.B.BoundedElementLiftThroughPlace
import P.GeometricBounds.G.GaloisClosureDegreeBound
import P.GeometricBounds.B.BoundedElementFieldModel

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial Module ArithmeticCore.V.Vojta CombinedExplicitBoundsForm
private theorem exists_restrict_to_intermediate_field {K F M : Type} [Field K] [Field F] [Field M] [Algebra F M] (z : ScaledPoint K M)
    (E : IntermediateField F M) : ∃ z' : ScaledPoint K E, (∀ y, y ∈ z'.A ↔ y ∈ z.A ∧ z.val y ∈ E) ∧
      ∀ y ∈ z'.A, ((z'.val y : E) : M) = z.val y := by
  classical
  let B : Subring z.A := (E.toSubalgebra.toSubring).comap z.φ
  let e := B.equivMapOfInjective z.A.subtype Subtype.val_injective
  let resHom : B →+* E := (z.φ.comp B.subtype).codRestrict E (fun b => Subring.mem_comap.mp b.2)
  have hValEq55 : ∀ {y : K} (hy : y ∈ z.A), z.val y = z.φ ⟨y, hy⟩ := fun hy => by simp [ScaledPoint.val, hy]
  refine ⟨⟨B.map z.A.subtype, resHom.comp e.symm.toRingHom⟩, ?_, ?_⟩
  · intro y
    constructor
    · rintro ⟨b, hb, rfl⟩
      refine ⟨b.2, ?_⟩
      show z.val (b : K) ∈ E
      rw [hValEq55 b.2]
      simpa [B] using hb
    · rintro ⟨hy, hyProp⟩
      refine ⟨⟨y, hy⟩, ?_, rfl⟩
      rw [hValEq55 hy] at hyProp
      exact hyProp
  · intro y hy
    have hyA : y ∈ z.A := by
      obtain ⟨b, -, rfl⟩ := hy
      exact b.2
    have hb : ((e.symm ⟨y, hy⟩ : B) : z.A) = ⟨y, hyA⟩ := by
      apply Subtype.ext
      have := Subring.coe_equivMapOfInjective_apply B z.A.subtype Subtype.val_injective (e.symm ⟨y, hy⟩)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    have h1 : (⟨B.map z.A.subtype, resHom.comp e.symm.toRingHom⟩ : ScaledPoint K E).val y = resHom (e.symm ⟨y, hy⟩) := by
      simp [ScaledPoint.val, hy]
    rw [h1, hValEq55 hyA]
    show z.φ ((e.symm ⟨y, hy⟩ : B) : z.A) = z.φ ⟨y, hyA⟩
    rw [hb]

private theorem bounded_mono211 {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 a P) (hab : a ≤ b) :
    Bounded2 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

private theorem exceptional_mono {σ R : Type} [CommRing R] {a b : ℕ} {t : σ → R} (h : Exceptional2 a t)
    (hab : a ≤ b) : Exceptional2 b t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, bounded_mono211 hb hab, hz⟩

private theorem alg_of_size_mono2 {ι R : Type} [CommRing R] {a b : ℕ} {y : ι → R} {x : R} (h : AlgOfSize2 a y x)
    (hab : a ≤ b) : AlgOfSize2 b y x :=
  exceptional_mono h hab

private theorem aeval_comp_eq_map_aeval2 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : σ → R)
    (P : MvPolynomial σ ℤ) : aeval (f ∘ x) P = f (aeval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem aeval_mem_subring3 {σ R : Type} [CommRing R] (A : Subring R) (x : σ → R) (hx : ∀ i, x i ∈ A)
    (P : MvPolynomial σ ℤ) : aeval x P ∈ A := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [intCast_mem A a]
  | add p q hp hq => rw [map_add]; exact A.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact A.mul_mem hp (hx i)

private theorem exceptional_of_map {σ F M : Type} [Field F] [Field M] {a : ℕ} {t : σ → F}
    (f : F →+* M) (h : Exceptional2 a (f ∘ t)) : Exceptional2 a t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  refine ⟨H, h0, hb, f.injective ?_⟩
  rw [← aeval_comp_eq_map_aeval2, hz, map_zero]

private theorem self_le_growth {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem iterate_le_iterate_of_le38 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le (fun x => self_le_growth hG x) k b : b ≤ G^[k] b)

private theorem scaled_point_val_zero2 {K M : Type} [Field K] [Field M] (z : ScaledPoint K M) : z.val 0 = 0 := by
  simp only [ScaledPoint.val, z.A.zero_mem, dite_true]
  exact map_zero z.φ


theorem point_specialization_bound : GaloisModelFromSpecialization := by
  intro hD hE hLift G G' hL hS hC hV s e n F _ _ t hns hse hex
  have hG := hL.1
  have hLeG : ∀ b, b ≤ G b := self_le_growth hG
  have hLeGPrime : ∀ b, b ≤ G' b := fun b =>
    (iterate_le_iterate_of_le38 hG (Nat.zero_le 99) b).trans (hL.2 b)
  have hGGLeGPrime : G (G e) ≤ G' e := (iterate_le_iterate_of_le38 hG (by norm_num : 2 ≤ 99) e).trans (hL.2 e)
  have h2s : G (G s) ≤ G' s := (iterate_le_iterate_of_le38 hG (by norm_num : 2 ≤ 99) s).trans (hL.2 s)
  have hGsLe2 : G s ≤ G e := hG.1 hse
  set e' := max e (G s) with heBound2
  have hePrimeLe : e' ≤ G e := max_le (hLeG e) hGsLe2
  have hGePrimeLe : G e' ≤ G' e := (hG.1 hePrimeLe).trans hGGLeGPrime
  have hee' : e ≤ e' := le_max_left _ _
  have hGsLePrime : G s ≤ e' := le_max_right _ _
  have hs1 : 1 ≤ s := by omega
  have hGOneLe : G 1 ≤ e' := (hG.1 hs1).trans hGsLePrime
  have hsLe2 : s ≤ e' := hse.trans hee'
  obtain ⟨K, _, _, τ, hτ, hfg, r, w, hr, hw, hwProp, hgen, hlift⟩ := BoundedFieldModel.exists_bounded_generating_field G hC s n hns.le
  obtain ⟨witness, hWitness⟩ := DualDerivationBasis2.exists_dual_derivation_basis2 hD hE τ hτ
  let X : DifferentialField n := ⟨K, τ, witness, hτ, hWitness, hfg⟩
  let Ω := AlgebraicClosure F
  let t' : Fin n → Ω := algebraMap F Ω ∘ t
  have hNotExceptional : ∀ a ≤ G' e, ¬ Exceptional2 a t' := fun a ha h =>
    hex (exceptional_mono (exceptional_of_map (algebraMap F Ω) h) ha)
  obtain ⟨z', hzTau, hzMemDom⟩ := hLift n K Ω τ t' hτ.1
  have hAlgMemDom : ∀ a ≤ G' e, ∀ f, AlgOfSize2 a τ f → f ∈ z'.A := fun a ha f hf => hzMemDom a (hNotExceptional a ha) f hf
  have h0 : AlgOfSize2 1 τ (0 : K) := by
    refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨by simp, ?_⟩, by simp⟩
    simp [MvPolynomial.support_X, MvPolynomial.coeff_X]
  have hTauAlgOfSize : ∀ l, AlgOfSize2 (G 1) τ (τ l) :=
    (hS.1 { K := K, τ := Fin n, y := τ, indep := hτ.1 } 1 0 0 h0 h0).2.2.2.2.1
  obtain ⟨-, -, hVSpec⟩ := hV e' n X Ω z' (hns.le.trans hsLe2) (fun f hf => hAlgMemDom _ hGePrimeLe f hf)
  have hCompTau : z'.val ∘ τ = t' := funext fun l => (hzTau l).2
  have hValEq55 : ∀ P : MvPolynomial (Fin n) ℤ, z'.val (aeval τ P) = aeval t' P := fun P => by
    rw [((hVSpec (Fin n) τ fun l => alg_of_size_mono2 (hTauAlgOfSize l) hGOneLe).1 P).1]
    exact congrArg (fun u => aeval u P) hCompTau
  have hle : s ≤ G' e := hse.trans (hLeGPrime e)
  have hExistsLift : ∀ x : Ω, AlgOfSize2 s t' x → ∃ a, AlgOfSize2 s τ a ∧ z'.val a = x :=
    BoundedLiftThroughPlace.exists_bounded_lift_of_place τ z' s t' hlift (fun f hf => hAlgMemDom s hle f hf) hValEq55 (hNotExceptional s hle)
  let imageSet : Set Ω := Set.range (fun i => z'.val (w i))
  have hValAlgOfSize : ∀ i, AlgOfSize2 s t' (z'.val (w i)) := by
    intro i
    obtain ⟨H, hH, hb, hz⟩ := hw i
    refine ⟨H, hH, hb, ?_⟩
    have hElimAlgSize : ∀ o : Option (Fin n), AlgOfSize2 e' X.τ (o.elim (w i) τ) := by
      intro o
      cases o with
      | none => exact alg_of_size_mono2 (hw i) hsLe2
      | some l => exact alg_of_size_mono2 (hTauAlgOfSize l) hGOneLe
    have key := ((hVSpec (Option (Fin n)) (fun o => o.elim (w i) τ) hElimAlgSize).1 H).1
    have hElimCompEq : (fun o : Option (Fin n) => o.elim (z'.val (w i)) t') = z'.val ∘ fun o => o.elim (w i) τ := by
      funext o
      cases o with
      | none => rfl
      | some l => exact (hzTau l).2.symm
    rw [hElimCompEq, ← key]
    change z'.val (aeval (fun o : Option (Fin n) => o.elim (w i) τ) H) = 0
    rw [hz, scaled_point_val_zero2]
  have hExistsAnnPoly : ∀ v ∈ imageSet, ∃ q : Polynomial F, q ≠ 0 ∧ q.natDegree ≤ s ∧ Polynomial.aeval v q = 0 ∧
      ∀ y : Ω, Polynomial.aeval y q = 0 → y ∈ imageSet := by
    rintro v ⟨i, rfl⟩
    obtain ⟨q, hqNeZero, hqDegLe, hqv, hqSpec⟩ :=
      BoundedLiftThroughPlace.exists_bounded_annihilating_poly t (fun h => hex (exceptional_mono h hle)) _ (hValAlgOfSize i)
    refine ⟨q, hqNeZero, hqDegLe, hqv, fun y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := hExistsLift y (hqSpec y hy)
    obtain ⟨j, rfl⟩ := hwProp a ha
    exact ⟨j, rfl⟩
  obtain ⟨hRootClosed, hIsGalois, hFinrankLePow⟩ := GaloisAdjoinBounds.adjoin_root_closed_galois_finrank_le imageSet (Set.finite_range _) s hExistsAnnPoly
  set E := IntermediateField.adjoin F imageSet with hEEq
  have := hRootClosed
  have hNF : NumberField E :=
    { to_charZero := inferInstance, to_finiteDimensional := Module.Finite.trans F E }
  obtain ⟨z, hmem, hzValEq⟩ := exists_restrict_to_intermediate_field z' E
  have hValMemE : ∀ f, AlgOfSize2 e' τ f → z'.val f ∈ E := by
    intro f hf
    have hc := (hVSpec (Fin r) w (fun i => alg_of_size_mono2 (hw i) hsLe2)).2 (by simpa using hr.trans hGsLePrime) f
      (by rw [hgen]; trivial) hf
    have hsub : Subfield.closure (Set.range (z'.val ∘ w)) ≤ E.toSubfield :=
      Subfield.closure_le.mpr (by rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin F imageSet ⟨i, rfl⟩)
    exact hsub hc
  have hMemOfSize : ∀ f, AlgOfSize2 e τ f → f ∈ z.A := fun f hf =>
    (hmem f).2 ⟨hAlgMemDom e (hLeGPrime e) f hf, hValMemE f (alg_of_size_mono2 hf hee')⟩
  have hTauMemA : ∀ l, τ l ∈ z.A := fun l =>
    (hmem _).2 ⟨(hzTau l).1, by rw [(hzTau l).2]; exact E.algebraMap_mem (t l)⟩
  have hzCompTauEq : z.val ∘ τ = algebraMap F E ∘ t :=
    funext fun l => Subtype.ext (by rw [Function.comp_apply, hzValEq _ (hTauMemA l), (hzTau l).2]; rfl)
  have hAevalTPrime : ∀ P : MvPolynomial (Fin n) ℤ, aeval t' P = algebraMap F Ω (aeval t P) := fun P =>
    aeval_comp_eq_map_aeval2 (algebraMap F Ω) t P
  have hAevalMem7 : ∀ P : MvPolynomial (Fin n) ℤ, aeval τ P ∈ z.A := fun P =>
    (hmem _).2 ⟨aeval_mem_subring3 z'.A τ (fun l => (hzTau l).1) P,
      by rw [hValEq55, hAevalTPrime]; exact E.algebraMap_mem _⟩
  have hzAevalEq : ∀ P : MvPolynomial (Fin n) ℤ, z.val (aeval τ P) = algebraMap F E (aeval t P) := fun P =>
    Subtype.ext (by rw [hzValEq _ (hAevalMem7 P), hValEq55, hAevalTPrime]; rfl)
  have hNcardLe : imageSet.ncard ≤ r := by
    have := Set.ncard_image_le (s := (Set.univ : Set (Fin r))) (f := fun i => z'.val (w i)) (Set.toFinite _)
    rwa [Set.image_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have hFinrankLe : finrank F E ≤ G' s := by
    calc finrank F E ≤ s ^ imageSet.ncard := hFinrankLePow
      _ ≤ s ^ r := Nat.pow_le_pow_right hs1 hNcardLe
      _ ≤ s ^ G s := Nat.pow_le_pow_right hs1 hr
      _ ≤ (G s + 2) ^ (G s + 2) :=
        (Nat.pow_le_pow_left (by linarith [hLeG s]) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G s) := hG.2 (G s)
      _ ≤ G' s := h2s
  have hwMemA : ∀ i, w i ∈ z.A := fun i => hMemOfSize _ (alg_of_size_mono2 (hw i) hse)
  have himage : E.val '' Set.range (z.val ∘ w) = imageSet := by
    ext x
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (hzValEq _ (hwMemA i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, hzValEq _ (hwMemA i)⟩
  have hXOver : X.Over z F (G' s) := by
    refine ⟨hns.le.trans (hLeGPrime s), fun l => ⟨t l, ?_⟩, r, w,
      ⟨hr.trans ((hLeG (G s)).trans h2s), fun i => alg_of_size_mono2 (hw i) (hLeGPrime s)⟩, hgen, ?_⟩
    · exact (congrFun hzCompTauEq l).symm
    · apply IntermediateField.map_injective E.val
      rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val, himage]
  have hCanTransfer : X.SurjectsOnSmallElements z.val s := by
    intro L _ ρ x hx
    let zRho : ScaledPoint K L := ⟨z.A, ρ.comp z.φ⟩
    have hzρ : ∀ y, zRho.val y = ρ (z.val y) := by
      intro y
      by_cases hy : y ∈ z.A
      · simp [ScaledPoint.val, hy, zRho]
      · simp [ScaledPoint.val, hy, zRho]
    have hRhoCompEq : ρ ∘ z.val ∘ τ = (ρ.comp (algebraMap F E)) ∘ t := by
      rw [hzCompTauEq]
      rfl
    obtain ⟨a, ha, hax⟩ := BoundedLiftThroughPlace.exists_bounded_lift_of_place τ zRho s (ρ ∘ z.val ∘ τ) hlift
      (fun f hf => hMemOfSize f (alg_of_size_mono2 hf hse))
      (fun P => by rw [hzρ, hzAevalEq, hRhoCompEq, aeval_comp_eq_map_aeval2]; rfl)
      (by rw [hRhoCompEq]; exact fun h => hex (exceptional_mono (exceptional_of_map _ h) hle)) x hx
    exact ⟨a, ha, by rw [← hzρ]; exact hax⟩
  exact ⟨X, E, inferInstance, hNF, inferInstance, z, hIsGalois, hFinrankLe, hXOver, hMemOfSize, hzCompTauEq,
    fun L _ ρ x hx => hlift L ρ x hx, hCanTransfer⟩

end ArithmeticCore.MilnorWood2.Cone
