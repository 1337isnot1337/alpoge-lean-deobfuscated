/- Reading edition
Sets up linear maps for multiplying by a curve equation and evaluating on point sets, then
uses dimension counting and Bézout-type bounds to find multiples of a curve and compute
restricted box dimensions.
-/

import Mathlib
import P.AdditionalResults.B.BidegreeBoxesAndPlaneCurves
import P.AdditionalResults.B.BidegreeBoxSubmoduleAndCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open Polynomial

variable {L : Type} [Field L]

namespace C

noncomputable def divisionDefectMap {W : Type*} [AddCommGroup W] [Module L W] (SampleDomain : L[X][X])
    (hOrderAux : W →ₗ[L] L[X][X]) (r s : ℕ) : (W × boxSubmodule (L := L) r s) →ₗ[L] L[X][X] :=
  hOrderAux.comp (LinearMap.fst L W (boxSubmodule r s)) - (LinearMap.mulLeft L SampleDomain).comp
    ((boxSubmodule r s).subtype.comp (LinearMap.snd L W (boxSubmodule r s)))

theorem divisionDefectMap_apply {W : Type*} [AddCommGroup W] [Module L W] (SampleDomain : L[X][X])
    (hOrderAux : W →ₗ[L] L[X][X]) (r s : ℕ) (x : W × boxSubmodule (L := L) r s) :
    divisionDefectMap SampleDomain hOrderAux r s x = hOrderAux x.1 - SampleDomain * (x.2 : L[X][X]) := rfl

noncomputable def constCoeffLinear : L[X] →ₗ[L] L[X][X] where
  toFun u := C u
  map_add' u v := map_add C u v
  map_smul' c u := by simp [Polynomial.smul_C]

noncomputable def mulSubConstMap (G : L[X][X]) (r s n : ℕ) :
    (boxSubmodule (L := L) r s × degreeLT L n) →ₗ[L] L[X][X] :=
  (LinearMap.mulRight L G).comp ((boxSubmodule r s).subtype.comp (LinearMap.fst L _ _)) -
    constCoeffLinear.comp ((degreeLT L n).subtype.comp (LinearMap.snd L _ _))

theorem mulSubConstMap_apply (G : L[X][X]) (r s n : ℕ) (c : boxSubmodule (L := L) r s × degreeLT L n) :
    mulSubConstMap G r s n c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) := rfl

noncomputable def mulLeftBox (SampleDomain : L[X][X]) (r s : ℕ) : boxSubmodule (L := L) r s →ₗ[L] L[X][X] :=
  (LinearMap.mulLeft L SampleDomain).comp (boxSubmodule r s).subtype

theorem curveMul_apply (SampleDomain : L[X][X]) (r s : ℕ) (R : boxSubmodule (L := L) r s) :
    mulLeftBox SampleDomain r s R = SampleDomain * (R : L[X][X]) := rfl

end C

theorem exists_ne_zero_dvd_of_finrank_lt2 {SampleDomain : L[X][X]} (hMeas3 : SampleDomain ≠ 0) {p q : ℕ} (hp : degreeInX SampleDomain ≤ p) (hq : yDegree SampleDomain ≤ q)
    {W : Type*} [AddCommGroup W] [Module L W] (hOrderAux : W →ₗ[L] L[X][X])
    (hps : ∀ c, hOrderAux c ∈ box p q)
    (hW : (p + 1) * (q + 1) - (p + 1 - degreeInX SampleDomain) * (q + 1 - yDegree SampleDomain) < Module.finrank L W) :
    ∃ c, c ≠ 0 ∧ SampleDomain ∣ hOrderAux c := by
  classical
  set a := degreeInX SampleDomain
  set b := yDegree SampleDomain
  have hmem : ∀ x : W × TwoEmbeddingInterpolation.C.boxSubmodule (L := L) (p - a) (q - b),
      hOrderAux x.1 - SampleDomain * (x.2 : L[X][X]) ∈ TwoEmbeddingInterpolation.C.boxSubmodule (L := L) p q := by
    intro x
    have h1 := TwoEmbeddingInterpolation.C.mul_mem_box (p := a) (q := b) ⟨le_rfl, le_rfl⟩
      (TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff.mp x.2.2)
    have h2 := TwoEmbeddingInterpolation.C.box_mono (L := L) (by omega : a + (p - a) ≤ p) (by omega : b + (q - b) ≤ q) h1
    exact (TwoEmbeddingInterpolation.C.boxSubmodule p q).sub_mem (hps x.1) h2
  obtain ⟨T, hT⟩ : ∃ T : (W × TwoEmbeddingInterpolation.C.boxSubmodule (L := L) (p - a) (q - b)) →ₗ[L]
      TwoEmbeddingInterpolation.C.boxSubmodule (L := L) p q, ∀ x, (T x : L[X][X]) = hOrderAux x.1 - SampleDomain * (x.2 : L[X][X]) :=
    ⟨LinearMap.codRestrict _ (TwoEmbeddingInterpolation.C.divisionDefectMap SampleDomain hOrderAux (p - a) (q - b)) hmem, fun x => rfl⟩
  have hpos : 0 < Module.finrank L W := lt_of_le_of_lt (Nat.zero_le _) hW
  have : FiniteDimensional L W := Module.finite_of_finrank_pos hpos
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  have hle : Module.finrank L (LinearMap.range T) ≤ (p + 1) * (q + 1) := by
    rw [← TwoEmbeddingInterpolation.finrank_bidegree_space (L := L) p q]
    exact Submodule.finrank_le _
  rw [Module.finrank_prod, TwoEmbeddingInterpolation.finrank_bidegree_space] at hrn
  have hKer : 0 < Module.finrank L (LinearMap.ker T) := by
    have e : p - a + 1 = p + 1 - a := by omega
    have e' : q - b + 1 = q + 1 - b := by omega
    rw [e, e'] at hrn
    generalize Module.finrank L (LinearMap.ker T) = K at hrn ⊢
    generalize Module.finrank L (LinearMap.range T) = boundedStrip at hrn hle
    generalize Module.finrank L W = F at hrn hW
    generalize (p + 1) * (q + 1) = X at hle hW
    generalize (p + 1 - a) * (q + 1 - b) = Y at hrn hW
    omega
  have hNonzero : LinearMap.ker T ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hKer
    exact lt_irrefl 0 hKer
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNonzero
  rw [LinearMap.mem_ker] at hx
  have hx' : hOrderAux x.1 - SampleDomain * (x.2 : L[X][X]) = 0 := by
    have := congrArg Subtype.val hx
    rw [hT] at this
    simpa using this
  refine ⟨x.1, ?_, ⟨x.2, sub_eq_zero.mp hx'⟩⟩
  intro h1
  apply hx0
  have h2 : SampleDomain * (x.2 : L[X][X]) = 0 := by
    rw [h1, map_zero, zero_sub, neg_eq_zero] at hx'
    exact hx'
  have h3 : (x.2 : L[X][X]) = 0 := (mul_eq_zero.mp h2).resolve_left hMeas3
  exact Prod.ext h1 (Subtype.ext h3)

namespace C

theorem card_curvePoints_le_of_fst_mem {m : ℕ} {SampleDomain : L[X][X]} (hMeas3 : IsAdmissibleCurve m SampleDomain) (Z : Finset (L × L))
    (hDataZ : ∀ z ∈ Z, z ∈ zeroLocus3 SampleDomain) (S : Finset L) (hS : ∀ z ∈ Z, z.1 ∈ S) :
    Z.card ≤ S.card * yDegree SampleDomain := by
  classical
  calc Z.card ≤ yDegree SampleDomain * (Z.image Prod.fst).card := by
        apply Finset.card_le_mul_card_image
        intro x _
        have : ((Z.filter fun z => z.1 = x).image Prod.snd).card =
            (Z.filter fun z => z.1 = x).card := by
          apply Finset.card_image_of_injOn
          intro hOneLeZ2 hLt topGram hz2 h
          rw [Finset.mem_coe, Finset.mem_filter] at hLt hz2
          exact Prod.ext (hLt.2.trans hz2.2.symm) h
        rw [← this]
        apply TwoEmbeddingInterpolation.C.card_fibre_le_yDegree hMeas3 x
        intro y hy
        simp only [Finset.mem_image, Finset.mem_filter] at hy
        obtain ⟨z, ⟨hz, hzx⟩, rfl⟩ := hy
        subst hzx
        exact hDataZ z hz
    _ ≤ yDegree SampleDomain * S.card := by
        apply Nat.mul_le_mul_left
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_image] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        exact hS z hz
    _ = S.card * yDegree SampleDomain := Nat.mul_comm _ _

end C

theorem card_common_zeros_le_of_not_dvd {m : ℕ} {SampleDomain : L[X][X]} (hMeas3 : IsAdmissibleCurve m SampleDomain) {p q : ℕ} {G : L[X][X]}
    (hG : G ∈ box p q) (hdvd : ¬ SampleDomain ∣ G) (Z : Finset (L × L))
    (hDataZ : ∀ z ∈ Z, z ∈ zeroLocus3 SampleDomain ∧ z ∈ zeroLocus3 G) : Z.card ≤ m ^ 2 * (p + q) := by
  classical
  have hA7 := hMeas3.2.1
  have ham := hMeas3.2.2.1
  have hb1 := hMeas3.2.2.2.1
  have hSizeEq2 := hMeas3.2.2.2.2
  have hm : 1 ≤ m := hA7.trans ham
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    set g := G.coeff 0 with hgDef
    have hGNonneg : G = C g := eq_C_of_natDegree_le_zero hG.2
    have hg : g ≠ 0 := by
      intro h
      apply hdvd
      rw [hGNonneg, h, C_0]
      exact dvd_zero _
    have hgDegree : g.natDegree ≤ p := by
      have := hG.1
      rw [hGNonneg] at this
      unfold degreeInX at this
      rw [Bivariate.swap_C, natDegree_map_eq_of_injective C_injective] at this
      exact this
    have h1 := TwoEmbeddingInterpolation.C.card_curvePoints_le_of_fst_mem hMeas3 Z (fun z hz => (hDataZ z hz).1) g.roots.toFinset (by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
      have := (hDataZ z hz).2
      change G.evalEval z.1 z.2 = 0 at this
      rw [hGNonneg, evalEval_C] at this
      exact this)
    have h2 : g.roots.toFinset.card ≤ p :=
      ((Multiset.toFinset_card_le _).trans (card_roots' g)).trans hgDegree
    calc Z.card ≤ _ := h1
      _ ≤ p * m := Nat.mul_le_mul h2 hSizeEq2
      _ ≤ m ^ 2 * (p + 0) := by
          rw [add_zero]
          nlinarith [Nat.mul_le_mul_left (p * m) hm]
  · set a := degreeInX SampleDomain with haDef
    set b := yDegree SampleDomain with hbDef2
    set n := p * b + a * q with hn
    have hpn : p ≤ n := le_trans (Nat.le_mul_of_pos_right p hb1) (Nat.le_add_right _ _)
    have han : a ≤ n := le_trans (Nat.le_mul_of_pos_right a hq) (Nat.le_add_left _ _)
    obtain ⟨hOrderAux, hExpansionSpec2⟩ : ∃ hOrderAux : (TwoEmbeddingInterpolation.C.boxSubmodule (L := L) (n - p) (b - 1) × degreeLT L (n + 1))
        →ₗ[L] L[X][X], ∀ c, hOrderAux c = (c.1 : L[X][X]) * G - C (c.2 : L[X]) :=
      ⟨TwoEmbeddingInterpolation.C.mulSubConstMap G (n - p) (b - 1) (n + 1), fun c => rfl⟩
    have hps : ∀ c, hOrderAux c ∈ box n (q + b - 1) := by
      intro c
      rw [hExpansionSpec2]
      have h1 : (c.1 : L[X][X]) * G ∈ box n (q + b - 1) := by
        have := TwoEmbeddingInterpolation.C.mul_mem_box (TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff.mp c.1.2) hG
        exact TwoEmbeddingInterpolation.C.box_mono (by omega) (by omega) this
      have h2 : (C (c.2 : L[X]) : L[X][X]) ∈ box n (q + b - 1) := by
        have := TwoEmbeddingInterpolation.C.C_mem_box_natDegree (TwoEmbeddingInterpolation.C.natDegree_le_of_mem_degreeLT c.2.2)
        exact TwoEmbeddingInterpolation.C.box_mono le_rfl (Nat.zero_le _) this
      exact (TwoEmbeddingInterpolation.C.boxSubmodule n (q + b - 1)).sub_mem h1 h2
    have hResult3 : Module.finrank L (TwoEmbeddingInterpolation.C.boxSubmodule (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) =
        (n - p + 1) * (b - 1 + 1) + (n + 1) := by
      rw [Module.finrank_prod, TwoEmbeddingInterpolation.finrank_bidegree_space, (Polynomial.degreeLTEquiv L (n + 1)).finrank_eq,
        Module.finrank_fin_fun]
    have hW : (n + 1) * (q + b - 1 + 1) - (n + 1 - a) * (q + b - 1 + 1 - b) <
        Module.finrank L (TwoEmbeddingInterpolation.C.boxSubmodule (L := L) (n - p) (b - 1) × degreeLT L (n + 1)) := by
      rw [hResult3]
      have e1 : q + b - 1 + 1 = q + b := by omega
      have e2 : q + b - b = q := by omega
      have e3 : b - 1 + 1 = b := by omega
      rw [e1, e2, e3]
      have hle : (n + 1 - a) * q ≤ (n + 1) * (q + b) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_add_right _ _)
      have ha' : a ≤ n + 1 := by omega
      have hnz : (n : ℤ) = p * b + a * q := by rw [hn]; push_cast; ring
      zify [hle, ha', hpn]
      nlinarith [hnz]
    obtain ⟨c, hc0, hc⟩ := TwoEmbeddingInterpolation.exists_ne_zero_dvd_of_finrank_lt2 (TwoEmbeddingInterpolation.C.IsAdmissibleCurve.ne_zero2 hMeas3) (p := n) (q := q + b - 1) han (by omega) hOrderAux hps hW
    rw [hExpansionSpec2] at hc
    have hR : (c.2 : L[X]) ≠ 0 := by
      intro hRBound
      apply hc0
      have hP : (c.1 : L[X][X]) = 0 := by
        rw [hRBound, C_0, sub_zero] at hc
        have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp hMeas3.1
        rcases hprime.dvd_or_dvd hc with h | h
        · obtain ⟨S, hS⟩ := h
          by_contra hNonzero
          have hS0 : S ≠ 0 := by
            rintro rfl
            rw [mul_zero] at hS
            exact hNonzero hS
          have := (TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff.mp c.1.2).2
          rw [hS, TwoEmbeddingInterpolation.C.yDegree_mul (TwoEmbeddingInterpolation.C.IsAdmissibleCurve.ne_zero2 hMeas3) hS0] at this
          omega
        · exact absurd h hdvd
      exact Prod.ext (Subtype.ext (by simpa using hP)) (Subtype.ext (by simpa using hRBound))
    have hroots : ∀ z ∈ Z, z.1 ∈ (c.2 : L[X]).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, mem_roots hR, IsRoot.def]
      have h1 := evalEval_dvd z.1 z.2 hc
      have hEvalEvalZero : SampleDomain.evalEval z.1 z.2 = 0 := (hDataZ z hz).1
      have hGZero2 : G.evalEval z.1 z.2 = 0 := (hDataZ z hz).2
      rw [hEvalEvalZero, zero_dvd_iff, evalEval_sub, evalEval_mul, evalEval_C, hGZero2, mul_zero, zero_sub,
        neg_eq_zero] at h1
      exact h1
    have hcard := TwoEmbeddingInterpolation.C.card_curvePoints_le_of_fst_mem hMeas3 Z (fun z hz => (hDataZ z hz).1) _ hroots
    have hrc : (c.2 : L[X]).roots.toFinset.card ≤ n :=
      ((Multiset.toFinset_card_le _).trans (card_roots' _)).trans
        (TwoEmbeddingInterpolation.C.natDegree_le_of_mem_degreeLT c.2.2)
    calc Z.card ≤ _ := hcard
      _ ≤ n * b := Nat.mul_le_mul_right _ hrc
      _ = p * (b * b) + q * (a * b) := by rw [hn]; ring
      _ ≤ p * (m * m) + q * (m * m) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hSizeEq2 hSizeEq2))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul ham hSizeEq2))
      _ = m ^ 2 * (p + q) := by ring

namespace C

noncomputable def evalOnLinearMap (Z : Set (L × L)) : L[X][X] →ₗ[L] (Z → L) where
  toFun G := fun z => G.evalEval z.1.1 z.1.2
  map_add' := by
    intro G H
    funext z
    exact evalEval_add _ _ G H
  map_smul' := by
    intro c G
    funext z
    simp [evalEval_smul]

theorem evalOnSet_apply (Z : Set (L × L)) (G : L[X][X]) (z : Z) :
    evalOnLinearMap Z G z = G.evalEval z.1.1 z.1.2 := rfl

noncomputable def restrictedBoxSpace (Z : Set (L × L)) (p q : ℕ) : Submodule L (Z → L) :=
  (boxSubmodule p q).map (evalOnLinearMap Z)

end C

theorem curve_evaluation_finrank {m k : ℕ} {SampleDomain : L[X][X]} (hMeas3 : IsAdmissibleCurve m SampleDomain) {Z : Set (L × L)}
    (hDataZ : Z ⊆ zeroLocus3 SampleDomain) (TraceOrthogonalAndProjectionBounds : Finset (L × L)) (hOneLeZ : (TraceOrthogonalAndProjectionBounds : Set (L × L)) ⊆ Z)
    (hcard : 2 * m ^ 2 * k < TraceOrthogonalAndProjectionBounds.card) (hk : m ≤ k) :
    (∀ f ∈ C.restrictedBoxSpace Z k k, (∀ z : Z, (z : L × L) ∈ TraceOrthogonalAndProjectionBounds → f z = 0) → f = 0) ∧
      Module.finrank L (C.restrictedBoxSpace Z k k) = (degreeInX SampleDomain + yDegree SampleDomain) * (k + 1) - degreeInX SampleDomain * yDegree SampleDomain := by
  classical
  have hDvdOfVanish : ∀ G : L[X][X], G ∈ box k k → (∀ z ∈ TraceOrthogonalAndProjectionBounds, z ∈ zeroLocus3 G) → SampleDomain ∣ G := by
    intro G hG h0
    by_contra hnd
    have h1 := TwoEmbeddingInterpolation.card_common_zeros_le_of_not_dvd hMeas3 hG hnd TraceOrthogonalAndProjectionBounds (fun z hz => ⟨hDataZ (hOneLeZ hz), h0 z hz⟩)
    have h2 : TraceOrthogonalAndProjectionBounds.card ≤ 2 * m ^ 2 * k := by
      calc TraceOrthogonalAndProjectionBounds.card ≤ m ^ 2 * (k + k) := h1
        _ = 2 * m ^ 2 * k := by ring
    exact absurd hcard (not_lt.mpr h2)
  have hEvalZero : ∀ G : L[X][X], SampleDomain ∣ G → ∀ z ∈ Z, z ∈ zeroLocus3 G := by
    intro G hG z hz
    obtain ⟨R, rfl⟩ := hG
    show Polynomial.evalEval z.1 z.2 (SampleDomain * R) = 0
    have h := hDataZ hz
    change SampleDomain.evalEval z.1 z.2 = 0 at h
    rw [evalEval_mul, h, zero_mul]
  refine ⟨?_, ?_⟩
  · intro f hf h0
    obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
    have hd := hDvdOfVanish G hG (fun z hz => h0 ⟨z, hOneLeZ hz⟩ hz)
    funext z
    exact hEvalZero G hd z z.2
  · set a := degreeInX SampleDomain
    set b := yDegree SampleDomain
    have hak : a ≤ k := hMeas3.2.2.1.trans hk
    have hbAux3 : b ≤ k := hMeas3.2.2.2.2.trans hk
    obtain ⟨T, hT, hrange⟩ : ∃ T : TwoEmbeddingInterpolation.C.boxSubmodule (L := L) k k →ₗ[L] (Z → L),
        (∀ G, T G = TwoEmbeddingInterpolation.C.evalOnLinearMap Z (G : L[X][X])) ∧ LinearMap.range T = TwoEmbeddingInterpolation.C.restrictedBoxSpace Z k k :=
      ⟨(TwoEmbeddingInterpolation.C.evalOnLinearMap Z).comp (TwoEmbeddingInterpolation.C.boxSubmodule k k).subtype, fun G => rfl, by
        rw [LinearMap.range_comp, Submodule.range_subtype]
        rfl⟩
    have hmem : ∀ R : TwoEmbeddingInterpolation.C.boxSubmodule (L := L) (k - a) (k - b),
        SampleDomain * (R : L[X][X]) ∈ TwoEmbeddingInterpolation.C.boxSubmodule (L := L) k k := by
      intro R
      have := TwoEmbeddingInterpolation.C.mul_mem_box (p := a) (q := b) ⟨le_rfl, le_rfl⟩ (TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff.mp R.2)
      exact TwoEmbeddingInterpolation.C.box_mono (by omega) (by omega) this
    obtain ⟨M, hM⟩ : ∃ M : TwoEmbeddingInterpolation.C.boxSubmodule (L := L) (k - a) (k - b) →ₗ[L]
        TwoEmbeddingInterpolation.C.boxSubmodule (L := L) k k, ∀ R, (M R : L[X][X]) = SampleDomain * (R : L[X][X]) :=
      ⟨LinearMap.codRestrict _ (TwoEmbeddingInterpolation.C.mulLeftBox SampleDomain (k - a) (k - b)) hmem, fun R => rfl⟩
    have hMInjective : Function.Injective M := by
      intro R S h
      have h' : SampleDomain * (R : L[X][X]) = SampleDomain * S := by
        rw [← hM, ← hM]
        exact congrArg Subtype.val h
      exact Subtype.ext (mul_left_cancel₀ (TwoEmbeddingInterpolation.C.IsAdmissibleCurve.ne_zero2 hMeas3) h')
    have hKer : LinearMap.range M = LinearMap.ker T := by
      ext G
      constructor
      · rintro ⟨R, rfl⟩
        rw [LinearMap.mem_ker]
        funext z
        rw [hT]
        exact hEvalZero _ ⟨R, hM R⟩ z z.2
      · intro hG
        rw [LinearMap.mem_ker] at hG
        have hd := hDvdOfVanish G (TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff.mp G.2) (fun z hz => by
          have := congrFun hG ⟨z, hOneLeZ hz⟩
          rw [hT] at this
          exact this)
        obtain ⟨R, hR, hGBound4⟩ := TwoEmbeddingInterpolation.C.exists_cofactor_mem_box (TwoEmbeddingInterpolation.C.IsAdmissibleCurve.ne_zero2 hMeas3)
          (TwoEmbeddingInterpolation.C.mem_boxSubmodule_iff.mp G.2) hd
        exact ⟨⟨R, hR⟩, Subtype.ext (by rw [hM]; exact hGBound4.symm)⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [hrange, ← hKer, LinearMap.finrank_range_of_inj hMInjective, TwoEmbeddingInterpolation.finrank_bidegree_space, TwoEmbeddingInterpolation.finrank_bidegree_space] at hrn
    have hab : a * b ≤ (a + b) * (k + 1) := Nat.mul_le_mul (Nat.le_add_right a b) (by omega)
    zify [hak, hbAux3] at hrn
    zify [hab]
    linear_combination hrn

end TwoEmbeddingInterpolation
