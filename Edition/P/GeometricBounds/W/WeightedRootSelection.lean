/- Reading edition
Picks among bounded weighted roots of nonzero coordinates one of maximal value, using zpow
valuation monotonicity and iterated growth comparisons to deduce a weighted root bound.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open ArithmeticCore.V.Vojta

private lemma algOfSize_mono50 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, ⟨hHLe, hsum⟩, hHouseZero⟩ := hx
  exact ⟨H, hH, ⟨hHLe.trans h, hsum.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hHouseZero⟩

private lemma self_le_apply11 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b := by
  have h1 : b < (b + 2) ^ (b + 2) := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) (b + 2))
  exact (h1.trans_le (hG.2 b)).le

private lemma growth_growth_le_iterate {G : ℕ → ℕ} (hG : Good G) (s : ℕ) : G (G s) ≤ G^[99] s := by
  have hIdLe : id ≤ G := self_le_apply11 hG
  exact Function.monotone_iterate_of_id_le hIdLe (show 2 ≤ 99 by norm_num) s

private lemma ne_zero_of_zpow_eq {K : Type} [Field K] {a b : K} {w : ℤ} (hw : 0 < w) (h : a ^ w = b) (hb : b ≠ 0) :
    a ≠ 0 := by
  rintro rfl
  exact hb (h ▸ zero_zpow w hw.ne')

private lemma valuation_zpow_le {K : Type} [Field K] (O : ValuationSubring K) {a c : K} {w : ℤ} (hw : 0 ≤ w)
    (h : O.valuation a ≤ O.valuation c) : O.valuation (a ^ w) ≤ O.valuation (c ^ w) := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hw
  simp only [zpow_natCast, map_pow]
  exact pow_le_pow_left' h k

namespace System
variable (Q : System) {n : ℕ} (X : DifferentialField n)

private lemma exists_max_weighted_root {Γ : Type} [LinearOrder Γ] (v : X.K → Γ) (s : ℕ) (z : Fin Q.r × (Fin Q.N → X.K))
    (hw : ∀ p ∈ Q.additional_joint_input_proof, 0 < Q.wt p) (hNonzero : ∃ p ∈ Q.additional_joint_input_proof, z.2 p ≠ 0)
    (hRoots22 : ∀ p ∈ Q.additional_joint_input_proof, ∃ a, AlgOfSize2 s X.τ a ∧ a ^ Q.wt p = z.2 p) :
    ∃ m : X.K, m ≠ 0 ∧ AlgOfSize2 s X.τ m ∧ (∃ p ∈ Q.additional_joint_input_proof, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.additional_joint_input_proof, z.2 p = 0 ∨ ∃ a', AlgOfSize2 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m := by
  classical
  choose! rootOf hrNeTop using hRoots22
  set S := Q.additional_joint_input_proof.filter fun p => z.2 p ≠ 0
  have hSNonempty : S.Nonempty := by
    obtain ⟨p, hp, hz⟩ := hNonzero
    exact ⟨p, Finset.mem_filter.2 ⟨hp, hz⟩⟩
  obtain ⟨p₁, hp₁, hmax⟩ := S.exists_max_image (fun p => v (rootOf p)) hSNonempty
  obtain ⟨hpMem7, hpFilter⟩ := Finset.mem_filter.1 hp₁
  refine ⟨rootOf p₁, ne_zero_of_zpow_eq (hw p₁ hpMem7) (hrNeTop p₁ hpMem7).2 hpFilter, (hrNeTop p₁ hpMem7).1,
    ⟨p₁, hpMem7, (hrNeTop p₁ hpMem7).2⟩, fun p hp => ?_⟩
  by_cases hz : z.2 p = 0
  · exact Or.inl hz
  · exact Or.inr ⟨rootOf p, (hrNeTop p hp).1, (hrNeTop p hp).2, hmax p (Finset.mem_filter.2 ⟨hp, hz⟩)⟩

end System

theorem bounded_weighted_roots : RootSelectionFromSize := by
  classical
  intro G G' hGrowthPair hAssump s n Q X x Γ _ v hQ hR
  obtain ⟨_, hRData, ⟨hPAux, -, hcard, -, -⟩, hForms⟩ := hR
  have hw : ∀ p ∈ Q.additional_joint_input_proof, 0 < Q.wt p := hQ.weights.2.2
  have hPoint := hQ.point X.K x hPAux
  have hM : ∀ z ∈ Q.forms2 x, ∃ m : X.K, m ≠ 0 ∧ AlgOfSize2 s X.τ m ∧ (∃ p ∈ Q.additional_joint_input_proof, m ^ Q.wt p = z.2 p) ∧
      ∀ p ∈ Q.additional_joint_input_proof, z.2 p = 0 ∨ ∃ a', AlgOfSize2 s X.τ a' ∧ a' ^ Q.wt p = z.2 p ∧ v a' ≤ v m :=
    fun z hz => Q.exists_max_weighted_root X v s z hw (hPoint.2.2.1 z hz) (hForms z hz).2
  choose! M hMNe3 hMSize hExistsPoint2 hMaximal4 using hM
  have hfin : (Q.forms2 x).Finite := Set.finite_of_encard_le_coe hcard
  set T := hfin.toFinset
  have hTNonempty : T.Nonempty := ⟨(Q.base, x), hfin.mem_toFinset.2 hPoint.1⟩
  obtain ⟨z₀, hzMinMem, hz0Min⟩ := T.exists_min_image (fun z => v (M z)) hTNonempty
  have hz₀ : z₀ ∈ Q.forms2 x := hfin.mem_toFinset.1 hzMinMem
  have hTcard : T.card ≤ s := by
    have := hfin.encard_eq_coe_toFinset_card ▸ hcard
    exact_mod_cast this
  let c : Fin T.card → X.K := fun i => M (T.equivFin.symm i).1
  have hEnumMem : ∀ i, (T.equivFin.symm i).1 ∈ Q.forms2 x := fun i => hfin.mem_toFinset.1 (T.equivFin.symm i).2
  let E : IndependentParameterField := { K := X.K, τ := Fin n, y := X.τ, indep := hRData.1 }
  have hGGLe : G (G s) ≤ G' s := (growth_growth_le_iterate hGrowthPair.1 s).trans (hGrowthPair.2 s)
  have hsG : s ≤ G' s := (self_le_apply11 hGrowthPair.1 s).trans ((self_le_apply11 hGrowthPair.1 (G s)).trans hGGLe)
  refine ⟨M z₀, T.card, c, hMNe3 z₀ hz₀, hMSize z₀ hz₀, ⟨hTcard, fun i => hMSize _ (hEnumMem i)⟩,
    ⟨hTcard.trans hsG, fun i => ?_⟩, fun i => ⟨hMNe3 _ (hEnumMem i), hz0Min _ (T.equivFin.symm i).2⟩, ?_,
    z₀, hz₀, hMaximal4 z₀ hz₀⟩
  ·
    have hAssumpE := hAssump.1 E
    have hinv : AlgOfSize2 (G s) X.τ (c i)⁻¹ := (hAssumpE s (c i) (c i) (hMSize _ (hEnumMem i)) (hMSize _ (hEnumMem i))).2.2.2.1
    have ha : AlgOfSize2 (G s) X.τ (M z₀) := algOfSize_mono50 (self_le_apply11 hGrowthPair.1 s) (hMSize z₀ hz₀)
    have hmul := (hAssumpE (G s) (M z₀) (c i)⁻¹ ha hinv).2.1
    show AlgOfSize2 (G' s) X.τ (M z₀ / c i)
    rw [div_eq_mul_inv]
    exact algOfSize_mono50 hGGLe hmul
  ·
    intro O hO z hz
    obtain ⟨p, hp, hpz⟩ := hExistsPoint2 z hz
    refine ⟨p, hp, ?_⟩
    set i := T.equivFin ⟨z, hfin.mem_toFinset.2 hz⟩
    have hci : c i = M z := by simp [c, i]
    have hq : O.valuation (M z₀ / M z) ≤ 1 := hci ▸ O.valuation_le_one ⟨M z₀ / c i, hO.2 i⟩
    have hValNe : O.valuation (M z) ≠ 0 := by simpa using hMNe3 z hz
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hValNe)] at hq
    rw [← hpz]
    exact valuation_zpow_le O (hw p hp).le hq

end ArithmeticCore.MilnorWood2.Cone
