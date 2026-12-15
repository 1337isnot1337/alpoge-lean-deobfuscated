/- Reading edition
Defines the Galois group action on places of an extension field and shows stabilizers have
cardinality equal to the ramification index, using order preservation and uniformizer
residue ratios to detect automorphisms.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace GaloisPlaces2

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E]

private theorem place_ext2 {P P' : Place5 k E} (h : P.R = P'.R) : P = P' := by
  cases P; cases P'; cases h; rfl

private noncomputable abbrev placeGaloisAction : MulAction (E ≃ₐ[F] E) (Place5 k E) where
  smul σ Q := Q.mapPlace (SemilinearFieldIso.ofAlgEquiv2 σ)
  one_smul Q := place_ext2 <| by
    ext x
    exact Iff.rfl
  mul_smul σ τ Q := place_ext2 <| by
    ext x
    exact Iff.rfl

attribute [local instance] placeGaloisAction

private theorem restriction_smul_eq [FiniteDimensional F E] (σ : E ≃ₐ[F] E) (Q : Place5 k E) :
    (σ • Q).le_ack_five_factorial_add F = Q.le_ack_five_factorial_add F := place_ext2 <| by
  ext a
  change algebraMap F E a ∈ Q.R.comap _ ↔ algebraMap F E a ∈ Q.R
  simp [SemilinearFieldIso.ofAlgEquiv2]

private theorem order_smul_apply (orderTransport2 : orderTransport) [IsCurveFunctionField k E] (σ : E ≃ₐ[F] E) (Q : Place5 k E)
    (f : E) : (σ • Q).order3 (σ f) = Q.order3 f :=
  (orderTransport2 k E E (SemilinearFieldIso.ofAlgEquiv2 σ) Q f).1

private theorem ramIndex_smul (orderTransport2 : orderTransport) [IsCurveFunctionField k E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (Q : Place5 k E) : (σ • Q).ramificationIndex F = Q.ramificationIndex F := by
  unfold Place5.ramificationIndex
  rw [restriction_smul_eq]
  have h := order_smul_apply orderTransport2 σ Q (algebraMap F E (Q.le_ack_five_factorial_add F).uniformizer5)
  rw [AlgEquiv.commutes] at h
  rw [h]

private theorem card_stabilizer_eq_ramIndex (placeTransitivity : galoisTransitive) (hSR : fundamentalIdentity) (orderTransport2 : orderTransport)
    [FiniteDimensional F E] [IsGalois F E] [IsCurveFunctionField k F] [IsCurveFunctionField k E] (Q : Place5 k E) :
    Nat.card (MulAction.stabilizer (E ≃ₐ[F] E) Q) = Q.ramificationIndex F := by
  obtain ⟨S, hS, hsum⟩ := hSR k F E (Q.le_ack_five_factorial_add F)
  have hRestrictEq : ∀ Q' ∈ S, Q'.ramificationIndex F = Q.ramificationIndex F := by
    intro Q' hQ'
    obtain ⟨σ, rfl⟩ := placeTransitivity k F E Q Q' ((hS Q').2 hQ').symm
    exact ramIndex_smul orderTransport2 σ Q
  rw [Finset.sum_congr rfl hRestrictEq, Finset.sum_const, smul_eq_mul] at hsum
  have hOrbit : MulAction.orbit (E ≃ₐ[F] E) Q = (S : Set (Place5 k E)) := by
    ext Q'
    simp only [MulAction.mem_orbit_iff, Finset.mem_coe, ← hS]
    constructor
    · rintro ⟨σ, rfl⟩
      exact restriction_smul_eq σ Q
    · intro h
      exact placeTransitivity k F E Q Q' h.symm
  have hidx := MulAction.index_stabilizer (E ≃ₐ[F] E) Q
  rw [hOrbit, Set.ncard_coe_finset] at hidx
  have hmul := (MulAction.stabilizer (E ≃ₐ[F] E) Q).card_mul_index
  rw [hidx, IsGalois.card_aut_eq_finrank, ← hsum, mul_comm (S.card)] at hmul
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Q, (hS Q).1 rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

private theorem order_zero8 (Q : Place5 k E) : Q.order3 0 = 0 := by
  have hOrderSet : {n : ℕ | ∃ h : (0 : E) ∈ Q.R, (⟨0, h⟩ : Q.R) ∈ (IsLocalRing.maximalIdeal Q.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨Q.R.zero_mem, Submodule.zero_mem _⟩
  unfold Place5.order3 Place5.idealOrder2
  split_ifs with h0
  · rw [hOrderSet, Nat.sSup_of_not_bddAbove not_bddAbove_univ, Nat.cast_zero]
  · exact absurd Q.R.zero_mem h0

section FieldScaling

variable (hRatioBound3 : OrderMul) (hMemSpec2 : upperTailAdd) (hClosure16 : orderConstZero) [IsCurveFunctionField k E] (Q : Place5 k E)
include hRatioBound3 hClosure16

omit hRatioBound3 in
private theorem order_one11 : Q.order3 (1 : E) = 0 := by
  simpa using hClosure16 k E Q 1 one_ne_zero

private theorem order_inv10 {a : E} (ha : a ≠ 0) : Q.order3 a⁻¹ = -Q.order3 a := by
  have h := hRatioBound3 k E Q a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, order_one11 hClosure16] at h
  omega

private theorem order_ge_neg {n : ℤ} {a : E} (h : Q.OrderAtLeast3 n a) : Q.OrderAtLeast3 n (-a) := by
  unfold Place5.OrderAtLeast3 at *
  by_cases ha : a = 0
  · left
    simp [ha]
  right
  have hm1 : Q.order3 (-1 : E) = 0 := by simpa using hClosure16 k E Q (-1) (by norm_num)
  rw [neg_eq_neg_one_mul, hRatioBound3 k E Q _ _ (by norm_num) ha, hm1, zero_add]
  exact h.resolve_left ha

include hMemSpec2 in
private theorem order_ge_sub {n : ℤ} {a b : E} (ha : Q.OrderAtLeast3 n a) (hb : Q.OrderAtLeast3 n b) : Q.OrderAtLeast3 n (a - b) := by
  rw [sub_eq_add_neg]
  exact hMemSpec2 k E Q n a (-b) ha (order_ge_neg hRatioBound3 hClosure16 Q hb)

omit hClosure16 in
private theorem order_ge_mul {m n : ℤ} {a b : E} (ha : Q.OrderAtLeast3 m a) (hb : Q.OrderAtLeast3 n b) :
    Q.OrderAtLeast3 (m + n) (a * b) := by
  unfold Place5.OrderAtLeast3 at *
  by_cases a0 : a = 0
  · left
    simp [a0]
  by_cases hbZero6 : b = 0
  · left
    simp [hbZero6]
  right
  rw [hRatioBound3 k E Q a b a0 hbZero6]
  have := ha.resolve_left a0
  have := hb.resolve_left hbZero6
  omega

omit hRatioBound3 hClosure16 [IsCurveFunctionField k E] in
private theorem order_ge_mono {m n : ℤ} {a : E} (hmn : m ≤ n) (h : Q.OrderAtLeast3 n a) : Q.OrderAtLeast3 m a := by
  unfold Place5.OrderAtLeast3 at *
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (hmn.trans h)

omit hRatioBound3 hClosure16 [IsCurveFunctionField k E] in
private theorem eq_zero_of_orderGe_all {d : E} (h : ∀ j : ℕ, Q.OrderAtLeast3 j d) : d = 0 := by
  by_contra hd
  have h1 := (h ((Q.order3 d).toNat + 1)).resolve_left hd
  have h2 := Int.self_le_toNat (Q.order3 d)
  push_cast at h1
  omega

include hMemSpec2 in
private theorem uniformizer_add_high_order {a b : E} (ha : Q.order3 a = 1) (a0 : a ≠ 0) (hb : Q.OrderAtLeast3 2 b) :
    a + b ≠ 0 ∧ Q.order3 (a + b) = 1 := by
  have hnot : ¬ Q.OrderAtLeast3 2 (a + b) := by
    intro h
    have h' : Q.OrderAtLeast3 2 a := by simpa using order_ge_sub hRatioBound3 hMemSpec2 hClosure16 Q h hb
    have := h'.resolve_left a0
    omega
  have hab : a + b ≠ 0 := fun h => hnot (Or.inl h)
  have h1 : Q.OrderAtLeast3 1 (a + b) :=
    hMemSpec2 k E Q 1 a b (Or.inr ha.ge) (order_ge_mono Q (by norm_num) hb)
  refine ⟨hab, ?_⟩
  have := h1.resolve_left hab
  have : ¬ 2 ≤ Q.order3 (a + b) := fun h => hnot (Or.inr h)
  omega

end FieldScaling

section Fix

variable (orderTransport2 : orderTransport) (hRatioBound3 : OrderMul) (hMemSpec2 : upperTailAdd) (hClosure16 : orderConstZero) (residueInput4 : subValUpperTailOne)
  [IsCurveFunctionField k E] (Q : Place5 k E)

include orderTransport2 in
private theorem order_apply_of_fixed {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) (f : E) : Q.order3 (σ f) = Q.order3 f := by
  have h := order_smul_apply orderTransport2 σ Q f
  rwa [hσ] at h

include orderTransport2 in
private theorem orderGe_apply_of_fixed {σ : E ≃ₐ[F] E} (hσ : σ • Q = Q) {n : ℤ} {a : E} (h : Q.OrderAtLeast3 n a) :
    Q.OrderAtLeast3 n (σ a) := by
  unfold Place5.OrderAtLeast3 at *
  rcases h with h | h
  · left
    simp [h]
  · right
    rwa [order_apply_of_fixed orderTransport2 Q hσ]

include orderTransport2 hRatioBound3 hMemSpec2 hClosure16 residueInput4 in
private theorem eq_one_of_fixes_uniformizer [FiniteDimensional F E] (z : E) (hz : Q.order3 z = 1)
    (ρ : E ≃ₐ[F] E) (hρ : ρ • Q = Q) (h2 : Q.OrderAtLeast3 2 (ρ z - z)) : ρ = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [order_zero8] at hz
    exact zero_ne_one hz
  have hRhoPow : ∀ n : ℕ, (ρ ^ n) • Q = Q ∧ Q.OrderAtLeast3 2 ((ρ ^ n) z - z) := by
    intro n
    induction n with
    | zero => exact ⟨one_smul _ Q, Or.inl (by simp)⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ', mul_smul, ih.1, hρ], ?_⟩
      have he : (ρ ^ (n + 1)) z - z = ρ ((ρ ^ n) z - z) + (ρ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [he]
      exact hMemSpec2 k E Q 2 _ _ (orderGe_apply_of_fixed orderTransport2 Q hρ ih.2) h2
  set m := orderOf ρ with hm
  have hm0 : 0 < m := orderOf_pos ρ
  set w := ∑ n ∈ Finset.range m, (ρ ^ n) z with hw
  have hRhoW : ρ w = w := by
    have h1 := Finset.sum_range_succ' (fun n => (ρ ^ n) z) m
    rw [Finset.sum_range_succ, pow_orderOf_eq_one, pow_zero] at h1
    rw [hw, map_sum]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    exact (add_right_cancel h1).symm
  have hwz : w = algebraMap k E (m : k) * z + ∑ n ∈ Finset.range m, ((ρ ^ n) z - z) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul,
      hw]
    ring
  have hmNeZero : (m : k) ≠ 0 := by
    have := (inferInstance : IsCurveFunctionField k E).charZero3
    exact_mod_cast hm0.ne'
  have hValOne : Q.order3 (algebraMap k E (m : k) * z) = 1 := by
    rw [hRatioBound3 k E Q _ _ ((map_ne_zero _).mpr hmNeZero) z0, hClosure16 k E Q _ hmNeZero, hz, zero_add]
  have hsum : Q.OrderAtLeast3 2 (∑ n ∈ Finset.range m, ((ρ ^ n) z - z)) :=
    Finset.sum_induction _ (Q.OrderAtLeast3 2) (fun a b ha hb => hMemSpec2 k E Q 2 a b ha hb) (Or.inl rfl)
      (fun n _ => (hRhoPow n).2)
  obtain ⟨hW, hw1⟩ := uniformizer_add_high_order hRatioBound3 hMemSpec2 hClosure16 Q hValOne
    (mul_ne_zero ((map_ne_zero _).mpr hmNeZero) z0) hsum
  rw [← hwz] at hW hw1
  have hconst : ∀ c : k, ρ (algebraMap k E c) = algebraMap k E c := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E, AlgEquiv.commutes]
  have hShiftUpper : ∀ j : ℕ, ∀ f : E, Q.OrderAtLeast3 0 f → Q.OrderAtLeast3 j (ρ f - f) := by
    intro j
    induction j with
    | zero =>
      intro f hf
      simpa using order_ge_sub hRatioBound3 hMemSpec2 hClosure16 Q (orderGe_apply_of_fixed orderTransport2 Q hρ hf) hf
    | succ j ih =>
      intro f hf
      have hc := residueInput4 k E Q f hf
      obtain ⟨f1, hf1⟩ : ∃ f1, f1 = (f - algebraMap k E (Q.val f)) / w := ⟨_, rfl⟩
      have hfe : f = algebraMap k E (Q.val f) + w * f1 := by
        rw [hf1, mul_div_cancel₀ _ hW]
        ring
      have hTailF : Q.OrderAtLeast3 0 f1 := by
        have hwi : Q.OrderAtLeast3 (-1) w⁻¹ := Or.inr (by rw [order_inv10 hRatioBound3 hClosure16 Q hW, hw1])
        have := order_ge_mul hRatioBound3 Q hc hwi
        rw [hf1, div_eq_mul_inv]
        simpa using this
      have key : ρ f - f = w * (ρ f1 - f1) := by
        rw [hfe, map_add, map_mul, hRhoW, hconst]
        ring
      rw [key]
      have := order_ge_mul hRatioBound3 Q (Or.inr hw1.ge : Q.OrderAtLeast3 1 w) (ih f1 hTailF)
      push_cast
      rwa [add_comm]
  have hfix : ∀ f : E, Q.OrderAtLeast3 0 f → ρ f = f := fun f hf =>
    sub_eq_zero.mp (eq_zero_of_orderGe_all Q fun j => hShiftUpper j f hf)
  ext f
  rw [AlgEquiv.one_apply]
  by_cases hf : Q.OrderAtLeast3 0 f
  · exact hfix f hf
  have hfNeZero : f ≠ 0 := fun h => hf (Or.inl h)
  have hfi : Q.OrderAtLeast3 0 f⁻¹ := by
    right
    have : Q.order3 f < 0 := by
      by_contra h
      exact hf (Or.inr (not_lt.mp h))
    rw [order_inv10 hRatioBound3 hClosure16 Q hfNeZero]
    omega
  have := hfix f⁻¹ hfi
  rwa [map_inv₀, inv_inj] at this

include orderTransport2 hRatioBound3 hMemSpec2 hClosure16 residueInput4 in
private theorem eq_of_same_residue_ratio [FiniteDimensional F E] (z : E) (hz : Q.order3 z = 1)
    (σ τ : E ≃ₐ[F] E) (hσ : σ • Q = Q) (hτ : τ • Q = Q)
    (hWitness : Q.val (σ z / z) = Q.val (τ z / z)) : σ = τ := by
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [order_zero8] at hz
    exact zero_ne_one hz
  have hτi : τ⁻¹ • Q = Q := by rw [inv_smul_eq_iff, hτ]
  have hρ : (τ⁻¹ * σ) • Q = Q := by rw [mul_smul, hσ, hτi]
  have hunit : ∀ {φ : E ≃ₐ[F] E}, φ • Q = Q → Q.OrderAtLeast3 0 (φ z / z) := by
    intro φ hφ
    right
    have hPhiZNeZero : φ z ≠ 0 := (map_ne_zero φ).mpr z0
    rw [div_eq_mul_inv, hRatioBound3 k E Q _ _ hPhiZNeZero (inv_ne_zero z0), order_inv10 hRatioBound3 hClosure16 Q z0,
      order_apply_of_fixed orderTransport2 Q hφ, hz]
    norm_num
  have hu := residueInput4 k E Q _ (hunit hσ)
  have hv' := residueInput4 k E Q _ (hunit hτ)
  rw [hWitness] at hu
  have hd : Q.OrderAtLeast3 1 (σ z / z - τ z / z) := by
    have := order_ge_sub hRatioBound3 hMemSpec2 hClosure16 Q hu hv'
    simpa using this
  have h2 : Q.OrderAtLeast3 2 (σ z - τ z) := by
    have := order_ge_mul hRatioBound3 Q (Or.inr hz.ge : Q.OrderAtLeast3 1 z) hd
    have he : z * (σ z / z - τ z / z) = σ z - τ z := by
      field_simp
    rw [he] at this
    simpa using this
  have h2' : Q.OrderAtLeast3 2 ((τ⁻¹ * σ) z - z) := by
    have := orderGe_apply_of_fixed orderTransport2 Q hτi h2
    rwa [map_sub, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply] at this
  have := eq_one_of_fixes_uniformizer orderTransport2 hRatioBound3 hMemSpec2 hClosure16 residueInput4 Q z hz (τ⁻¹ * σ) hρ h2'
  exact (inv_mul_eq_one.mp this).symm

end Fix

end GaloisPlaces2

theorem inertia_fixed_residue : InertiaResidueStep := by
  intro placeTransitivity hSR _ orderTransport2 _ _ _ hRatioBound3 hMemSpec2 hClosure16 _ residueInput4 k F E _ _ _ _ _ _ _ _ _ _ _ Q z hz
  exact ⟨GaloisPlaces2.card_stabilizer_eq_ramIndex placeTransitivity hSR orderTransport2 Q, fun σ τ hσ hτ hWitness =>
    GaloisPlaces2.eq_of_same_residue_ratio orderTransport2 hRatioBound3 hMemSpec2 hClosure16 residueInput4 Q z hz σ τ hσ hτ hWitness⟩

end ArithmeticCore.ValuedFunctionFields
