/- Reading edition
Transports places along a field isomorphism compatible with a constant automorphism,
proving that valuation rings, ideal depths, orders and residue values correspond under the
transport.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace PlaceTransport

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

private theorem transport_mem_iff (φ : SemilinearFieldIso k F F') (P : Place5 k F) (a : F) :
    φ.σ a ∈ (P.mapPlace φ).R ↔ a ∈ P.R := by
  change φ.σ a ∈ P.R.comap φ.σ.symm.toRingHom ↔ _
  rw [ValuationSubring.mem_comap]
  simp

private def transportRingEquiv (φ : SemilinearFieldIso k F F') (P : Place5 k F) :
    P.R ≃+* (P.mapPlace φ).R where
  toFun x := ⟨φ.σ x, (transport_mem_iff φ P x).mpr x.2⟩
  invFun y := ⟨φ.σ.symm y, by
    have hy := y.2
    change (y : F') ∈ P.R.comap φ.σ.symm.toRingHom at hy
    rw [ValuationSubring.mem_comap] at hy
    simpa using hy⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

private theorem transport_idealDepth (φ : SemilinearFieldIso k F F') (P : Place5 k F) (a : F) :
    (P.mapPlace φ).idealOrder2 (φ.σ a) = P.idealOrder2 a := by
  unfold Place5.idealOrder2
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq]
  have hMaxIdealPowIff : ∀ ha : a ∈ P.R, (⟨a, ha⟩ : P.R) ∈ IsLocalRing.maximalIdeal P.R ^ n ↔
      transportRingEquiv φ P ⟨a, ha⟩ ∈ IsLocalRing.maximalIdeal (P.mapPlace φ).R ^ n := by
    intro ha
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal (transportRingEquiv φ P), ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff.symm
  constructor
  · rintro ⟨h, hn⟩
    have ha : a ∈ P.R := (transport_mem_iff φ P a).mp h
    exact ⟨ha, (hMaxIdealPowIff ha).mpr hn⟩
  · rintro ⟨ha, hn⟩
    exact ⟨(transport_mem_iff φ P a).mpr ha, (hMaxIdealPowIff ha).mp hn⟩

private theorem transport_order (φ : SemilinearFieldIso k F F') (P : Place5 k F) (a : F) :
    (P.mapPlace φ).order3 (φ.σ a) = P.order3 a := by
  unfold Place5.order3
  rw [show (φ.σ a)⁻¹ = φ.σ a⁻¹ from (map_inv₀ φ.σ a).symm, transport_idealDepth, transport_idealDepth]
  simp only [transport_mem_iff]

private theorem upperTail_map_iff (φ : SemilinearFieldIso k F F') (P : Place5 k F) (n : ℤ) (a : F) :
    (P.mapPlace φ).OrderAtLeast3 n (φ.σ a) ↔ P.OrderAtLeast3 n a := by
  unfold Place5.OrderAtLeast3
  rw [transport_order]
  simp

private theorem residue_const_unique2 [IsCurveFunctionField k F] (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (P : Place5 k F) {a : F} {c d : k} (hc : P.OrderAtLeast3 1 (a - algebraMap k F c))
    (hd : P.OrderAtLeast3 1 (a - algebraMap k F d)) : c = d := by
  have h := P.bounded_sub8 hM hA hd hc
  have h2 : a - algebraMap k F d - (a - algebraMap k F c) = algebraMap k F (c - d) := by
    rw [map_sub]; ring
  rw [h2] at h
  exact sub_eq_zero.mp (P.eq_zero_of_const_upperTail_one hC h)

private theorem transport_residue [IsCurveFunctionField k F] (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero)
    (φ : SemilinearFieldIso k F F') (P : Place5 k F) (a : F) :
    (P.mapPlace φ).val (φ.σ a) = φ.τ (P.val a) := by
  have hcong : ∀ c : k, (P.mapPlace φ).OrderAtLeast3 1 (φ.σ a - algebraMap k F' c) ↔
      P.OrderAtLeast3 1 (a - algebraMap k F (φ.τ.symm c)) := by
    intro c
    have hs : φ.σ a - algebraMap k F' c = φ.σ (a - algebraMap k F (φ.τ.symm c)) := by
      rw [map_sub, φ.comm, RingEquiv.apply_symm_apply]
    rw [hs, upperTail_map_iff]
  unfold Place5.val
  by_cases h : ∃ c : k, P.OrderAtLeast3 1 (a - algebraMap k F c)
  · have h' : ∃ c : k, (P.mapPlace φ).OrderAtLeast3 1 (φ.σ a - algebraMap k F' c) := by
      obtain ⟨c, hc⟩ := h
      exact ⟨φ.τ c, (hcong _).mpr (by simpa using hc)⟩
    rw [dite_eq_left h, dite_eq_left h',
      residue_const_unique2 hM hA hC P (Classical.choose_spec h) ((hcong _).mp (Classical.choose_spec h'))]
    simp
  · have h' : ¬∃ c : k, (P.mapPlace φ).OrderAtLeast3 1 (φ.σ a - algebraMap k F' c) :=
      fun ⟨c, hc⟩ => h ⟨_, (hcong c).mp hc⟩
    rw [dite_eq_right h, dite_eq_right h', map_zero]

end PlaceTransport

theorem transport_order_and_residue : PlaceTransportStep := by
  intro hM hA hC _ k F F' _ _ _ _ _ _ φ P f
  exact ⟨PlaceTransport.transport_order φ P f, PlaceTransport.transport_residue hM hA hC φ P f⟩

end ArithmeticCore.ValuedFunctionFields
