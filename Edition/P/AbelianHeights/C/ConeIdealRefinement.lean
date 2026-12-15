/- Reading edition
Replaces the ideal of a cone datum by the span of a chosen integer generating family,
proving the refined cone stays a lattice theta cone and remains bounded with an explicit
exponent.
-/

module
public import P.AbelianHeights.Z.ZilberPinkPipelineStatements
public import P.Arithmetic.W.WeightedComponentsOfHomogeneousIdeals

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta Fintype

variable {g M s : ℕ} (T : ThetaConeRealization g M) (f : Fin s → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (Δ : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)
  (hf : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.lossWeight d)
  (hq : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
    q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f))
  (hEqnMem4 : ∀ α i, T.cone.eqn α i ∈ Set.range f)
  (hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ α)
  (hDetDvd3 : ∀ α, (Matrix.of fun i j : T.cone.bound α =>
    pderiv (j : T.cone.θ ⊕ T.cone.η) (T.cone.eqn α i)).det ∣ Δ α)
  (hSpanTop7 : ∀ α j, Δ α * f j ∈ Ideal.span (Set.range (T.cone.eqn α)))

def refinedCone : Cone :=
  { T.cone with
    I := Ideal.span (Set.range f)
    blockOfSubmodules := fun G hG m => ArithmeticCore.HeightUnderFieldExtension.weightedHomogeneousComponent_mem_span _ f hf hG m
    integral := hq
    genMem := fun α i => Ideal.subset_span (hEqnMem4 α i)
    Δ := Δ
    homogeneous2 := fun α => by
      obtain ⟨n, hn, h⟩ := hΔ α
      obtain ⟨m, hm⟩ := T.cone.homogeneous2 α
      refine ⟨m, fun d hd => hm ?_⟩
      rw [h, MvPolynomial.coeff_smul, nsmul_eq_mul]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) hd
    dvd2 := hDetDvd3
    span := fun α G hG => by
      have h := hSpanTop7 α
      induction hG using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        exact h j
      | zero => simp
      | add x y _ _ hx hy =>
        rw [mul_add]
        exact add_mem hx hy
      | smul a x _ hx =>
        rw [smul_eq_mul, mul_left_comm]
        exact Ideal.mul_mem_left _ a hx }

theorem refinedCone_isLatticeTheta (hI : ∀ j, f j ∈ T.cone.I) :
    (refinedCone T f Δ hf hq hEqnMem4 hΔ hDetDvd3 hSpanTop7).HasThetaFrameRealization g M := by
  obtain ⟨hk, thetaEquiv, frameEquiv, value, c, hc, hValueSpec⟩ := T.is_lattice_theta
  refine ⟨hk, thetaEquiv, frameEquiv, value, c, hc, fun τ hτ => ?_⟩
  obtain ⟨h₁, ⟨α, hα⟩, h₃, h₄⟩ := hValueSpec τ hτ
  have hle : Ideal.span (Set.range f) ≤ T.cone.I := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hI j)
  refine ⟨fun G hG => h₁ G (hle hG), ⟨α, fun h₀ => hα ?_⟩, h₃, h₄⟩
  obtain ⟨n, -, he⟩ := hΔ α
  rw [he, map_nsmul]
  exact (congrArg (n • ·) h₀).trans (smul_zero n)

private theorem bounded_totalDegree_coeff_le {σ : Type} {s : ℕ} (k : ℕ) {P : MvPolynomial σ ℤ} (h : Bounded2 s P) :
    P.totalDegree ≤ 2 ^ (s + k) ∧ ∀ a, |P.coeff a| ≤ ((2 ^ (s + k) : ℕ) : ℤ) := by
  have h₂ : 2 ^ s ≤ 2 ^ (s + k) := Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)
  refine ⟨h.1.trans (Nat.lt_two_pow_self.le.trans h₂), fun a => ?_⟩
  have hc : (P.coeff a).natAbs ≤ 2 ^ s := by
    by_cases ha : a ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) ha).trans h.2
    · rw [notMem_support_iff.mp ha, Int.natAbs_zero]
      exact Nat.zero_le _
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hc.trans h₂

theorem refinedCone_bounded (h : BoundedConeDatum T s) (hfb : ∀ j, Bounded2 s (f j)) (hDeltaBounded2 : ∀ α, Bounded2 s (Δ α))
    (hqb : ∀ y, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧ UnivariateCoefficientBound s q ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ Ideal.span (Set.range f)) :
    (refinedCone T f Δ hf hq hEqnMem4 hΔ hDetDvd3 hSpanTop7).HasComplexityAtMost (2 ^ (s + thetaFrameExponent g)) := by
  choose q hqm hBounded26 hqRoot2 using hqb
  have hsS : s ≤ 2 ^ (s + thetaFrameExponent g) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _))
  have hframe : card (ThetaCharacteristic g M) ≤ card (Frame g M) := by
    rw [card_fun]
    exact Nat.le_self_pow (by simp) _
  have hLevel := h.level
  obtain ⟨τ, _, y, hy, -, hι, -⟩ := h.sized
  rw [card_sum, card_sum] at hι
  have hθ : card T.cone.θ ≤ s := by
    rw [card_congr T.thetaEquiv]
    omega
  have hΦ : card T.cone.Φ ≤ s := by
    rw [card_congr T.frameEquiv]
    omega
  refine ⟨Finset.univ.image f, q, ?_, ?_, ?_, fun y => ⟨hqm y, hqRoot2 y, (hBounded26 y).1.trans hsS,
    fun k => bounded_totalDegree_coeff_le _ ((hBounded26 y).2 k)⟩, hθ.trans hsS, (by omega : card T.cone.η ≤ s).trans hsS,
    hΦ.trans hsS, h.baseLe3.2.2.2.1.trans hsS, fun y => (h.weight y).trans hsS, ?_,
    fun f => bounded_totalDegree_coeff_le _ (h.forms2.1 f), fun α => bounded_totalDegree_coeff_le _ (hDeltaBounded2 α), fun α i => ?_⟩
  · show Ideal.span ((Finset.univ.image f : Finset _) : Set (MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ)) =
      Ideal.span (Set.range f)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  · exact Finset.card_image_le.trans ((Finset.card_univ.trans (card_fin s)).le.trans hsS)
  · intro G hG
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hG
    exact bounded_totalDegree_coeff_le _ (hfb j)
  · change T.cone.k₁ ≤ _
    rw [T.k₁_eq]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_left _ _))
  · obtain ⟨j, hj⟩ := hEqnMem4 α i
    have hb := bounded_totalDegree_coeff_le (thetaFrameExponent g) (hfb j)
    rw [hj] at hb
    exact hb

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
