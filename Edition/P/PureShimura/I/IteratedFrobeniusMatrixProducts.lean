/- Reading edition
Studies iterated twisted matrix products under Frobenius lifts, proving recursion and
conjugation formulas, closure of upper bound predicates under products and maps, and
lifting weight properties over large primes.
-/

import P.PureShimura.W.WeightProjectorAndShiftMatrixAlgebra
import P.PureShimura.F.FrobeniusLiftsAndPowerSeriesStrips

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.TriBits
open Matrix
open Transfer4 (WeightedLieData)
variable {n l p N M : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : SquareMatrix n A} {Z : Vec2 n A} {φ : A →+* A}

theorem weight_property_of_primes {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop}
    (h : ∀ p n l (H : WeightedLieData n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → TaggedIndex H μ A) → Q p H μ Λ c) : ForAllLargePrimes Q :=
  fun n l H s => (curve_point_gives_solution s).imp fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
theorem base_scale_input (h : TorsionApproximation p A) : (p : A) ∈ Ideal.jacobson ⊥ :=
  have := h.2
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton_self _)
theorem map_pow_map_eq_map_pow_succ (M : SquareMatrix n A) (N : ℕ) : (M.map (φ ^ N : A →+* A)).map φ = M.map (φ ^ (N + 1) : A →+* A) := by
  rw [pow_succ']; rfl
theorem iterate_conjugation_comm (h : Intertwining2 φ G G' c) (N : ℕ) : iterate_shifted_ack_le φ G' N * c = c.map (φ ^ N : A →+* A) * iterate_shifted_ack_le φ G N := by
  induction N with
  | zero => exact (one_mul c).trans (mul_one c).symm
  | succ N ih => rw [iterate_shifted_ack_le, iterate_shifted_ack_le, mul_assoc, h, ← mul_assoc, ← Matrix.map_mul, ih, Matrix.map_mul, map_pow_map_eq_map_pow_succ, mul_assoc]
theorem iterate_succ3 (N : ℕ) : iterate_shifted_ack_le φ G (N + 1) = G.map (φ ^ N : A →+* A) * iterate_shifted_ack_le φ G N := by
  induction N with
  | zero => exact ((congrArg (· * G) (Matrix.map_one _ (map_zero φ) (map_one φ))).trans (one_mul G)).trans (mul_one G).symm
  | succ N ih => rw [← map_pow_map_eq_map_pow_succ]; exact (congrArg (·.map φ * G) ih).trans ((congrArg (· * G) Matrix.map_mul).trans (mul_assoc _ _ _))
theorem computable_nat_mul {G'' c' : SquareMatrix n A} (a : Intertwining2 φ G G' c) (b : Intertwining2 φ G' G'' c') : Intertwining2 φ G G'' (c' * c) := by
  rw [Intertwining2, ← mul_assoc, b, mul_assoc, a, Matrix.map_mul, mul_assoc]
theorem commutesWithCalc_symm_inv (a : Intertwining2 φ G G' c) (u : IsUnit c.det) : Intertwining2 φ G' G c⁻¹ := by
  rw [Intertwining2, ← mul_nonsing_inv_cancel_right c G' u, a, ← mul_assoc, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ u,
    Matrix.map_one _ (map_zero φ) (map_one φ), one_mul]
theorem commutesWithCalc_map {ψ : B →+* B} (a : Intertwining2 φ G G' c) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : Intertwining2 ψ (G.map τ) (G'.map τ) (c.map τ) := by
  rw [Intertwining2, ← Matrix.map_mul, a, Matrix.map_mul]
  exact congrArg (· * _) (Matrix.ext fun i j => (DFunLike.congr_fun e _).symm)
theorem gateInput_map2 (a : HasIndexFactorization p H μ Λ G) (τ : A →+* B) : HasIndexFactorization p H μ Λ (G.map τ) :=
  let ⟨_, a, e⟩ := a; ⟨_, map_ringHom2 a τ, by rw [e, Matrix.map_mul, pScaling_map]⟩
theorem upper_mul (a : Upper p H Λ N Γ) (b : Upper p H Λ M Γ') : Upper p H Λ (N + M) (Γ * Γ') := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  obtain ⟨hScaledLe, ⟨v, hTagCapacity⟩, hFirstIndexCard⟩ := b
  refine ⟨fun x => ?_, ⟨v * u, ?_⟩, SubFamily.mul (H := H) (S := Λ) (T := Λ) (U := Λ) a3 hFirstIndexCard fun _ s _ t => Λ.add_mem s t⟩
  · rw [pow_add, mul_smul, mul_assoc, ← mul_smul_comm, hScaledLe, ← mul_assoc, ← smul_mul_assoc, a1, mulVec_mulVec, mul_assoc]
  · rw [mul_assoc, ← mul_assoc Γ', hTagCapacity, smul_mul_assoc, one_mul, mul_smul_comm, a2, smul_smul, ← pow_add, mul_add, add_comm]
theorem upper_map (a : Upper p H Λ N Γ) (τ : A →+* B) : Upper p H Λ N (Γ.map τ) := by
  obtain ⟨a1, ⟨u, a2⟩, a3⟩ := a
  refine ⟨fun x => by simpa using map_smul_mul_ad_eq τ a1 x, ⟨u.map τ, ?_⟩, SubFamily.map (H := H) (S := Λ) a3 τ⟩
  rw [← Matrix.map_mul, a2]
  ext i j
  simp [one_apply, apply_ite τ]
theorem upper_zero_of_automorphism (a : isLatticeAutomorphism H Λ g) : Upper p H Λ 0 g :=
  ⟨fun x => by rw [pow_zero, one_smul, a.1.2], ⟨g⁻¹, by rw [mul_nonsing_inv _ (bounded_det2 a), pow_zero, one_smul]⟩, a.2⟩
theorem upper_conj_mul (a : isLatticeAutomorphism H Λ g) (b : Upper p H Λ N Γ) (d : isLatticeAutomorphism H Λ g') : Upper p H Λ N (g * Γ * g') := by
  simpa using upper_mul (upper_mul (upper_zero_of_automorphism a) b) (upper_zero_of_automorphism (p := p) d)
theorem isRegular_det_of_upper (r : IsRegular (p : A)) (a : Upper p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨u, e⟩ := a.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem reduce2 (l : Lift p φ) (r : IsPthRootClosed p A) {a : A} (h : (p : A) ∣ φ a) : (p : A) ∣ a :=
  r a ((dvd_sub_right h).1 (Ideal.mem_span_singleton.1 (l a)))
theorem lift_comp_constantCoeff (hOrderAux : PowerSeriesLiftProperties) (hp : p.Prime) {m : ℕ} {ψ : FormalCoordinateData m A →+* FormalCoordinateData m A} (w : isPowerSeriesFrobeniusLift p φ ψ) :
    MvPowerSeries.constantCoeff.comp ψ = φ.comp MvPowerSeries.constantCoeff :=
  ((hOrderAux p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique
    ⟨RingHom.ext fun a => congrArg MvPowerSeries.constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
    ⟨rfl, fun i => by simp⟩

end PureShimura2.LatticeModel.TriBits
