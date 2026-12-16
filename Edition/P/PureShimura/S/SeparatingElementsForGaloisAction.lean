/- Reading edition
Shows automorphisms moving all elements slightly must fix the field, finds a single
element moved by a definite amount by every nontrivial automorphism, and extends
automorphisms to algebraic closures.
-/

import P.PureShimura.U.UniformizersInCyclotomicTower
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PureShimura2.uniformHeightOrSubspace.DiscriminantPrimeFactorBound
open IntermediateField IsUltrametricDist
noncomputable section
variable {K C : Type} [Field K] [NormedField C] [IsUltrametricDist C] [Algebra K C] {p : ℕ}

section
variable [CharZero C] [IsAlgClosed C] [Algebra.IsAlgebraic K C] (B : Base K C p)
  (L : IntermediateField (pPowerRootField K C p) C) [FiniteDimensional (pPowerRootField K C p) L]
include B
theorem Base.fixes_of_small_displacement (σ : C ≃ₐ[pPowerRootField K C p] C) {r : ℝ} (r1 : r < 1) (h : ∀ y ∈ L, ‖y‖ ≤ 1 → ‖σ y - y‖ ≤ r) : ∀ y ∈ L, σ y = y := by
  obtain ⟨t, t1, ht⟩ := B.exists_uniform_pth_power_approx L
  obtain ⟨ϖ, w0, hNormLt4, hPiSpec12⟩ := B.exists_mem_pPowerRootField_lt_norm_lt_one (max_lt (max_lt r1 t1) B.lt)
  simp only [max_lt_iff] at hNormLt4
  have hNormPos16 := B.scaled_adjoint_product_nonneg.trans hNormLt4.2
  have hPiNeZero := norm_pos_iff.1 hNormPos16
  have hPiMem : ϖ ∈ L := L.algebraMap_mem ⟨ϖ, w0⟩
  have hSigmaFix : σ ϖ = ϖ := σ.commutes ⟨ϖ, w0⟩
  have key : ∀ n : ℕ, ∀ y ∈ L, ‖y‖ ≤ 1 → ‖σ y - y‖ ≤ ‖ϖ‖ ^ n := fun n => by
    induction n with
    | zero => exact fun y a b => (h y a b).trans (r1.le.trans_eq (pow_zero _).symm)
    | succ n ih =>
      intro y a b
      obtain ⟨z, z0, hTraceBounds, hzSpec⟩ := ht y a b
      have d1 := h z z0 hTraceBounds
      have d2 := ih z z0 hTraceBounds
      have d3 := ih _ (div_mem (sub_mem a (pow_mem z0 p)) hPiMem) ((norm_div _ _).trans_le
        (div_le_one_of_le₀ (hzSpec.trans hNormLt4.1.2.le) hNormPos16.le))
      rw [show σ y - y = ((z + (σ z - z)) ^ p - z ^ p - (σ z - z) ^ p) + (σ z - z) ^ p +
        ϖ * (σ ((y - z ^ p) / ϖ) - (y - z ^ p) / ϖ) by rw [map_div₀, map_sub, map_pow, hSigmaFix, add_sub_cancel]; field_simp; ring,
        pow_succ']
      refine norm_add_le_of_le5 (norm_add_le_of_le5 ((survives B.prime hTraceBounds (d1.trans r1.le)).trans (mul_le_mul hNormLt4.2.le d2 (norm_nonneg _) hNormPos16.le)) ?_)
        ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left d3 hNormPos16.le))
      rw [norm_pow]
      exact (pow_le_pow_of_le_one (norm_nonneg _) (d1.trans r1.le) B.prime.two_le).trans ((sq _).trans_le
        (mul_le_mul (d1.trans hNormLt4.1.1.le) d2 (norm_nonneg _) hNormPos16.le))
  intro y hy
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (‖y‖ + 1)⁻¹) hPiSpec12
  have hNormLe34 : ‖ϖ ^ k * y‖ ≤ 1 := by
    have := (lt_inv_mul_iff₀ (by positivity)).1 (hk.trans_eq (mul_one _).symm)
    rw [norm_mul, norm_pow]
    nlinarith [pow_pos hNormPos16 k]
  refine mul_left_cancel₀ (pow_ne_zero k hPiNeZero) (by_contra fun c => ?_)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 (sub_ne_zero.2 c)) hPiSpec12
  exact hn.not_ge (by simpa only [map_mul, map_pow, hSigmaFix] using key n _ (mul_mem (pow_mem hPiMem k) hy) hNormLe34)
theorem Base.exists_separating_element3 {r : ℝ} (r1 : r < 1) : ∃ y ∈ L, ‖y‖ ≤ 1 ∧ ∀ σ : C ≃ₐ[pPowerRootField K C p] C, (∃ x ∈ L, σ x ≠ x) → r < ‖σ y - y‖ := by
  classical
  have key : ∀ (S : Finset (C ≃ₐ[pPowerRootField K C p] C)) (r : ℝ), r < 1 →
      ∃ y ∈ L, ‖y‖ ≤ 1 ∧ ∀ σ ∈ S, (∃ x ∈ L, σ x ≠ x) → r < ‖σ y - y‖ := fun S => by
    induction S using Finset.induction_on with
    | empty => exact fun r _ => ⟨1, one_mem _, norm_one.le, by simp⟩
    | insert τ S _ ih =>
      intro r r1
      obtain ⟨ϖ, w0, hNormLt4, hPiSpec12⟩ := B.exists_mem_pPowerRootField_lt_norm_lt_one (max_lt (by linarith : (1 + r) / 2 < 1) one_pos)
      obtain ⟨hNormLt4, hNormPos16⟩ := max_lt_iff.1 hNormLt4
      have hrLt : r < ‖ϖ‖ * ‖ϖ‖ := by nlinarith [sq_nonneg (1 - ‖ϖ‖)]
      obtain ⟨y, hyPos, hNormLe34, y2⟩ := ih _ hPiSpec12
      by_cases c : (∃ x ∈ L, τ x ≠ x) → r < ‖τ y - y‖
      · exact ⟨y, hyPos, hNormLe34, Finset.forall_mem_insert _ _ _ |>.2 ⟨c, fun σ a b => lt_trans (by linarith) (y2 σ a b)⟩⟩
      obtain ⟨⟨x, x0, x1⟩, c⟩ := Classical.not_imp.1 c
      obtain ⟨u, u0, u1, hNormGt⟩ : ∃ u ∈ L, ‖u‖ ≤ 1 ∧ ‖ϖ‖ < ‖τ u - u‖ := by
        by_contra! a
        exact x1 (B.fixes_of_small_displacement L τ hPiSpec12 a x x0)
      have e : ∀ σ : C ≃ₐ[pPowerRootField K C p] C, σ (y + ϖ * u) - (y + ϖ * u) = σ y - y + ϖ * (σ u - u) := fun σ => by
        rw [map_add, map_mul, show σ ϖ = ϖ from σ.commutes ⟨ϖ, w0⟩]; ring
      refine ⟨y + ϖ * u, add_mem hyPos (mul_mem (L.algebraMap_mem ⟨ϖ, w0⟩) u0), norm_add_le_of_le5 hNormLe34 (norm_mul_le_of_le_one hPiSpec12.le u1),
        Finset.forall_mem_insert _ _ _ |>.2 ⟨fun _ => ?_, fun σ a b => ?_⟩⟩
      · have : r < ‖ϖ * (τ u - u)‖ := hrLt.trans ((mul_lt_mul_of_pos_left hNormGt hNormPos16).trans_eq (norm_mul _ _).symm)
        rwa [e, add_comm, norm_add_eq_of_lt3 ((not_lt.1 c).trans_lt this)]
      · rw [e, norm_add_eq_of_lt3 (b := ϖ * (σ u - u)) ((norm_mul_le_of_le_one le_rfl (norm_sub_le_of_le5 ((B.iso (σ.restrictScalars K) u).trans_le u1) u1)).trans_lt (y2 σ a b))]
        exact lt_trans (by linarith) (y2 σ a b)
  choose τ hτ using ext L
  obtain ⟨y, hyPos, hNormLe34, y2⟩ := key (Finset.univ.image τ) r r1
  refine ⟨y, hyPos, hNormLe34, fun σ ⟨x, x0, x1⟩ => ?_⟩
  have e : ∀ z ∈ L, τ (σ.toAlgHom.comp L.val) z = σ z := fun z hz => hτ _ ⟨z, hz⟩
  rw [← e y hyPos]
  exact y2 _ (Finset.mem_image_of_mem τ (Finset.mem_univ _)) ⟨x, x0, (e x x0).trans_ne x1⟩
end

theorem exists_extend_ringEquiv_algClosed {A Ω : Type} [Field A] [Field Ω] [IsAlgClosed Ω] [Algebra A Ω] (τ : A ≃+* A) :
    ∃ σ : Ω ≃+* Ω, ∀ a, σ (algebraMap A Ω a) = algebraMap A Ω (τ a) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A Ω
  haveI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e := (hs.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv s τ)).trans hs.1.aevalEquiv.toRingEquiv
  refine ⟨IsAlgClosure.equivOfEquiv Ω Ω e, fun a => (IsAlgClosure.equivOfEquiv_algebraMap Ω Ω e (algebraMap A _ a)).trans ?_⟩
  simp [e]

theorem exists_separating_element3 {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (ν : AbsoluteValue Ω ℝ) (K : Subfield Ω) (b : Finset Ω) (r : ℝ)
    (hp : p.Prime) (add7 : IsNonarchimedean ν) (lt : ν p < 1)
    (hK : ∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1))
    (iso : ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) (hb : ∀ a ∈ b, IsAlgebraic K a) (r1 : r < 1) :
    ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set Ω), ν y ≤ 1 ∧ ∀ σ : Ω ≃+* Ω, (∀ a ∈ K, σ a = a) →
      (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y) := by
  let A := algebraicClosure K Ω
  letI : NormedField A := (ν.comp (algebraMap A Ω).injective).toNormedField
  haveI : IsUltrametricDist A := isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => add7 x y
  haveI : IsAlgClosed A := (algebraicClosure.isAlgClosure K Ω).isAlgClosed
  have B : Base K A p := ⟨.of_dist_le2 hp lt fun a => (hK a a.2).1,
    fun a h => ((hK a a.2).2 h).elim fun c e => ⟨⟨c, e.1⟩, e.2⟩, fun τ x => by
      obtain ⟨σ, hσ⟩ := exists_extend_ringEquiv_algClosed (Ω := Ω) τ.toRingEquiv
      exact (congrArg ν (hσ x)).symm.trans (iso σ (fun a ha => (hσ (algebraMap K A ⟨a, ha⟩)).trans
        (congrArg Subtype.val (τ.commutes ⟨a, ha⟩))) x (mem_algebraicClosure_iff.1 x.2))⟩
  haveI := (b.finite_toSet.preimage (f := fun x : A => (x : Ω)) Subtype.val_injective.injOn).to_subtype
  haveI := finiteDimensional_adjoin (K := pPowerRootField K A p) (S := (fun x : A => (x : Ω)) ⁻¹' b) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  obtain ⟨y, hyPos, hNormLe34, y2⟩ := B.exists_separating_element3 (adjoin (pPowerRootField K A p) ((fun x : A => (x : Ω)) ⁻¹' b)) r1
  refine ⟨y, ?_, hNormLe34, fun σ s1 s2 ⟨a, a1, a2⟩ => ?_⟩
  · let T := (Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set Ω)).comap (algebraMap A Ω)
    have k : pPowerRootField K A p ≤ T.toIntermediateField fun x => Subfield.subset_closure (.inl (.inl x.2)) :=
      adjoin_le_iff.2 fun z ⟨j, e⟩ => Subfield.subset_closure (.inr ⟨j, congrArg Subtype.val e⟩)
    exact (adjoin_le_iff (T := T.toIntermediateField fun x => k x.2)).2 (fun z hz => Subfield.subset_closure (.inl (.inr hz))) hyPos
  · let τ := (AlgEquiv.ofRingEquiv (f := σ) fun x : K => s1 x x.2).restrictNormal A
    have t : ∀ x : A, (τ x : Ω) = σ x := AlgEquiv.restrictNormal_commutes _ A
    have k : ∀ x ∈ pPowerRootField K A p, τ x = x := fun x hx => by
      induction hx using adjoin_induction with
      | mem z h => exact h.elim fun j e => Subtype.ext ((t z).trans (s2 _ j (congrArg Subtype.val e)))
      | algebraMap a => exact τ.commutes a
      | add a b _ _ x y => rw [map_add, x, y]
      | inv a _ x => rw [map_inv₀, x]
      | mul a b _ _ x y => rw [map_mul, x, y]
    rw [← t]
    exact y2 (AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) fun x => k x x.2) ⟨⟨a, mem_algebraicClosure_iff.2 (hb a a1)⟩,
      subset_adjoin _ _ a1, fun e => a2 ((t _).symm.trans (congrArg Subtype.val e))⟩

end
end PureShimura2.uniformHeightOrSubspace.DiscriminantPrimeFactorBound
