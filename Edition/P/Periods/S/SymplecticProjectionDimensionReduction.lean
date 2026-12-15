/- Reading edition
Factors a proper rational idempotent through a smaller symplectic space and restricts the
group action to bound fixed classes in its image.
-/

import P.Periods.T.ThetaSystemTransportAlongIsometries
import P.Periods.S.ScaledIdempotentPeriodFactorization

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix

variable {g : ℕ}

private def ratPairEquiv (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] RatCharSpace (Fin g) := LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem period_map_flatten_eq_mulVec (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    remaining_condition Ω (withTensor (ratPairEquiv g x)) = periodMatrix Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem ratSymp_ratPairEquiv (x y) : hyPolar (ratPairEquiv g x) (ratPairEquiv g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [ratPairEquiv, hyPolar, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem ratPairEquiv_mem_intLattice_iff {x} : ratPairEquiv g x ∈ intLattice _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [intLattice, ratPairEquiv, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem exists_isometric_split_of_projection {Ω N : Matrix (Fin g) (Fin g) ℂ} (hPos22 : CellAssignment Ω) {p : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)}
    (linear : ∀ a, remaining_condition Ω (withTensor (p a)) = N *ᵥ remaining_condition Ω (withTensor a)) (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ intLattice _, d • p l ∈ intLattice _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ) (φ : RatCharSpace (Fin h) →ₗ[ℚ] RatCharSpace (Fin g))
      (ψ : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin h)), CellAssignment W ∧ (∀ a, remaining_condition Ω (withTensor (φ a)) = M *ᵥ remaining_condition W (withTensor a)) ∧
      (∀ a b, hyPolar (φ a) (φ b) = hyPolar a b) ∧ (∀ a, φ (ψ a) = p a) ∧ (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ intLattice _ → a ∈ intLattice _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, ratPairEquiv g (E *ᵥ x) = p (ratPairEquiv g x) :=
    ⟨LinearMap.toMatrix' ((ratPairEquiv g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (ratPairEquiv_mem_intLattice_iff (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (ratPairEquiv_mem_intLattice_iff.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have hIdem : E * E = E := ext_iff_mulVec.2 fun x => (ratPairEquiv g).injective (by rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ := exists_symplectic_period_factor (Rat.castHom ℂ)
    (N := N) (e := e) hPos22 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he, Matrix.smul_mul,
        Matrix.mul_smul, hIdem, Nat.cast_smul_eq_nsmul])) (by
      have : periodMatrix Ω * E.map ((↑) : ℚ → ℂ) = N * periodMatrix Ω := by
        ext a b
        have := linear (ratPairEquiv g (Pi.single b 1))
        rw [← hE, period_map_flatten_eq_mulVec, period_map_flatten_eq_mulVec, cast, mulVec_mulVec, mulVec_mulVec, show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E := smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, ratPairEquiv g ∘ₗ Φ.mulVecLin ∘ₗ (ratPairEquiv h).symm,
    ratPairEquiv h ∘ₗ Ψ.mulVecLin ∘ₗ (ratPairEquiv g).symm, hW, (ratPairEquiv h).surjective.forall.2 fun x => ?_,
    (ratPairEquiv h).surjective.forall₂.2 fun x y => ?_, (ratPairEquiv g).surjective.forall.2 fun x => by simp [range, hE],
    fun a => by simp [inv], (ratPairEquiv h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((ratPairEquiv h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, period_map_flatten_eq_mulVec,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, ratSymp_ratPairEquiv]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (ratPairEquiv_mem_intLattice_iff (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact ratPairEquiv_mem_intLattice_iff.2 (int x n hn)

theorem exists_restricted_action3 {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B] (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (bounded_images_form_sublattice : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using bounded_images_form_sublattice
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem projection_dimension_reduction : ProjectionDimensionReduction := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ intLattice (Fin g)) : (c * k) • p l ∈ intLattice _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    exists_isometric_split_of_projection X.siegelProof hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : RatCharSpace (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := exists_restricted_action3 X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.bounded_images_form_sublattice σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.comap7 hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha => int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩, (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (mem_intLattice_of_ratSymp_int fun m hm => (exists_int_symp (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, ratSymp_nsmul_left, hp.adjoint, keep, ratSymp_nsmul_right]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end PeriodLatticeRealization
