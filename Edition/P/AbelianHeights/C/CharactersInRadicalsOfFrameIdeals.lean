/- Reading edition
Shows some positive divisor of an iterated factorial, times each character polynomial,
lies in the radicals of the presentation ideal joined with frame or determinant
polynomials, via a Rabinowitsch-style argument.
-/

module
public import P.AbelianHeights.C.ChartDataToConeDatum
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem bounded_mono2 {σ : Type} {b b' : ℕ} (h : b ≤ b') {p : MvPolynomial σ ℤ} (hp : Bounded2 b p) :
    Bounded2 b' p :=
  (polynomial_bound_properties2 σ σ b b' p 0).1 h hp

private theorem bounded_rename45 {σ τ : Type} (f : σ → τ) {b : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 b p) :
    Bounded2 b (rename f p) :=
  (polynomial_bound_properties2 σ τ b b p 0).2.2.2.2.2.2.2.2.2.1 hp f

private theorem bounded_one_sub_X_mul {σ : Type} (i : σ) {b : ℕ} {q : MvPolynomial σ ℤ} (hq : Bounded2 b q) :
    Bounded2 (b + 2) (1 - X i * q) := by
  have hBounded : Bounded2 (b + 1) (X i * q) := by
    have h := (polynomial_bound_properties2 σ σ 1 b (X i) q).2.2.2.2.2.2.1 ((polynomial_bound_properties2 σ σ 1 b (X i) q).2.2.1 i) hq
    rwa [add_comm] at h
  have hC : Bounded2 (b + 1) (C 1 : MvPolynomial σ ℤ) :=
    (polynomial_bound_properties2 σ σ (b + 1) 0 (C 1) 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hneg : Bounded2 (b + 1) (-(X i * q)) := (polynomial_bound_properties2 σ σ (b + 1) 0 (X i * q) 0).2.2.2.2.1 hBounded
  have h := (polynomial_bound_properties2 σ σ (b + 1) 0 (C 1) (-(X i * q))).2.2.2.2.2.1 hC hneg
  rwa [map_one, ← sub_eq_add_neg] at h

private theorem map_aeval_eq_aeval_comp2 {σ A B F : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] [FunLike F A B]
    [RingHomClass F A B] (e : F) (v : σ → A) (P : MvPolynomial σ ℤ) :
    e (aeval v P) = aeval (fun i => e (v i)) P := by
  rw [← RingHom.coe_coe e, map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

private theorem difference_equations_eq_ideal (P : NormalThetaPresentation g M) :
    differenceChartEquations (fun l => baseFractionToFiberField g (P.generator4 l)) = P.relationIdeal2 := by
  ext F
  change F ∈ RingHom.ker _ ↔ F ∈ RingHom.ker _
  rw [RingHom.mem_ker, RingHom.mem_ker]
  let e : FunctionField3 g →+* ThetaFiberFractionField g := baseFractionToFiberField g
  have h : aeval (fun l => baseFractionToFiberField g (P.generator4 l)) F = e (aeval P.generator4 F) :=
    (map_aeval_eq_aeval_comp2 e P.generator4 F).symm
  rw [h, map_eq_zero_iff e e.injective]

private theorem exists_pow_mul_C_mem_of_span_inversion {σ κ : Type} (J : Ideal (MvPolynomial σ ℤ)) (f : κ → MvPolynomial σ ℤ)
    (hf : ∀ j, f j ∈ J) (h : MvPolynomial σ ℤ) (n : ℕ)
    (hn : (n : MvPolynomial (σ ⊕ Unit) ℤ) ∈ Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h))) :
    ∃ e : ℕ, h ^ e * C (n : ℤ) ∈ J := by
  let R := MvPolynomial σ ℤ ⧸ J
  let hR : R := Ideal.Quotient.mk J h
  let L := Localization.Away hR
  let v : σ ⊕ Unit → L :=
    Sum.elim (fun i => algebraMap R L (Ideal.Quotient.mk J (X i))) fun _ => IsLocalization.Away.invSelf hR
  let ψ : MvPolynomial (σ ⊕ Unit) ℤ →+* L := eval₂Hom (Int.castRingHom L) v
  have hψ : ∀ p : MvPolynomial σ ℤ, ψ (rename Sum.inl p) = algebraMap R L (Ideal.Quotient.mk J p) := by
    intro p
    have e : eval₂Hom (Int.castRingHom L) (v ∘ Sum.inl) = (algebraMap R L).comp (Ideal.Quotient.mk J) :=
      MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [v]
    simp only [ψ, coe_eval₂Hom, eval₂_rename]
    exact DFunLike.congr_fun e p
  have hSpanEq : Ideal.span (Set.range (Sum.elim (fun j => rename Sum.inl (f j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl h)) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    rcases j with j | u
    · rw [Sum.elim_inl, hψ, Ideal.Quotient.eq_zero_iff_mem.mpr (hf j), map_zero]
    · rw [Sum.elim_inr, map_sub, map_one, map_mul, hψ]
      simp only [ψ, coe_eval₂Hom, eval₂_X, v, Sum.elim_inr]
      rw [mul_comm, IsLocalization.Away.mul_invSelf, sub_self]
  have h0 : algebraMap R L (n : R) = 0 := by
    have := hSpanEq hn
    rw [RingHom.mem_ker, map_natCast] at this
    rwa [map_natCast]
  obtain ⟨⟨m, hm⟩, hm0⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers hR) L _).mp h0
  obtain ⟨e, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hm
  refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_mul, map_pow, map_natCast C, map_natCast]
  exact hm0

private theorem factorial_scaled_mem_radical {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M}
    {s B : ℕ} (hsB : s ≤ B) (hI : Fintype.card P.PresentationVariable2 ≤ B) (f : Fin (G s) → MvPolynomial P.PresentationVariable2 ℤ)
    (hf : ∀ j, f j ∈ P.relationIdeal2 ∧ Bounded2 (G s) (f j))
    (hgen : ∀ F ∈ P.relationIdeal2, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f))
    {α : Type} [Fintype α] (hα : Fintype.card α ≤ B) (V : α → MvPolynomial P.PresentationVariable2 ℤ) (hVBounded : ∀ a, Bounded2 B (V a))
    (q : MvPolynomial P.PresentationVariable2 ℤ) (hqb : Bounded2 B q) {N₀ : ℕ} (hN₀ : 0 < N₀)
    (hq : C (N₀ : ℤ) * q ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range V)).radical) :
    C (((G^[3] B)! : ℕ) : ℤ) * q ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range V)).radical := by
  classical
  set J := P.relationIdeal2 ⊔ Ideal.span (Set.range V) with hIndexJ
  let F : (Fin (G s) ⊕ α) ⊕ Unit → MvPolynomial (P.PresentationVariable2 ⊕ Unit) ℤ :=
    Sum.elim (fun j => rename Sum.inl (Sum.elim f V j)) fun _ => 1 - X (Sum.inr ()) * rename Sum.inl q
  have h2B : 2 * B + 2 ≤ G B := by
    have h1 : (B + 2) ^ 2 ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 B
    nlinarith
  have hsum : G s + (2 * B + 2) ≤ G^[2] B := hG.val_add_le (i := 1) (hG.1 hsB) h2B
  have hBLe : B + 2 ≤ G^[2] B := hG.add_le_iterate 2 B
  have hGsLe : G s ≤ G^[2] B := by omega
  have hcard : Fintype.card (P.PresentationVariable2 ⊕ Unit) + Fintype.card ((Fin (G s) ⊕ α) ⊕ Unit) ≤ G^[2] B := by
    have hI' := hI
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin] at hI' ⊢
    omega
  have hFBounded : ∀ j, Bounded2 (G^[2] B) (F j) := by
    rintro ((j | a) | u)
    · exact bounded_rename45 _ (bounded_mono2 hGsLe (hf j).2)
    · exact bounded_rename45 _ (bounded_mono2 (by omega) (hVBounded a))
    · exact bounded_mono2 hBLe (bounded_one_sub_X_mul _ (bounded_rename45 _ hqb))
  have hz : ∀ x : P.PresentationVariable2 ⊕ Unit → ℂ, ∃ j, aeval x (F j) ≠ 0 := by
    intro x
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    have hRenameEval : ∀ p : MvPolynomial P.PresentationVariable2 ℤ, aeval x (rename Sum.inl p) = aeval (x ∘ Sum.inl) p :=
      fun p => by rw [aeval_rename]
    have hfz : ∀ j, aeval (x ∘ Sum.inl) (f j) = 0 := fun j => by rw [← hRenameEval]; exact hcon (Sum.inl (Sum.inl j))
    have hVZero : ∀ a, aeval (x ∘ Sum.inl) (V a) = 0 := fun a => by rw [← hRenameEval]; exact hcon (Sum.inl (Sum.inr a))
    have hJLeKer : J ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] ℂ) := by
      refine sup_le (fun E hE => ?_) (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun a => RingHom.mem_ker.mpr (hVZero a)))
      obtain ⟨a, ha⟩ := hgen E hE
      have hs : Ideal.span (Set.range f) ≤ RingHom.ker (aeval (x ∘ Sum.inl) : MvPolynomial P.PresentationVariable2 ℤ →ₐ[ℤ] ℂ) :=
        Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j => RingHom.mem_ker.mpr (hfz j))
      have h0 := hs ha
      rw [RingHom.mem_ker, map_nsmul, nsmul_eq_mul] at h0
      rw [RingHom.mem_ker]
      refine (mul_eq_zero.mp h0).resolve_left ?_
      exact_mod_cast pow_ne_zero _ (Nat.factorial_ne_zero _)
    obtain ⟨m, hm⟩ := hq
    have h1 := hJLeKer hm
    rw [RingHom.mem_ker, map_pow, map_mul, aeval_C] at h1
    have hqz : aeval (x ∘ Sum.inl) q = 0 := by
      refine (mul_eq_zero.mp (eq_zero_of_pow_eq_zero h1)).resolve_left ?_
      simpa using hN₀.ne'
    have h3 := hcon (Sum.inr ())
    simp only [F, Sum.elim_inr, map_sub, map_one, map_mul, aeval_X, hRenameEval, hqz, mul_zero, sub_zero] at h3
    exact one_ne_zero h3
  have hmem := (hT.2.1.2.2.2.1 (G^[2] B) (P.PresentationVariable2 ⊕ Unit) ((Fin (G s) ⊕ α) ⊕ Unit) F hcard hFBounded hz)
  have hN : G (G^[2] B) = G^[3] B := (Function.iterate_succ_apply' G 2 B).symm
  rw [hN] at hmem
  have hF : F = Sum.elim (fun j => rename Sum.inl (Sum.elim f V j))
      fun _ : Unit => 1 - X (Sum.inr ()) * rename Sum.inl q := rfl
  rw [hF] at hmem
  obtain ⟨e, he⟩ := exists_pow_mul_C_mem_of_span_inversion J (Sum.elim f V)
    (fun j => by
      rcases j with j | a
      · exact Ideal.mem_sup_left (hf j).1
      · exact Ideal.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)) q _ hmem
  refine ⟨e + 1, ?_⟩
  have h : (C (((G^[3] B)! : ℕ) : ℤ) * q) ^ (e + 1) =
      (C (((G^[3] B)! : ℕ) : ℤ) ^ e * q) * (q ^ e * C (((G^[3] B)! : ℕ) : ℤ)) := by ring
  rw [h]
  exact J.mul_mem_left _ he

theorem char_scaled_mem_radical {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M}
    {s B : ℕ} (hP : BoundedPresentation2 P s) (hsB : s ≤ B) (hGood : IsAdmissibleLevel g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.PresentationVariable2 ℤ)
    (hW : ∀ f, aeval P.generator4 (W f) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (frameJacobianForm M f))
    (hWBounded : ∀ f, Bounded2 B (W f)) (D : (Fin g → ThetaCharacteristic g M) → MvPolynomial P.PresentationVariable2 ℤ)
    (hD : ∀ E, aeval P.generator4 (D E) = c * algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (scaledGradientDet M E))
    (hDBounded4 : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.PresentationVariable2 ℤ)
    (hch : ∀ k, ∃ n : (ThetaCharacteristic g 2 → ThetaCharacteristic g M) → ℤ, (∀ σ, n σ ≠ 0 → IsParityLift σ) ∧
      aeval P.generator4 (ch k) = algebraMap (SiegelChartAlgebra g) (FunctionField3 g) (thetaProductLinearCombination M n))
    (hChBounded : ∀ k, Bounded2 B (ch k))
:
    ∃ N : ℕ, 0 < N ∧ N ∣ (G^[3] B)! ∧ ∀ k,
      C (N : ℤ) * ch k ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range W)).radical ∧
        C (N : ℤ) * ch k ∈ (P.relationIdeal2 ⊔ Ideal.span (Set.range D)).radical := by
  classical
  obtain ⟨N₀, hN₀, hN0Spec2⟩ := P.exists_nat_mul_mem_both_radicals hGood.2.2.2.2.2.2.2.1 hc W hW D hD ch hch
  obtain ⟨τ, _, y, hy, hSized⟩ := hP.sized
  have hc := hSized.2.1
  simp only [Fintype.card_sum, Fintype.card_option] at hc
  have hI : Fintype.card P.PresentationVariable2 ≤ B := by simp only [Fintype.card_sum]; omega
  have hframe : Fintype.card (Frame g M) ≤ B := by omega
  have hCardLe : Fintype.card (Fin g → ThetaCharacteristic g M) ≤ B := by omega
  obtain ⟨f, hf, hgen⟩ := hT.2.2.1 (IndependentParameterField.mk (ThetaFiberFractionField g) τ y hy) s P.PresentationVariable2
    (fun l => baseFractionToFiberField g (P.generator4 l)) ⟨hSized.1, by simp only [Fintype.card_sum]; omega,
      fun l => hSized.2.2 (Sum.inl l)⟩
  rw [difference_equations_eq_ideal] at hf hgen
  refine ⟨(G^[3] B)!, Nat.factorial_pos _, dvd_rfl, fun k => ⟨?_, ?_⟩⟩
  · exact factorial_scaled_mem_radical hG hT hsB hI f hf hgen hframe W hWBounded (ch k) (hChBounded k) hN₀ (hN0Spec2 k).1
  · exact factorial_scaled_mem_radical hG hT hsB hI f hf hgen hCardLe D hDBounded4 (ch k) (hChBounded k) hN₀ (hN0Spec2 k).2

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
