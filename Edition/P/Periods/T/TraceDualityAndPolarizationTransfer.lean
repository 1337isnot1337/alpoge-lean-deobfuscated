/- Reading edition
P.M29564 · How do trace duality and a polarization pass to a summand of a period lattice?

Let j be a real matrix and d a natural number. j has trace duality with factor d when every
additive φ : End(j) → ℤ has some b in End(j) with trace(a b) = d φ(a) for all a in End(j). A
polarization form for j of exponent d is an integer matrix E with Eᵀ = −E, jᵀE positive definite,
and E' E = d · 1 for some integer matrix E'. The number d need not be the smallest one.
The last theorem (source lines 142–167) concerns abelian varieties A over number fields K of
degree at most β(n), where dim A ≤ β(n), the degree and the absolute value of the discriminant of
K are at most n, and A has good reduction at the places above primes larger than n. It assumes
EffectiveEightfoldThetaHeight β with β computable, which is not proved here. This gives a
computable S and, for each A, a matrix Ω of size 8 dim A. The period lattice of A is a summand of
L(Ω) as in P.M27224, and the endomorphisms of L(Ω) satisfy GeneratedBySmallTrace with S(n)
(P.M85154). The result is one computable H such that the period lattice of every such A has trace
duality with factor H(n)! and a polarization form of exponent H(n)!.

1. Duality upstairs (lines 44–70). Let j' have size at most t, a principal polarization and
   GeneratedBySmallTrace for t. P.M63514 and step 1 of P.M71550 give χ with
   ⟨a, χ⟩ = N φ(a), where N = factorialPowerFactorial(t²) is a factorial. Expanding ‖a + χ‖² and
   trace(a χ*) = trace(χ a*) give ⟨a, χ⟩ = trace(a χ*). So b = χ* has the required property.
2. Duality on a summand (lines 72–92). Let A and B be integer matrices with A B = 1, A j' = j A
   and B j = j' B. For φ on End(j) apply duality on End(j') to x ↦ φ(A x B), which gives b'. Then
   b = A b' B works with the same factor: trace(a A b' B) = trace((B a A) b') = d φ(A B a A B),
   and A B = 1 makes the last term d φ(a).
3. Where A and B come from (lines 21–32 and 111–120). The linear maps Q and M of the embedding
   take one lattice into the other. On period coordinates they are integer matrices A and B that
   respect multiplication by i, and Q M = 1 gives A B = 1.
4. The polarization (lines 94–109 and 122–138). P.M85154 and P.M27224 give Ω' and N with
   N⁻¹Λ ⊆ L(Ω') and k N L(Ω') ⊆ Λ. The maps N⁻¹ and k N are integer matrices C and D on period
   coordinates, with C D = D C = k · 1. With E₀ = −J, the pullback E = Cᵀ E₀ C is positive
   definite after multiplication by jᵀ because C is injective, and
   (D E₀⁻¹ Dᵀ) E = D E₀⁻¹ (C D)ᵀ E₀ C = k D C = k² · 1. So E has exponent k².
5. The bound (lines 145–167). The matrix j' for Ω has size 16 dim A. Take t = S(n) + 16 β(n), so
   the size and S(n) are both at most t. H(n) is a sum of two terms, u with N = u! and k². Hence
   both N and k² divide H(n)!, and both properties hold with the larger number.

P.M41256 uses steps 1 and 3 directly. P.M92148 uses the theorem, under the same hypothesis, to
get polarizations compatible with the Galois action.
-/

import P.Periods.P.PolarizedEndomorphismTraceLemmas
import P.Periods.E.EffectivePeriodAndPolarizationConditions
import P.AdditionalResults.E.EffectivePeriodLatticeRealization

namespace PeriodLatticeRealization

open Matrix

section
variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ} {j' : Matrix κ' κ' ℝ}
  {E : Matrix κ κ ℤ} {g h d k t : ℕ} {P : Matrix (Fin g) κ ℂ} {P' : Matrix (Fin h) κ' ℂ}

omit [DecidableEq κ] in
private theorem IsComplexStructure.cancel_period_mul_intCast (p : IsComplexStructure P j) {ι : Type} {X Y : Matrix κ ι ℤ}
    (e : P * X.map ((↑) : ℤ → ℂ) = P * Y.map ((↑) : ℤ → ℂ)) : X = Y :=
  Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.real_matrix_eq_of_mul_eq (by
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rwa [ofReal_map_intCast_matrix, ofReal_map_intCast_matrix]))

omit [DecidableEq κ'] in
private theorem IsComplexStructure.exists_int_matrix_intertwining (p : IsComplexStructure P j) (p' : IsComplexStructure P' j') {T : Matrix (Fin h) (Fin g) ℂ}
    (hT : ∀ m : κ → ℤ, ∃ m' : κ' → ℤ, P' *ᵥ (fun i => (m' i : ℂ)) = T *ᵥ P *ᵥ fun i => (m i : ℂ)) :
    ∃ a : Matrix κ' κ ℤ, P' * a.map ((↑) : ℤ → ℂ) = T * P ∧ a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ) := by
  choose m hm using fun a => hT (Pi.single a 1)
  have he : P' * (Matrix.of fun a b => m b a).map ((↑) : ℤ → ℂ) = T * P := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  refine ⟨_, he, p'.real_matrix_eq_of_mul_eq ?_⟩
  rw [map_ofReal_mul5, map_ofReal_mul5, ofReal_map_intCast_matrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, p'.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

private theorem HasTraceDuality.of_dvd3 (H : HasTraceDuality j d) (e : d ∣ k) : HasTraceDuality j k := fun φ => by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨b, hb⟩ := H (c • φ)
  exact ⟨b, fun a => by rw [hb]; simp [mul_assoc]⟩

private theorem IsPolarizationForm.of_dvd3 (H : IsPolarizationForm j E d) (e : d ∣ k) : IsPolarizationForm j E k := by
  obtain ⟨c, rfl⟩ := e
  obtain ⟨E', hE⟩ := H.exponent
  exact ⟨H.alternating, H.positive, c • E', by rw [smul_mul_assoc, hE, smul_smul, mul_comm]⟩

private theorem IsPrincipalPolarization.hasTraceDuality_transfer (hE : IsPrincipalPolarization j E) (hκ : Fintype.card κ ≤ t) (hS : GeneratedBySmallTrace j E t) :
    HasTraceDuality j (Independence4.factorialPowerFactorial (t * t)) := fun φ => by
  obtain ⟨F, adjoint, norm⟩ := hE.exists_adjoint_embedding2
  have hSquare : F.GeneratedByShort (t * t) := fun a => by
    obtain ⟨n, n₀, hn⟩ := hS a a.2
    refine ⟨n, n₀, (AddSubgroup.mem_map_iff_mem (f := (endomorphismRing j).subtype.toAddMonoidHom) Subtype.val_injective).1 ?_⟩
    rw [AddMonoidHom.map_closure]
    refine AddSubgroup.closure_mono (fun b hb => ?_) hn
    refine ⟨⟨b, hb.1⟩, (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).1 ((norm _).trans_le ?_), rfl⟩
    exact_mod_cast hb.2.trans (Nat.cast_le.2 ((Nat.le_mul_self t).trans (Nat.le_self_pow two_ne_zero _)))
  obtain ⟨χ, hχ⟩ := hSquare.exists_inner_eq_smul_functional (by rw [finrank_euclideanSpace, Fintype.card_prod]; gcongr) φ
  refine ⟨F.adjoint χ, fun a => ?_⟩
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, hE.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ hE.detIsUnit])
  have symm : ((χ : Matrix κ κ ℤ) * (E⁻¹ * (a : Matrix κ κ ℤ)ᵀ * E)).trace =
      ((a : Matrix κ κ ℤ) * (E⁻¹ * (χ : Matrix κ κ ℤ)ᵀ * E)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, inv, hE.alternating,
      mul_neg, neg_mul_neg, mul_assoc, trace_mul_comm]
    simp only [mul_assoc]
  have polar := norm_add_sq_real (F.embed a) (F.embed χ)
  rw [← map_add, norm, norm, norm, hχ] at polar
  simp only [rosatiTrace, Subring.coe_add, transpose_add, mul_add, add_mul, trace_add, symm] at polar
  rw [adjoint]
  refine Int.cast_injective (α := ℝ) ?_
  push_cast at polar ⊢
  linarith

private theorem HasTraceDuality.trace_duality_of_retract (H : HasTraceDuality j' d) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ} (AB : A * B = 1)
    (hA : A.map ((↑) : ℤ → ℝ) * j' = j * A.map ((↑) : ℤ → ℝ)) (hB : B.map ((↑) : ℤ → ℝ) * j = j' * B.map ((↑) : ℤ → ℝ)) :
    HasTraceDuality j d := fun φ => by
  have down : ∀ x : endomorphismRing j', A * x.1 * B ∈ endomorphismRing j := fun x => intertwines_self_iff_mem.1 <| by
    rw [IntertwinesComplex, map_intCast_mul5, map_intCast_mul5, Matrix.mul_assoc, hB, Matrix.mul_assoc, ← Matrix.mul_assoc _ j',
      intertwines_self_iff_mem.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hA]
    simp only [Matrix.mul_assoc]
  have up : ∀ x : endomorphismRing j, B * x.1 * A ∈ endomorphismRing j' := fun x => intertwines_self_iff_mem.1 <| by
    rw [IntertwinesComplex, map_intCast_mul5, map_intCast_mul5, Matrix.mul_assoc, hA, Matrix.mul_assoc, ← Matrix.mul_assoc _ j,
      intertwines_self_iff_mem.2 x.2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB]
    simp only [Matrix.mul_assoc]
  obtain ⟨b, hb⟩ := H (φ.comp (AddMonoidHom.mk' (fun x => ⟨_, down x⟩) fun x y =>
    Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])))
  refine ⟨⟨_, down b⟩, fun a => ?_⟩
  have e : (⟨_, down ⟨_, up a⟩⟩ : endomorphismRing j) = a := Subtype.ext <| by
    simp only [Matrix.mul_assoc, AB, Matrix.mul_one]
    rw [← Matrix.mul_assoc, AB, Matrix.one_mul]
  refine Eq.trans ?_ ((hb ⟨_, up a⟩).trans (congrArg (fun x => (d : ℤ) * φ x) e))
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm B]
  simp only [Matrix.mul_assoc]

private theorem IsPrincipalPolarization.isPolarizationForm_pullback {j' : Matrix κ κ ℝ} (hE : IsPrincipalPolarization j' E) {C D : Matrix κ κ ℤ} (k₀ : k ≠ 0)
    (hDC2 : D * C = k • 1) (hCD2 : C * D = k • 1) (hC : C.map (↑) * j = j' * C.map (↑)) :
    IsPolarizationForm j (Cᵀ * E * C) (k * k) := by
  refine ⟨?_, ?_, D * E⁻¹ * Dᵀ, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, hE.alternating, neg_mul, mul_neg, mul_assoc]
  · have inj : Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y e => by
      have e' := congrArg (D.map ((↑) : ℤ → ℝ) *ᵥ ·) e
      have c : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
        (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
      simp only [mulVec_mulVec, ← map_intCast_mul5, hDC2, c, smul_mulVec, one_mulVec] at e'
      exact nsmul_right_injective k₀ e'
    have := hE.positive.conjTranspose_mul_mul_same inj
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← hC, transpose_mul, ← transpose_map,
      mul_assoc, mul_assoc, ← map_intCast_mul5, ← map_intCast_mul5, ← mul_assoc] at this
  · rw [mul_assoc Cᵀ, mul_assoc _ Dᵀ, ← mul_assoc Dᵀ, ← transpose_mul, hCD2, transpose_smul, transpose_one, smul_one_mul,
      mul_smul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ hE.detIsUnit, hDC2, smul_smul]

private theorem IsSiegelLatticeEmbedding.hasTraceDuality_transfer {Λ : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ} (f : IsSiegelLatticeEmbedding Λ Ω)
    (p : IsComplexStructure P j) (hLattice : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ, z = P *ᵥ fun i => (m i : ℂ)) {j'}
    (p' : IsComplexStructure (periodMatrix Ω) j') (H : HasTraceDuality j' d) : HasTraceDuality j d := by
  obtain ⟨-, N, Q, hQRel, hQ, hN⟩ := f
  obtain ⟨A, hA, hAEq⟩ := p'.exists_int_matrix_intertwining p (T := Q) fun m =>
    ((hLattice _).1 (hQ _ (mem_periodLattice_iff5.2 ⟨m, rfl⟩))).imp fun _ => Eq.symm
  obtain ⟨B, hB, hBEq⟩ := p.exists_int_matrix_intertwining p' (T := N) fun m => mem_periodLattice_iff5.1 ((hN _).1 ((hLattice _).2 ⟨m, rfl⟩))
  refine H.trace_duality_of_retract (p.cancel_period_mul_intCast ?_) hAEq hBEq
  rw [map_intCast_mul5, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hQRel,
    Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.one_mul, Matrix.mul_one]

private theorem IsogenousToSiegelLattice.exists_polarization_sq_exponent {Λ : AddSubgroup (Fin g → ℂ)} (c : IsogenousToSiegelLattice Λ k) (k₀ : k ≠ 0)
    {P : Matrix (Fin g) (symplecticIndex g) ℂ} {j} (p : IsComplexStructure P j)
    (hLattice : ∀ z, z ∈ Λ ↔ ∃ m : symplecticIndex g → ℤ, z = P *ᵥ fun i => (m i : ℂ)) : ∃ E, IsPolarizationForm j E (k * k) := by
  obtain ⟨Ω, N, hW, N₀, h₁, h₂⟩ := c
  obtain ⟨j', p', pr⟩ := exists_polarized_complex_structure hW
  have u : IsUnit N.det := isUnit_iff_ne_zero.2 N₀
  obtain ⟨C, hC, hCEq⟩ := p.exists_int_matrix_intertwining p' (T := N⁻¹) fun m => mem_periodLattice_iff5.1 (h₁ _ ((hLattice _).2
    ⟨m, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩))
  obtain ⟨D, hD, -⟩ := p'.exists_int_matrix_intertwining p (T := k • N) fun m =>
    ((hLattice _).1 (h₂ _ (mem_periodLattice_iff5.2 ⟨m, rfl⟩))).imp fun _ e => e.symm.trans (smul_mulVec _ _ _).symm
  have c : (k • (1 : Matrix (symplecticIndex g) (symplecticIndex g) ℤ)).map ((↑) : ℤ → ℂ) = k • 1 :=
    (map_nsmul (Int.castRingHom ℂ).mapMatrix k 1).trans (by rw [map_one])
  refine ⟨_, pr.isPolarizationForm_pullback (D := D) k₀ (p.cancel_period_mul_intCast ?_) (p'.cancel_period_mul_intCast ?_) hCEq⟩
  · rw [map_intCast_mul5, ← Matrix.mul_assoc, hD, Matrix.mul_assoc, hC, c, Matrix.smul_mul,
      mul_nonsing_inv_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]
  · rw [map_intCast_mul5, ← Matrix.mul_assoc, hC, Matrix.mul_assoc, hD, c, Matrix.smul_mul, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u, Matrix.mul_smul, Matrix.mul_one]

end

theorem transfer_computable_period_bounds {β : ℕ → ℕ} (hβ : Computable β) (s : EffectiveEightfoldThetaHeight β) : EffectiveTraceDualAndPolarization β := by
  obtain ⟨S, hS, s⟩ := s
  obtain ⟨H, hH, f⟩ := idempotent_bounded
  let t : ℕ → ℕ := fun n => S n + 16 * β n
  have ht : Computable t := by fun_prop
  have hs : Computable fun n => t n * t n := Computable2.tailComplementSum.mul ht ht
  have hk : Computable fun n => (H (t n)).factorial := Computable2.tailComplementSum.factorial2 (hH.comp ht)
  refine ⟨fun n => (t n * t n).factorial * (t n * t n * (t n * t n) + 1) ^ (t n * t n) +
    (H (t n)).factorial * (H (t n)).factorial, Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul (Computable2.tailComplementSum.factorial2 hs)
      (Computable2.tailComplementSum.pow (Computable2.tailComplementSum.add (Computable2.tailComplementSum.mul hs hs) (.const 1)) hs)) (Computable2.tailComplementSum.mul hk hk),
    fun n K _ A e g F hb hd hK good => ?_⟩
  have dim := F.dim_eq
  subst dim
  obtain ⟨Ω, j, fac, -, hFrame, span⟩ := s n K A _ _ _ _ hb hd hK good F.uniformization2
  obtain ⟨j', hPeriod, pr⟩ := exists_polarized_complex_structure fac.1
  obtain rfl : j = j' := hFrame.real_matrix_eq_of_mul_eq (hFrame.1.trans hPeriod.1.symm)
  have card : Fintype.card (Fin (8 * AbelianVarietyGalois.dim A) ⊕ Fin (8 * AbelianVarietyGalois.dim A)) ≤ t n := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact le_add_left (by omega)
  replace span : GeneratedBySmallTrace j (-J _ ℤ) (t n) := fun T hT => (span T hT).imp fun _ h =>
    ⟨h.1, AddSubgroup.closure_mono (fun _ => And.imp_right (·.trans (Nat.cast_le.2 (Nat.le_add_right _ _)))) h.2⟩
  exact ⟨(fac.hasTraceDuality_transfer F.periodLattice4 F.kernel hFrame (pr.hasTraceDuality_transfer card span)).of_dvd3
    (Nat.factorial_dvd_factorial (Nat.le_add_right _ _)),
    ((fac.exists_bounded_period_realization hFrame (Nat.factorial_ne_zero _) (f _ j _ _ card pr span)).exists_polarization_sq_exponent
      (Nat.factorial_ne_zero _) F.periodLattice4 F.kernel).imp
      fun E h => h.of_dvd3 (Nat.dvd_factorial (by positivity) (Nat.le_add_left _ _))⟩

end PeriodLatticeRealization
