/- Reading edition
Counts fixed-point representatives over a discretely valued field and uses a bounded
field-extension hypothesis to bound the number of cosets of a coweight double coset
between q^Σ and (q+c)q^Σ/q.
-/

import P.PureShimura.C.CanonicalUnipotentCosetRepresentatives
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ} {ρ : K → K} {s : List (Fin n)}
variable (O ϖ ρ) in
def fixedIntegralElements (r : ℕ) : Type := {z : K // ρ z = z ∧ ϖ.1 ^ r * z ∈ O.toSubring}
theorem card_fixed_scaled_eq_residue_pow (d : IsDVRWithUniformizer O ϖ) (σ : coefficientSpace O.toSubring ρ) (r : ℕ) : Nat.card (fixedIntegralElements O ϖ ρ r) = Nat.card (ResidueField O) ^ r := by
  obtain ⟨generator, h, e⟩ := d
  haveI : IsPrincipalIdealRing O := ⟨fun I => IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  have p0 := pow_ne_zero r ϖ.ne_zero
  have ne : maximalIdeal O ≠ ⊥ := by
    rw [e, Ne, Ideal.span_singleton_eq_bot]; exact fun z => ϖ.ne_zero (congrArg Subtype.val z)
  refine (Nat.card_eq_of_bijective (fun z : fixedIntegralElements O ϖ ρ r => Ideal.Quotient.mk (maximalIdeal O ^ r) ⟨_, z.2.2⟩)
    ⟨fun z z' f => ?_, fun ξ => ?_⟩).trans (cardQuot_pow_of_prime ne)
  · have f := Ideal.Quotient.eq.1 f
    rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at f
    obtain ⟨c, hc⟩ := f
    have hc : ϖ.1 ^ r * z.1 - ϖ.1 ^ r * z'.1 = ϖ.1 ^ r * c.1 := congrArg Subtype.val hc
    rw [← mul_sub, mul_right_inj' p0] at hc
    exact Subtype.ext (z.2.1.symm.trans ((σ.eq _ _ (hc ▸ c.2)).trans z'.2.1))
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective ξ
    have k : ϖ.1 ^ r * ρ (b.1 / ϖ.1 ^ r) - b.1 = ϖ.1 ^ r * (ρ (b.1 / ϖ.1 ^ r) - b.1 / ϖ.1 ^ r) := by rw [mul_sub, mul_div_cancel₀ _ p0]
    refine ⟨⟨ρ (b.1 / ϖ.1 ^ r), σ.eq _ _ (σ.sub _), ?_⟩, Ideal.Quotient.eq.2 ?_⟩
    · rw [eq_add_of_sub_eq k]; exact add_mem (mul_mem (pow_mem h _) (σ.sub _)) b.2
    · rw [e, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact ⟨⟨_, σ.sub _⟩, Subtype.ext k⟩
theorem IsUniformizer2.nu2 (φ : IsUniformizer2 O ϖ) {r : ℤ} (h : 0 < r) {z : O.toSubring} {b} (hb : b ∈ O.toSubring) (e : z.1 = (ϖ ^ r).1 * b) : ¬IsUnit z := fun u => by
  obtain ⟨t, t1, t2⟩ := exists_right_inv_of_isUnit u
  have : (ϖ ^ (-r)).1 ∈ O.toSubring := by
    rw [_root_.zpow_neg, Units.inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← e, t2] : (ϖ ^ r).1 * (b * t) = 1)]
    exact mul_mem hb t1
  have := (φ.pow _).1 this
  omega
theorem IsUniformizer2.isBetweenAt_of_affine (φ : IsUniformizer2 O ϖ) {z : O.toSubring} (h : ¬IsUnit z) : (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ O.toSubring := by
  by_cases z0 : z.1 = 0
  · rw [z0, mul_zero]; exact zero_mem _
  obtain ⟨a, e⟩ := isUnit_iff_ne_zero.2 z0
  obtain ⟨r, ε, p, rfl⟩ := φ.fac a
  rw [← e, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]
  refine mul_mem ((φ.pow _).2 (by_contra fun f => h (IsUnit.of_mul_eq_one ⟨_, mul_mem ((φ.pow (-r)).2 (by omega)) p.2⟩
    (Subtype.ext ?_)))) p.1
  show z.1 * ((ϖ ^ (-r)).1 * ε⁻¹.1) = 1
  rw [← e, ← Units.val_mul, ← Units.val_mul, _root_.zpow_neg, ← mul_inv, mul_inv_cancel, Units.val_one]
theorem mapMatrix_subtype_injective {M M' : SquareMatrix n A} (h : A.subtype.mapMatrix M = A.subtype.mapMatrix M') : M = M' :=
  Matrix.ext fun a b => Subtype.ext (partitionEntropy h a b)
theorem fixed_scaled_eq_zero_of_level_zero (σ : coefficientSpace O.toSubring ρ) {r} (h : r = 0) (z : fixedIntegralElements O ϖ ρ r) : z.1 = 0 := by
  subst h
  obtain ⟨z, p, q⟩ := z
  exact p.symm.trans ((σ.eq z 0 (by simpa using q)).trans σ.zero)
theorem AdmissibleRing.exists_iwasawa_reduction [IsLocalRing A] (γ' : AdmissibleRing H A) {ϖ : Rˣ} {ρ : R → R} (hϖ : ϖ.1 ∈ A)
    (nu : ∀ {r : ℤ}, 0 < r → ∀ {z : A} {b}, b ∈ A → z.1 = (ϖ ^ r).1 * b → ¬IsUnit z)
    (coordWeight : ∀ {z : A}, ¬IsUnit z → (ϖ ^ (-1 : ℤ)).1 * z.1 ∈ A) (hundred_le_lam : leviDecompProperty H A Λ) (σ : coefficientSpace A ρ)
    (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ affineLineGrading Λ ν 0) {u y : SquareMatrix n A} (hu : u ∈ U H ⊤ {v | v ∈ affineLineGrading Λ μ 0 ∧ 0 < v ⬝ᵥ ν})
    (hy : y ∈ reductionTriangularSubmonoid H _ Λ ν) : ∃ a : Vec2 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧
      (∀ i, (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧ (∀ i, H.wt i ⬝ᵥ μ ≤ 0 → (ϖ ^ (-1 + H.wt i ⬝ᵥ ν)).1 * a i ∈ A) ∧
      SameCoset H Λ A (A.subtype.mapMatrix (u * y) * H.scale2 ν ϖ) (H.scale2 ν ϖ * F H s a) := by
  have γ := (γ'.map A.subtype).toTaggedIndex
  obtain ⟨v, v1, v0, m, m1, v', v2, rfl⟩ := γ'.reduction_submonoid_factorization hundred_le_lam hy
  have u1 := upper_subtype_map_mem γ'.two (mul_mem (mem_upper_of_unipotent hu fun i _ q => ⟨q.1.1, q.2⟩) v1)
  have hGammaAux := map_mem_G2 γ'.two m1
  have h1 := (((sameCoset_mul_tensorPow hϖ (upper_subtype_map_mem γ'.two v2) fun i _ p => ⟨p.1, by have := p.2; rw [dotProduct_neg] at this; omega⟩).mul _).trans
    ⟨_, G_mono inf_le_left hGammaAux, commute_torusElt_of_orthogonal hGammaAux (fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (mem_kernel_lattice_iff.1 p).2)) ϖ⟩).mul
      (A.subtype.mapMatrix (u * v))
  have pi := tensorPow_mul_neg (H := H) ν ϖ
  obtain ⟨W, hWidthBound, hWSpec⟩ := torus_mul_unipotent_eq (torusElt_mem_torus2 (-ν) ϖ) (upper_mem_top u1)
  have hIntertwine : H.scale2 ν ϖ * W = A.subtype.mapMatrix (u * v) * H.scale2 ν ϖ := by
    rw [← mul_one W, ← mul_eq_one_comm.1 pi, ← mul_assoc W, ← hWSpec, ← mul_assoc, ← mul_assoc, pi, one_mul]
  obtain ⟨a, a1, a2, z, hzCondition, hzSpec⟩ := exists_unipotent_factorization_fixed γ nd hs σ hWidthBound
  obtain ⟨M, p1, p2⟩ := unipotent_induction (P := fun z => ∃ M : SquareMatrix n A, (residue A).mapMatrix M = 1 ∧
    H.scale2 ν ϖ * z = A.subtype.mapMatrix M * H.scale2 ν ϖ) ⟨1, map_one _, by rw [map_one, one_mul, mul_one]⟩
    (fun i _ q b r => ⟨x H i ⟨_, mul_mem (uniformizer_zpow_mem hϖ q.2.le) r⟩, by
      rw [mapMatrix_root _ γ'.two, (residue_eq_zero_iff _).2 (nu q.2 r rfl), rootElt_zero], by rw [mapMatrix_root _ γ'.two, torusElt_mul_rootElt]; rfl⟩)
    (fun _ _ ⟨M, p, q⟩ ⟨M', p', q'⟩ => ⟨M * M', by rw [map_mul, p, p', one_mul], by
      rw [← mul_assoc, q, mul_assoc, q', map_mul, mul_assoc]⟩) hzCondition
  have e1 : F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) = A.subtype.mapMatrix (u * v * M) := by
    rw [← mul_one (F H s _), ← pi, ← mul_assoc, ← coweight_mul_ordered_product, hzSpec, ← mul_assoc, hIntertwine, mul_assoc _ _ z, p2, map_mul _ _ M, mul_assoc, mul_assoc, pi,
      mul_one]
  have a3 := coeff_mem_of_product_mem γ γ'.toTaggedIndex nd hs (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) (fun i q => by simp only [a1 i q, mul_zero])
    fun i j => by rw [e1]; exact ((u * v * M) i j).2
  have e2 : F H s (fun i => (⟨_, a3 i⟩ : A)) = u * v * M := mapMatrix_subtype_injective (by rw [mapMatrix_unipotentProduct2 _ γ'.two]; exact e1)
  have hResidueEq := congrArg (residue A).mapMatrix e2
  rw [mapMatrix_unipotentProduct2 _ γ'.two, map_mul, map_mul, v0, p1, mul_one, mul_one] at hResidueEq
  refine ⟨a, a1, a2, a3, fun i q => ?_, (SameCoset.of_eq2 (by simp only [map_mul, mul_assoc])).trans (h1.trans (SameCoset.symm ⟨z, upper_le_G hzCondition, ?_⟩ γ))⟩
  · have := coordWeight ((residue_eq_zero_iff _).1 (coeff_eq_zero_of_nonpos_height (γ'.map (residue A)).toTaggedIndex nd hs (fun j r => by
      rw [show (⟨_, a3 j⟩ : A) = 0 from Subtype.ext (by simp [a1 j r]), map_zero])
      (hResidueEq ▸ mem_upper_of_unipotent (map_mem_unipotent _ γ'.two hu) fun _ _ c => c.1) q))
    rwa [_root_.zpow_add, Units.val_mul, mul_assoc]
  · rw [hzSpec, ← mul_assoc, hIntertwine]
theorem coset_eq_iff_rel (γ : TaggedIndex H R) : (g * ·) '' (G H Λ A : Set (SquareMatrix n R)) = (g' * ·) '' G H Λ A ↔ SameCoset H Λ A g g' :=
  ⟨fun h => let ⟨k, p, q⟩ := h.le ⟨1, one_mem _, mul_one g⟩; ⟨k, p, q.symm⟩, fun h => Set.ext fun _ =>
    ⟨fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := SameCoset.trans ⟨k, p, q.symm⟩ h; ⟨k', p', q'.symm⟩,
      fun ⟨k, p, q⟩ => let ⟨k', p', q'⟩ := SameCoset.trans ⟨k, p, q.symm⟩ (h.symm γ); ⟨k', p', q'.symm⟩⟩⟩

def CosetCountBound : Prop := everyAtom fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ (q : ℕ), IsDVRWithUniformizer O ϖ → withinBounds c O.toSubring →
  0 < q → Nat.card (ResidueField O) = q → ∀ ν (s : Finset _), (∀ i, i ∈ s ↔ H.wt i ∈ Λ) → ∃ m : ℕ,
    Set.encard {S : Set (SquareMatrix _ F) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.scale2 ν ϖ * ·) '' G H Λ O.toSubring} = m ∧
      q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat ≤ m ∧ q * m ≤ (q + c) * q ^ ∑ i ∈ s, (H.wt i ⬝ᵥ ν).toNat
theorem coset_count_bound_of_common_extension (hundred_le_lam : boundedCommonFieldExtension) : CosetCountBound := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := exists_factorial_threshold_local hundred_le_lam σ
  refine ⟨c + n ^ n * n + 1, by omega, fun Λ K _ O ϖ q d ok q0 hq ν t ht => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.scaleParameter
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  obtain ⟨ρ, τ⟩ := filteredWindow O.toSubring
  obtain ⟨s, nd, -, hs⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ ν 0)
  obtain ⟨r, r1, r2⟩ := γ'.exists_finite_coset_reps (Λ := Λ) (A := ⊤) (γ'.map (Subring.topEquiv (R := O.toSubring)).symm.toRingHom).two
  obtain ⟨e, e1, e2, hExponentSpec⟩ : ∃ e : Fin n → ℕ, (∀ i ∈ s, (e i : ℤ) = H.wt i ⬝ᵥ ν) ∧ (∀ i, i ∉ s → e i = 0) ∧
      ∑ i ∈ t, (H.wt i ⬝ᵥ ν).toNat = ∑ i, e i := by
    refine ⟨fun i => if i ∈ t then (H.wt i ⬝ᵥ ν).toNat else 0, fun i p => ?_, fun i p => ?_, by rw [Finset.sum_ite_mem, Finset.univ_inter]⟩
    · obtain ⟨p, p'⟩ := (hs i).1 p
      simp only [if_pos ((ht i).2 p)]; omega
    · have : H.wt i ∈ Λ → ¬(0 : ℤ) < H.wt i ⬝ᵥ ν := fun a b => p ((hs i).2 ⟨a, b⟩)
      by_cases f : i ∈ t
      · have := this ((ht i).1 f)
        simp only [if_pos f]; omega
      · simp only [if_neg f]
  rw [hExponentSpec]
  have hZpowValEqPow : ∀ {k : ℕ} {z : ℤ}, (k : ℤ) = z → (ϖ ^ z).1 = ϖ.1 ^ k := fun h => by rw [← h, _root_.zpow_natCast, Units.val_pow_eq_pow_val]
  let residueTuples : (Fin n → ℕ) → Type := fun e => ∀ i, fixedIntegralElements O ϖ ρ (e i)
  have hTupleCard : ∀ e, Nat.card (residueTuples e) = q ^ ∑ i, e i := fun e => by
    rw [Nat.card_pi, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun i _ => by rw [card_fixed_scaled_eq_residue_pow d τ, hq]
  haveI instFinite3 : ∀ e, Finite (residueTuples e) := fun e => Nat.finite_of_card_ne_zero (by rw [hTupleCard]; positivity)
  let cs : SquareMatrix n K → Set (SquareMatrix n K) := fun g => (g * ·) '' G H Λ O.toSubring
  let cosetOfTuple : residueTuples e → Set (SquareMatrix n K) := fun ξ => cs (H.scale2 ν ϖ * F H s fun i => (ξ i).1)
  let ψ : residueTuples e ⊕ (Σ p : (Fin n → Fin n) × {i // i ∈ s}, residueTuples (e - Pi.single p.2.1 1)) → Set (SquareMatrix n K) := Sum.elim cosetOfTuple fun p =>
    cs (O.toSubring.subtype.mapMatrix (r p.1.1) * (H.scale2 ν ϖ * F H s fun i => (p.2 i).1))
  generalize hS : {S : Set (SquareMatrix n K) | ∃ k ∈ G H Λ O.toSubring, S = (k * H.scale2 ν ϖ * ·) '' G H Λ O.toSubring} = 𝒮
  have sub : 𝒮 ⊆ ψ '' Set.univ := by
    rw [← hS]
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨M, p, rfl⟩ := group_le_map γ'.two hk
    obtain ⟨μ, u, hu, y, hy, f⟩ := γ'.leadingCoefficientSpace r1 r2 ν p
    obtain ⟨a, a1, a2, a3, haAux, haSpec⟩ := γ'.exists_iwasawa_reduction (isUniformizer_of_dvr d).mem (isUniformizer_of_dvr d).nu2 (isUniformizer_of_dvr d).isBetweenAt_of_affine (b Λ) τ nd hs hu hy
    have hScaledEntryMem : ∀ i, ϖ.1 ^ e i * a i ∈ O.toSubring := fun i => by
      by_cases z : i ∈ s
      · rw [← hZpowValEqPow (e1 i z)]; exact a3 i
      · rw [a1 i z, mul_zero]; exact zero_mem _
    rcases f with rfl | ⟨f, i, one_le_I_two, alpha_add_three_le_two_pow_I_two, rfl⟩
    · exact ⟨.inl fun i => ⟨a i, a2 i, hScaledEntryMem i⟩, trivial, ((coset_eq_iff_rel γ).2 haSpec).symm⟩
    refine ⟨.inr ⟨(f, ⟨i, (hs i).2 one_le_I_two⟩), fun j => ⟨a j, a2 j, ?_⟩⟩, trivial, ((coset_eq_iff_rel γ).2 ?_).symm⟩
    · show ϖ.1 ^ (e j - (Pi.single i 1 : Fin n → ℕ) j) * a j ∈ _
      by_cases z : j = i
      · rw [z, Pi.single_eq_same, ← hZpowValEqPow (z := -1 + H.wt i ⬝ᵥ ν) (by have := e1 i ((hs i).2 one_le_I_two); have := one_le_I_two.2; omega)]
        exact haAux i alpha_add_three_le_two_pow_I_two
      · rw [Pi.single_eq_of_ne z]; exact hScaledEntryMem j
    · rw [map_mul, mul_assoc]; exact haSpec.mul _
  have fin := (Set.finite_univ.image ψ).subset sub
  have z0 : ∀ (ξ : residueTuples e) i, i ∉ s → (ξ i).1 = 0 := fun ξ i p => fixed_scaled_eq_zero_of_level_zero τ (e2 i p) _
  refine ⟨𝒮.ncard, fin.cast_ncard_eq.symm, ?_, ?_⟩
  · rw [← hTupleCard, ← Set.ncard_univ]
    refine Set.ncard_le_ncard_of_injOn cosetOfTuple (fun ξ _ => hS ▸ ⟨_, ordered_product_mem (s := s) (a := fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * (ξ i).1) fun i p =>
      rootElt_mem_G (ne_zero_of_mem_level ((hs i).1 p)) ((hs i).1 p).1 (by rw [hZpowValEqPow (e1 i p)]; exact (ξ i).2.2), congrArg cs (coweight_mul_ordered_product _ _ _ _)⟩) (fun ξ _ eta _ f => ?_) fin
    have := ((coset_eq_iff_rel γ).1 f).mul (H.scale2 (-ν) ϖ)
    rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (tensorPow_mul_neg ν ϖ), one_mul, one_mul] at this
    exact funext fun i => Subtype.ext (congrFun (canonical_coeffs_unique γ nd hs τ γ'.toTaggedIndex (z0 eta) (z0 ξ) (fun i => (eta i).2.1) (fun i => (ξ i).2.1) this) i)
  · have h1 := (Set.ncard_le_ncard sub (Set.finite_univ.image ψ)).trans (Set.ncard_image_le Set.finite_univ)
    rw [Set.ncard_univ, Nat.card_sum, Nat.card_sigma, hTupleCard] at h1
    have h2 : ∀ p : (Fin n → Fin n) × {i // i ∈ s}, q * Nat.card (residueTuples (e - Pi.single p.2.1 1)) = q ^ ∑ i, e i := fun p => by
      rw [hTupleCard, ← pow_succ']
      congr 1
      rw [show 1 = ∑ j, (Pi.single p.2.1 1 : Fin n → ℕ) j by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := e1 _ p.2.2
      have := ((hs _).1 p.2.2).2
      by_cases z : j = p.2.1
      · simp [z]; omega
      · simp [z]
    have h3 : Fintype.card ((Fin n → Fin n) × {i // i ∈ s}) ≤ n ^ n * n := by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin n))
    refine (Nat.mul_le_mul_left q h1).trans ?_
    rw [mul_add, Finset.mul_sum, Finset.sum_congr rfl fun p _ => h2 p, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
theorem of_impl (h : CosetCountBound) : SmallPointGapAndCounting := fun n l H σ => by
  obtain ⟨c, -, h⟩ := h n l H σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ q d ⟨b, hbMem, hbCondition⟩ q0 hq ν t ht => ?_⟩
  obtain ⟨m, p1, p2, hmSpec⟩ := h Λ K O ϖ q d ⟨b * (c + 1 : ℕ), mul_mem hbMem (natCast_mem _ _), by
    rw [← hbCondition, Nat.factorial_succ, Nat.cast_mul, mul_assoc]⟩ q0 hq ν t ht
  refine ⟨m, p1, p2, Nat.le_of_mul_le_mul_left (hmSpec.trans ?_) q0⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
