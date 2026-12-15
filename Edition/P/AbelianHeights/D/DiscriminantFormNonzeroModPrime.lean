/- Reading edition
Shows the discriminant form of an integral basis of 𝓞 L stays nonzero modulo every prime
q, by building idempotent decompositions and Hensel-style residue generators to find a
power-basis element over the algebraic closure.
-/

module
public import P.AbelianHeights.I.IndexFormPrimitiveElements

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Polynomial NumberField Module
open scoped TensorProduct

variable {L : Type} [Field L] [NumberField L]

private theorem linearIndependent_generator_powers {K B : Type} [Field K] [CommRing B]
    [Algebra K B] {n : ℕ} (hB : finrank K B = n) {x : B}
    (hx : Algebra.adjoin K {x} = ⊤) : LinearIndependent K (fun j : Fin n => x ^ (j : ℕ)) := by
  by_contra hli
  obtain ⟨g, hg, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hli
  set p : K[X] := ∑ j : Fin n, Polynomial.C (g j) * Polynomial.X ^ (j : ℕ) with hp
  have hcoeff : p.coeff i₀ = g i₀ := by
    rw [hp, Polynomial.finsetSum_coeff]
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Fin.val_inj]
  have hp0 : p ≠ 0 := fun h => hi₀ (by rw [← hcoeff, h, Polynomial.coeff_zero])
  have hpx : Polynomial.aeval x p = 0 := by
    rw [hp, map_sum]
    simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    rw [← hg]
    simp [Algebra.smul_def]
  have hpn : p.natDegree < n :=
    (Polynomial.natDegree_lt_iff_degree_lt hp0).mpr (Polynomial.degree_sum_fin_lt g)
  set p' : K[X] := p * Polynomial.C (p.leadingCoeff)⁻¹ with hp'
  have hMonic : p'.Monic := Polynomial.monic_mul_leadingCoeff_inv hp0
  have hAevalMulZero : Polynomial.aeval x p' = 0 := by rw [hp', map_mul, hpx, zero_mul]
  have hNatDegEq : p'.natDegree = p.natDegree :=
    Polynomial.natDegree_mul_C (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0))
  have hNPos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i₀.2
  have hPNeOne : p' ≠ 1 := by
    intro h1
    rw [h1, map_one] at hAevalMulZero
    have : Subsingleton B := subsingleton_of_zero_eq_one hAevalMulZero.symm
    have h0 : finrank K B = 0 := Module.finrank_zero_of_subsingleton
    omega
  set V : Submodule K B :=
    Submodule.span K (Set.range fun j : Fin p'.natDegree => x ^ (j : ℕ)) with hV
  have hAevalMem : ∀ r : K[X], Polynomial.aeval x r ∈ V := by
    intro r
    rw [← Polynomial.aeval_modByMonic_eq_self_of_root hAevalMulZero,
      Polynomial.aeval_eq_sum_range' (Polynomial.natDegree_modByMonic_lt r hMonic hPNeOne)]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
  have htop : V = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Algebra.adjoin K {x} := by rw [hx]; exact Algebra.mem_top
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨r, rfl⟩ := hz
    exact hAevalMem r
  have hle : finrank K V ≤ p'.natDegree := by
    have := finrank_range_le_card (R := K) (fun j : Fin p'.natDegree => x ^ (j : ℕ))
    rw [Fintype.card_fin] at this
    exact this
  rw [htop, finrank_top, hB, hNatDegEq] at hle
  omega

private theorem mul_aeval_eq_of_mul_eq {K B : Type} [CommRing K] [CommRing B] [Algebra K B]
    {e w w' : B} (h : e * w = e * w') (p : K[X]) : e * aeval w p = e * aeval w' p := by
  have hMulPowEq : ∀ k : ℕ, e * w ^ k = e * w' ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc e * w ^ (k + 1) = (e * w ^ k) * w := by ring
        _ = (e * w' ^ k) * w := by rw [ih]
        _ = w' ^ k * (e * w) := by ring
        _ = w' ^ k * (e * w') := by rw [h]
        _ = e * w' ^ (k + 1) := by ring
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm, mul_smul_comm, hMulPowEq]

private theorem exists_shifts_coprime {K : Type} [Field K] [IsAlgClosed K] {ι : Type}
    [Finite ι] (h : ι → K[X]) (hh : ∀ i, h i ≠ 0) :
    ∃ s : ι → K, ∀ i j, i ≠ j →
      IsCoprime ((h i).comp (X - C (s i))) ((h j).comp (X - C (s j))) := by
  classical
  let _ := Fintype.ofFinite ι
  set c : ι → K := fun i => Infinite.natEmbedding K (Fintype.equivFin ι i) with hc
  have hCInj : Function.Injective c := fun i j hij =>
    (Fintype.equivFin ι).injective (Fin.ext ((Infinite.natEmbedding K).injective hij))
  set T : Finset K := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j =>
    ((h i).roots.toFinset ×ˢ (h j).roots.toFinset).image
      fun pair : K × K => (pair.2 - pair.1) / (c i - c j)
    with hT
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset T
  refine ⟨fun i => t * c i, fun i j hij => ?_⟩
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) K _ _).mpr fun a => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [aeval_comp, map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
    coe_aeval_eq_eval] at h1 h2
  have hCSubNe : c i - c j ≠ 0 := sub_ne_zero.mpr fun e => hij (hCInj e)
  refine ht (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
    ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨(a - t * c i, a - t * c j), ?_, ?_⟩⟩⟩)
  · rw [Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_toFinset,
      mem_roots (hh i), mem_roots (hh j)]
    exact ⟨h1, h2⟩
  · field_simp
    ring

private theorem exists_generator_of_idempotents {K B : Type} [Field K] [IsAlgClosed K]
    [CommRing B] [Algebra K B] {ι : Type} [Fintype ι] (e y : ι → B)
    (h : ι → K[X]) (he : ∀ i, e i * e i = e i) (hOrthogonal10 : ∀ i j, i ≠ j → e i * e j = 0)
    (hsum : ∑ i, e i = 1) (hh : ∀ i, (h i).Monic) (hhy : ∀ i, e i * aeval (y i) (h i) = 0)
    (hgen : ∀ i, ∀ z : B, ∃ R : K[X], e i * z = e i * aeval (y i) R) :
    ∃ x : B, Algebra.adjoin K {x} = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := exists_shifts_coprime h fun i => (hh i).ne_zero
  set shiftedY : ι → B := fun i => y i + algebraMap K B (s i) with hxi
  set H : ι → K[X] := fun i => (h i).comp (X - C (s i)) with hHDef
  set x : B := ∑ i, e i * shiftedY i with hx
  refine ⟨x, ?_⟩
  have hex : ∀ i, e i * x = e i * shiftedY i := by
    intro i
    rw [hx, Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← mul_assoc, he]
    · intro j _ hji
      rw [← mul_assoc, hOrthogonal10 i j (Ne.symm hji), zero_mul]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hH : ∀ i, e i * aeval (shiftedY i) (H i) = 0 := by
    intro i
    have : aeval (shiftedY i) (H i) = aeval (y i) (h i) := by
      simp only [hHDef, hxi, aeval_comp, map_sub, aeval_X, aeval_C, add_sub_cancel_right]
    rw [this]
    exact hhy i
  have hsplit : ∀ z : B, z = ∑ i, e i * z := by
    intro z
    rw [← Finset.sum_mul, hsum, one_mul]
  have hEMemAdjoin : ∀ i, e i ∈ Algebra.adjoin K {x} := by
    intro i
    set Q : K[X] := ∏ j ∈ Finset.univ.erase i, H j with hQ
    have hcop : IsCoprime (H i) Q :=
      IsCoprime.prod_right fun j hj => hs i j (Finset.ne_of_mem_erase hj).symm
    obtain ⟨a, b', hab⟩ := hcop
    have hAevalEq : aeval x (b' * Q) = e i := by
      rw [hsplit (aeval x (b' * Q)), Finset.sum_eq_single i]
      · rw [mul_aeval_eq_of_mul_eq (hex i), show b' * Q = 1 - a * H i by linear_combination hab,
          map_sub, map_one, map_mul, mul_sub, mul_one, mul_left_comm, hH i, mul_zero, sub_zero]
      · intro j _ hji
        rw [mul_aeval_eq_of_mul_eq (hex j)]
        obtain ⟨w, hw⟩ : H j ∣ b' * Q := dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)) _
        rw [hw, map_mul, ← mul_assoc, hH j, zero_mul]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [← hAevalEq]
    exact aeval_mem_adjoin_singleton K x
  have hMulMemAdjoin : ∀ i, e i * y i ∈ Algebra.adjoin K {x} := by
    intro i
    have e1 : e i * y i = e i * x - algebraMap K B (s i) * e i := by
      rw [hex i, hxi]
      ring
    rw [e1]
    exact sub_mem (mul_mem (hEMemAdjoin i) (Algebra.self_mem_adjoin_singleton K x))
      (mul_mem (Subalgebra.algebraMap_mem _ _) (hEMemAdjoin i))
  rw [eq_top_iff]
  intro z _
  rw [hsplit z]
  refine Subalgebra.sum_mem _ fun i _ => ?_
  obtain ⟨R, hR⟩ := hgen i z
  have hw : e i * (e i * y i) = e i * y i := by rw [← mul_assoc, he]
  rw [hR, ← mul_aeval_eq_of_mul_eq hw R]
  exact mul_mem (hEMemAdjoin i) (Algebra.adjoin_le (Set.singleton_subset_iff.mpr (hMulMemAdjoin i))
    (aeval_mem_adjoin_singleton K _))

private theorem aeval_sub_mem_ideal_of_sub_mem {R : Type*} [CommRing R] {J : Ideal R} {x y : R}
    (h : x - y ∈ J) (P : ℤ[X]) : aeval x P - aeval y P ∈ J := by
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x y (P.map (algebraMap ℤ R))
  rw [aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, hc]
  exact J.mul_mem_right c h

private theorem generates_mod_of_congruent {R : Type*} [CommRing R] {J : Ideal R} {x θ : R}
    (hx : ∀ y : R, ∃ P : ℤ[X], y - aeval x P ∈ J) (h : θ - x ∈ J) :
    ∀ y : R, ∃ P : ℤ[X], y - aeval θ P ∈ J := by
  intro y
  obtain ⟨P, hP⟩ := hx y
  refine ⟨P, ?_⟩
  have e : y - aeval θ P = (y - aeval x P) - (aeval θ P - aeval x P) := by ring
  rw [e]
  exact J.sub_mem hP (aeval_sub_mem_ideal_of_sub_mem h P)

private theorem pow_le_span_pow_sup {R : Type*} [CommRing R] [IsDedekindDomain R] {P : Ideal R}
    [P.IsPrime] (hP : P ≠ ⊥) {t : R} (ht : t ∈ P) (hNotSq : t ∉ P ^ 2) (k : ℕ) :
    P ^ k ≤ Ideal.span {t ^ k} ⊔ P ^ (k + 1) := by
  have h1 : P ≤ Ideal.span {t} ⊔ P ^ 2 := by
    have hlt : P ^ (1 + 1) < Ideal.span {t} ⊔ P ^ 2 :=
      lt_of_le_of_ne le_sup_right fun h =>
        hNotSq (h ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self t))
    have hle : Ideal.span {t} ⊔ P ^ 2 ≤ P ^ 1 := by
      rw [pow_one]
      exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr ht) (Ideal.pow_le_self two_ne_zero)
    have := Ideal.eq_prime_pow_of_succ_lt_of_le hP hlt hle
    rw [pow_one] at this
    rw [this]
  induction k with
  | zero => simp
  | succ k ih =>
    calc P ^ (k + 1) = P ^ k * P := pow_succ _ _
      _ ≤ (Ideal.span {t ^ k} ⊔ P ^ (k + 1)) * (Ideal.span {t} ⊔ P ^ 2) := Ideal.mul_mono ih h1
      _ ≤ Ideal.span {t ^ (k + 1)} ⊔ P ^ (k + 1 + 1) := by
        rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
        have hSpanLe : Ideal.span {t ^ k} ≤ P ^ k :=
          (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow ht k)
        have htP : Ideal.span {t} ≤ P := (Ideal.span_singleton_le_iff_mem _).mpr ht
        refine sup_le (sup_le ?_ ?_) (sup_le ?_ ?_)
        · rw [Ideal.span_singleton_mul_span_singleton, ← pow_succ]
          exact le_sup_left
        · refine le_sup_of_le_right ?_
          calc Ideal.span {t ^ k} * P ^ 2 ≤ P ^ k * P ^ 2 := Ideal.mul_mono_left hSpanLe
            _ = P ^ (k + 1 + 1) := by rw [← pow_add]
        · refine le_sup_of_le_right ?_
          calc P ^ (k + 1) * Ideal.span {t} ≤ P ^ (k + 1) * P := Ideal.mul_mono_right htP
            _ = P ^ (k + 1 + 1) := (pow_succ _ _).symm
        · refine le_sup_of_le_right ?_
          rw [← pow_add]
          exact Ideal.pow_le_pow_right (by omega)

private theorem generates_mod_prime_pow {R : Type*} [CommRing R] [IsDedekindDomain R] {P : Ideal R}
    [P.IsPrime] (hP : P ≠ ⊥) {β : R} (hβ : ∀ y : R, ∃ Q : ℤ[X], y - aeval β Q ∈ P) {h : ℤ[X]}
    (ht : aeval β h ∈ P) (hNotSq : aeval β h ∉ P ^ 2) (e : ℕ) :
    ∀ y : R, ∃ Q : ℤ[X], y - aeval β Q ∈ P ^ e := by
  induction e with
  | zero => exact fun y => ⟨0, by simp⟩
  | succ k ih =>
    intro y
    obtain ⟨Q, hQ⟩ := ih y
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (pow_le_span_pow_sup hP ht hNotSq k hQ)
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    obtain ⟨Q', hQ'⟩ := hβ s
    refine ⟨Q + h ^ k * Q', ?_⟩
    have e : y - aeval β (Q + h ^ k * Q') =
        b + (aeval β h) ^ k * (s - aeval β Q') := by
      simp only [map_add, map_mul, map_pow]
      linear_combination (-1 : R) * hab
    rw [e, pow_succ]
    exact Ideal.add_mem _ (by rwa [← pow_succ])
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow ht k) hQ')

private theorem card_quot_span_nat (q : ℕ) :
    Nat.card (𝓞 L ⧸ Ideal.span {(q : 𝓞 L)}) = q ^ finrank ℚ L := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
    Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]

private theorem finite_quot_span_prime {q : ℕ} (hq : q.Prime) :
    Finite (𝓞 L ⧸ Ideal.span {(q : 𝓞 L)}) := by
  have hcard := card_quot_span_nat (L := L) q
  have hpos : 0 < q ^ finrank ℚ L := pow_pos hq.pos _
  exact Nat.finite_of_card_ne_zero (by omega)

omit [NumberField L] in
private theorem aeval_quotient_mk {q : ℕ} [Fact q.Prime] {P : Ideal (𝓞 L)}
    [CharP (𝓞 L ⧸ P) q] (x : 𝓞 L) (H : ℤ[X]) :
    letI := ZMod.algebra (𝓞 L ⧸ P) q
    Ideal.Quotient.mk P (aeval x H) =
      aeval (Ideal.Quotient.mk P x) (H.map (Int.castRingHom (ZMod q))) := by
  let _ := ZMod.algebra (𝓞 L ⧸ P) q
  rw [aeval_def, aeval_def, eval₂_map, hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

private theorem mul_not_mem_sq {R : Type*} [CommRing R] [IsDedekindDomain R] {P : Ideal R}
    [hPp : P.IsPrime] (hP : P ≠ ⊥) {a b : R} (ha : a ∉ P) (hb : b ∈ P) (hb2 : b ∉ P ^ 2) :
    a * b ∉ P ^ 2 := by
  intro hab
  obtain ⟨c, i, hi, hci⟩ := (hPp.isMaximal hP).exists_inv ha
  apply hb2
  have e : b = c * (a * b) + i * b := by linear_combination (-b) * hci
  rw [e, pow_two]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (by rwa [pow_two] at hab)) (Ideal.mul_mem_mul hi hb)

private theorem exists_lift_not_mem_sq {R : Type*} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hPp : P.IsPrime] (hP : P ≠ ⊥) {β : R} {g : ℤ[X]}
    (hg' : aeval β (derivative g) ∉ P) :
    ∃ β' : R, β' - β ∈ P ∧ aeval β' g ∉ P ^ 2 := by
  by_cases h : aeval β g ∈ P ^ 2
  · obtain ⟨π, hπ, hPiNotMem⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self P hP hPp.ne_top 2 le_rfl)
    refine ⟨β + π, by simpa using hπ, fun h' => ?_⟩
    obtain ⟨k, hk⟩ := binomExpansion (g.map (algebraMap ℤ R)) β π
    have hd : aeval β (derivative g) = (derivative (g.map (algebraMap ℤ R))).eval β := by
      rw [derivative_map, aeval_def, eval₂_eq_eval_map]
    have e : aeval β (derivative g) * π =
        aeval (β + π) g - aeval β g - k * π ^ 2 := by
      rw [hd, aeval_def, aeval_def, eval₂_eq_eval_map, eval₂_eq_eval_map, hk]
      ring
    apply mul_not_mem_sq hP hg' hπ hPiNotMem
    rw [e]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ h' h) (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hπ 2))
  · exact ⟨β, by simp, h⟩

private theorem exists_residue_generator {q : ℕ} (hq : q.Prime) {P : Ideal (𝓞 L)}
    (hP : P.IsMaximal) (hSpanLe13 : Ideal.span {(q : 𝓞 L)} ≤ P) :
    ∃ (γ : 𝓞 L) (G : ℤ[X]), G.Monic ∧ (∀ y : 𝓞 L, ∃ Q : ℤ[X], y - aeval γ Q ∈ P) ∧
      aeval γ G ∈ P ∧ aeval γ (derivative G) ∉ P := by
  classical
  have hF : Fact q.Prime := ⟨hq⟩
  set k := 𝓞 L ⧸ P
  let _ : Field k := Ideal.Quotient.field P
  have hqZero3 : ((q : ℕ) : k) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
    exact hSpanLe13 (Ideal.mem_span_singleton_self _)
  have hchar : CharP k q := (CharP.charP_iff_prime_eq_zero hq).mpr hqZero3
  let _ := ZMod.algebra k q
  have := finite_quot_span_prime (L := L) hq
  have : Finite k := Finite.of_surjective _ (Ideal.Quotient.factor_surjective hSpanLe13)
  have hfd : FiniteDimensional (ZMod q) k := Module.Finite.of_finite
  obtain ⟨g, hg⟩ := IsCyclic.exists_monoid_generator (α := kˣ)
  obtain ⟨γ, hγ⟩ := Ideal.Quotient.mk_surjective (g : k)
  have hint : IsIntegral (ZMod q) (g : k) := Algebra.IsIntegral.isIntegral _
  have hlift : minpoly (ZMod q) (g : k) ∈ Polynomial.lifts (Int.castRingHom (ZMod q)) :=
    Polynomial.lifts_iff_coeff_lifts _ |>.mpr fun n =>
      ZMod.ringHom_surjective (Int.castRingHom (ZMod q)) _
  obtain ⟨G, hG, -, hMonic49⟩ :=
    Polynomial.lifts_and_degree_eq_and_monic hlift (minpoly.monic hint)
  refine ⟨γ, G, hMonic49, ?_, ?_, ?_⟩
  · intro y
    have hgen : ∀ z : k, ∃ Q : ℤ[X], z = aeval (g : k) Q := by
      intro z
      by_cases hz : z = 0
      · exact ⟨0, by simp [hz]⟩
      · obtain ⟨m, hm⟩ := Submonoid.mem_powers_iff _ _ |>.mp (hg (Units.mk0 z hz))
        refine ⟨X ^ m, ?_⟩
        rw [map_pow, aeval_X, ← Units.val_pow_eq_pow_val, hm, Units.val_mk0]
    obtain ⟨Q, hQ⟩ := hgen (Ideal.Quotient.mk P y)
    refine ⟨Q, ?_⟩
    rw [← Ideal.Quotient.eq, hQ, ← hγ]
    exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ P) γ Q)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_quotient_mk, hG, hγ]
    exact minpoly.aeval _ _
  · rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_quotient_mk, ← derivative_map, hG, hγ]
    exact (PerfectField.separable_of_irreducible (minpoly.irreducible hint))
      |>.aeval_derivative_ne_zero (minpoly.aeval _ _)

private theorem exists_mod_q_idempotent_decomposition {q : ℕ} (hq : q.Prime) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (ε y : ι → 𝓞 L) (h : ι → ℤ[X]),
      (∀ i, (h i).Monic) ∧ (∀ i, ε i * ε i - ε i ∈ Ideal.span {(q : 𝓞 L)}) ∧
      (∀ i j, i ≠ j → ε i * ε j ∈ Ideal.span {(q : 𝓞 L)}) ∧
      (∑ i, ε i - 1 ∈ Ideal.span {(q : 𝓞 L)}) ∧
      (∀ i, ε i * aeval (y i) (h i) ∈ Ideal.span {(q : 𝓞 L)}) ∧
      ∀ i, ∀ z : 𝓞 L, ∃ R : ℤ[X], ε i * (z - aeval (y i) R) ∈ Ideal.span {(q : 𝓞 L)} := by
  classical
  set I : Ideal (𝓞 L) := Ideal.span {(q : 𝓞 L)} with hI3
  have hI : I ≠ ⊥ := by
    rw [hI3, Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hq.ne_zero
  set s := (UniqueFactorizationMonoid.factors I).toFinset with hs
  have hpr : ∀ P ∈ s, Prime P := fun P hP =>
    UniqueFactorizationMonoid.prime_of_factor P (Multiset.mem_toFinset.mp hP)
  have hle : ∀ P ∈ s, I ≤ P := fun P hP =>
    Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_factors (Multiset.mem_toFinset.mp hP))
  set e : Ideal (𝓞 L) → ℕ := fun P => (UniqueFactorizationMonoid.factors I).count P with he
  have hMemI : ∀ z : 𝓞 L, (∀ P ∈ s, z ∈ P ^ e P) → z ∈ I := by
    intro z hz
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply (IsDedekindDomain.quotientEquivPiFactors hI).injective
    rw [map_zero, IsDedekindDomain.quotientEquivPiFactors_mk]
    funext P
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hz P P.2)
  have hloc : ∀ P ∈ s, ∃ (y : 𝓞 L) (g : ℤ[X]), g.Monic ∧ aeval y g ∈ P ∧
      ∀ z : 𝓞 L, ∃ Q : ℤ[X], z - aeval y Q ∈ P ^ e P := by
    intro P hP
    have hPp : P.IsPrime := Ideal.isPrime_of_prime (hpr P hP)
    have hP0 : P ≠ ⊥ := (hpr P hP).ne_zero
    obtain ⟨γ, G, hMonic49, hgen, hG, hG'⟩ :=
      exists_residue_generator hq (hPp.isMaximal hP0) (hle P hP)
    obtain ⟨β, hβ, hBetaSpec⟩ := exists_lift_not_mem_sq hP0 hG'
    have hGen := generates_mod_of_congruent hgen hβ
    have hAevalMem2 : aeval β G ∈ P := by
      have e1 : aeval β G = (aeval β G - aeval γ G) + aeval γ G := by ring
      rw [e1]
      exact Ideal.add_mem _ (aeval_sub_mem_ideal_of_sub_mem hβ G) hG
    exact ⟨β, G, hMonic49, hAevalMem2, generates_mod_prime_pow hP0 hGen hAevalMem2 hBetaSpec (e P)⟩
  choose! y g hgm hgy hgen using hloc
  have hε : ∀ P ∈ s, ∃ ε : 𝓞 L, ∀ P' ∈ s, ε - (if P' = P then 1 else 0) ∈ P' ^ e P' := by
    intro P _
    exact IsDedekindDomain.exists_forall_sub_mem_ideal (s := s) id e
      (fun P' hP' => hpr P' hP') (fun _ _ _ _ h => h) (fun P' => if P' = P then 1 else 0)
  choose! ε hε using hε
  have hEpsSubMem : ∀ P ∈ s, ε P - 1 ∈ P ^ e P := fun P hP => by simpa using hε P hP P hP
  have hε0 : ∀ P ∈ s, ∀ P' ∈ s, P' ≠ P → ε P ∈ P' ^ e P' := fun P hP P' hP' h => by
    simpa [h] using hε P hP P' hP'
  refine ⟨s, inferInstance, inferInstance, fun P => ε P, fun P => y P, fun P => g P ^ e P,
    fun P => (hgm P P.2).pow _, fun P => ?_, fun P Q hPQ => ?_, ?_, fun P => ?_, fun P z => ?_⟩
  · refine hMemI _ fun P' hP' => ?_
    rw [show ε P * ε P - ε P = ε P * (ε P - 1) by ring]
    by_cases h : P' = P
    · subst h
      exact Ideal.mul_mem_left _ _ (hEpsSubMem _ P.2)
    · exact Ideal.mul_mem_right _ _ (hε0 _ P.2 P' hP' h)
  · refine hMemI _ fun P' hP' => ?_
    by_cases h : P' = P
    · subst h
      exact Ideal.mul_mem_left _ _ (hε0 _ Q.2 _ hP' fun h' => hPQ (Subtype.ext h'))
    · exact Ideal.mul_mem_right _ _ (hε0 _ P.2 P' hP' h)
  · refine hMemI _ fun P' hP' => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨P', hP'⟩ : s))]
    rw [show ε P' + ∑ i ∈ Finset.univ.erase (⟨P', hP'⟩ : s), ε (i : Ideal (𝓞 L)) - 1 =
      (ε P' - 1) + ∑ i ∈ Finset.univ.erase (⟨P', hP'⟩ : s), ε (i : Ideal (𝓞 L)) by ring]
    refine Ideal.add_mem _ (hEpsSubMem P' hP') (Ideal.sum_mem _ fun i hi => ?_)
    exact hε0 _ i.2 P' hP' fun h => (Finset.ne_of_mem_erase hi) (Subtype.ext h.symm)
  · refine hMemI _ fun P' hP' => ?_
    rw [map_pow]
    by_cases h : P' = P
    · subst h
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (hgy _ P.2) _)
    · exact Ideal.mul_mem_right _ _ (hε0 _ P.2 P' hP' h)
  · obtain ⟨R, hR⟩ := hgen P P.2 z
    refine ⟨R, hMemI _ fun P' hP' => ?_⟩
    by_cases h : P' = P
    · subst h
      exact Ideal.mul_mem_left _ _ hR
    · exact Ideal.mul_mem_right _ _ (hε0 _ P.2 P' hP' h)

private theorem exists_tensor_idempotent_decomposition (K : Type) [Field K] {q : ℕ} (hq : q.Prime)
    [CharP K q] : ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (e y : ι → K ⊗[ℤ] 𝓞 L)
      (h : ι → K[X]), (∀ i, e i * e i = e i) ∧ (∀ i j, i ≠ j → e i * e j = 0) ∧
      (∑ i, e i = 1) ∧ (∀ i, (h i).Monic) ∧ (∀ i, e i * aeval (y i) (h i) = 0) ∧
      ∀ i, ∀ z : K ⊗[ℤ] 𝓞 L, ∃ R : K[X], e i * z = e i * aeval (y i) R := by
  obtain ⟨ι, _, _, ε, y, h, hh, hε2, hySpec6, hScale, hHeightAux, hEpsilonBound⟩ := exists_mod_q_idempotent_decomposition (L := L) hq
  set f : 𝓞 L →ₐ[ℤ] K ⊗[ℤ] 𝓞 L := Algebra.TensorProduct.includeRight with hf
  have hqZero3 : ∀ z ∈ Ideal.span {(q : 𝓞 L)}, f z = 0 := by
    intro z hz
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [map_mul, map_natCast, ← map_natCast (algebraMap K (K ⊗[ℤ] 𝓞 L)), CharP.cast_eq_zero,
      map_zero, mul_zero]
  have hAevalMap : ∀ (x : 𝓞 L) (p : ℤ[X]),
      aeval (f x) (p.map (Int.castRingHom K)) = f (aeval x p) := by
    intro x p
    rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply]
  refine ⟨ι, inferInstance, inferInstance, fun i => f (ε i), fun i => f (y i),
    fun i => (h i).map (Int.castRingHom K), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := hqZero3 _ (hε2 i)
    rw [map_sub, map_mul] at this
    exact sub_eq_zero.mp this
  · intro i j hij
    have := hqZero3 _ (hySpec6 i j hij)
    rwa [map_mul] at this
  · have := hqZero3 _ hScale
    rw [map_sub, map_sum, map_one] at this
    exact sub_eq_zero.mp this
  · intro i
    exact (hh i).map _
  · intro i
    have := hqZero3 _ (hHeightAux i)
    rw [hAevalMap, ← map_mul]
    exact this
  · intro i z
    induction z using TensorProduct.inductionOn with
    | tmul k w =>
      obtain ⟨R, hR⟩ := hEpsilonBound i w
      have h1 := hqZero3 _ hR
      rw [map_mul, map_sub, mul_sub, sub_eq_zero] at h1
      refine ⟨Polynomial.C k * R.map (Int.castRingHom K), ?_⟩
      have ht : k ⊗ₜ[ℤ] w = algebraMap K (K ⊗[ℤ] 𝓞 L) k * f w := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hf,
          Algebra.TensorProduct.includeRight_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ht, map_mul, aeval_C, hAevalMap]
      linear_combination (algebraMap K (K ⊗[ℤ] 𝓞 L) k) * h1
    | add z₁ z₂ h₁ h₂ =>
      obtain ⟨R₁, hR₁⟩ := h₁
      obtain ⟨R₂, hR₂⟩ := h₂
      refine ⟨R₁ + R₂, ?_⟩
      rw [mul_add, hR₁, hR₂, map_add, mul_add]

private theorem exists_power_basis_alg_closure {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 L)) (q : ℕ)
    [Fact q.Prime] : ∃ x : AlgebraicClosure (ZMod q) ⊗[ℤ] 𝓞 L,
      LinearIndependent (AlgebraicClosure (ZMod q)) (fun j : Fin n => x ^ (j : ℕ)) := by
  obtain ⟨ι, _, _, e, y, h, he, hOrthogonal10, hsum, hh, hhy, hgen⟩ :=
    exists_tensor_idempotent_decomposition (L := L) (AlgebraicClosure (ZMod q)) (Fact.out : q.Prime)
  obtain ⟨x, hx⟩ := exists_generator_of_idempotents e y h he hOrthogonal10 hsum hh hhy hgen
  have hB : finrank (AlgebraicClosure (ZMod q)) (AlgebraicClosure (ZMod q) ⊗[ℤ] 𝓞 L) = n := by
    rw [finrank_eq_card_basis (Algebra.TensorProduct.basis (AlgebraicClosure (ZMod q)) b),
      Fintype.card_fin]
  exact ⟨x, linearIndependent_generator_powers hB hx⟩

theorem discriminant_form_mod_prime_ne_zero {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 L)) {q : ℕ}
    (hq : q.Prime) : MvPolynomial.map (Int.castRingHom (ZMod q)) (indexFormPolynomial b) ≠ 0 := by
  have := Fact.mk hq
  intro h0
  obtain ⟨x, hx⟩ := exists_power_basis_alg_closure (L := L) b q
  let tensorBasis : Basis (Fin n) (AlgebraicClosure (ZMod q)) (AlgebraicClosure (ZMod q) ⊗[ℤ] 𝓞 L) :=
    Algebra.TensorProduct.basis (AlgebraicClosure (ZMod q)) b
  have hSpanTop : Submodule.span (AlgebraicClosure (ZMod q))
      (Set.range fun j : Fin n => x ^ (j : ℕ)) = ⊤ :=
    hx.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, finrank_eq_card_basis tensorBasis,
      Fintype.card_fin])
  have hunit := (tensorBasis.is_basis_iff_det).mp ⟨hx, hSpanTop⟩
  have hx' : x = ∑ k, tensorBasis.repr x k • tensorBasis k := (tensorBasis.sum_repr x).symm
  have hMapZero :
      MvPolynomial.map (Int.castRingHom (AlgebraicClosure (ZMod q))) (indexFormPolynomial b) = 0 := by
    have e : Int.castRingHom (AlgebraicClosure (ZMod q)) =
        (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))).comp (Int.castRingHom (ZMod q)) :=
      RingHom.ext_int _ _
    rw [e, ← MvPolynomial.map_map, h0, map_zero]
  have := eval_map_indexForm_eq_det b (AlgebraicClosure (ZMod q)) (tensorBasis.repr x)
  rw [hMapZero, map_zero] at this
  change 0 = tensorBasis.det (fun j : Fin n => (∑ k, tensorBasis.repr x k • tensorBasis k) ^ (j : ℕ)) at this
  rw [← hx'] at this
  exact hunit.ne_zero this.symm

end ArithmeticCore.AbelianHeights2
