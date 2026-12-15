/- Reading edition
Proves local homomorphism criteria for valuation ring maps, residue field Frobenius-type
facts, and existence of prime ideals avoiding an element, feeding a chain argument for
derivations on Noetherian domains.
-/

import P.SurfaceInequalities.P.PlaceLiftFromPrimeChains

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice

open Module ValuedFunctionFields Coordinates4 Scheme IsLocalRing
open scoped Classical TensorProduct

namespace PrimeSelection4

theorem isLocalHom_of_comap_mem {F E : Type} [Field F] [Field E] (f : F →+* E) {O : ValuationSubring F} {Q : ValuationSubring E}
    (ι : O →+* Q) (hQ : ∀ a, f a ∈ Q → a ∈ O) (hι : ∀ a, (ι a : E) = f a) : IsLocalHom ι := ⟨fun a h => by
  obtain ⟨u, hu⟩ := h.exists_left_inv
  have h1 : (u : E) * f a = 1 := hι a ▸ congrArg Subtype.val hu
  have h2 : (a : F)⁻¹ ∈ O := hQ _ (by rw [map_inv₀, ← eq_inv_of_mul_eq_one_left h1]; exact u.2)
  exact .of_mul_eq_one ⟨_, h2⟩ (Subtype.ext (mul_inv_cancel₀ ((_root_.map_ne_zero _).1 (right_ne_zero_of_mul_eq_one h1))))⟩

theorem exists_residue_data {Q : ValuationSubring Qbar} {z : Qbar} (hz : z ∉ Q) (a b : Q) :
    (∃ q : ℕ, (q : ResidueField Q) = 0 ∧ residue Q a ^ q = residue Q a) ∧ (¬IsUnit a → b ≠ 0 → ∃ n, b ∣ a ^ n) := by
  let E := IntermediateField.adjoin ℚ ({z, a.1, b.1} : Set Qbar)
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have : NumberField E := {}
  have m : ∀ x ∈ ({z, a.1, b.1} : Set Qbar), x ∈ E := fun x hx => IntermediateField.subset_adjoin _ _ hx
  obtain ⟨_, _⟩ := dvr_finite_residue E (Q.comap (algebraMap E Qbar)) fun h => hz (h.ge (ValuationSubring.mem_top ⟨z, m z (by simp)⟩))
  obtain ⟨j, _, ⟨a', ha⟩, b', hb⟩ : ∃ j : Q.comap (algebraMap E Qbar) →+* Q, IsLocalHom j ∧ a ∈ j.range ∧ b ∈ j.range :=
    ⟨((algebraMap E Qbar).comp (ValuationSubring.subtype _)).codRestrict Q fun x => x.2,
      isLocalHom_of_comap_mem (algebraMap E Qbar) _ (fun _ => id) fun _ => rfl, ⟨⟨⟨_, m a (by simp)⟩, a.2⟩, rfl⟩, ⟨⟨_, m b (by simp)⟩, b.2⟩, rfl⟩
  rw [← ha, ← hb]
  refine ⟨?_, fun h1 h2 => ?_⟩
  · have := Fintype.ofFinite (ResidueField (Q.comap (algebraMap E Qbar)))
    exact ⟨_, by simpa only [map_natCast, map_zero] using congrArg (ResidueField.map j) (FiniteField.cast_card_eq_zero _),
      by simpa using congrArg (ResidueField.map j) (FiniteField.pow_card (residue _ a'))⟩
  · obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (Q.comap (algebraMap E Qbar))
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := b') (fun h => h2 (by simp [h])) hπ
    have h3 : π ∣ a' := Ideal.mem_span_singleton.1 (hπ.maximalIdeal_eq ▸ fun h : IsUnit a' => h1 (h.map j))
    exact ⟨n, map_pow j a' n ▸ map_dvd j (hn.dvd.trans (pow_dvd_pow_of_dvd h3 n))⟩

variable {B : Type} [CommRing B]

theorem exists_prime_le_avoiding_of_pow_mul (I p : Ideal B) [p.IsPrime] (x : B) (h : ∀ (n : ℕ), ∀ s ∉ p, x ^ n * s ∉ I) :
    ∃ q : Ideal B, q.IsPrime ∧ I ≤ q ∧ q ≤ p ∧ x ∉ q := by
  obtain ⟨q, h1, h2, h3⟩ := I.exists_le_prime_disjoint (.powers x ⊔ p.primeCompl) (Set.disjoint_right.2 fun y hy => by
    obtain ⟨_, ⟨n, rfl⟩, s, hs, rfl⟩ := Submonoid.mem_sup.1 hy
    exact h n s hs)
  exact ⟨q, h1, h2, fun s hs => by_contra fun h => Set.disjoint_left.1 h3 hs (Submonoid.mem_sup_right h),
    fun h => Set.disjoint_left.1 h3 h (Submonoid.mem_sup_left (Submonoid.mem_powers x))⟩

theorem exists_primes_under_ker_containing_and_avoiding [IsDomain B] [IsNoetherianRing B] {k : Type} [Field k] (δ : Derivation ℤ B B) (e : B →+* k) {π : B}
    (h0 : δ ≠ 0) (hPiNe25 : π ≠ 0) (h1 : δ π = 0) (h2 : e π = 0) (h3 : (Ideal.span {π}).IsRadical)
    (h4 : ∀ a : k, ∃ q : ℕ, (q : k) = 0 ∧ a ^ q = a) :
    (∃ q : Ideal B, q.IsPrime ∧ q ≤ RingHom.ker e ∧ π ∈ q ∧ ∃ x ∉ q, e x = 0) ∧
      ∃ q : Ideal B, q.IsPrime ∧ q ≤ RingHom.ker e ∧ π ∉ q ∧ ∃ b ∈ q, b ≠ 0 := by
  have := RingHom.ker_isPrime e
  obtain ⟨x, hx, hx'⟩ : ∃ x, e x = 0 ∧ ∀ s w, e s ≠ 0 → s * x ≠ π * w := by
    by_contra! h
    let R := Localization.AtPrime (RingHom.ker e)
    have : IsNoetherianRing R := IsLocalization.isNoetherianRing (RingHom.ker e).primeCompl _ ‹_›
    have m : ∀ b c, e b = 0 → algebraMap B R (b * δ c) ∈ maximalIdeal R • Ideal.span (.range fun b => algebraMap B R (δ b)) :=
      fun b c hb => map_mul (algebraMap B R) b _ ▸ Submodule.smul_mem_smul
        ((IsLocalization.AtPrime.to_map_mem_maximal_iff R (RingHom.ker e) b).2 hb) (Ideal.subset_span ⟨c, rfl⟩)
    have h5 := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _ (IsNoetherian.noetherian _)
      (Ideal.span_le (s := .range fun b => algebraMap B R (δ b)).2 ?_) (maximalIdeal_le_jacobson _)
    · exact h0 (Derivation.ext fun b => IsLocalization.injective R (RingHom.ker e).primeCompl_le_nonZeroDivisors
        ((Ideal.span_eq_bot.1 h5 _ ⟨b, rfl⟩).trans (map_zero _).symm))
    rintro _ ⟨b, rfl⟩
    obtain ⟨q, hqPos5, hPowEq35⟩ := h4 (e b)
    have hKerMem2 : e (b ^ q - b) = 0 := by rw [map_sub, map_pow, hPowEq35, sub_self]
    obtain ⟨s, w, s1, s2⟩ := h _ hKerMem2
    have hDeltaExpand : s * δ b = (s * q * b ^ (q - 1)) * δ b + (b ^ q - b) * δ s - π * δ w := by
      have := congrArg δ s2
      simp only [Derivation.leibniz, map_sub, Derivation.leibniz_pow, h1, smul_eq_mul, nsmul_eq_mul] at this
      linear_combination -this
    refine (Ideal.unit_mul_mem_iff_mem _ ((IsLocalization.AtPrime.isUnit_to_map_iff R (RingHom.ker e) s).2 s1)).1 ?_
    rw [← map_mul, hDeltaExpand, map_sub, map_add]
    exact sub_mem (add_mem (m _ _ (by simp [hqPos5])) (m _ _ hKerMem2)) (m _ _ h2)
  obtain ⟨p, p1, p2, hIdealLe13, hxNotMem8⟩ := exists_prime_le_avoiding_of_pow_mul (.span {π}) (RingHom.ker e) x fun n s hs h => by
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (h3 ⟨n + 1, show (s * x) ^ (n + 1) ∈ _ by
      rw [show (s * x) ^ (n + 1) = s ^ n * x * (x ^ n * s) by ring]; exact Ideal.mul_mem_left _ _ h⟩)
    exact hx' s w hs hw
  refine ⟨⟨p, p1, hIdealLe13, p2 (Ideal.subset_span rfl), x, hxNotMem8, hx⟩, ?_⟩
  obtain ⟨b, hbMem35, hbNotMem3⟩ := Set.not_subset.1 (mt (Ideal.subset_union_prime_finite (f := id) (I := RingHom.ker e)
    (Ideal.finite_minimalPrimes_of_isNoetherianRing B (.span {π})) ⊤ ⊤ fun i h _ _ => h.1.1).1
      fun ⟨i, h, h'⟩ => hxNotMem8 (h.2 ⟨p1, p2⟩ (hIdealLe13.trans h') (h' hx)))
  have hBCancel : ∀ u, b * u ∈ Ideal.span {π} → u ∈ Ideal.span {π} := fun u hu => h3 (Ideal.sInf_minimalPrimes.le
    (Ideal.mem_sInf.2 fun {i} h => (h.1.1.mem_or_mem (h.1.2 hu)).resolve_left fun h' => hbNotMem3 (Set.mem_biUnion h h')))
  obtain ⟨q, hqPos5, hPowEq35, hKerMem2, hTail30⟩ := exists_prime_le_avoiding_of_pow_mul (.span {b}) (RingHom.ker e) π fun n s hs h => by
    induction n with
    | zero => exact hs ((Ideal.span_singleton_le_iff_mem _).2 hbMem35 (by simpa using h))
    | succ n ih =>
      obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 h
      obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.1 (hBCancel u (Ideal.mem_span_singleton.2 ⟨π ^ n * s, by rw [← hu]; ring⟩))
      exact ih (Ideal.mem_span_singleton.2 ⟨w, mul_left_cancel₀ hPiNe25 (by linear_combination hu)⟩)
  exact ⟨q, hqPos5, hKerMem2, hTail30, b, hPowEq35 (Ideal.subset_span rfl), fun h => hxNotMem8 (p2 (hBCancel x (by simp [h])))⟩

end PrimeSelection4

theorem chain_of_normal : LocalCriterion := by
  intro F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O Q ι hO hQ hι
  have := (dvr_finite_residue F O hO).1
  have := PrimeSelection4.isLocalHom_of_comap_mem (algebraMap F Qbar) ι (fun a => (hQ a).1) hι
  obtain ⟨z, hz⟩ : ∃ z, z ∉ O := not_forall.1 fun h => hO (eq_top_iff.2 fun z _ => h z)
  have rk := PrimeSelection4.exists_residue_data (mt (hQ z).1 hz)
  refine ⟨fun p hp => or_iff_not_imp_left.2 fun h => (le_maximalIdeal hp.ne_top).antisymm fun a ha => ?_,
    fun B θ S e he π hπ => ?_⟩
  · obtain ⟨b, hbMem35, hbNotMem3⟩ := p.ne_bot_iff.1 h
    obtain ⟨n, hn⟩ := (rk a b).2 ha hbNotMem3
    exact hp.mem_of_pow_mem n (p.mem_of_dvd hn hbMem35)
  have := S.fin
  have := S.is_fraction_ring_of_adjoin_eq_top2
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  let δ : Derivation ℤ B B := .mk' (AddMonoidHom.toIntLinearMap (.mk' (fun b => ⟨_, S.stability_of_bounds _ b.2⟩)
    fun a b => Subtype.ext (by simp [add_div]))) fun a b => Subtype.ext (by simp [add_div, mul_div_assoc])
  obtain ⟨⟨p, p1, p2, hIdealLe13, x, hxNotMem8, hxProp⟩, q, hqPos5, hPowEq35, hKerMem2, hTail30⟩ := PrimeSelection4.exists_primes_under_ker_containing_and_avoiding δ e (π := algebraMap O B π) (fun h => by
      have h1 : ∀ b : B, d (algebraMap B K₀ b) = 0 := fun b =>
        (div_eq_zero_iff.1 (congrArg Subtype.val (DFunLike.congr_fun h b))).resolve_right S.ne
      obtain ⟨t, ht⟩ := hx
      have h2 := hd t
      obtain ⟨u, w, hw, rfl⟩ := IsFractionRing.div_surjective (A := B) t
      have hwNe : algebraMap B K₀ w ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hw
      rw [ht, X.hD, log_chart_reduction_proof.deriv_eq_zero_of_mul_eq d hwNe (div_mul_cancel₀ _ hwNe) (h1 u) (h1 w), map_zero] at h2
      exact one_ne_zero h2)
    (fun h => hπ.ne_zero (Subtype.ext ((_root_.map_eq_zero (algebraMap F K₀)).1 (congrArg Subtype.val h))))
    (Subtype.ext (div_eq_zero_iff.2 (.inl (d.map_algebraMap π))))
    ((he π).trans ((residue_eq_zero_iff _).2 fun h => hπ.not_isUnit (isUnit_of_map_unit ι π h)))
    (by simpa [hπ.maximalIdeal_eq, Ideal.map_span] using surjectivity_to_closed_reduction_proof.is_radical_of_reduced_fiber O B S.red)
    fun a => by obtain ⟨a, rfl⟩ := residue_surjective a; exact (rk a 0).1
  exact ⟨⟨p, p1, p2.lt_of_ne fun h => hxNotMem8 (h.ge hxProp), hIdealLe13⟩, q, hqPos5, hPowEq35, q.ne_bot_iff.2 hTail30, hKerMem2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice
