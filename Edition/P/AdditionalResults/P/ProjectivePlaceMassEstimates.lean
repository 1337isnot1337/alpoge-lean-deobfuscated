/- Reading edition
Normalizes projective points to a unit first coordinate and, under a Vojta-type
hypothesis, bounds place masses where homogeneous forms vanish to high order by constant
multiples of ultra heights.
-/

import P.AdditionalResults.L.LogWronskianPlaceMassBounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace BoundContext
open MvPolynomial IntermediateField Filter ArithmeticBackground ENNReal
noncomputable section

theorem InfiniteDepthScaling.exists_dehomogenized_point (σ : InfiniteDepthScaling) {t : ℕ} (s : Fin (t + 1) → σ.Q) (hs : ∀ a ∈ embed2 s, σ.Small2 a) (h0 : s 0 ≠ 0) :
    ∃ y : Fin (t + 1) → σ.Q, y 0 = 1 ∧ (∀ a ∈ embed2 y, σ.Small2 a) ∧ σ.indicatorWeight y = σ.indicatorWeight s ∧
      (∀ (P : MvPolynomial (Fin (t + 1)) Qbar) m, P.IsHomogeneous m → aeval s P = aeval y P * s 0 ^ m) ∧
      ∀ O : ValuationSubring σ.Q, (∀ a, O.valuation (y a) = 1) → maxValuation2 O s = O.valuation (s 0) := by
  refine ⟨(s 0)⁻¹ • s, inv_mul_cancel₀ h0, ?_, σ.height_smul_of_ne_zero2 s (inv_ne_zero h0), fun P m h => ?_, fun O h => ?_⟩
  · rintro _ ⟨i, j, rfl⟩
    exact hs _ ⟨i, j, mul_div_mul_left _ _ (inv_ne_zero h0)⟩
  · rw [ArithmeticBackground.aeval_smul_of_is_homogeneous h, mul_right_comm, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
  · refine le_antisymm (Finset.sup_le fun a _ => ?_) (Finset.le_sup (f := fun a => O.valuation (s a)) (Finset.mem_univ 0))
    rw [← mul_inv_cancel_left₀ h0 (s a), map_mul]
    exact (congrArg _ (h a)).trans_le (mul_one _).le
theorem exists_uniform_reduction_mass_bound (hV : LinearVojtaBound) (t : ℕ) : ∃ C : ℕ, ∀ A : Set (MvPolynomial (Fin (t + 1)) Qbar), (∀ P ∈ A, ∃ m, P.IsHomogeneous m) →
    (∀ β, Prime β → ∃ P ∈ A, ¬ β ∣ P) → (∃ P ∈ A, P ≠ 0) → 0 < t → ∃ (G : MvPolynomial (Fin (t + 1)) Qbar) (e : ℕ), G ≠ 0 ∧
    G.IsHomogeneous e ∧ ∀ (σ : InfiniteDepthScaling) (s : Fin (t + 1) → σ.Q), (∀ a ∈ embed2 s, σ.Small2 a) → aeval s G ≠ 0 →
      σ.canonicalPlaceSystem.mass {q | ∀ P ∈ A, (σ.canonicalPlaceSystem.O q).valuation (aeval s P) < maxValuation2 (σ.canonicalPlaceSystem.O q) s ^ P.totalDegree} ≤ C * σ.indicatorWeight s := by
  refine ⟨2 * t + 3, fun A h1 h2 _ _ => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := common_zero_mass_le hV A h1 h2
  refine ⟨X 0 * G, 1 + e, mul_ne_zero (X_ne_zero _) a1, (isHomogeneous_X _ _).mul a2, fun σ s hs h => ?_⟩
  rw [map_mul, aeval_X, mul_ne_zero_iff] at h
  obtain ⟨y, hyPos, b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ := σ.exists_dehomogenized_point s hs h.1
  rw [← b2]
  refine le_trans ?_ (a3 σ y hyPos b1 (left_ne_zero_of_mul (first_index_card_le_two_pow_T G e a2 ▸ h.2)))
  refine σ.placeMass_mono _ _ fun q hq hu P hP => ?_
  rcases eq_or_ne P 0 with rfl | P0
  · simp
  obtain ⟨m, hm⟩ := h1 P hP
  have : (σ.placeSubring2 q).valuation (aeval s P) < maxValuation2 (σ.placeSubring2 q) s ^ P.totalDegree := hq P hP
  rwa [first_index_card_le_two_pow_T P m hm, hm.totalDegree P0, first_construction_cost_le_size _ hu, map_mul, map_pow,
    mul_lt_iff_lt_one_left (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h.1)) _)] at this
theorem exists_lattice_matrix_factorization (hV : LinearVojtaBound) (t : ℕ) : ∃ C : ℕ, ∀ (H : MvPolynomial (Fin (t + 1)) Qbar) (m : ℕ), H.IsHomogeneous m → Squarefree H →
    ∀ (σ : InfiniteDepthScaling) (s : Fin (t + 1) → σ.Q), (∀ a ∈ embed2 s, σ.Small2 a) → translateWitt Qbar (embed2 s) = t → s ≠ 0 →
      σ.canonicalPlaceSystem.mass {q | (σ.canonicalPlaceSystem.O q).valuation (aeval s H) ≤
        (σ.canonicalPlaceSystem.O q).valuation (σ.canonicalPlaceSystem.ϖ q) ^ 2 * maxValuation2 (σ.canonicalPlaceSystem.O q) s ^ m} ≤ C * σ.indicatorWeight s := by
  classical
  refine ⟨2 * t + 3 + (2 * t + 3), fun H m hH hq σ s hs ht s0 => ?_⟩
  obtain ⟨G, e, a1, a2, a3⟩ := common_zero_mass_le hV (insert H (Set.range fun i => pderiv i H)) (by
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨m, hH⟩, ⟨_, hH.pderiv⟩]) fun β hβ => by
      by_cases h : β ∣ H
      exacts [(exists_pderiv_not_dvd_of_squarefree hβ hq h).elim fun i h => ⟨_, .inr ⟨i, rfl⟩, h⟩, ⟨H, .inl rfl, h⟩]
  obtain ⟨G', e', c1, c2, hFamilySpec⟩ := jacobian_degeneracy_mass_le hV (Finset.univ.image fun i : Fin t => Function.update (fun a => X a.succ) i H)
  have h0 : s 0 ≠ 0 := by simpa using aeval_ne_zero_of_full_ratio_trdeg ht s0 (isHomogeneous_X Qbar 0) (X_ne_zero _)
  obtain ⟨y, hyPos, b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ := σ.exists_dehomogenized_point s hs h0
  rw [← b2, Nat.cast_add, add_mul]
  refine (σ.placeMass_mono _ _ fun q hq => or_iff_not_imp_right.2 fun h hu => ?_).trans ((σ.placeMass_union_le _ _).trans (add_le_add
    (a3 σ y hyPos b1 (left_ne_zero_of_mul (first_index_card_le_two_pow_T G e a2 ▸ aeval_ne_zero_of_full_ratio_trdeg ht s0 a2 a1)))
    (hFamilySpec σ y hyPos b1 (left_ne_zero_of_mul (first_index_card_le_two_pow_T G' e' c2 ▸ aeval_ne_zero_of_full_ratio_trdeg ht s0 c2 c1)))))
  have l : (σ.placeSubring2 q).valuation (aeval s H) ≤ (σ.placeSubring2 q).valuation (σ.uniformizer7 q) ^ 2 * maxValuation2 (σ.placeSubring2 q) s ^ m := hq
  rw [first_index_card_le_two_pow_T H m hH, first_construction_cost_le_size _ hu, map_mul, map_pow,
    mul_le_mul_iff_left₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 h0)) _)] at l
  obtain ⟨p, hp, hp'⟩ := (σ.placeSubring_over q).exists_prime_of_valuation2 fun a => ((σ.placeSubring2 q).valuation_le_one_iff _).1 (hu a).le
  have d0 : H ∈ p := (hp' H).2.1.2 (l.trans_lt (pow_lt_one₀ zero_le (σ.uniformizer_properties q).2.1 two_ne_zero))
  have d1 : ∀ i : Fin t, pderiv i.succ H ∈ p := fun i => by_contra fun e => h fun _ =>
    ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), (chartJacobian_update_vars i i H H).1.symm ▸ (hp' _).2.2.1 e, by
      rw [map_prod]
      exact (Finset.prod_le_prod_of_subset_of_le_one' (Finset.subset_univ {i}) fun a _ _ => (hp' _).1).trans
        (by simpa using l)⟩
  have d2 : pderiv 0 H ∈ p := (hp.mem_or_mem (x := X 0) (by
    have := hH.sum_X_mul_pderiv
    rw [Fin.sum_univ_succ, ← eq_sub_iff_add_eq] at this
    exact this ▸ sub_mem (nsmul_mem d0 m) (sum_mem fun i _ => p.mul_mem_left _ (d1 i)))).resolve_left
      ((hp' _).2.2.2 (by simp [hyPos]))
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [(hp' _).2.1.1 d0, (hp' _).2.1.1 (Fin.cases d2 d1 i)]
theorem height_le_via_shifted_root_mass (hV : LinearVojtaBound) (t : ℕ) : ∃ C : ℕ, ∀ (β : MvPolynomial (Fin (t + 1)) Qbar) (m : ℕ), β.IsHomogeneous m →
    (∀ i, β.coeff (Finsupp.single i m) ≠ 0) → ∀ (σ : InfiniteDepthScaling) (s : Fin (t + 1) → σ.Q), (∀ a ∈ embed2 s, σ.Small2 a) →
    translateWitt Qbar (embed2 s) = t → s ≠ 0 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (a : ι → σ.Q) (g : κ → σ.Q) (e e' r : ℕ), a ≠ 0 →
    (∀ O : ValuationSubring σ.Q, Over Qbar O → maxValuation2 O g * maxValuation2 O a ≤ maxValuation2 O s ^ (e + e') ∧ (maxValuation2 O a ≤ maxValuation2 O s ^ e ∨
      ∃ i δ, aeval (Function.update s i (s i - δ)) β = 0 ∧ maxValuation2 O a * O.valuation δ ^ r ≤ maxValuation2 O s ^ (e + r))) →
    σ.indicatorWeight a ≤ (e + C * r) * σ.indicatorWeight s + C * r * σ.canonicalPlaceSystem.mass {q | maxValuation2 (σ.canonicalPlaceSystem.O q) g < maxValuation2 (σ.canonicalPlaceSystem.O q) s ^ e'} := by
  refine ⟨2 * (t + 1), fun β m hβ hc σ s hs ht s0 ι κ _ _ a g e e' r ha h => ?_⟩
  obtain ⟨Ω, _, _, c, z, hz, rfl⟩ := exists_cone_realization σ s hs ht s0
  have hO : ∀ i, c.s i ∈ z.O := fun i => (z.O.valuation_le_one_iff _).1 (hz.unit i).le
  have hSpec := aeval_ne_zero_of_full_ratio_trdeg ht s0 hβ fun e => hc 0 (by rw [e]; rfl)
  have h0 : z.val (c.s 0) ≠ 0 := (z.val_ops_of_mem (hO 0) (hO 0) 0).2.2.2.1.2 (hz.unit 0)
  have hd : ∀ i n, shiftDerivation c.D (List.replicate n i) (aeval c.s β) = aeval c.s ((pderiv i)^[n] β) := fun i n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine (congrArg (c.D i) ih).trans ?_
      simp [derivation_aeval_eq_sum_pderiv41, c.dual]
  obtain ⟨B, _, j, u, hb, hf⟩ := c.frames hV hz (fun _ : Unit => aeval c.s β) (fun _ => m) (fun _ => by
    rw [zpow_natCast, div_eq_inv_mul, ← inv_pow, ← ArithmeticBackground.aeval_smul_of_is_homogeneous hβ]
    exact aeval_mem_intermediateField4 _ (fun i => c.rangeSubset ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) β) β.totalDegree
  have pos : ∀ O : ValuationSubring σ.Q, 0 < O.valuation (z.val (c.s 0)) ∧ 0 < maxValuation2 O (z.val ∘ c.s) := fun O =>
    have p := zero_lt_iff.2 ((map_ne_zero O.valuation).2 h0)
    ⟨p, p.trans_le (Finset.le_sup (f := fun i => O.valuation (z.val (c.s i))) (Finset.mem_univ 0))⟩
  have fin : ∀ (O : ValuationSubring σ.Q) b, maxValuation2 O a ≤ (O.valuation (j b) * (maxValuation2 O (z.val ∘ c.s) /
      O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ (2 * r) * maxValuation2 O (z.val ∘ c.s) ^ e →
      O.valuation (z.val (c.s 0) ^ ((t + 1) * (2 * r))) * maxValuation2 O a ≤
        O.valuation (j b) ^ (2 * r) * maxValuation2 O (z.val ∘ c.s) ^ (e + (t + 1) * (2 * r)) := fun O b l => by
    refine (mul_le_mul_right l _).trans_eq ?_
    have := (pos O).1.ne'
    rw [map_pow, mul_pow, ← pow_mul, div_pow, pow_add _ e]
    field_simp
  have plain := fun O hO (l : maxValuation2 O a ≤ maxValuation2 O (z.val ∘ c.s) ^ e) => (hf O hO _ _ rfl fun _ => rfl).1.imp fun b q =>
    And.intro q.1 (fin O b (l.trans (le_mul_of_one_le_left' (one_le_pow₀ q.2.1))))
  have m1 := σ.height_add_mass_le_of_place_bounds (z.val ∘ c.s) ha hb (2 * r) 0 _ (pow_ne_zero _ h0) ∅
    {q | maxValuation2 (σ.placeSubring2 q) g < maxValuation2 (σ.placeSubring2 q) (z.val ∘ c.s) ^ e'} (fun O hOMem => ?_) (fun q hq => plain _ (σ.placeSubring_over q) ?_)
    fun _ h => h.elim
  · rw [Nat.cast_zero, zero_mul, add_zero, mul_zero, add_zero] at m1
    refine m1.trans (add_le_add (le_of_eq ?_) (mul_le_mul_left ?_ _))
    · push_cast; ring
    · exact_mod_cast Nat.mul_le_mul_right r (by omega)
  · obtain l | ⟨i, δ, e1, l⟩ := (h O hOMem).2
    · exact (plain O hOMem l).imp fun _ q => q.2
    obtain ⟨b, q⟩ := (hf O hOMem _ _ rfl fun _ => rfl).2 () fun e => hSpec (by
      rw [← (z.aeval_mem_and_val_aeval32 hO β).2, show aeval c.s β = 0 from e]; exact (z.val_coe 0).trans (map_zero _))
    obtain ⟨n, n0, n1, l1⟩ := exists_pderiv_valuation_bound_of_root O hOMem β _ i δ e1 hSpec
    have hReplicate := q (List.replicate n i) (by simpa using n1)
    rw [hd, (z.aeval_mem_and_val_aeval32 hO _).2, (z.aeval_mem_and_val_aeval32 hO _).2, List.length_replicate, pow_mul] at hReplicate
    refine ⟨b, fin O b ?_⟩
    rw [pow_mul]
    generalize (O.valuation (j b) * (maxValuation2 O (z.val ∘ c.s) / O.valuation (z.val (c.s 0))) ^ (t + 1)) ^ 2 = ρ at hReplicate ⊢
    have hValBound : maxValuation2 O (z.val ∘ c.s) ≤ O.valuation δ * ρ := le_of_pow_le_pow_left₀ n0.ne' zero_le (le_of_mul_le_mul_left
      ((mul_le_mul_left l1 _).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_right hReplicate _).trans_eq (by
        rw [mul_pow]; ac_rfl)))) (zero_lt_iff.2 ((map_ne_zero _).2 hSpec)))
    refine le_of_mul_le_mul_right ((mul_le_mul_right (pow_le_pow_left' hValBound r) _).trans ?_) (pow_pos (pos O).2 r)
    rw [mul_pow, ← mul_assoc, mul_assoc (ρ ^ r), ← pow_add, mul_comm (ρ ^ r)]
    exact mul_le_mul_left l _
  · refine le_of_mul_le_mul_left ((mul_le_mul_left (not_lt.1 hq) _).trans ((h _ (σ.placeSubring_over q)).1.trans_eq ?_))
      (pow_pos (pos _).2 e')
    rw [pow_add, mul_comm]

end
end BoundContext
