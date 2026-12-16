/- Reading edition
Defines a structure packaging a homogeneous prime ideal, a degree δ homogeneous self-map,
an auxiliary graph ideal and dense specialization points, and proves such data exist over
algebraically closed characteristic-zero fields.
-/

import P.AdditionalResults.P.PointSpecializationSubalgebra
set_option autoImplicit false

namespace DerivationHeights.MinpolyAux
open MvPolynomial IntermediateField BoundContext BoundContext.Generation2
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]

structure DescentData4 (T : Set (k →+* k)) {M : ℕ} (δ n : ℕ) (F : Fin (M + 1) → FinSuccPolynomial M k) (Y : Set (Fin (M + 1) → k)) where
  (N r : ℕ)
  I : Ideal (FinSuccPolynomial N k)
  G : Fin (N + 1) → FinSuccPolynomial N k
  Γ : Ideal (MvPolynomial (Fin (M + 1) ⊕ Fin (N + 1)) k)
  prime : I.IsPrime
  hom : Hom I
  homogG : ∀ j, (G j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ G P ∈ I
  nd : ∀ z : Fin (N + 1) → k, I ≤ defectIdeal k z → map_mem2 G z = 0 → z = 0
  dim : Algebra.trdeg k (FinSuccPolynomial N k ⧸ I) = n
  lin : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0
  linearlyNormal_preserved : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (N + 1) → L), defectIdeal k x = I → ∀ a ∈ adjoin k (Set.range x),
    (∀ O : ValuationSubring L, Over k O → O.valuation a ≤ maxValuation2 O x) → a ∈ Submodule.span k (Set.range x)
  step : ∀ (v : Fin (M + 1) → k) z, Γ ≤ defectIdeal k (Sum.elim v z) → Γ ≤ defectIdeal k (Sum.elim (map_mem2 F v) (map_mem2 G z))
  scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → Γ ≤ defectIdeal k (Sum.elim v z) → Γ ≤ defectIdeal k (Sum.elim (c • v) (c ^ r • z))
  fin : ∀ v : Fin (M + 1) → k, {z | Γ ≤ defectIdeal k (Sum.elim v z)}.Finite
  dense : ∀ P ∉ I, ∃ p ∈ Y, ∃ z, Γ ≤ defectIdeal k (Sum.elim p z) ∧ I ≤ defectIdeal k z ∧ (∀ τ ∈ T, ∀ j, τ (z j) = z j) ∧ aeval z P ≠ 0
  twist : ∀ τ ∈ T, ∀ j l, MvPolynomial.map τ (G j) * G l - MvPolynomial.map τ (G l) * G j ∈ I

theorem cast_val_of_dvd [IsAlgClosed k] [CharZero k] (T : Set (k →+* k)) {M δ n : ℕ} {F : Fin (M + 1) → FinSuccPolynomial M k} {Y : Set (Fin (M + 1) → k)}
    {x : Fin (M + 1) → L} (hδ : δ ≠ 0) (h : Top k x) (hh : Hom (defectIdeal k x)) {l : Fin (M + 1)} (hl : x l ≠ 0)
    (hF : ∀ j, (F j).IsHomogeneous δ) (maps : ∀ P ∈ defectIdeal k x, bind₁ F P ∈ defectIdeal k x)
    (nd : ∀ v : Fin (M + 1) → k, defectIdeal k x ≤ defectIdeal k v → map_mem2 F v = 0 → v = 0) (dim : Algebra.trdeg k (FinSuccPolynomial M k ⧸ defectIdeal k x) = n)
    (hY : ∀ p ∈ Y, defectIdeal k x ≤ defectIdeal k p) (hd : ∀ G ∉ defectIdeal k x, ∃ p ∈ Y, aeval p G ≠ 0)
    (hT : ∀ p ∈ Y, ∀ τ ∈ T, (∀ i, τ (p i) = p i) ∧ ∃ c : k, c ≠ 0 ∧ ∀ i, τ (c * map_mem2 F p i) = c * map_mem2 F p i) :
    Nonempty (DescentData4 T δ n F Y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hδ
  have hx : x ≠ 0 := Function.ne_iff.2 ⟨l, hl⟩
  obtain ⟨φ, hφ⟩ := h.exists_algHom_of_ideal_eq (y := map_mem2 F x) (ker_eq_of_centered (fun i => IsIntegral.of_pow m.succ_pos (isIntegral_of_mem_bounded (exists_prime_valuation_of_not_integral hh hx hF nd i)))
    (fun P hP => (aeval_bind₁ x F P).symm.trans (maps P hP)) dim)
  obtain ⟨r, hr⟩ := h.gen hh hl
  haveI : Module.Finite k (B k x (r + 1)) := Module.Finite.iff_fg.2 (hr _).1
  obtain ⟨N, β, q, hq⟩ := h.eventual_base_mem hY hd (B k x (r + 1))
  haveI : Nontrivial (B k x (r + 1)) := ⟨⟨⟨_, coordinate_pow_mem_graded_piece l _⟩, 0, fun e => pow_ne_zero _ hl (congrArg Subtype.val e)⟩⟩
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos_iff_nonempty.2 β.index_nonempty).ne'
  obtain ⟨w, hwDef⟩ : ∃ w : Fin (N + 1) → L, w = fun j => (β j : L) := ⟨_, rfl⟩
  have hw : ∀ j, w j ∈ B k x (r + 1) := fun j => hwDef ▸ (β j).2
  have sp : B k x (r + 1) ≤ Submodule.span k (Set.range w) := by
    rw [hwDef, show (Set.range fun j => (β j : L)) = (B k x (r + 1)).subtype '' Set.range β from Set.range_comp _ _,
      ← Submodule.map_span, β.span_eq, Submodule.map_subtype_top]
  have li : LinearIndependent k w := hwDef ▸ β.linearIndependent.map' (B k x (r + 1)).subtype (Submodule.ker_subtype _)
  choose G hG hWeightBound14 using fun j => forms2 (fun j hj => (hr j).2 (Nat.le_of_succ_le hj)) sp m (mul_comm (m + 1) (r + 1) ▸
    B_le_mul (w := fun i => φ.toRingHom (x i)) (fun i O hO => by
      rw [show φ.toRingHom (x i) = _ from hφ i]; exact valuation_aeval_le_max_pow2 O hO x (hF i))
      (map_mem_bounded_of_ringHom φ.toRingHom (fun c => ⟨c, φ.commutes c⟩) hx (hw j)))
  replace hWeightBound14 : ∀ j, φ (w j) = map_mem2 G w j := fun j => (hWeightBound14 j).symm
  have hs : ∀ c : k, c ≠ 0 → ∃ s : L →ₐ[k] L, (∀ i, s (x i) = algebraMap k L c * x i) ∧
      ∀ j, s (w j) = algebraMap k L (c ^ (r + 1)) * w j := fun c hc => by
    obtain ⟨s, hs⟩ := h.scale_transfer_props hh hc
    exact ⟨s, hs, fun j => by rw [map_pow]; exact h.scaling_eq_pow_mul_of_mem_bounded hh hl s ((map_ne_zero _).2 hc) hs (hw j)⟩
  have hIntegral : ∀ i, IsIntegral (Algebra.adjoin k (Set.range w)) (x i) := fun i =>
    IsIntegral.of_pow r.succ_pos (is_integral_of_mem_subalgebra11 (Algebra.span_le_adjoin k _ (sp (coordinate_pow_mem_graded_piece i _))))
  have step : ∀ (v : Fin (M + 1) → k) z, defectIdeal k (Sum.elim x w) ≤ defectIdeal k (Sum.elim v z) →
      defectIdeal k (Sum.elim x w) ≤ defectIdeal k (Sum.elim (map_mem2 F v) (map_mem2 G z)) := fun v z hWitness => by
    convert defect_ideal_le_of_substitution hWitness φ (Sum.elim (fun i => rename Sum.inl (F i)) fun j => rename Sum.inr (G j)) (by
      rintro (i | j) <;> simp [aeval_rename, map_mem2, hφ, hWeightBound14]) using 2
    ext (i | j) <;> simp only [Sum.elim_inl, Sum.elim_inr, aeval_rename, map_mem2, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have scale : ∀ (v : Fin (M + 1) → k) z (c : k), c ≠ 0 → defectIdeal k (Sum.elim x w) ≤ defectIdeal k (Sum.elim v z) →
      defectIdeal k (Sum.elim x w) ≤ defectIdeal k (Sum.elim (c • v) (c ^ (r + 1) • z)) := fun v z c hc hWitness => by
    obtain ⟨s, s1, s2⟩ := hs c hc
    convert defect_ideal_le_of_substitution hWitness s (Sum.elim (fun i => C c * X (.inl i)) fun j => C (c ^ (r + 1)) * X (.inr j)) (by
      rintro (i | j) <;> simp [s1, s2]) using 2
    ext (i | j) <;> simp
  have fin := stableLead fun j => isIntegral_of_mem_bounded (hw j)
  have hψ : ∀ τ ∈ T, ∃ ψ : L →+* L, (∀ P, ψ (aeval x P) = aeval x (MvPolynomial.map τ P)) ∧ ∀ j, ψ (w j) = w j := fun τ hτ => by
    have e : ∀ p ∈ Y, ∀ P, aeval p (MvPolynomial.map τ P) = 0 ↔ aeval p P = 0 := fun p hp P => by
      rw [← map_aeval_of_commutes2 τ τ (fun _ => rfl) (hT p hp τ hτ).1, map_eq_zero]
    obtain ⟨ψ, hψ⟩ := h.lift ((aeval x : FinSuccPolynomial M k →ₐ[k] L).toRingHom.comp (MvPolynomial.map τ)) fun P =>
      ⟨fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd P b; exact c ((e p hp P).1 (hY p hp a)),
        fun a => by_contra fun b => by obtain ⟨p, hp, c⟩ := hd _ b; exact c ((e p hp P).2 (hY p hp a))⟩
    refine ⟨ψ, hψ, fun j => ?_⟩
    have a1 : (fun i => ψ (x i)) = x := funext fun i => by simpa using hψ (X i)
    have a2 : ψ (w j) ∈ B k x (r + 1) := by
      have := map_mem_bounded_of_ringHom ψ (fun c => ⟨τ c, by simpa using hψ (C c)⟩) hx (hw j)
      rwa [a1] at this
    subst hwDef
    refine congrArg Subtype.val (β.ext_elem (x := ⟨_, a2⟩) (y := β j) fun i => ?_)
    refine (specialization_unique (hY _ (hq i).1) ((hq i).2 ⟨_, a2⟩) (ev_map_algHom τ ψ hψ (hT _ (hq i).1 τ hτ).1 ((hq i).2 (β j)))).trans ?_
    rw [β.repr_self, Finsupp.single_apply]
    split_ifs <;> simp
  refine ⟨⟨N, r + 1, defectIdeal k w, G, defectIdeal k (Sum.elim x w), RingHom.ker_isPrime _, fun P hP j => aeval_homogeneous_component_eq_zero (fun c hc => ?_) j, hG,
    fun P hP => ?_, fun z hz h0 => ?_, (le_antisymm (trdeg_le_of_algebraic_dependence fun j => isIntegral_of_mem_bounded (hw j)) (trdeg_le_of_algebraic_dependence hIntegral)).trans dim, fun P hP h1 => ?_,
    fun L' _ _ y hy a ha hO => ?_, step, scale, fin, fun P hP => ?_, fun τ hτ j j' => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    obtain ⟨s, -, h⟩ := hs c fun h => hc (by simp [h])
    rw [← funext h, ← comp_aeval_apply, show aeval w P = 0 from hP, map_zero]
  · rw [mem_defect_ideal_iff, aeval_bind₁, show (fun i => aeval w (G i)) = fun i => φ (w i) from (funext hWeightBound14).symm, ← comp_aeval_apply,
      mem_defect_ideal_iff.1 hP, map_zero]
  · obtain ⟨u, u1, rfl⟩ := exists_integral_coordinate_lift (Sum.elim x w) Sum.inr (by
      rintro (i | j)
      exacts [hIntegral i, is_integral_of_mem_subalgebra11 (Algebra.subset_adjoin ⟨j, rfl⟩)]) z hz
    rw [← Sum.elim_comp_inl_inr u] at u1
    have a1 := step _ _ u1
    have a2 : u ∘ Sum.inl = 0 := nd _ (fun P hP => by
      have := mem_defect_ideal_iff.1 (u1 (x := rename Sum.inl P) (mem_defect_ideal_iff.2 (by rw [aeval_rename]; exact hP)))
      rwa [aeval_rename] at this) (funext fun i => by
        obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (coordinate_pow_mem_graded_piece i _))
        have := mem_defect_ideal_iff.1 (a1 (x := ∑ j, c j • X (.inr j) - X (.inl i) ^ (r + 1)) (mem_defect_ideal_iff.2 (by
          simp [-Fintype.sum_sum_type, hc])))
        simpa [-Fintype.sum_sum_type, h0] using this)
    by_contra a3
    refine ((Set.finite_singleton (0 : k)).infinite_compl.image (smul_left_injective k a3).injOn) ((fin 0).subset ?_)
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c r.succ_pos
    have := scale _ _ c (fun h => hc (by simp [h])) u1
    rwa [a2, smul_zero] at this
  · obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (homogeneousSubmodule_one_eq_span_X.le h1)
    have := Fintype.linearIndependent_iff.1 li c (by simpa [mem_defect_ideal_iff] using hP)
    simp [this]
  · obtain ⟨ρ, hρ⟩ := (top_up (k := k) (x := y)).exists_algHom_of_ideal_eq (y := w) (hy.symm.trans vanishingIdeal_up_eq.symm)
    have a0 : up k y ≠ 0 := fun e => li.ne_zero 0 (by rw [← hρ, e]; exact map_zero ρ)
    have a1 := map_mem_bounded_of_ringHom ρ.toRingHom (fun c => ⟨c, ρ.commutes c⟩) a0 (mem_bounded_of_algHom_map (adjoin k (Set.range y)).val a0
      (s := ⟨a, ha⟩) (j := 1) fun O h => by rw [pow_one]; exact hO O h)
    rw [show (fun i => ρ.toRingHom (up k y i)) = w from funext hρ] at a1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 (sp (mul_one (r + 1) ▸ B_le_mul hw a1))
    have a2 : ∑ j, c j • up k y j = ⟨a, ha⟩ := ρ.toRingHom.injective (by
      rw [← hc]; show ρ _ = _; simp [hρ])
    refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨c, ?_⟩
    have := congrArg (adjoin k (Set.range y)).val a2
    simp only [map_sum, map_smul] at this
    exact this
  · obtain ⟨p, hp, z, a1, a2⟩ := h.exists_point_specializing_nonzero hY hd w (b := aeval w P) hP
    refine ⟨p, hp, z, vanishingIdeal_le_of_specializes (hY p hp) (by rintro (i | j); exacts [var_mem i, a1 j]), vanishingIdeal_le_of_specializes (hY p hp) a1, fun τ hτ j => ?_,
      a2 _ (aeval_mem6 a1 P)⟩
    obtain ⟨ψ, b1, b2⟩ := hψ τ hτ
    exact specialization_unique (hY p hp) (b2 j ▸ ev_map_algHom τ ψ b1 (hT p hp τ hτ).1 (a1 j)) (a1 j)
  · obtain ⟨ψ, b1, b2⟩ := hψ τ hτ
    have hPsiAlgMap : ∀ c, ψ (algebraMap k L c) = algebraMap k L (τ c) := fun c => by simpa using b1 (C c)
    have hPsiX : ∀ i, ψ (x i) = x i := fun i => by simpa using b1 (X i)
    have hCommute : ψ (φ (w j / w j')) = φ (ψ (w j / w j')) := eq_on_approxClosure (ψ.comp φ.toRingHom) (φ.toRingHom.comp ψ)
      (fun c => by show ψ (φ _) = φ (ψ _); rw [φ.commutes, hPsiAlgMap, φ.commutes]) (fun i i' => by
        show ψ (φ _) = φ (ψ _)
        by_cases h0 : x i' = 0
        · simp [h0]
        have c1 := (map_ne_zero φ).2 h0
        have c2 : MvPolynomial.map τ (F i) * F i' - MvPolynomial.map τ (F i') * F i ∈ defectIdeal k x := by_contra fun e => by
          obtain ⟨p, hp, d⟩ := hd _ e
          obtain ⟨d1, c, d2, d3⟩ := hT p hp τ hτ
          refine d (mul_left_cancel₀ ((map_ne_zero τ).2 d2) ?_)
          have hDerivI := d3 i
          have hDerivIPrime := d3 i'
          simp only [map_sub, map_mul, ← map_aeval_of_commutes2 τ τ (fun _ => rfl) d1, map_mem2] at hDerivI hDerivIPrime ⊢
          linear_combination aeval p (F i') * hDerivI - aeval p (F i) * hDerivIPrime
        rw [mem_defect_ideal_iff, map_sub, map_mul, map_mul, ← b1, ← b1, sub_eq_zero] at c2
        rw [map_div₀, map_div₀, map_div₀, hPsiX, hPsiX, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, hφ, hφ]
        exact c2.trans (mul_comm _ _)) _ (h.div_mem_ratio_adjoin hh hl (hw j) (hw j'))
    have c1 := (map_ne_zero φ).2 (li.ne_zero j')
    rw [map_div₀, map_div₀, map_div₀, b2, b2, map_div₀, div_eq_div_iff ((map_ne_zero ψ).2 c1) c1, hWeightBound14, hWeightBound14] at hCommute
    rw [mem_defect_ideal_iff, map_sub, map_mul, map_mul, ← map_aeval_of_commutes2 τ ψ hPsiAlgMap b2, ← map_aeval_of_commutes2 τ ψ hPsiAlgMap b2, sub_eq_zero]
    exact hCommute.trans (mul_comm _ _)

end
end DerivationHeights.MinpolyAux
