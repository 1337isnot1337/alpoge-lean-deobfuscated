/- Reading edition
Bounds conjugate determinants by successive row estimates, bounds independent vectors
proportional to few directions, derives a parameter contradiction, and combines these into
a Galois-twisted determinant counting statement.
-/

import P.MixedShimura.T.ThetaArithmeticStatementInterfaces
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.NormalizerSizePolyBound
open Matrix Complex MixedShimura2.Special2 MixedShimura2.MixedArithmeticBounds

theorem det_norm_le_prod_beta (hThetaArith : ThetaMatrixArithmetic.hInitialBound3) {K : ComplexSubfield} {r : ℕ}
    (M : Matrix (Fin r) (Fin r) K) (σ : K ≃ₐ[ℚ] K) (β : Fin r → ℝ)
    (h : ∀ j (ξ : Fin r → ℂ), (∀ a, ‖ξ a‖ ≤ 1) → (∀ i < j, ∑ a, ξ a * ((σ (M i a) : K) : ℂ) = 0) →
      ‖∑ a, ξ a * ((σ (M j a) : K) : ℂ)‖ ≤ β j) :
    ‖((σ M.det : K) : ℂ)‖ ≤ ∏ j, β j := by
  have e : ((σ M.det : K) : ℂ) = (Matrix.of fun j a => ((σ (M j a) : K) : ℂ)).det := by
    have := RingHom.map_det ((K.val : K →ₐ[ℚ] ℂ).toRingHom.comp (σ : K →+* K)) M
    simpa [RingHom.mapMatrix_apply, Matrix.map] using this
  rw [e]
  exact hThetaArith r _ β h

theorem card_le_of_proportional {m m' ρ : ℕ} {X : Type} [Nonempty X] (v : Fin m → Fin m' → ℂ)
    (hWitness : LinearIndependent ℂ v) (J : Finset (Fin m)) (P : Finset X) (hP : P.card ≤ ρ)
    (u : X → Fin m' → ℂ) (h : ∀ j ∈ J, ∃ p ∈ P, ∃ c : ℂ, v j = c • u p) : J.card ≤ ρ := by
  classical
  choose! F hFMem9 c hc using h
  refine (Finset.card_le_card_of_injOn F (by intro j hj; exact hFMem9 j hj) ?_).trans hP
  intro j hj j' hj' hIndexRelation
  by_contra hNonzero
  have hsum := linearIndependent_iff'.1 hWitness {j, j'} (fun i => if i = j then c j' else -c j) (by
    rw [Finset.sum_pair hNonzero]
    simp only [Ne.symm hNonzero, ↓reduceIte]
    rw [hc j hj, hc j' hj', hIndexRelation]
    module)
  have h1 := hsum j (by simp)
  have h2 := hsum j' (by simp)
  simp only [↓reduceIte] at h1
  simp only [Ne.symm hNonzero, ↓reduceIte, neg_eq_zero] at h2
  exact hWitness.ne_zero j (by rw [hc j hj, h2, zero_smul])

theorem parameter_contradiction {ρ ν d : ℕ} {G S L l : ℝ} (hG : 0 < G) (hl : 0 ≤ l)
    (hCardLe58 : (ρ + 1) * G ≤ ν * S) (h4 : S * L ≤ d * G * ((2 * ρ + 1) * l))
    (hLtL : 2 * ν * d * l < L) : False := by
  have hν : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hρ : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
  have hLogTermNonneg : 0 ≤ 2 * ν * d * l := by positivity
  have hL : 0 < L := lt_of_le_of_lt hLogTermNonneg hLtL
  have h1 : (ρ + 1) * G * L ≤ ν * (S * L) := by
    have := mul_le_mul_of_nonneg_right hCardLe58 hL.le
    linarith
  have h2 : ν * (S * L) ≤ ν * (d * G * ((2 * ρ + 1) * l)) := mul_le_mul_of_nonneg_left h4 hν
  have h3 : ν * (d * G * ((2 * ρ + 1) * l)) ≤ (ρ + 1) * G * (2 * ν * d * l) := by
    have := mul_nonneg (mul_nonneg (mul_nonneg hν hd) hG.le) hl
    nlinarith
  have hpos : 0 < (ρ + 1) * G := by positivity
  have := le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hpos
  linarith

theorem galois_determinant_proof : ThetaMatrixArithmetic.hBOne → ThetaMatrixArithmetic.hMonoParams → ThetaMatrixArithmetic.hInitialBound3 → BinaryPolynomial2 → ThetaSiegelLemma := by
  intro hB1 hTwoLe hThetaArith hP2 K _ _ T G R C _ _ _ _ _ _ s S₀ w n ν d ρ π Φ η ε y hYSpec hw hν hd hη hε hGammaCond hγ hFieldCond hP hLtL
  classical
  haveI : Nonempty R := ⟨y 0⟩
  obtain ⟨S, hS0, -, hSCondition, hAddClosure, hCard, hSConclusion⟩ := hB1 T G S₀ w n ν hYSpec hw hν
  let S' : ℕ → Set C := fun t => π ⁻¹' S t
  let col : C → Fin (2 * ρ + 1) → K := fun b i => Φ (y i) b
  by_cases hSpanTop11 : Submodule.span K (col '' ⋃ t, S' t) = ⊤
  · exfalso
    obtain ⟨p, t, hli, hpS, hLastCond⟩ := hTwoLe K C (2 * ρ + 1) col S' hSpanTop11
    haveI : Nonempty C := ⟨p 0⟩
    letI : Fintype G := Fintype.ofFinite G
    let M : Matrix (Fin (2 * ρ + 1)) (Fin (2 * ρ + 1)) K := Matrix.of fun j a => col (p j) a
    have hM : M.det ≠ 0 := by
      have : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.1 hli
      exact (Matrix.isUnit_iff_isUnit_det M).1 this |>.ne_zero
    let evalAtPoints : Fin (2 * ρ + 1) → R → K := fun j a => Φ a (p j)
    let supNormMatrix : G → Fin (2 * ρ + 1) → ℝ := fun σ j => ⨆ a, ‖((s σ (evalAtPoints j a) : K) : ℂ)‖
    have hSp : ∀ σ j a, ‖((s σ (evalAtPoints j a) : K) : ℂ)‖ ≤ supNormMatrix σ j := fun σ j a =>
      le_ciSup (f := fun a => ‖((s σ (evalAtPoints j a) : K) : ℂ)‖) (Set.finite_range _).bddAbove a
    have hr0 : (0 : ℝ) ≤ ((2 * ρ + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hNormBoundAux : ∀ (σ : G) j (ξ : Fin (2 * ρ + 1) → ℂ), (∀ a, ‖ξ a‖ ≤ 1) →
        ‖∑ a, ξ a * ((s σ (M j a) : K) : ℂ)‖ ≤ ((2 * ρ + 1 : ℕ) : ℝ) * supNormMatrix σ j := by
      intro σ j ξ hξ
      calc ‖∑ a, ξ a * ((s σ (M j a) : K) : ℂ)‖ ≤ ∑ a, ‖ξ a * ((s σ (M j a) : K) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _a : Fin (2 * ρ + 1), supNormMatrix σ j := Finset.sum_le_sum fun a _ => by
          rw [norm_mul]
          exact (mul_le_mul (hξ a) (hSp σ j (y a)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        _ = ((2 * ρ + 1 : ℕ) : ℝ) * supNormMatrix σ j := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    let good : G → Finset (Fin (2 * ρ + 1)) := fun γ => Finset.univ.filter fun j =>
      ∃ m, t j = m + 1 ∧ ∃ k : ℤ, γ • π (p j) - k • w ∈ S m
    have hDetNormLe : ∀ γ : G, ‖((s γ M.det : K) : ℂ)‖ ≤
        ((2 * ρ + 1 : ℕ) : ℝ) ^ (2 * ρ + 1) * Real.exp (-(-((good γ).card * Real.log ε))) *
          ∏ j, supNormMatrix γ j := by
      intro γ
      obtain ⟨P', f, c, hc⟩ := hγ γ
      refine (det_norm_le_prod_beta hThetaArith M (s γ)
        (fun j => if j ∈ good γ then ε * (((2 * ρ + 1 : ℕ) : ℝ) * supNormMatrix γ j) else ((2 * ρ + 1 : ℕ) : ℝ) * supNormMatrix γ j)
        ?_).trans (le_of_eq ?_)
      · intro j ξ hξ hRowCondition
        split_ifs with hj
        · obtain ⟨m, htm, k, hk⟩ := (Finset.mem_filter.1 hj).2
          have key : ∀ v ∈ Submodule.span K ((fun i => col (p i)) '' {i | i < j}),
              ∑ a, ξ a * ((s γ (v a) : K) : ℂ) = 0 := by
            intro v hWitness
            induction hWitness using Submodule.span_induction with
            | mem x hx =>
              obtain ⟨i, hi, rfl⟩ := hx
              exact hRowCondition i hi
            | zero => simp
            | add x x' _ _ hx hx' =>
              simp only [Pi.add_apply, map_add, IntermediateField.coe_add, mul_add,
                Finset.sum_add_distrib, hx, hx', add_zero]
            | smul e x _ hx =>
              simp only [Pi.smul_apply, smul_eq_mul, map_mul, IntermediateField.coe_mul]
              calc ∑ a, ξ a * (((s γ e : K) : ℂ) * ((s γ (x a) : K) : ℂ))
                  = ((s γ e : K) : ℂ) * ∑ a, ξ a * ((s γ (x a) : K) : ℂ) := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
                _ = 0 := by rw [hx, mul_zero]
          have hq : π (f (p j)) - k • w ∈ S m := by rw [(hc (p j)).2.1]; exact hk
          have hShiftMem : ∀ b', π b' - (π (f (p j)) - k • w) ∈ S₀ →
              ∑ i, ξ i * ((Φ (P' (y i)) b' : K) : ℂ) = 0 := by
            intro b' hb'
            have hfb : f (f.symm b') = b' := f.apply_symm_apply b'
            obtain ⟨hc0, hSecondCond, hThirdCond⟩ := hc (f.symm b')
            have h1 : π b' ∈ S m := by
              have := hAddClosure m _ hq _ hb'
              have e : (π (f (p j)) - k • w) + (π b' - (π (f (p j)) - k • w)) = π b' := by abel
              rwa [e] at this
            have h2 : π (f.symm b') ∈ S m := by
              have := hSCondition m γ⁻¹ _ h1
              have e : π b' = γ • π (f.symm b') := by rw [← hSecondCond, hfb]
              rwa [e, inv_smul_smul] at this
            have h3 := key _ (hLastCond j m htm (f.symm b') h2)
            have h4 : ∑ a, ξ a * ((s γ (col (f.symm b') a) : K) : ℂ) =
                c (f.symm b') * ∑ i, ξ i * ((Φ (P' (y i)) b' : K) : ℂ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [show col (f.symm b') a = Φ (y a) (f.symm b') from rfl, hThirdCond, hfb]
              ring
            rw [h4] at h3
            exact (mul_eq_zero.1 h3).resolve_left hc0
          have hb := hFieldCond (fun i => P' (y i)) ξ (f (p j)) k hShiftMem
          have e1 : ∑ a, ξ a * ((s γ (M j a) : K) : ℂ) =
              c (p j) * ∑ i, ξ i * ((Φ (P' (y i)) (f (p j)) : K) : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [show M j a = Φ (y a) (p j) from rfl, (hc (p j)).2.2]
            ring
          have hSumNormLe : ∑ i, ‖ξ i‖ ≤ ((2 * ρ + 1 : ℕ) : ℝ) := by
            calc ∑ i, ‖ξ i‖ ≤ ∑ _i : Fin (2 * ρ + 1), (1 : ℝ) := Finset.sum_le_sum fun i _ => hξ i
              _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
          obtain ⟨U, hSupEq⟩ : ∃ U, U = ⨆ a, ‖((Φ a (f (p j)) : K) : ℂ)‖ := ⟨_, rfl⟩
          rw [← hSupEq] at hb
          have hUNonneg : 0 ≤ U := hSupEq ▸ (norm_nonneg _).trans
            (le_ciSup (f := fun a => ‖((Φ a (f (p j)) : K) : ℂ)‖) (Set.finite_range _).bddAbove (y 0))
          have hcU : ‖c (p j)‖ * U ≤ supNormMatrix γ j := by
            rw [hSupEq, Real.mul_iSup_of_nonneg (norm_nonneg _)]
            refine ciSup_le fun a => ?_
            have := hSp γ j (P'.symm a)
            rw [show evalAtPoints j (P'.symm a) = Φ (P'.symm a) (p j) from rfl, (hc (p j)).2.2, norm_mul,
              P'.apply_symm_apply] at this
            exact this
          rw [e1, norm_mul]
          calc ‖c (p j)‖ * ‖∑ i, ξ i * ((Φ (P' (y i)) (f (p j)) : K) : ℂ)‖
              ≤ ‖c (p j)‖ * (ε * ((∑ i, ‖ξ i‖) * U)) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
            _ ≤ ‖c (p j)‖ * (ε * (((2 * ρ + 1 : ℕ) : ℝ) * U)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hSumNormLe hUNonneg) hε.le) (norm_nonneg _)
            _ = ε * (((2 * ρ + 1 : ℕ) : ℝ) * (‖c (p j)‖ * U)) := by ring
            _ ≤ ε * (((2 * ρ + 1 : ℕ) : ℝ) * supNormMatrix γ j) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcU hr0) hε.le
        · exact hNormBoundAux γ j ξ hξ
      · rw [neg_neg, Real.exp_nat_mul, Real.exp_log hε]
        calc ∏ j, (if j ∈ good γ then ε * (((2 * ρ + 1 : ℕ) : ℝ) * supNormMatrix γ j)
              else ((2 * ρ + 1 : ℕ) : ℝ) * supNormMatrix γ j)
            = ∏ j, (((2 * ρ + 1 : ℕ) : ℝ) * ((if j ∈ good γ then ε else 1) * supNormMatrix γ j)) :=
              Finset.prod_congr rfl fun j _ => by split_ifs <;> ring
          _ = ((2 * ρ + 1 : ℕ) : ℝ) ^ (2 * ρ + 1) * ε ^ (good γ).card * ∏ j, supNormMatrix γ j := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
              ring
    have hPairingBound := hP2 K G R s d (2 * ρ + 1) evalAtPoints Mᵀ η (fun γ => -((good γ).card * Real.log ε)) hd
      (by rw [Matrix.det_transpose]; exact hM) hη
      (fun i j v => le_ciSup (f := fun a => v (evalAtPoints j a)) (Set.finite_range _).bddAbove (y i))
      (fun j => hGammaCond (p j))
      (fun σ => by rw [Matrix.det_transpose]; exact hDetNormLe σ)
    obtain ⟨P, hPc, hPx⟩ := hP
    have hRowsIndependent : LinearIndependent ℂ fun j (i : Fin (2 * ρ + 1)) => ((M j i : K) : ℂ) := by
      have hMappedDetNeZero : ((K.val : K →ₐ[ℚ] ℂ).toRingHom.mapMatrix M).det ≠ 0 := by
        rw [← RingHom.map_det]
        simpa using hM
      exact Matrix.linearIndependent_rows_iff_isUnit.2
        ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hMappedDetNeZero))
    have hZeroLevelCardLe : (Finset.univ.filter fun j => t j = 0).card ≤ ρ := by
      refine card_le_of_proportional _ hRowsIndependent _ P hPc (fun p₀ i => ((Φ (y i) p₀ : K) : ℂ)) ?_
      intro j hj
      have hmem : π (p j) ∈ S₀ := by
        have := hpS j
        change π (p j) ∈ S (t j) at this
        rw [(Finset.mem_filter.1 hj).2, hS0] at this
        exact this
      obtain ⟨p₀, hp₀, c₀, hc₀⟩ := hPx _ hmem
      exact ⟨p₀, hp₀, c₀, funext fun i => by simpa [M, col] using hc₀ i⟩
    have hJ1 : ρ + 1 ≤ (Finset.univ.filter fun j => ¬ t j = 0).card := by
      have := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin (2 * ρ + 1) => t j = 0)
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hswap : ∑ γ, (good γ).card = ∑ j, (Finset.univ.filter fun γ => j ∈ good γ).card := by
      calc ∑ γ, (good γ).card = ∑ γ, ∑ j, if j ∈ good γ then 1 else 0 := by
            simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, Nat.cast_id]
        _ = ∑ j, ∑ γ, if j ∈ good γ then 1 else 0 := Finset.sum_comm
        _ = ∑ j, (Finset.univ.filter fun γ => j ∈ good γ).card := by
            simp only [Finset.sum_boole, Nat.cast_id]
    have hCardLe58 : (ρ + 1) * Nat.card G ≤ ν * ∑ γ, (good γ).card := by
      calc (ρ + 1) * Nat.card G
          ≤ (Finset.univ.filter fun j => ¬ t j = 0).card * Nat.card G := Nat.mul_le_mul_right _ hJ1
        _ = ∑ _j ∈ Finset.univ.filter fun j => ¬ t j = 0, Nat.card G := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.filter fun j => ¬ t j = 0,
              ν * (Finset.univ.filter fun γ => j ∈ good γ).card := by
            refine Finset.sum_le_sum fun j hj => ?_
            obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.mem_filter.1 hj).2
            have hp : π (p j) ∈ S (m + 1) := by
              have := hpS j
              change π (p j) ∈ S (t j) at this
              rw [hm] at this
              exact this
            refine (hCard m (π (p j)) hp).trans_eq ?_
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
            congr 2
            ext γ
            simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, hm, Nat.succ_eq_add_one,
              Nat.add_right_cancel_iff, exists_eq_left']
        _ ≤ ∑ j, ν * (Finset.univ.filter fun γ => j ∈ good γ).card :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = ν * ∑ γ, (good γ).card := by rw [hswap, Finset.mul_sum]
    refine parameter_contradiction (ρ := ρ) (ν := ν) (d := d) (G := (Nat.card G : ℝ))
      (S := ∑ γ, ((good γ).card : ℝ)) (L := -Real.log ε) (l := η + Real.log (2 * ρ + 1))
      (by exact_mod_cast Nat.card_pos)
      (add_nonneg hη (Real.log_nonneg (by have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _; linarith)))
      (by exact_mod_cast hCardLe58) ?_ hLtL
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at hPairingBound
    push_cast at hPairingBound
    linarith
  · obtain ⟨f, hKernelLe, hFunctionalNeZero⟩ :=
      (Submodule.span K (col '' ⋃ t, S' t)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.2 hSpanTop11)
    let ξ : Fin (2 * ρ + 1) → K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ v, f v = ∑ i, v i * ξ i := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ]; rfl
    refine ⟨fun i => ((ξ i : K) : ℂ), ?_, ?_⟩
    · intro h0
      apply hKernelLe
      have hξ : ∀ i, ξ i = 0 := fun i => by
        have := congrFun h0 i
        simpa using this
      refine LinearMap.ext fun v => ?_
      rw [hf v, LinearMap.zero_apply]
      exact Finset.sum_eq_zero fun i _ => by rw [hξ i, mul_zero]
    · intro b j hx
      obtain ⟨t, ht⟩ := hSConclusion _ hx j
      have hb : b ∈ ⋃ t, S' t := Set.mem_iUnion.2 ⟨t, by
        change π b ∈ S t
        rwa [sub_add_cancel] at ht⟩
      have hmem : col b ∈ Submodule.span K (col '' ⋃ t, S' t) := Submodule.subset_span ⟨_, hb, rfl⟩
      have h0 := hFunctionalNeZero hmem
      rw [LinearMap.mem_ker, hf] at h0
      have hComplexEq := congrArg (fun z : K => (z : ℂ)) h0
      push_cast at hComplexEq
      rw [← hComplexEq]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end MixedShimura2.NormalizerSizePolyBound
