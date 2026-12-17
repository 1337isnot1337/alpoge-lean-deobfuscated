/- Reading edition
Preliminary monotonicity lemmas: bounded_rename_of_injective7 preserves Bounded2
under injective renaming, bounded_mono44 enlarges a Bounded2 bound, and
exceptional_mono enlarges the bound in Exceptional2.
exceptional_case_split_assembly then proves ExceptionalSplitStatement from its
intro'd assumed inputs (hreg, hHomExt, hLiesOver, hDepthPos, hdiag, hMonicRel,
htan, and the cardinality and boundedness hypotheses), splitting on whether
Exceptional2 (arithmeticTowerBound g) holds for the inl coordinates. In the
exceptional case the conclusion is immediate. In the complement, the assumed
inputs are used to build a model, relations with nonzero derivative, and tangent
data, and hdiag is applied: its exceptional alternative at a smaller bound
contradicts the complement assumption via exceptional_mono, and its remaining
alternative gives a height estimate that is converted to the final bound.
-/

import P.Vojta.A.AtlasValuationAndHeightTransfer
import P.Vojta.F.FiveLevelTowerGrowthBounds
import P.Vojta.T.TangentSystemsAndSpecializedDerivations

namespace ArithmeticCore.V.AtlasAssembly
open MvPolynomial NumberField Module Height ArithmeticCore.V.Vojta ExceptionalSplitStatement
open Fintype (card)
open ArithmeticCore.UniformSelection.PolyNorms (Small2)

namespace ExceptionalSplitStatement

theorem bounded_rename_of_injective7 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded2 b P) : Bounded2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

theorem bounded_mono44 {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b') (hP : Bounded2 b P) :
    Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem exceptional_mono {σ F : Type} [CommRing F] {b b' : ℕ} {t : σ → F} (h : b ≤ b')
    (ht : Exceptional2 b t) : Exceptional2 b' t :=
  let ⟨H, h0, hb, hz⟩ := ht
  ⟨H, h0, bounded_mono44 h hb, hz⟩

end ExceptionalSplitStatement

theorem exceptional_case_split_assembly : ExceptionalSplitStatement := by
  intro hreg hHomExt hLiesOver hDepthPos hdiag g σ ν _ _ _ _ ρ hcard hρ F _ _ hMonicRel x v htan
  by_cases hex : Exceptional2 (arithmeticTowerBound g) (x ∘ .inl)
  · exact .inl hex
  right
  have hσ : card σ ≤ g := (Nat.le_add_right _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  have hν : card ν ≤ g := (Nat.le_add_left _ _).trans (Fintype.card_sum (α := σ) (β := ν) ▸ hcard)
  obtain ⟨setupData, hs₀, -⟩ := hHomExt.2
  have : IsEmpty (Fin setupData.s) := by rw [hs₀]; infer_instance
  have hEqSize : ∀ i, Small2 2 (size (g + 1)) (equations (π := Empty) ρ i) := by
    rintro (t | l)
    · exact ⟨by simp [equations], by simp [equations, ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5]⟩
    · exact small_mono10 (by norm_num) le_rfl ((Nat.le_succ g).trans (le_size _))
        (bounded_rename_of_injective7 Sum.inr_injective (hρ l))
  obtain ⟨𝒢, ε, c, e, hc, -, hT, hTSpec⟩ := hLiesOver ℚ F setupData (g + 1) 2 (g + 1) Empty (σ ⊕ ν) Empty.elim
    (Finset.univ.image Sum.inl) (equations ρ) x (by omega) le_rfl le_rfl
    (by rw [Fintype.card_empty, zero_add]; exact hcard.trans (Nat.le_succ g |>.trans Nat.lt_two_pow_self.le))
    (fun k => k.elim) hEqSize (regular_equations_of_tangent htan _)
  let ψ : σ → Fin 𝒢.s := fun s => e (.inr ⟨.inl s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩)
  have hψ : Function.Bijective ψ := by
    refine ⟨fun s t h => ?_, fun b => ?_⟩
    · simpa using e.injective h
    · rcases hb : e.symm b with k | ⟨i, hi⟩
      · exact isEmptyElim k
      · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hi
        exact ⟨s, by rw [← e.apply_symm_apply b, hb]⟩
  let φ : Fin 𝒢.s → σ := (Equiv.ofBijective ψ hψ).symm
  have hψφ : ∀ b, ψ (φ b) = b := (Equiv.ofBijective ψ hψ).apply_symm_apply
  have hTEq : ∀ b, 𝒢.T b = c (.inl (φ b)) := fun b =>
    (congrArg 𝒢.T (hψφ b).symm).trans (hT _)
  have hφ : Function.Injective φ := (Equiv.ofBijective ψ hψ).symm.injective
  have hs : 𝒢.s ≤ g + 1 := by
    have := Fintype.card_congr (Equiv.ofBijective ψ hψ)
    rw [Fintype.card_fin] at this
    omega
  have hCMem : ∀ l, c l ∈ 𝒢.z.A := fun l => (hc l).1.1
  have hx : x = 𝒢.z.val ∘ c := funext fun l => (hc l).2.symm
  have hxq : ∀ q, aeval x q = 𝒢.z.val (aeval c q) := fun q => by
    rw [hx, (aeval_mem_and_val_aeval12 𝒢.z c hCMem q).2]
  have hAdmissibleCutWeight : 𝒢.Admissible4 (g + 1) 2 (g + 1 + endpointCutWeight (g + 1) 1) 2 := by
    refine ⟨hs, by omega, le_rfl, fun H hH hHBounded hHAevalZero => hex ⟨rename φ H, fun h0 => hH ?_, ?_, ?_⟩⟩
    · exact rename_injective φ hφ (h0.trans (map_zero _).symm)
    · exact bounded_mono44 (size_scaled_parameter_le_tower g) (bounded_rename_of_injective7 hφ (b := size (scaledGrowthParameter g)) hHBounded)
    · have hXComp : (x ∘ Sum.inl) ∘ φ = 𝒢.z.val ∘ 𝒢.T := funext fun b => by simp [hTEq, hx]
      rw [aeval_rename, hXComp]
      exact hHAevalZero
  have hR := hreg F 𝒢 (g + 1) 2 (g + 1 + endpointCutWeight (g + 1) 1)
  have hRAux := hR.2.1 le_rfl
  have hDMem : ∀ b l, 𝒢.D b (c l) ∈ 𝒢.z.A := fun b l =>
    (hR.2.2.2.2.2.1 (c l) (𝒢.D b) hAdmissibleCutWeight (hc l).1 fun i => hRAux.1.2 b i).1
  have hrel : ∀ l : ν, ∃ P : MvPolynomial (Option (Fin 𝒢.s)) ℤ, Small2 2 (size (scaledGrowthParameter g)) P ∧
      aeval (fun o => o.elim (c (.inr l)) 𝒢.T) P = 0 ∧
      aeval (fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T)) (pderiv none P) ≠ 0 := fun l =>
    (hDepthPos F 𝒢 (Fin 𝒢.s) 𝒢.T).2 (g + 1) 2 (g + 1 + endpointCutWeight (g + 1) 1) (c (.inr l)) hAdmissibleCutWeight 𝒢.basis.1
      hRAux.2 (hc _).1 fun d hd => by rw [hR.2.2.1 d]; simp [hd]
  choose P hPBound16 hPRel hEach3 using hrel
  let R : ν → MvPolynomial (Option σ) ℤ := fun l => rename (Option.map φ) (P l)
  have hMapInj : Function.Injective (Option.map φ) := Option.map_injective hφ
  have hcR : ∀ l, aeval c (off_lines_criterion R l) = 0 := fun l => by
    have hf : c ∘ ((fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ) =
        fun o => o.elim (c (.inr l)) 𝒢.T := by
      funext o
      cases o with
      | none => rfl
      | some b => simp [hTEq]
    simp only [off_lines_criterion, R, rename_rename, aeval_rename, hf]
    exact hPRel l
  have hz : ∀ l, aeval x (off_lines_criterion R l) = 0 := fun l => by rw [hxq, hcR, val_zero2]
  have hPderivNe : ∀ l, aeval (x ∘ fun o : Option σ => o.elim (.inr l) .inl) (pderiv none (R l)) ≠ 0 := by
    intro l
    have e1 : pderiv none (R l) = rename (Option.map φ) (pderiv none (P l)) := pderiv_rename hMapInj none (P l)
    have hf : (x ∘ fun o : Option σ => o.elim (Sum.inr l : σ ⊕ ν) Sum.inl) ∘ Option.map φ =
        fun o => 𝒢.z.val (o.elim (c (.inr l)) 𝒢.T) := by
      funext o
      cases o with
      | none => simp [hx]
      | some b => simp [hTEq, hx]
    rw [e1, aeval_rename, hf]
    exact hEach3 l
  have hSumZero : ∀ s l, ∑ k, v s k * aeval x (pderiv k (off_lines_criterion R l)) = 0 := by
    intro s l
    have hDerivationAevalSumZeroOfAevalZero : ∀ q : MvPolynomial (σ ⊕ ν) ℤ, aeval c q = 0 →
        ∑ k, 𝒢.z.val (𝒢.D (ψ s) (c k)) * aeval x (pderiv k q) = 0 := fun q hq => by
      have h := val_derivation_aeval_sum 𝒢.z (𝒢.D (ψ s)) c hCMem (fun k => hDMem _ k) q
      rw [hq, map_zero, val_zero2, ← hx] at h
      exact h.symm
    have hw : (fun k => 𝒢.z.val (𝒢.D (ψ s) (c k))) = v s := by
      refine eq_tangent_of_normalized_solution htan s _ (fun t => ?_) (fun j => hDerivationAevalSumZeroOfAevalZero _ ?_)
      · have h1 : c (.inl t) = 𝒢.T (ψ t) :=
          (hT ⟨.inl t, Finset.mem_image_of_mem _ (Finset.mem_univ t)⟩).symm
        simp only [h1, 𝒢.dual, hψ.1.eq_iff]
        split_ifs <;> simp [val_one2, val_zero2]
      · have h := hTSpec (.inr j) (by simp)
        simpa [equations, aeval_rename] using h
    have h := hDerivationAevalSumZeroOfAevalZero _ (hcR l)
    simpa only [congrFun hw] using h
  have hTangentAux2 : IsTangentData (off_lines_criterion R) x v := tangent_of_simple_coordinate_roots R x v hz hPderivNe htan.2.2.1 hSumZero
  have hRb : ∀ l, Bounded2 (2 ^ 2 ^ scaledGrowthParameter g) (R l) := fun l => bounded_rename_of_injective7 hMapInj (hPBound16 l)
  have hν' : card ν ≤ 2 ^ 2 ^ scaledGrowthParameter g := hν.trans (lt_size_scaled_growth_parameter g).le
  rcases hdiag g (2 ^ scaledGrowthParameter g) σ ν R hσ hν' hRb F x v hTangentAux2 with hDiag7 | hbound
  · exact absurd (exceptional_mono (scaled_growth_le_five_level_tower hMonicRel) hDiag7) hex
  intro a b ha hb
  have h := hbound a b ha hb
  dsimp only at h
  have hβ : (g : ℝ) + 1 ≤ 2 ^ 2 ^ scaledGrowthParameter g := by
    have h' : g + 1 ≤ 2 ^ 2 ^ scaledGrowthParameter g := lt_size_scaled_growth_parameter g
    exact_mod_cast h'
  have hinv : (1 / 2 ^ 2 ^ scaledGrowthParameter g : ℝ) ≤ 1 / ((g : ℝ) + 1) :=
    one_div_le_one_div_of_le (Nat.cast_add_one_pos g) hβ
  have hSumLeftNonneg : 0 ≤ ∑ i, logHeight₁ (x (.inl i)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hSumRightNonneg : 0 ≤ ∑ j, logHeight₁ (x (.inr j)) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have h1 : (1 / 2 ^ 2 ^ scaledGrowthParameter g : ℝ) * ∑ i, logHeight₁ (x (.inl i)) ≤
      1 / ((g : ℝ) + 1) * ∑ l, logHeight₁ (x l) := by
    rw [Fintype.sum_sum_type]
    calc (1 / 2 ^ 2 ^ scaledGrowthParameter g : ℝ) * ∑ i, logHeight₁ (x (.inl i))
        ≤ 1 / ((g : ℝ) + 1) * ∑ i, logHeight₁ (x (.inl i)) := mul_le_mul_of_nonneg_right hinv hSumLeftNonneg
      _ ≤ 1 / ((g : ℝ) + 1) * (∑ i, logHeight₁ (x (.inl i)) + ∑ j, logHeight₁ (x (.inr j))) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.mpr (Nat.cast_add_one_pos g)).le
  have h2 : (tangentMinorTowerBound (g + finrank ℚ F) (2 ^ scaledGrowthParameter g) : ℝ) ≤ arithmeticTowerBound g := by
    exact_mod_cast scaled_growth_le_five_level_tower hMonicRel
  linarith

end ArithmeticCore.V.AtlasAssembly
