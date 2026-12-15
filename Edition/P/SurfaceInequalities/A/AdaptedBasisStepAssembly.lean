/- Reading edition
Proves the adapted basis step using the characteristic of the base field, a spanning
hypothesis, and linear independence of the chosen basis vectors.
-/

import P.SurfaceInequalities.L.LocalDropStatementInterfaces
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts
import P.SurfaceInequalities.L.LocalRingAtBranchProperties

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields IntermediateField ExistsParameterWitness
open scoped NNReal Classical Matrix

theorem adapted_basis_step_proof : AdaptedBasisStep := by
  intro boundedSlopeInput _ hIntegralZero L Ω F _ _ _ _ _ _ t hB hg X b S M hM P hP ρ η hSpan hind
  classical
  have := hB.char
  have h2 : b.1 (2 : Ω) = 1 := by
    have h := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at h
  have hTwoNe : (2 : Ω) ≠ 0 := fun h => by rw [h, map_zero] at h2; exact zero_ne_one h2
  have hfin : Module.Finite Ω (X.R 2 0) := by
    rw [← hSpan]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range η)
  have hAdapted := AdaptedBasisExistence.unitSubmodule boundedSlopeInput hB hM hP hfin
  have hρ : finrank Ω (X.R 2 0) = ρ := by
    rw [← hSpan, finrank_span_eq_card hind, Fintype.card_fin]
  have hch : ∀ β : S.ComponentPlace, ∃ (c : Ω) (y y' : Place5 Ω F), M.Over y β ∧ M.Over y' β ∧ (β ∈ P → c ≠ 0 ∧ b.1 c < 1 ∧
      M.par β * M.par (S.other4 β) = algebraMap Ω F c ∧ ∀ a ∈ M.CoordPolynomial β, ((∃ a' ∈ M.CoordPolynomial β, ∃ a'' ∈ M.CoordPolynomial β,
        a = M.par β * a' + M.par (S.other4 β) * a'') ↔ b.1 (y.val a + y'.val a) ≤ b.1 c)) := by
    intro β
    by_cases hβ : β ∈ P
    · obtain ⟨c, hc0, hc1, hc⟩ := (hM.par β).2.2 (hP.sub hβ)
      obtain ⟨y, y', -, hy, hy', -, hiff, -⟩ := hIntegralZero L Ω F t hB X b S M hM.pre β (hP.sub hβ) c hc
      exact ⟨c, y, y', hy, hy', fun _ => ⟨hc0, hc1, hc, hiff⟩⟩
    · obtain ⟨x, hx⟩ := hM.exists_gauss_norm_eq_weighted_coeff β
      exact ⟨1, x, x, hx, hx, fun h => absurd h hβ⟩
  choose c y y' hy hy' hBeta25 using hch
  let mu : S.ComponentPlace → F → Ω := fun β q => (y β).val (q * M.gen X β ^ 2) + (y' β).val (q * M.gen X β ^ 2)
  have hMuLinearCombination : ∀ β {n : ℕ} (a : Fin n → Ω) (q : Fin n → F), (∀ i, q i ∈ X.R 2 0) →
      mu β (∑ i, a i • q i) = ∑ i, a i * mu β (q i) := by
    intro β n a q hq
    simp only [mu]
    rw [AdaptedBasisExistence.val_sum_smul_mul_gen_sq boundedSlopeInput hB hM (hy β) _ a q hq, AdaptedBasisExistence.val_sum_smul_mul_gen_sq boundedSlopeInput hB hM (hy' β) _ a q hq,
      ← Finset.sum_add_distrib]
    simp only [mul_add]
  have hMuSmul : ∀ β (a : Ω) q, q ∈ X.R 2 0 → mu β (a • q) = a * mu β q := by
    intro β a q hq
    simpa using hMuLinearCombination β (n := 1) (fun _ => a) (fun _ => q) fun _ => hq
  have hMuAdd : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q + q') = mu β q + mu β q' := by
    intro β q q' hq hq'
    have := hMuLinearCombination β (n := 2) (fun _ => 1) ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two] using this
  have hMuSub : ∀ β q q', q ∈ X.R 2 0 → q' ∈ X.R 2 0 → mu β (q - q') = mu β q - mu β q' := by
    intro β q q' hq hq'
    have := hMuLinearCombination β (n := 2) ![1, -1] ![q, q'] fun i => by fin_cases i <;> simpa
    simpa [Fin.sum_univ_two, sub_eq_add_neg] using this
  have hMuBound10 : ∀ β q, q ∈ X.R 2 0 → b.1 (mu β q) ≤ gaussSupNorm X 2 b.1 q :=
    fun β q hq => AdaptedBasisExistence.val_add_val_mul_gen_sq_le_norm boundedSlopeInput hB hM hAdapted hq (hy β) (hy' β)
  have hI : ∀ β ∈ P, ∀ q ∈ X.R 2 0, gaussSupNorm X 2 b.1 q ≤ 1 → ((∃ a' ∈ M.CoordPolynomial β, ∃ a'' ∈ M.CoordPolynomial β,
      q * M.gen X β ^ 2 = M.par β * a' + M.par (S.other4 β) * a'') ↔ b.1 (mu β q) ≤ b.1 (c β)) :=
    fun β hβ q hq hn => (hBeta25 β hβ).2.2.2 _ (AdaptedBasisExistence.mem_coordinateRing boundedSlopeInput hB hM hq hn β)
  let en : Fin P.card ≃ P := P.equivFin.symm
  have hEnumSurj : ∀ β ∈ P, ∃ m, (en m : S.ComponentPlace) = β := fun β hβ => ⟨en.symm ⟨β, hβ⟩, by simp⟩
  have hExistsNormedElt : ∀ i : Fin P.card, ∃ φ : F, φ ∈ X.R 2 0 ∧ gaussSupNorm X 2 b.1 φ ≤ 1 ∧
      ∀ j, b.1 (mu (en j) φ - if j = i then 2 else 0) < 1 := by
    intro i
    obtain ⟨φ, hφ, hn, hWitness⟩ := hP.free (en i) (en i).2
    refine ⟨φ, hφ, hn, fun j => ?_⟩
    have ha := AdaptedBasisExistence.mem_coordinateRing boundedSlopeInput hB hM hφ hn (en j)
    have e1 := (hM.value _ _ ha).2 _ (hy (en j))
    have e2 := (hM.value _ _ ha).2 _ (hy' (en j))
    have hEnumInj : ((en j : S.ComponentPlace) = en i) ↔ j = i := ⟨fun h => en.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    rw [hWitness (en j) (en j).2] at e1 e2
    simp only [hEnumInj] at e1 e2
    have e : mu (en j) φ - (if j = i then 2 else 0) =
        ((y (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) +
          ((y' (en j)).val (φ * M.gen X (en j) ^ 2) - algebraMap L Ω (if j = i then 1 else 0)) := by
      simp only [mu]
      split_ifs <;> simp only [map_one, map_zero] <;> ring
    rw [e]
    exact b.1.map_add_lt e1 e2
  choose φ hEtaMem17 hNAux7 hPhiEq2 using hExistsNormedElt
  let G : Matrix (Fin P.card) (Fin P.card) Ω := fun i j => (2 : Ω)⁻¹ * mu (en j) (φ i)
  have hG : ∀ i j, b.1 (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j) < 1 := by
    intro i j
    have e : G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j =
        (2 : Ω)⁻¹ * (mu (en j) (φ i) - if j = i then 2 else 0) := by
      rw [Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        simp only [G, ↓reduceIte]
        rw [mul_sub, inv_mul_cancel₀ hTwoNe]
      · simp only [G, hij, Ne.symm hij, ↓reduceIte, sub_zero]
    rw [e, map_mul, map_inv₀, h2, inv_one, one_mul]
    exact hPhiEq2 i j
  have hEntryLe : ∀ i j, b.1 (G i j) ≤ 1 := fun i j => by
    have := b.1.map_add (G i j - (1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
      ((1 : Matrix (Fin P.card) (Fin P.card) Ω) i j)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (hG i j).le (AdaptedBasisExistence.val_one_matrix_entry_le_one b.1 i j))
  have hDetNormOne := AdaptedBasisExistence.det_eq_one_of_near_identity b.1 G hG
  have hunit : IsUnit G.det := isUnit_iff_ne_zero.2 fun h => by rw [h, map_zero] at hDetNormOne; exact zero_ne_one hDetNormOne
  have hinv := AdaptedBasisExistence.inv_entry_le_one_of_det_eq_one b.1 G hEntryLe hDetNormOne
  let E : Fin P.card → F := fun i => ∑ j, G⁻¹ i j • φ j
  have hEMem : ∀ i, E i ∈ X.R 2 0 := fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hEtaMem17 j)
  have hENormLe : ∀ i, gaussSupNorm X 2 b.1 (E i) ≤ 1 := fun i => by
    refine (AdaptedBasisExistence.norm_sum_le_sup b.1 hAdapted _ _ fun j => Submodule.smul_mem _ _ (hEtaMem17 j)).trans
      (Finset.sup_le fun j _ => ?_)
    rw [AdaptedBasisExistence.norm_smul_of_mem b.1 hAdapted _ (hEtaMem17 j)]
    exact (mul_le_of_le_one_left zero_le (hinv i j)).trans (hNAux7 j)
  have hMuE : ∀ i m, mu (en m) (E i) = if i = m then 2 else 0 := by
    intro i m
    rw [hMuLinearCombination _ _ _ hEtaMem17]
    have e : ∀ j, G⁻¹ i j * mu (en m) (φ j) = 2 * (G⁻¹ i j * G j m) := fun j => by
      simp only [G]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.nonsing_inv_mul G hunit,
      Matrix.one_apply]
    split_ifs <;> simp
  let W' : Submodule Ω F :=
    { carrier := {q | q ∈ X.R 2 0 ∧ ∀ β ∈ P, mu β q = 0}
      add_mem' := fun {q q'} hq hq' => ⟨Submodule.add_mem _ hq.1 hq'.1, fun β hβ => by
        rw [hMuAdd β q q' hq.1 hq'.1, hq.2 β hβ, hq'.2 β hβ, add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, fun β _ => by
        simpa using hMuSmul β 0 0 (Submodule.zero_mem _)⟩
      smul_mem' := fun a q hq => ⟨Submodule.smul_mem _ _ hq.1, fun β hβ => by
        rw [hMuSmul β a q hq.1, hq.2 β hβ, mul_zero]⟩ }
  have hWLe6 : W' ≤ X.R 2 0 := fun q hq => hq.1
  obtain ⟨r, s, e, e', hSpanE, -, hSubSpec⟩ :=
    (boundedSlopeInput.degreeSub.norm Ω F F b.1).sub (gaussSupNorm X 2 b.1) (X.R 2 0) W' hAdapted hWLe6
  have he := AdaptedBasisExistence.orthonormal_of_append_left2 b.1 hSubSpec
  have hEMemW : ∀ l, e l ∈ W' := fun l => hSpanE ▸ Submodule.subset_span ⟨l, rfl⟩
  let h : Fin (P.card + r) → F := Fin.append E e
  have hHMem : ∀ i, h i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left i => simpa [h] using hEMem i
    | right l => simpa [h] using (hEMemW l).1
  have hMuSum : ∀ (a : Fin (P.card + r) → Ω) m, mu (en m) (∑ i, a i • h i) = 2 * a (Fin.castAdd r m) := by
    intro a m
    rw [hMuLinearCombination _ _ _ hHMem, Fin.sum_univ_add]
    simp only [h, Fin.append_left, Fin.append_right, hMuE, (hEMemW _).2 _ (en m).2, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
    simp [mul_comm]
  have hFamilyNorm : IsOrthonormal2 b.1 (gaussSupNorm X 2 b.1) h := by
    refine AdaptedBasisExistence.orthonormal_of_coeff_bound b.1 hAdapted h hHMem (fun i => ?_) (fun a i => ?_)
    · induction i using Fin.addCases with
      | left i => simpa [h] using hENormLe i
      | right l => simp [h, he.apply l]
    · have hWitness : ∑ j, a j • h j ∈ X.R 2 0 := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hHMem j)
      have hleft : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ gaussSupNorm X 2 b.1 (∑ j, a j • h j) := fun m => by
        have := hMuBound10 (en m) _ hWitness
        rwa [hMuSum, map_mul, h2, one_mul] at this
      induction i using Fin.addCases with
      | left m => exact hleft m
      | right l =>
        have hSumMem : ∑ m, a (Fin.castAdd r m) • E m ∈ X.R 2 0 :=
          Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hEMem m)
        have hTailEq : ∑ l, a (Fin.natAdd P.card l) • e l = ∑ j, a j • h j - ∑ m, a (Fin.castAdd r m) • E m := by
          rw [Fin.sum_univ_add]
          simp [h]
        refine (AdaptedBasisExistence.coeff_le_norm_sum b.1 he (fun l => a (Fin.natAdd P.card l)) l).trans ?_
        rw [hTailEq]
        refine (AdaptedBasisExistence.norm_sub_le_max4 b.1 hAdapted hWitness hSumMem).trans (max_le le_rfl ?_)
        refine (AdaptedBasisExistence.norm_sum_le_sup b.1 hAdapted _ _ fun m => Submodule.smul_mem _ _ (hEMem m)).trans
          (Finset.sup_le fun m _ => ?_)
        rw [AdaptedBasisExistence.norm_smul_of_mem b.1 hAdapted _ (hEMem m)]
        exact (mul_le_of_le_one_right zero_le (hENormLe m)).trans (hleft m)
  have hSpanFamily : Submodule.span Ω (Set.range h) = X.R 2 0 := by
    apply le_antisymm
    · exact Submodule.span_le.2 (Set.range_subset_iff.2 hHMem)
    · intro q hq
      have hsum : ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ X.R 2 0 :=
        Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hEMem m)
      have hResidMem : q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m ∈ W' := by
        refine ⟨Submodule.sub_mem _ hq hsum, fun β hβ => ?_⟩
        obtain ⟨m, rfl⟩ := hEnumSurj β hβ
        rw [hMuSub _ _ _ hq hsum, hMuLinearCombination _ _ _ hEMem]
        simp only [hMuE]
        rw [Finset.sum_eq_single m (fun i _ hi => by simp [hi]) (by simp)]
        simp only [↓reduceIte]
        field_simp
        ring
      rw [← hSpanE] at hResidMem
      have e1 : q = (q - ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m) + ∑ m, ((2 : Ω)⁻¹ * mu (en m) q) • E m := by
        abel
      have hsub : Set.range e ⊆ Set.range h := Set.range_subset_iff.2 fun l => ⟨Fin.natAdd P.card l, by simp [h]⟩
      rw [e1]
      refine Submodule.add_mem _ (Submodule.span_mono hsub hResidMem) (Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Fin.castAdd r m, by simp [h]⟩))
  have hRhoEq : ρ = P.card + r := by
    rw [← hρ]
    exact HasOrthogonalBasis.finrank_eq_of_span_eq hFamilyNorm hSpanFamily
  have hpos : 0 < P.card + r := hRhoEq ▸ hρ ▸ AdaptedBasisExistence.finrank_quadratic_sections_pos boundedSlopeInput hg
  subst hRhoEq
  let η' : Fin (P.card + r) → F := Fin.append (fun m => c (en m) • E m) e
  let w : Fin (P.card + r) → Ω := Fin.append (fun m => c (en m)) fun _ => 1
  let io : S.ComponentPlace → Fin (P.card + r) := fun β =>
    if hβ : β ∈ P then Fin.castAdd r (en.symm ⟨β, hβ⟩)
    else if hβ' : S.other4 β ∈ P then Fin.castAdd r (en.symm ⟨S.other4 β, hβ'⟩) else ⟨0, hpos⟩
  have hc0 : ∀ m, c (en m) ≠ 0 := fun m => (hBeta25 _ (en m).2).1
  have hScaledEq : (fun j => (w j)⁻¹ • η' j) = h := by
    funext j
    induction j using Fin.addCases with
    | left m => simp [w, η', h, inv_smul_smul₀ (hc0 m)]
    | right l => simp [w, η', h]
  have hEtaIndependent : LinearIndependent Ω η' := by
    have := hFamilyNorm.linear_independent2.units_smul (Fin.append (fun m => Units.mk0 (c (en m)) (hc0 m)) fun _ => 1)
    convert this using 1
    funext j
    induction j using Fin.addCases with
    | left m => simp [η', h]
    | right l => simp [η', h]
  have hEtaMem6 : ∀ i, η' i ∈ X.R 2 0 := fun i => by
    induction i using Fin.addCases with
    | left m => simpa [η'] using Submodule.smul_mem _ _ (hEMem m)
    | right l => simpa [η'] using (hEMemW l).1
  have hIoEn : ∀ m, io (en m) = Fin.castAdd r m := fun m => by simp [io, (en m).2]
  obtain ⟨m, hmProp, hm⟩ := AdaptedBasisExistence.exists_transition_matrix_of_span η η' hind hEtaIndependent fun i => hSpan ▸ hEtaMem6 i
  refine ⟨m, w, io, hmProp, ?_⟩
  rw [hm]
  refine ⟨?_, ?_, AdaptedBasisExistence.involution_not_mem_of_mem boundedSlopeInput hB hM hP, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hScaledEq]
    exact hFamilyNorm
  · refine AdaptedBasisExistence.orthonormal_of_integral_cover b.1 _ η' hEtaIndependent (fun i => ?_) ?_
    · induction i using Fin.addCases with
      | left m =>
        have hn : gaussSupNorm X 2 b.1 (c (en m) • E m) ≤ 1 := by
          rw [AdaptedBasisExistence.norm_smul_of_mem b.1 hAdapted _ (hEMem m)]
          exact (mul_le_of_le_one_right zero_le (hENormLe m)).trans (hBeta25 _ (en m).2).2.1.le
        simp only [η', Fin.append_left]
        refine ⟨Submodule.smul_mem _ _ (hEMem m), hn, fun β hβ =>
          (hI β hβ _ (Submodule.smul_mem _ _ (hEMem m)) hn).2 ?_⟩
        obtain ⟨m', rfl⟩ := hEnumSurj β hβ
        rw [hMuSmul _ _ _ (hEMem m), hMuE]
        split_ifs with hmm
        · subst hmm
          rw [map_mul, h2, mul_one]
        · rw [mul_zero, map_zero]
          exact zero_le
      | right l =>
        simp only [η', Fin.append_right]
        refine ⟨(hEMemW l).1, (he.apply l).le, fun β hβ => (hI β hβ _ (hEMemW l).1 (he.apply l).le).2 ?_⟩
        rw [(hEMemW l).2 β hβ, map_zero]
        exact zero_le
    · rintro q ⟨hq, hn, hqAux⟩
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (show q ∈ Submodule.span Ω (Set.range h)
        by rw [hSpanFamily]; exact hq)
      have ha : ∀ i, b.1 (a i) ≤ 1 := fun i => (AdaptedBasisExistence.coeff_le_norm_sum b.1 hFamilyNorm a i).trans hn
      have hac : ∀ m, b.1 (a (Fin.castAdd r m)) ≤ b.1 (c (en m)) := fun m => by
        have := (hI _ (en m).2 _ hq hn).1 (hqAux _ (en m).2)
        rwa [hMuSum, map_mul, h2, one_mul] at this
      refine ⟨Fin.append (fun m => a (Fin.castAdd r m) / c (en m)) fun l => a (Fin.natAdd P.card l),
        fun i => ?_, ?_⟩
      · induction i using Fin.addCases with
        | left m =>
          simp only [Fin.append_left]
          rw [map_div₀]
          exact div_le_one_of_le₀ (hac m) zero_le
        | right l => simpa using ha _
      · rw [Fin.sum_univ_add, Fin.sum_univ_add]
        simp only [η', h, Fin.append_left, Fin.append_right, smul_smul, div_mul_cancel₀ _ (hc0 _)]
  · intro β
    by_cases hβ : β ∈ P
    · have hβ' := AdaptedBasisExistence.involution_not_mem_of_mem boundedSlopeInput hB hM hP β hβ
      have hInvolMem : S.other4 (S.other4 β) ∈ P := by rw [S.mapEq]; exact hβ
      simp only [io, hβ, hβ', hInvolMem, dite_true, dite_false]
      congr 2
      exact Subtype.ext (S.mapEq β)
    · by_cases hβ' : S.other4 β ∈ P
      · simp [io, hβ, hβ']
      · simp [io, hβ, hβ', S.mapEq]
  · intro β hβ β' hβ' hEqImg
    rw [Finset.mem_coe] at hβ hβ'
    simp only [io, hβ, hβ', ↓reduceDIte] at hEqImg
    exact congrArg Subtype.val (en.symm.injective (Fin.castAdd_injective _ _ hEqImg))
  · intro β hβ
    obtain ⟨m, rfl⟩ := hEnumSurj β hβ
    rw [hIoEn]
    simpa [w] using (hBeta25 _ (en m).2).2.2.1
  · intro j hj
    induction j using Fin.addCases with
    | left m => exact absurd (hIoEn m) (hj _ (en m).2)
    | right l => simp [w]
  · intro β hβ j
    obtain ⟨m, rfl⟩ := hEnumSurj β hβ
    rw [congrFun hScaledEq j, hIoEn]
    have hEntryBound := AdaptedBasisExistence.mem_coordinateRing boundedSlopeInput hB hM (hHMem j) (hFamilyNorm.apply j).le (en m)
    have hz : h j * M.gen X (en m) ^ 2 - (if j = Fin.castAdd r m then 1 else 0) ∈ M.CoordPolynomial (en m) := by
      split_ifs
      · exact AdaptedBasisExistence.sub_mem_localRing2 boundedSlopeInput hEntryBound (AdaptedBasisExistence.one_mem_localRing boundedSlopeInput _)
      · rw [sub_zero]
        exact hEntryBound
    refine ((hBeta25 _ (en m).2).2.2.2 _ hz).2 ?_
    have hMuFamily : mu (en m) (h j) = if j = Fin.castAdd r m then 2 else 0 := by
      induction j using Fin.addCases with
      | left i => simp [h, hMuE]
      | right l =>
        simp only [h, Fin.append_right, (hEMemW l).2 _ (en m).2]
        rw [eq_comm, ite_eq_right_iff]
        intro hh
        have := congrArg Fin.val hh
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
    have hWitness : ∀ x : Place5 Ω F, M.Over x (en m) →
        x.val (h j * M.gen X (en m) ^ 2 - if j = Fin.castAdd r m then 1 else 0) =
          x.val (h j * M.gen X (en m) ^ 2) - if j = Fin.castAdd r m then 1 else 0 := by
      intro x hx
      split_ifs
      · rw [x.val_sub18 boundedSlopeInput.saturated_of_lift_base (hEntryBound.1 x hx) ((AdaptedBasisExistence.one_mem_localRing boundedSlopeInput _).1 x hx), x.val_one2 boundedSlopeInput.saturated_of_lift_base]
      · rw [sub_zero, sub_zero]
    rw [hWitness _ (hy _), hWitness _ (hy' _)]
    have e2 : (y (en m)).val (h j * M.gen X (en m) ^ 2) + (y' (en m)).val (h j * M.gen X (en m) ^ 2) =
        if j = Fin.castAdd r m then 2 else 0 := hMuFamily
    rw [show ∀ u u' z : Ω, (u - z) + (u' - z) = (u + u') - 2 * z from fun u u' z => by ring, e2]
    split_ifs <;> norm_num

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
