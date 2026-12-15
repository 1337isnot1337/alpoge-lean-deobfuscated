/- Reading edition
Combines function arithmetic, differential basis properties, local auxiliary bounds and
additional uniform estimates to derive a counting bound for points of large height.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
import P.Consequences.H.HeightAndGrowthAuxiliaryLemmas
import P.Arithmetic.T.TraceMatrixAndBivariateDegreeBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds
open LargeHeightPlaceCountAssembly

theorem assemble_large_height_point_count : LargeHeightPlaceCountAssembly := by
  intro hVal2 hSpan G G' hlift hrep hData4 hcover hUniform2 N Q err hFiberSum F K _ _ _ _ P t₀ y₀ g g' hK hgen hCongr3 hdeg
    hgg' hQ
  classical
  have hG := hlift.1
  set H := height2 P with hHDef
  have hHNonneg : 0 ≤ H := height_nonneg12 P
  set e := max 0 (err g' (finrank ℚ F) (Real.log |(discr F : ℝ)|)) with he
  have he0 : 0 ≤ e := le_max_left _ _
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨𝓑, P₁, y₁, hAtomCount2, hBasis12, hSpec30⟩ := hData4 F K P t₀ y₀ g H hK hCongr3 hdeg le_rfl
  set g₁ := G g
  set H₁ : ℝ := G g * (1 + H)
  obtain ⟨Ξ, S, hcard, hXiSpec, hS, hloc⟩ := hcover F K 𝓑 P₁ y₁ g₁ H₁ hAtomCount2
  set g₂ := G g₁
  set H₂ : ℝ := G g₁ * (1 + H₁)
  set g₃ := G g₂
  set H₃ : ℝ := G g₂ * (1 + H₂)
  set g₄ := G g₃
  set H₄ : ℝ := G g₃ * (1 + H₃)
  set hRename2 := g₃ + 4 * g₂ + 1
  have hH₁ : 0 ≤ H₁ := by positivity
  have hH₂ : H₁ ≤ H₂ := le_nat_mul_one_add hH₁ (one_le_growth2 hG g₁)
  have hHMono : H₂ ≤ H₃ := le_nat_mul_one_add (hH₁.trans hH₂) (one_le_growth2 hG g₂)
  have hH34 : H₃ ≤ H₄ := le_nat_mul_one_add ((hH₁.trans hH₂).trans hHMono) (one_le_growth2 hG g₃)
  have hg12 : g₁ ≤ g₂ := le_growth5 hG g₁
  have hg23 : g₂ ≤ g₃ := le_growth5 hG g₂
  have hg34 : g₃ ≤ g₄ := le_growth5 hG g₃
  have hModel9 := hAtomCount2.model
  have hDNe : 𝓑.D 𝓑.t = 1 := 𝓑.hTrans4
  obtain ⟨-, hRep2_2⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₂ H₂ hModel9 hDNe (degree_le_mono2 hAtomCount2.degree hg12)
    (hAtomCount2.height_le.trans hH₂)
  obtain ⟨-, hRep3_2⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₃ H₃ hModel9 hDNe
    (degree_le_mono2 hAtomCount2.degree (hg12.trans hg23)) ((hAtomCount2.height_le.trans hH₂).trans hHMono)
  obtain ⟨hRep4a, hRep4_2⟩ := hrep F K P₁ 𝓑.t y₁ 𝓑.D g₄ H₄ hModel9 hDNe
    (degree_le_mono2 hAtomCount2.degree ((hg12.trans hg23).trans hg34)) (((hAtomCount2.height_le.trans hH₂).trans hHMono).trans hH34)
  obtain ⟨hli, -, hPointwiseLe, -, -⟩ := hSpan F K 𝓑
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card (lt_of_lt_of_le (by norm_num) (hgen.trans hPointwiseLe))
  set s₀ := 𝓑.s a₀
  set s₁ := 𝓑.s a₁
  set r := s₁ * s₀⁻¹ with hr
  have hs₀ : s₀ ≠ 0 := hli.ne_zero a₀
  have hrSpec : 𝓑.D r ≠ 0 := derivation_ne_zero_of_transcendental hK 𝓑.D hDNe (transcendental_ratio_of_linearIndependent hK hli ha)
  have hTwoG1 : 2 * g₁ ≤ g₂ := (two_mul_add_one_le_growth2 hG g₁).trans' (Nat.le_succ _)
  have hCompat2_3 : ∀ a, DegreeCompatible F 𝓑.t y₁ g₂ H₂ (𝓑.s a) := fun a => by
    have hd := hAtomCount2.hSuccDegreeLePow a.1
    have := degree_compatible_parameter_pow_mul (hH₁) (hAtomCount2.basis a.1).2 (a.2 : ℕ)
    exact degree_compatible_mono this (by omega) hH₂
  have hCompatInv : DegreeCompatible F 𝓑.t y₁ g₃ H₃ s₀⁻¹ :=
    (hRep2_2 s₀ s₀ (hCompat2_3 a₀) (hCompat2_3 a₀)).1 _ (Or.inr (Or.inr (Or.inl rfl)))
  have hCompatR3 : DegreeCompatible F 𝓑.t y₁ g₄ H₄ r :=
    (hRep3_2 s₁ s₀⁻¹ (degree_compatible_mono (hCompat2_3 a₁) hg23 hHMono) hCompatInv).1 _ (Or.inr (Or.inl rfl))
  have hOneLeG4_2 : 1 ≤ g₄ := one_le_growth2 hG g₃
  have hHFourNonneg : 0 ≤ H₄ := ((hH₁.trans hH₂).trans hHMono).trans hH34
  have hComp2 : ∀ f, DegreeCompatible F 𝓑.t y₁ g₁ H₁ f → DegreeCompatible F 𝓑.t y₁ g₄ H₄ f := fun f hf =>
    degree_compatible_mono hf ((hg12.trans hg23).trans hg34) ((hH₂.trans hHMono).trans hH34)
  set Good : Set (points2 F K) := {O | (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
    (∀ l, residueValue O (𝓑.ω l) ≠ 0 ∧ residueValue O (𝓑.dual l) ≠ 0) ∧
    (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (residueValue O 𝓑.t) ≠ 0 ∧ residueValue O s₀ ≠ 0 ∧
    ht (residueValue O 𝓑.t) ≤ G g₄ * (1 + H₄ + ht (residueValue O r)) ∧
    ∀ b, b = y₁ ∨ b = t₀ ∨ b = y₀ → ht (residueValue O b) ≤ G g₄ * (1 + H₄ + ht (residueValue O 𝓑.t))} with hGrowth9
  set β : ℕ := G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 with hβ
  have hBadCard : Goodᶜ.encard ≤ β := by
    have hcBound3 : ∀ a, DegreeCompatible F 𝓑.t y₁ g₄ H₄ a → a ≠ 0 → {O : points2 F K | residueValue O a = 0}.encard ≤ G g₄ :=
      fun a ha ha0 => (Set.encard_le_encard fun O hO => Or.inl hO).trans ((hRep4_2 a a ha ha).2.1 ha0)
    have hc3 : ∀ a b, DegreeCompatible F 𝓑.t y₁ g₄ H₄ a → DegreeCompatible F 𝓑.t y₁ g₄ H₄ b → 𝓑.D a ≠ 0 →
        {O : points2 F K | (G g₄ : ℝ) * (1 + H₄ + ht (residueValue O a)) < ht (residueValue O b)}.encard ≤ G g₄ :=
      fun a b ha hb hEvalNe => (hRep4_2 a b ha hb).2.2 hEvalNe
    have hCompat4_2 : ∀ a, DegreeCompatible F 𝓑.t y₁ g₄ H₄ (𝓑.s a) := fun a =>
      degree_compatible_mono (hCompat2_3 a) (hg23.trans hg34) (hHMono.trans hH34)
    have hrNeTop : DegreeCompatible F 𝓑.t y₁ g₄ H₄ 𝓑.t := degreeCompatible_param hOneLeG4_2 hHFourNonneg
    have hDistLe : DegreeCompatible F 𝓑.t y₁ g₄ H₄ y₁ := degreeCompatible_y hOneLeG4_2 hHFourNonneg
    have hDtNe : 𝓑.D 𝓑.t ≠ 0 := by rw [hDNe]; exact one_ne_zero
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Basis.finiteDimensional_of_finite 𝓑.ω
    have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
    have hm : 𝓑.m + 1 ≤ g₁ := by
      rw [← hrank, ← hModel9.natDegree_eq]
      exact hAtomCount2.degree.1
    set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hp
    have hp0 : p ≠ 0 := basis_table_det_ne_zero 𝓑
    have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₁) := by
      refine (ArithmeticCore.forAllCurveFunctionFields.BivariateAnnihilatorDegreeBound.nat_degree_det_le_card_mul3 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
      exact ArithmeticCore.forAllCurveFunctionFields.BivariateAnnihilatorDegreeBound.natDegree_table_le 𝓑 hAtomCount2.hSuccDegreeLePow l l' 0
    have hroots : {O : points2 F K | p.eval (residueValue O 𝓑.t) = 0}.encard ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
      calc {O : points2 F K | p.eval (residueValue O 𝓑.t) = 0}.encard
          ≤ (⋃ c ∈ p.roots.toFinset, {O : points2 F K | residueValue O 𝓑.t = c}).encard := by
            refine Set.encard_le_encard fun O hO => ?_
            simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Multiset.mem_toFinset, exists_prop]
            exact ⟨_, (mem_roots hp0).2 hO, rfl⟩
        _ ≤ ∑ c ∈ p.roots.toFinset, {O : points2 F K | residueValue O 𝓑.t = c}.encard :=
            Finset.set_encard_biUnion_le _ _
        _ ≤ ∑ c ∈ p.roots.toFinset, ((2 * (𝓑.m + 1) : ℕ) : ℕ∞) := Finset.sum_le_sum fun c _ => by
            have := (hVal2 F K).2 𝓑.t 𝓑.transcendental hfin c
            rwa [hrank] at this
        _ = (p.roots.toFinset.card * (2 * (𝓑.m + 1)) : ℕ) := by simp
        _ ≤ ((𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) : ℕ) := by
            have := (Multiset.toFinset_card_le p.roots).trans ((card_roots' p).trans hpdeg)
            exact_mod_cast Nat.mul_le_mul_right _ this
    have hbasis : ∀ l, DegreeCompatible F 𝓑.t y₁ g₄ H₄ (𝓑.ω l) ∧ DegreeCompatible F 𝓑.t y₁ g₄ H₄ (𝓑.dual l) := fun l =>
      ⟨hComp2 _ (hAtomCount2.basis l).1, hComp2 _ (hAtomCount2.basis l).2⟩
    have hOmega2 : ∀ l, 𝓑.ω l ≠ 0 := fun l => 𝓑.ω.ne_zero l
    have hDualNe : ∀ l, 𝓑.dual l ≠ 0 := fun l h => by
      have := 𝓑.trace_dualBasis_mul l l
      simp [h] at this
    have hStepLe2 : (⋃ l, {O : points2 F K | residueValue O (𝓑.ω l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => hcBound3 _ (hbasis l).1 (hOmega2 l)).trans ?_
      simp
    have hScaledSum4 : (⋃ l, {O : points2 F K | residueValue O (𝓑.dual l) = 0}).encard ≤ ((𝓑.m + 1) * G g₄ : ℕ) := by
      refine (Set.encard_iUnion_le_of_fintype _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ ((G g₄ : ℕ) : ℕ∞) fun l _ => hcBound3 _ (hbasis l).2 (hDualNe l)).trans ?_
      simp
    set hBOne := {O : points2 F K | ¬ (𝓑.t ∈ O.1 ∧ y₁ ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
    set hInitialBound3 := {O : points2 F K | p.eval (residueValue O 𝓑.t) = 0}
    set SubstitutionDerivativeSystem := {O : points2 F K | residueValue O s₀ = 0}
    set DerivationAnnihilatorDescent := {O : points2 F K | (G g₄ : ℝ) * (1 + H₄ + ht (residueValue O r)) < ht (residueValue O 𝓑.t)}
    set C : K → Set (points2 F K) := fun b => {O | (G g₄ : ℝ) * (1 + H₄ + ht (residueValue O 𝓑.t)) < ht (residueValue O b)}
    have hsub : Goodᶜ ⊆ hBOne ∪ (⋃ l, {O : points2 F K | residueValue O (𝓑.ω l) = 0}) ∪
        (⋃ l, {O : points2 F K | residueValue O (𝓑.dual l) = 0}) ∪ hInitialBound3 ∪ SubstitutionDerivativeSystem ∪ DerivationAnnihilatorDescent ∪ C y₁ ∪ C t₀ ∪ C y₀ := by
      intro O hO
      by_contra hn
      apply hO
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hn
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, hAuxBound⟩, hGrowth⟩ := hn
      refine ⟨not_not.1 h1, fun l => ⟨h2 l, h3 l⟩, h4, h5, not_lt.1 h6, fun b hb => ?_⟩
      rcases hb with rfl | rfl | rfl
      · exact not_lt.1 h7
      · exact not_lt.1 hAuxBound
      · exact not_lt.1 hGrowth
    have key : ∀ (s t : Set (points2 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤ a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    have hEstimate12 := hcBound3 s₀ (hCompat4_2 a₀) hs₀
    have hRelBound := hc3 r 𝓑.t hCompatR3 hrNeTop hrSpec
    have hSeven := hc3 𝓑.t y₁ hrNeTop hDistLe hDtNe
    have hProduct4 := hc3 𝓑.t t₀ hrNeTop (hComp2 _ hBasis12) hDtNe
    have hScaleEstimate2 := hc3 𝓑.t y₀ hrNeTop (hComp2 _ hSpec30) hDtNe
    refine (Set.encard_le_encard hsub).trans ((key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ (key _ _ _ _
      (key _ _ _ _ (key _ _ _ _ (key _ _ _ _ hRep4a hStepLe2) hScaledSum4) hroots) hEstimate12) hRelBound) hSeven) hProduct4) hScaleEstimate2).trans ?_)
    have hA : (𝓑.m + 1) * G g₄ ≤ g₁ * G g₄ := Nat.mul_le_mul_right _ hm
    have hB : (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ 4 * g₁ ^ 3 := by
      calc (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) ≤ g₁ * (2 * g₁) * (2 * g₁) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ hm)
        _ = 4 * g₁ ^ 3 := by ring
    have hTopLeftEqOne : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (g₁ * G g₄) := by ring
    have hβ' : G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * G g₄ + (𝓑.m + 1) * (2 * g₁) * (2 * (𝓑.m + 1)) + G g₄ +
        G g₄ + G g₄ + G g₄ + G g₄ ≤ β := by
      rw [hβ, hTopLeftEqOne]
      omega
    exact_mod_cast hβ'
  set ScaleBounds3 : Set (points2 F K) := {O | G' g * (1 + H + e) < ht (residueValue O t₀) + ht (residueValue O y₀)} with hPrimeBound8
  by_contra hPowLe
  rw [not_le] at hPowLe
  set T := ScaleBounds3 ∩ Good with hT
  have hCount : G (hRename2 + N g') + β ≤ G' (g + N g') ∧ G hRename2 ≤ g' ∧ 64 * (1 + G (g₄ + hRename2)) ^ 8 ≤ G' g := by
    have hle := le_growth5 hG
    have h2 := two_mul_add_one_le_growth2 hG
    have hmono := hG.1
    have hEstimate12 : g₄ = G^[4] g := rfl
    have hgB : hRename2 ≤ g₄ := by
      have h3 : (g₃ + 2) ^ 2 ≤ (g₃ + 2) ^ (g₃ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4 := hG.2 g₃
      have h5 : g₂ ≤ g₃ := hle g₂
      have h6 : g₃ + 4 * g₂ + 1 ≤ (g₃ + 2) ^ 2 := by
        have hGrowth : (g₃ + 2) ^ 2 = g₃ * g₃ + 4 * g₃ + 4 := by ring
        have hPowerLowerBound := Nat.le_mul_self g₃
        rw [hGrowth]
        linarith
      change g₃ + 4 * g₂ + 1 ≤ G g₃
      omega
    have hGIter : G (g₄ + hRename2) ≤ G^[6] g := by
      have : g₄ + hRename2 ≤ G g₄ := by have := h2 g₄; omega
      change G (g₄ + hRename2) ≤ G (G (G (G (G (G g)))))
      exact hmono this
    have hPowerBound19 : 9 ≤ G (g₄ + hRename2) := by
      have := twenty_seven_le_growth hG (b := g₄ + hRename2) (by omega)
      omega
    have hIterate2 : ∀ b, G^[7] b ≤ G' b := fun b => (iterate_mono6 hG b (by norm_num)).trans (hlift.2 b)
    refine ⟨?_, ?_, ?_⟩
    · set c := g + N g'
      have hSign5 : g ≤ c := Nat.le_add_right _ _
      have hBSq : hRename2 ≤ G^[4] c := hgB.trans ((hmono.iterate 4) hSign5)
      have hNFourth : N g' ≤ G^[4] c := (Nat.le_add_left _ _).trans (iterate_mono6 hG c (Nat.zero_le 4))
      have hs : hRename2 + N g' ≤ G^[5] c := by
        have := h2 (G^[4] c)
        rw [Function.iterate_succ_apply']
        omega
      have hGSixEstimate : G (hRename2 + N g') ≤ G^[6] c := by
        rw [Function.iterate_succ_apply']
        exact hmono hs
      have hβ : β ≤ G^[6] c := by
        have hSizeBound9 : 27 ≤ G g₄ := twenty_seven_le_growth hG (by have := twenty_seven_le_growth hG (b := g₃ + 1) (by omega); omega)
        have hg1LeG2 : g₁ ≤ G g₄ := (hle _).trans ((hle _).trans ((hle _).trans (hle _)))
        have hIneq2 := twelve_cube_le_self_pow (G g₄) (by omega)
        have hLeGFifth := hG.2 (G g₄)
        have hb : β ≤ 12 * (G g₄) ^ 3 := by
          change G g₄ * (6 + 2 * g₁) + 4 * g₁ ^ 3 ≤ 12 * (G g₄) ^ 3
          have h7 : g₁ ^ 3 ≤ (G g₄) ^ 3 := Nat.pow_le_pow_left hg1LeG2 3
          have hAuxBound : G g₄ * g₁ ≤ G g₄ * G g₄ := Nat.mul_le_mul_left _ hg1LeG2
          have hGrowth : G g₄ * G g₄ ≤ G g₄ ^ 3 := by
            calc G g₄ * G g₄ = G g₄ ^ 2 := (sq _).symm
              _ ≤ G g₄ ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
          have hPowerLowerBound : G g₄ ≤ G g₄ * G g₄ := Nat.le_mul_of_pos_right _ (by omega)
          have hTopLeftEqOne : G g₄ * (6 + 2 * g₁) = 6 * G g₄ + 2 * (G g₄ * g₁) := by ring
          rw [hTopLeftEqOne]
          linarith
        have h6 : G (G g₄) ≤ G^[6] c := (hmono.iterate 6) hSign5
        exact hb.trans (hIneq2.trans (hLeGFifth.trans h6))
      have h7 := h2 (G^[6] c)
      have hAuxBound : G (G^[6] c) = G^[7] c := (Function.iterate_succ_apply' G 6 c).symm
      have := hIterate2 c
      omega
    · have : G hRename2 ≤ G^[5] g := hmono hgB
      have h5 : G^[5] g ≤ G^[7] g := iterate_mono6 hG g (by norm_num)
      have := hIterate2 g
      omega
    · have h1 := scaled_eighth_pow_le_self_pow _ hPowerBound19
      have h3 := hG.2 (G (g₄ + hRename2))
      have h4 : G (G (g₄ + hRename2)) ≤ G^[7] g := by
        rw [Function.iterate_succ_apply']
        exact hmono hGIter
      have := hIterate2 g
      omega
  have hTcard : (G (hRename2 + N g') : ℕ∞) < T.encard := by
    have h1 : ScaleBounds3.encard ≤ T.encard + Goodᶜ.encard := by
      refine (Set.encard_le_encard ?_).trans (Set.encard_union_le _ _)
      intro O hO
      by_cases h : O ∈ Good
      · exact Or.inl ⟨hO, h⟩
      · exact Or.inr h
    by_contra hle
    rw [not_lt] at hle
    have h2 : ((G (hRename2 + N g') : ℕ) : ℕ∞) + (β : ℕ∞) ≤ (G' (g + N g') : ℕ∞) := by exact_mod_cast hCount.1
    exact absurd ((hPowLe.trans_le h1).trans_le ((add_le_add hle hBadCard).trans h2)) (lt_irrefl _)
  set 𝒰 : Finset K := Ξ ∪ Ξ.image 𝓑.D with hUDef4
  have h𝒰 : ∀ u ∈ 𝒰, u ≠ 0 ∧ DegreeCompatible F 𝓑.t y₁ hRename2 H₃ u := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu
    · refine ⟨fun h0 => (hXiSpec u hu).1 (by rw [h0, map_zero]), degree_compatible_mono (hXiSpec u hu).2 (by omega) hHMono⟩
    · obtain ⟨v, hWitness, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨(hXiSpec v hWitness).1, degree_compatible_mono ((hRep2_2 v v (hXiSpec v hWitness).2 (hXiSpec v hWitness).2).1 _ (Or.inr (Or.inr (Or.inr rfl))))
        (by omega) le_rfl⟩
  have hUCard2 : 𝒰.card ≤ 2 * Ξ.card := (Finset.card_union_le _ _).trans (by
    have := Finset.card_image_le (s := Ξ) (f := 𝓑.D)
    omega)
  have hCard9 : Fintype.card Unit + Fintype.card 𝒰 + 𝒰.card + S.card ≤ hRename2 := by
    have h1 : Fintype.card 𝒰 = 𝒰.card := by simp
    have h2 := hcard
    rw [Fintype.card_unit, h1]
    omega
  obtain ⟨x, z, hx, hRealization, hz, hOff2⟩ := hUniform2 N Q err hFiberSum F K P₁ 𝓑.t y₁ 𝓑.D hRename2 g' H₃ Empty Unit 𝒰
    (singleCopyModel 𝓑.D) Empty.elim Subtype.val 𝒰 S T hModel9 hDNe (degree_le_mono2 hAtomCount2.degree (by omega))
    ((hAtomCount2.height_le.trans hH₂).trans hHMono) (fun j => j.elim) hCard9
    (fun f => (h𝒰 f.1 f.2).2) (fun u hu => ⟨(h𝒰 u hu).1, quotOfSize_of_eq_var (i := ((), ⟨u, hu⟩)) (by omega) rfl⟩)
    (fun c hc => ⟨(hS c hc).1, (hS c hc).2.trans hHMono⟩) hCount.2.1 hQ hTcard
  obtain ⟨⟨hValIff, hOProps⟩, hΦ, -⟩ := hx ()
  set O := x () with hODef
  obtain ⟨⟨htMemO, hY5, hDualMem2⟩, hOmegaMem9, hDetMem, hs0Val, hτ, hb⟩ := hOProps
  obtain ⟨phiO, hPhiOMap, hValMul5, hInvMemO⟩ := (hVal2 F K).1 O
  have hUMem6 : ∀ u ∈ 𝒰, u ∈ O.1 := fun u hu => hΦ ⟨u, hu⟩
  have hzVal : ∀ f ∈ O.1, z.val f = residueValue O f := fun f hf => (hRealization.mem (Sum.inr ()) f hf).2
  have hValNe8 : ∀ u ∈ Ξ, residueValue O u ≠ 0 ∧ residueValue O (𝓑.D u) ≠ 0 := fun u hu =>
    ⟨hzVal u (hUMem6 u (Finset.mem_union_left _ hu)) ▸ hz u (Finset.mem_union_left _ hu),
      hzVal _ (hUMem6 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))) ▸
        hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))⟩
  have hOmegaDualMem : ∀ l, 𝓑.ω l ∈ O.1 ∧ 𝓑.dual l ∈ O.1 := fun l =>
    ⟨mem_of_point_eval_ne_zero (hOmegaMem9 l).1, mem_of_point_eval_ne_zero (hOmegaMem9 l).2⟩
  have hsMem9 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem htMemO _) (hOmegaDualMem a.1).2
  have hs0Mem := hsMem9 a₀
  have hs0InvMem : s₀⁻¹ ∈ O.1 := hInvMemO s₀ hs0Val
  have hValR : residueValue O r = residueValue O s₁ / residueValue O s₀ := by
    rw [hr, value_mul2 hPhiOMap (hsMem9 a₁) hs0InvMem, value_inv hPhiOMap hs0Mem hs0InvMem hs₀, div_eq_mul_inv]
  have hCardMulBound : ∀ u ∈ Ξ, 𝓑.D u / u ∈ O.1 ∧ residueValue O (𝓑.D u / u) = residueValue O (𝓑.D u) / residueValue O u := by
    intro u hu
    have huMem2 := hUMem6 u (Finset.mem_union_left _ hu)
    have hDuMem2 := hUMem6 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))
    have hInvMem22 := hInvMemO u (hValNe8 u hu).1
    have hu0 : u ≠ 0 := fun h0 => (hXiSpec u hu).1 (by rw [h0, map_zero])
    refine ⟨by rw [div_eq_mul_inv]; exact mul_mem hDuMem2 hInvMem22, ?_⟩
    rw [div_eq_mul_inv, value_mul2 hPhiOMap hDuMem2 hInvMem22, value_inv hPhiOMap huMem2 hInvMem22 hu0, div_eq_mul_inv]
  set H' := ht (residueValue O 𝓑.t) + ht (residueValue O y₁) + ∑ l, (ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l)))
  have hHtOmega : ∀ l, ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l)) ≤
      ∑ l, (ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l))) := fun l =>
    Finset.single_le_sum (f := fun l => ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l)))
      (fun _ _ => add_nonneg (ht_nonneg6 _) (ht_nonneg6 _)) (Finset.mem_univ l)
  have hIsBasis : IsGoodPoint 𝓑 y₁ H' O := by
    refine ⟨hDualMem2, hDetMem, fun f hf => ?_⟩
    have h0 := ht_nonneg6 (residueValue O 𝓑.t)
    have h1 := ht_nonneg6 (residueValue O y₁)
    have h2 : 0 ≤ ∑ l, (ht (residueValue O (𝓑.ω l)) + ht (residueValue O (𝓑.dual l))) :=
      Finset.sum_nonneg fun _ _ => add_nonneg (ht_nonneg6 _) (ht_nonneg6 _)
    rcases hf with rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩
    · exact ⟨htMemO, by linarith⟩
    · exact ⟨hY5, by linarith⟩
    · have := hHtOmega l
      have := ht_nonneg6 (residueValue O (𝓑.dual l))
      exact ⟨(hOmegaDualMem l).1, by linarith⟩
    · have := hHtOmega l
      have := ht_nonneg6 (residueValue O (𝓑.ω l))
      exact ⟨(hOmegaDualMem l).2, by linarith⟩
  have hcov := hloc O H' hIsBasis fun u hu => (hValNe8 u hu).1
  set E := (G hRename2 : ℝ) * (1 + H₃ + ∑ i : Unit, (ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y₁))) / (g' + 1) + e
    with hE
  have hStep3 := hOff2 (fun _ => Ξ) ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _, fun i u hu =>
    ⟨(hXiSpec u hu).1, fun j hj => absurd hj (lt_irrefl 0)⟩⟩ fun i u hu =>
    ⟨Finset.mem_union_left _ hu, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)⟩
  have hKey5 := ht_div_le_of_local_bounds Ξ (residueValue O) (fun k => residueValue O (𝓑.D k)) S (G g₁) E (x₁ := residueValue O s₁)
    (x₂ := residueValue O s₀) hs0Val hValNe8
    (fun w ν hν hSum12 => by
      obtain ⟨u, hu, hBounded3⟩ := (hcov w).1 ν hν hSum12
      exact ⟨u, hu, by rw [← (hCardMulBound u hu).2]; exact hBounded3 a₁, by rw [← (hCardMulBound u hu).2]; exact hBounded3 a₀⟩)
    (fun w hw hS1 => by
      obtain ⟨u, hu, hu1, hBounded3⟩ := (hcov w).2 hw hS1
      exact ⟨u, hu, hu1, (hBounded3 a₁ a₁).1, (hBounded3 a₀ a₀).1⟩)
    (fun a b ha hb hunit => by
      have h := hStep3 (fun _ => a) (fun _ => b) (fun _ v => ha v) (fun _ w => hb w) (fun w hw _ => by
        have hw' : ∀ c ∈ S, w c = 1 := fun c hc => by
          have h2 : z.val (algebraMap F K c) = c := (hRealization.const c).2
          rw [← h2]
          exact hw _ (Finset.mem_map_of_mem _ hc)
        rw [hzVal _ (hUMem6 _ (Finset.mem_union_left _ (hb w)))]
        exact hunit w hw')
      simp only [Finset.univ_unique, Finset.sum_singleton] at h
      have e1 : ∀ k ∈ Ξ, z.val (𝓑.D k / k) = residueValue O (𝓑.D k) / residueValue O k := fun k hk => by
        rw [← (hCardMulBound k hk).2]
        exact hzVal _ (hCardMulBound k hk).1
      have ha' : (fun v => residueValue O (𝓑.D (a v)) / residueValue O (a v)) = fun v => z.val (𝓑.D (a v) / a v) :=
        funext fun v => (e1 _ (ha v)).symm
      have hb' : (fun w => residueValue O (𝓑.D (b w)) / residueValue O (b w)) = fun w => z.val (𝓑.D (b w) / b w) :=
        funext fun w => (e1 _ (hb w)).symm
      rw [ha', hb']
      exact h)
  rw [← hValR] at hKey5
  have hunit : ∑ i : Unit, (ht (residueValue (x i) 𝓑.t) + ht (residueValue (x i) y₁)) = ht (residueValue O 𝓑.t) + ht (residueValue O y₁) := by
    simp [hODef]
  rw [hE, hunit] at hKey5
  have hsS : ∑ c ∈ S, ht c ≤ (G g₁ : ℝ) * H₂ := by
    have h1 : ∑ c ∈ S, ht c ≤ S.card • H₂ := Finset.sum_le_card_nsmul _ _ _ fun c hc => (hS c hc).2
    rw [nsmul_eq_mul] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hH₁.trans hH₂))
    exact_mod_cast (Nat.le_add_left _ _).trans hcard
  set M := G (g₄ + hRename2) with hMDef
  have hMon := hG.1
  have hMemSpan : ∀ b, b ≤ g₄ + hRename2 → (G b : ℝ) ≤ M := fun b hb => by exact_mod_cast hMon hb
  have hg01 : g ≤ g₁ := le_growth5 hG g
  have hD : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ (g' : ℝ) + 1 := by
    have : 64 * (1 + M) ^ 8 ≤ g' := hCount.2.2.trans hgg'
    have : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ g' := by exact_mod_cast this
    linarith
  have hL : (64 * (1 + (M : ℝ)) ^ 8 : ℝ) ≤ G' g := by exact_mod_cast hCount.2.2
  exact false_of_height_estimates (M := M) (c₁ := G g) (c₂ := G g₁) (c₃ := G g₂) (c₄ := G g₃) (auxConst := G g₄) (boundedAlgField := G hRename2)
    (Nat.cast_nonneg _) hHNonneg he0
    ⟨Nat.cast_nonneg _, hMemSpan _ (by omega)⟩ ⟨Nat.cast_nonneg _, hMemSpan _ (by omega)⟩
    ⟨Nat.cast_nonneg _, hMemSpan _ (by omega)⟩ ⟨Nat.cast_nonneg _, hMemSpan _ (by omega)⟩
    ⟨Nat.cast_nonneg _, hMemSpan _ (by omega)⟩ ⟨Nat.cast_nonneg _, hMemSpan _ (by omega)⟩ hD hL hsS
    (Finset.sum_nonneg fun _ _ => ht_nonneg6 _) (ht_nonneg6 _) (ht_nonneg6 _) (ht_nonneg6 _) hKey5 hτ
    (hb y₁ (Or.inl rfl)) (hb t₀ (Or.inr (Or.inl rfl))) (hb y₀ (Or.inr (Or.inr rfl))) hValIff

end ArithmeticResults.Curves2
