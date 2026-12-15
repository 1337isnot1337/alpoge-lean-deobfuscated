/- Reading edition
Defines bounded Kähler differentials over a subfield, proves their closure properties and
valuation facts about determinants and sums, and assembles these into the rescaling
statement for triple forms.
-/

module
public import P.AbelianHeights.D.DiscreteSubfieldExtension
public import P.AbelianHeights.F.FormRescalingInSubfield

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2.UniformizedFormRescaling
open Dual IntermediateField
open scoped NNReal

variable {F : Type} [Field F] [Algebra AlgebraicNumbers3 F]

theorem exists_finite_constants_closure (K : Subfield F) (hK : adjoin AlgebraicNumbers3 (K : Set F) = ⊤) (y : F) :
    ∃ C : Finset AlgebraicNumbers3, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicNumbers3 F '' C) := by
  classical
  have mono : ∀ {C C' : Finset AlgebraicNumbers3}, C ⊆ C' → Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicNumbers3 F '' C) ≤
      Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicNumbers3 F '' C') := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono (Finset.coe_subset.2 h)))
  let S : Subfield F :=
    { carrier := {y | ∃ C : Finset AlgebraicNumbers3, y ∈ Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicNumbers3 F '' C)}
      mul_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', mul_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      one_mem' := ⟨∅, one_mem _⟩
      add_mem' := fun ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨C ∪ C', add_mem (mono Finset.subset_union_left hC)
        (mono Finset.subset_union_right hC')⟩
      zero_mem' := ⟨∅, zero_mem _⟩
      neg_mem' := fun ⟨C, hC⟩ => ⟨C, neg_mem hC⟩
      inv_mem' := fun _ ⟨C, hC⟩ => ⟨C, inv_mem hC⟩ }
  have hle : Subfield.closure (Set.range (algebraMap AlgebraicNumbers3 F) ∪ (K : Set F)) ≤ S := by
    refine Subfield.closure_le.2 (Set.union_subset ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact ⟨{c}, Subfield.subset_closure (Or.inr ⟨c, by simp, rfl⟩)⟩
    · intro y hy
      exact ⟨∅, Subfield.subset_closure (Or.inl hy)⟩
  have hy : y ∈ (adjoin AlgebraicNumbers3 (K : Set F)).toSubfield := by rw [hK]; trivial
  rw [adjoin_toSubfield] at hy
  exact hle hy

def boundedDifferentialOn (v : Valuation F ℝ≥0) (K : Subfield F) (ω : Ω[F⁄AlgebraicNumbers3]) : Prop :=
  ∃ (n : ℕ) (c k : Fin n → F), (∀ i, v (c i) ≤ 1) ∧ (∀ i, k i ∈ K ∧ v (k i) ≤ 1) ∧
    ω = ∑ i, c i • KaehlerDifferential.D AlgebraicNumbers3 F (k i)

section boundedDifferentialOn
variable {v : Valuation F ℝ≥0} {K : Subfield F}

theorem boundedDifferentialOn.topPath : boundedDifferentialOn v K 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

theorem boundedDifferentialOn.differential_of_mem_of_valuation_le_one {k : F} (hk : k ∈ K) (hWitness : v k ≤ 1) :
    boundedDifferentialOn v K (KaehlerDifferential.D AlgebraicNumbers3 F k) :=
  ⟨1, fun _ => 1, fun _ => k, fun _ => by simp, fun _ => ⟨hk, hWitness⟩, by simp⟩

theorem boundedDifferentialOn.add {ω ω' : Ω[F⁄AlgebraicNumbers3]} (h : boundedDifferentialOn v K ω) (h' : boundedDifferentialOn v K ω') :
    boundedDifferentialOn v K (ω + ω') := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  obtain ⟨n', c', k', hc', hk', rfl⟩ := h'
  refine ⟨n + n', Fin.append c c', Fin.append k k', fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hc, hc']
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hk, hk']
  · simp [Fin.sum_univ_add]

theorem boundedDifferentialOn.smul {ω : Ω[F⁄AlgebraicNumbers3]} {a : F} (ha : v a ≤ 1) (h : boundedDifferentialOn v K ω) :
    boundedDifferentialOn v K (a • ω) := by
  obtain ⟨n, c, k, hc, hk, rfl⟩ := h
  refine ⟨n, fun i => a * c i, k, fun i => ?_, hk, ?_⟩
  · rw [v.map_mul]; exact mul_le_one₀ ha zero_le' (hc i)
  · simp [Finset.smul_sum, mul_smul]

theorem boundedDifferentialOn.sub2 {ω ω' : Ω[F⁄AlgebraicNumbers3]} (h : boundedDifferentialOn v K ω) (h' : boundedDifferentialOn v K ω') :
    boundedDifferentialOn v K (ω - ω') := by
  rw [sub_eq_add_neg, ← neg_one_smul F ω']
  exact h.add (h'.smul (by simp))

theorem bounded_differential_of_mem_closure {L' : Subfield AlgebraicNumbers3} {y : F}
    (hy : y ∈ Subring.closure ((AlgHom.id AlgebraicNumbers3 F) '' {x ∈ K | v (AlgHom.id AlgebraicNumbers3 F x) ≤ 1} ∪
      (Algebra.ofId AlgebraicNumbers3 F) '' {c ∈ L' | v (Algebra.ofId AlgebraicNumbers3 F c) ≤ 1})) :
    v y ≤ 1 ∧ boundedDifferentialOn v K (KaehlerDifferential.D AlgebraicNumbers3 F y) := by
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨x, ⟨hxK, hxv⟩, rfl⟩ | ⟨c, ⟨-, hCMem8⟩, rfl⟩
    · simp only [AlgHom.id_apply] at hxv ⊢
      exact ⟨hxv, boundedDifferentialOn.differential_of_mem_of_valuation_le_one hxK hxv⟩
    · simp only [Algebra.ofId_apply] at hCMem8 ⊢
      exact ⟨hCMem8, by rw [Derivation.map_algebraMap]; exact boundedDifferentialOn.topPath⟩
  | zero => exact ⟨by simp, by rw [map_zero]; exact boundedDifferentialOn.topPath⟩
  | one => exact ⟨by simp, by rw [Derivation.map_one_eq_zero]; exact boundedDifferentialOn.topPath⟩
  | add x y _ _ hx hy =>
    exact ⟨(v.map_add x y).trans (max_le hx.1 hy.1), by rw [map_add]; exact hx.2.add hy.2⟩
  | neg x _ hx =>
    exact ⟨by rw [v.map_neg]; exact hx.1, by rw [map_neg, ← neg_one_smul F]; exact hx.2.smul (by simp)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by rw [v.map_mul]; exact mul_le_one₀ hx.1 zero_le' hy.1, ?_⟩
    rw [Derivation.leibniz]
    exact (hy.2.smul hx.1).add (hx.2.smul hy.1)

end boundedDifferentialOn

theorem det_valuation_le_one (v : Valuation F ℝ≥0) {g : ℕ} (a : Matrix (Fin g) (Fin g) F)
    (h : ∀ i j, v (a i j) ≤ 1) : v a.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine v.map_sum_le fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> rw [hs] <;>
    simp only [one_smul, Units.neg_smul, Valuation.map_neg, map_prod] <;>
    exact Finset.prod_le_one fun i _ => h _ _

theorem exists_valuation_ge_one_of_sum_eq_one (v : Valuation F ℝ≥0) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, 1 ≤ v (f i) := by
  by_contra hNonzero
  push_neg at hNonzero
  have := v.map_sum_lt one_ne_zero hNonzero
  rw [h, v.map_one] at this
  exact lt_irrefl _ this

theorem triple_form_eq_smul_one {g : ℕ} (φ : F) (x : Fin g → F) : tripleForm AlgebraicNumbers3 φ x = φ • tripleForm AlgebraicNumbers3 1 x := by
  simp [tripleForm]

theorem uniformized_form_rescaling_of_parts (facts : DistanceBounds) (hDescent11 : CompositumDiscreteValuation) (hA : ExtendRepresentingSubfield) (hD : TopFormChangeOfCoords) :
    UniformizedFormRescaling := by
  intro F _ _ s v g φ x L K π t hL hMapSpec hLK hComp hadj hPhi hxK hx hφ hnorm
  classical
  unfold RepresentsWithOpposite at hComp
  obtain ⟨hKey, T, ψ, hT, hPsiSpec, rfl⟩ := hnorm
  have hconst : ∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c := hKey.const
  have hRepresents : RepresentsWithOpposite s s.v L π := by
    refine ⟨hMapSpec, hComp.2.1, hComp.2.2.1, fun c hc hc0 => ?_⟩
    obtain ⟨n, hn⟩ := hComp.2.2.2 _ (hLK c hc) ((map_ne_zero (algebraMap AlgebraicNumbers3 F)).2 hc0)
    exact ⟨n, by rw [← hconst]; exact hn⟩
  choose C hC using fun j => exists_finite_constants_closure K hadj (T j)
  obtain ⟨L', π', hLLe, hApproxBound, hGrowthBound⟩ := hA s L π (Finset.univ.biUnion C) hRepresents
  have hValCompat : isValueCompatible s v := by
    refine ⟨hconst, fun y => ?_⟩
    obtain ⟨K₀, π₀, hy, -, -, -, hK₀⟩ := hKey.level {y}
    by_cases hy0 : y = 0
    · exact ⟨0, by simp [hy0]⟩
    obtain ⟨n, hn⟩ := hK₀ y (hy (Finset.mem_coe.2 (Finset.mem_singleton_self y))) hy0
    exact ⟨π₀ ^ n, by rw [hn, map_zpow₀]⟩
  have hAlgCompat : PreservesOrthonormality s v (AlgHom.id AlgebraicNumbers3 F) (Algebra.ofId AlgebraicNumbers3 F) := by
    intro n y hy e
    have := hy e
    simp only [AlgHom.id_apply, Algebra.ofId_apply, hconst] at this ⊢
    rw [← this]
    congr 1
    simp [Algebra.smul_def, mul_comm]
  have ha : segmentPoint v (AlgHom.id AlgebraicNumbers3 F) = v := Valuation.ext fun _ => rfl
  have hb : segmentPoint v (Algebra.ofId AlgebraicNumbers3 F) = s.v := Valuation.ext fun c => hconst c
  obtain ⟨-, hBaseChange⟩ := hDescent11 F AlgebraicNumbers3 F (AlgHom.id AlgebraicNumbers3 F) (Algebra.ofId AlgebraicNumbers3 F) s v hValCompat L K L' π π' hAlgCompat hL hMapSpec
    hLK (fun c hc => hLLe hc) (by rw [ha]; exact hComp) (by rw [hb]; exact hGrowthBound)
  have hDiffBound : ∀ j, boundedDifferentialOn v K (KaehlerDifferential.D AlgebraicNumbers3 F (T j)) := by
    intro j
    have hmem : T j ∈ Subfield.closure ((AlgHom.id AlgebraicNumbers3 F) '' K ∪ (Algebra.ofId AlgebraicNumbers3 F) '' L') := by
      refine Subfield.closure_mono (Set.union_subset_union ?_ ?_) (hC j)
      · intro y hy; exact ⟨y, hy, rfl⟩
      · rintro _ ⟨c, hc, rfl⟩
        exact ⟨c, hApproxBound (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hc⟩), rfl⟩
    obtain ⟨p, hp, q, hq, hqLower, hpq⟩ := hBaseChange (T j) hmem (hT.mem j)
    have hp' := bounded_differential_of_mem_closure hp
    have hq' := bounded_differential_of_mem_closure hq
    have hqNeZero : q ≠ 0 := fun h => by simp [h] at hqLower
    have hD : KaehlerDifferential.D AlgebraicNumbers3 F (T j) =
        q⁻¹ • (KaehlerDifferential.D AlgebraicNumbers3 F p - T j • KaehlerDifferential.D AlgebraicNumbers3 F q) := by
      rw [← hpq, Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hqNeZero, one_smul]
    rw [hD]
    exact (hp'.2.sub2 (hq'.2.smul (hT.mem j))).smul (by rw [map_inv₀, hqLower, inv_one])
  choose n c k hc hk hSum25 using hDiffBound
  have hFormExpand : tripleForm AlgebraicNumbers3 1 T = ∑ r : (∀ j, Fin (n j)), (∏ j, c j (r j)) • tripleForm AlgebraicNumbers3 1 (fun j => k j (r j)) := by
    simp only [tripleForm, one_smul]
    rw [show (fun i => KaehlerDifferential.D AlgebraicNumbers3 F (T i)) =
      fun i => ∑ m, c i m • KaehlerDifferential.D AlgebraicNumbers3 F (k i m) from funext hSum25]
    have key := (exteriorPower.ιMulti F g (M := Ω[F⁄AlgebraicNumbers3])).toMultilinearMap.map_sum
      (fun i m => c i m • KaehlerDifferential.D AlgebraicNumbers3 F (k i m))
    simp only [AlternatingMap.coe_multilinearMap] at key
    rw [key]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact (exteriorPower.ιMulti F g (M := Ω[F⁄AlgebraicNumbers3])).toMultilinearMap.map_smul_univ _ _
  have hExistsJ : ∀ r : (∀ j, Fin (n j)), ∃ J : F, v J ≤ 1 ∧
      tripleForm AlgebraicNumbers3 1 (fun j => k j (r j)) = J • tripleForm AlgebraicNumbers3 1 T := by
    intro r
    choose a ha hEvalNe using fun i => hT.span (k i (r i)) (hk i (r i)).2
    refine ⟨(Matrix.of a).det, det_valuation_le_one v _ fun i j => ha i j, ?_⟩
    rw [(facts.dual_foundation AlgebraicNumbers3 F g T).1 1 _ (Matrix.of a) hEvalNe, one_mul, triple_form_eq_smul_one]
  choose J hPosVal hIndexJ using hExistsJ
  have h1 : tripleForm AlgebraicNumbers3 1 T ≠ 0 := (facts.dual_foundation AlgebraicNumbers3 F g T).2.1.1 hT.basis.1
  have hsum : ∑ r, (∏ j, c j (r j)) * J r = 1 := by
    have h2 : tripleForm AlgebraicNumbers3 1 T = (∑ r, (∏ j, c j (r j)) * J r) • tripleForm AlgebraicNumbers3 1 T := by
      conv_lhs => rw [hFormExpand]
      simp only [hIndexJ, smul_smul, Finset.sum_smul]
    have h3 : (1 - ∑ r, (∏ j, c j (r j)) * J r) • tripleForm AlgebraicNumbers3 1 T = 0 := by
      rw [sub_smul, one_smul, ← h2, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h3).resolve_right h1)).symm
  obtain ⟨r, -, hr⟩ := exists_valuation_ge_one_of_sum_eq_one v Finset.univ _ hsum
  have hValJEqOne : v (J r) = 1 := by
    refine le_antisymm (hPosVal r) (hr.trans ?_)
    rw [v.map_mul]
    refine mul_le_of_le_one_left zero_le' ?_
    rw [map_prod]
    exact Finset.prod_le_one fun j _ => hc j (r j)
  have hJNeZero : J r ≠ 0 := fun h => by simp [h] at hValJEqOne
  have hf1 : tripleForm AlgebraicNumbers3 1 (fun j => k j (r j)) ≠ 0 := by rw [hIndexJ r]; exact smul_ne_zero hJNeZero h1
  have hfb : IsFiniteTranscendenceBasis2 AlgebraicNumbers3 (fun j => k j (r j)) :=
    ((facts.dual_foundation AlgebraicNumbers3 F g x).2.2 hx).2.1 _ ((facts.dual_foundation AlgebraicNumbers3 F g _).2.1.2 hf1)
  obtain ⟨ψ', hPsiAux9, hψ'⟩ := hD facts.dual_foundation facts.dual_foundation_step F K g φ x (fun j => k j (r j)) hPhi hxK
    (fun j => (hk j (r j)).1) hfb
  have hT' : tripleForm AlgebraicNumbers3 φ x = tripleForm AlgebraicNumbers3 (ψ / J r) (fun j => k j (r j)) := by
    rw [hPsiSpec, triple_form_eq_smul_one ψ T, triple_form_eq_smul_one (ψ / J r), hIndexJ r, smul_smul, div_mul_cancel₀ _ hJNeZero]
  have hPsiQuotient : ψ' = ψ / J r := (((facts.dual_foundation AlgebraicNumbers3 F g _).2.2 hfb).1 (tripleForm AlgebraicNumbers3 φ x)).unique hψ' hT'
  have hx1 : tripleForm AlgebraicNumbers3 1 x ≠ 0 := (facts.dual_foundation AlgebraicNumbers3 F g x).2.1.1 hx.1
  have hPsiNeZero : ψ' ≠ 0 := by
    rintro h0
    rw [h0, triple_form_eq_smul_one (0 : F), zero_smul, triple_form_eq_smul_one φ x] at hψ'
    exact smul_ne_zero hφ hx1 hψ'
  obtain ⟨m, hm⟩ := hComp.2.2.2 ψ' hPsiAux9 hPsiNeZero
  refine ⟨m, ?_⟩
  rw [← hm, hPsiQuotient, map_div₀, hValJEqOne, div_one]

end ArithmeticCore.AbelianHeights2.Semistable2.UniformizedFormRescaling

namespace ArithmeticCore.AbelianHeights2.Semistable2

public theorem uniformized_form_rescaling_holds : CompositumConsequenceStep := fun facts hDescent11 =>
  UniformizedFormRescaling.uniformized_form_rescaling_of_parts facts hDescent11 UniformizedFormRescaling.exists_discrete_subfield_extension UniformizedFormRescaling.exists_form_rescaling_in_subfield

end ArithmeticCore.AbelianHeights2.Semistable2
