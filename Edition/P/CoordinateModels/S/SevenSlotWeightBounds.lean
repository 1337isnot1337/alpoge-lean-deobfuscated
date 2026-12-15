/- Reading edition
Computes exact weights of base variables and their Frobenius powers, proves translation
behavior, and places powers of copied Frobenius lifts in sums of pair-vanishing and
tail-weight subspaces.
-/

module
public import P.CoordinateModels.W.WeightFiltrationComparisons

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

theorem seven_slot_depth_le (l : Fin 7) : sevenSlotDepth (m + 1) l ≤ m + 1 := by unfold sevenSlotDepth; split_ifs <;> omega

theorem sevenSlotDepth_pos (l : Fin 7) : 0 < sevenSlotDepth (m + 1) l := by unfold sevenSlotDepth; split_ifs <;> omega

def zeroCoordIdx9 (m : ℕ) (l : Fin 7) : CoordIndex (sevenSlotDepth (m + 1)) := ⟨(l, 0), sevenSlotDepth_pos l⟩

omit [Fact p.Prime] in
theorem witt_variables_coeff_zero5 (l : Fin 7) : (wittVariables p (sevenSlotDepth (m + 1)) K l).coeff 0 = X (zeroCoordIdx9 m l) := by
  simp [wittVariables, zeroCoordIdx9, sevenSlotDepth_pos l]

omit [Fact p.Prime] in
theorem copyIndex_frobeniusLift_X (i : Fin 2) : copyIndex p K m (wittFrobeniusSubstitution p _ K (X i)) = X (zeroCoordIdx9 m (i.castLE (by norm_num))) ^ p ^ m := by
  have hb : wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) K (X i) = X ⟨(i, 0), Nat.succ_pos m⟩ ^ p ^ m := by
    simp [wittFrobeniusSubstitution, wittVariables]
  rw [hb, map_pow]
  congr 1
  rw [copyIndex, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  fin_cases i <;> exact witt_variables_coeff_zero5 _

theorem translateWitt_X_base (z : Fin 7 → ℤ) (l : Fin 7) :
    translateWitt _ K (integerWittPoint p K z) (X (zeroCoordIdx9 m l)) = (z l : CoordPolynomial K (sevenSlotDepth (m + 1))) + X (zeroCoordIdx9 m l) := by
  rw [translateWitt, ev]
  refine (MvPolynomial.aeval_X _ _).trans ?_
  show ((CoordinateFamily.map (C : K →+* CoordPolynomial K (sevenSlotDepth (m + 1))) (integerWittPoint p K z) + wittVariables p (sevenSlotDepth (m + 1)) K) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, witt_variables_coeff_zero5]
  congr 1
  show C (WittVector.constantCoeff (z l : WittVector p K)) = _
  rw [map_intCast, map_intCast]

theorem translateWitt_X_base_pow [CharP K p] (z : Fin 7 → ℤ) (l : Fin 7) :
    translateWitt _ K (integerWittPoint p K z) (X (zeroCoordIdx9 m l) ^ p ^ m) = (z l : CoordPolynomial K (sevenSlotDepth (m + 1))) + X (zeroCoordIdx9 m l) ^ p ^ m := by
  rw [map_pow, translateWitt_X_base, add_pow_char_pow]
  congr 1
  have h := congrArg (ZMod.castHom (dvd_refl p) (CoordPolynomial K (sevenSlotDepth (m + 1))))
    (ZMod.pow_card_pow (p := p) (n := m) (z l : ZMod p))
  simpa only [map_pow, map_intCast] using h

private theorem X_pow_mem_exact_weight2 {ι : Type} {dep : ι → ℕ} (ω : ι → ℝ) (v : CoordIndex dep) (k : ℕ) :
    (X v ^ k : CoordPolynomial K dep) ∈ exactWeight p dep K ω (k * (ω v.1.1 * coordWeight p v)) := by
  rw [X_pow_eq_monomial, mem_exactWeight_iff]
  intro a ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simp [indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem mem_weightAbove_of_exact_gt {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ θ : ℝ} {Q : CoordPolynomial K dep}
    (h : Q ∈ exactWeight p dep K ω γ) (ht : θ < γ) : Q ∈ weightAbove p dep K ω θ :=
  mem_weight_gt_iff.2 fun a ha => by rw [mem_exactWeight_iff.1 h a ha]; exact ht

private theorem mem_weight_at_most_of_exact_weight2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ δ : ℝ} {Q : CoordPolynomial K dep}
    (h : Q ∈ exactWeight p dep K ω γ) (hγ : γ ≤ δ) : Q ∈ weightAtMost p dep K ω δ :=
  mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 h a ha).le.trans hγ

private theorem aeval_mem_weightAtMost3 {σ ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} (g : σ → CoordPolynomial K dep) (w : σ → ℝ)
    (hg : ∀ s, g s ∈ weightAtMost p dep K ω (w s)) {P : MvPolynomial σ K} {γ : ℝ}
    (hP : ∀ a ∈ P.support, (a.sum fun s c => (c : ℝ) * w s) ≤ γ) : aeval g P ∈ weightAtMost p dep K ω γ := by
  classical
  rw [P.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ (mem_weightAtMost_iff.2 fun b hb => (mem_weightAtMost_iff.1 ?_ b hb).trans (hP a ha))
  simp only [Finsupp.prod, Finsupp.sum]
  induction a.support using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p dep K ω 0)) 0
  | insert s t hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs]
    exact mul_mem_weightAtMost (pow_mem_weight_le (hg s) _) ih

private theorem X_base_pow_mem_exactWeight (ω : Fin 7 → ℝ) {l : Fin 7} (hl : l ≠ 6) :
    (X (zeroCoordIdx9 m l) ^ p ^ m : CoordPolynomial K (sevenSlotDepth (m + 1))) ∈ exactWeight p _ K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have h := X_pow_mem_exact_weight2 (p := p) (K := K) ω (zeroCoordIdx9 m l) (p ^ m)
  have key : ((p ^ m : ℕ) : ℝ) * (ω (zeroCoordIdx9 m l).1.1 * coordWeight p (zeroCoordIdx9 m l)) = ω l := by
    simp only [zeroCoordIdx9, coordWeight, sevenSlotDepth, hl, ↓reduceIte, zero_add, Nat.cast_pow]
    field_simp
    ring
  rwa [key] at h

theorem X_base_pow_mem_exactWeight_one {l : Fin 7} (hl : l ≠ 6) : (X (zeroCoordIdx9 m l) ^ p ^ m : CoordPolynomial K (sevenSlotDepth (m + 1))) ∈ exactWeight p _ K 1 1 :=
  X_base_pow_mem_exactWeight 1 hl

theorem copyIndex_homogeneous_mem_weightAtMost {f : MvPolynomial (Fin 2) K} {δ : ℕ} (hf : f.IsHomogeneous δ) {ω : Fin 7 → ℝ} {τ : ℝ}
    (h0 : ω 0 ≤ τ) (h1 : ω 1 ≤ τ) : copyIndex p K m (wittFrobeniusSubstitution p _ K f) ∈ weightAtMost p _ K ω (τ * δ) := by
  have e := congrArg (· f) (aeval_unique ((copyIndex p K m).comp (wittFrobeniusSubstitution p (constantDepth 2 (m + 1)) K)))
  simp only [AlgHom.comp_apply] at e
  rw [e]
  refine aeval_mem_weightAtMost3 _ (fun _ => τ) (fun i => ?_) fun a ha => ?_
  · show copyIndex p K m (wittFrobeniusSubstitution p _ K (X i)) ∈ _
    rw [copyIndex_frobeniusLift_X]
    have hl : i.castLE (by norm_num : 2 ≤ 7) ≠ 6 := by fin_cases i <;> decide
    refine mem_weight_at_most_of_exact_weight2 (X_base_pow_mem_exactWeight ω hl) ?_
    fin_cases i
    · exact h0
    · exact h1
  · have hd := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hd
    rw [← hd, Finsupp.sum, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

theorem copyIndex_mem_weightAtMost {γ : ℝ} {P : CoordPolynomial K (constantDepth 2 (m + 1))} (h : P ∈ weightAtMost p _ K 1 γ) : copyIndex p K m P ∈ weightAtMost p _ K 1 γ := by
  rw [copyIndex, ev]
  refine aeval_mem_weightAtMost3 _ (fun v => coordWeight p v) (fun v => ?_) fun a ha => ?_
  · obtain ⟨⟨i, j⟩, hj⟩ := v
    have hd : sevenSlotDepth (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) = m + 1 := by fin_cases i <;> rfl
    have hj' : j < sevenSlotDepth (m + 1) (i.castLE (by norm_num : 2 ≤ 7)) := by rw [hd]; exact hj
    have hu : ![wittVariables p (sevenSlotDepth (m + 1)) K 0, wittVariables p (sevenSlotDepth (m + 1)) K 1] i =
        wittVariables p (sevenSlotDepth (m + 1)) K (i.castLE (by norm_num)) := by fin_cases i <;> rfl
    have h := X_pow_mem_exact_weight2 (p := p) (K := K) (1 : Fin 7 → ℝ) ⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ 1
    rw [pow_one, Nat.cast_one, Pi.one_apply, one_mul, one_mul] at h
    refine mem_weight_at_most_of_exact_weight2 (γ := coordWeight p (⟨(i.castLE (by norm_num : 2 ≤ 7), j), hj'⟩ : CoordIndex (sevenSlotDepth (m + 1)))) ?_ (le_of_eq ?_)
    · show (![wittVariables p (sevenSlotDepth (m + 1)) K 0, wittVariables p (sevenSlotDepth (m + 1)) K 1] i).coeff j ∈ _
      rw [hu]
      simpa only [wittVariables, WittVector.coeff_mk, hj', ↓reduceDIte] using h
    · simp only [coordWeight, hd, constantDepth]
  · simpa [indexWeight, Finsupp.weight_apply] using mem_weightAtMost_iff.1 h a ha

theorem X_last_mem_exactWeight {ω : Fin 7 → ℝ} (h : ω 6 = 1) : (X (zeroCoordIdx9 m 6) : CoordPolynomial K (sevenSlotDepth (m + 1))) ∈ exactWeight p _ K ω 1 := by
  have hx := X_pow_mem_exact_weight2 (p := p) (K := K) ω (zeroCoordIdx9 m 6) 1
  have key : ((1 : ℕ) : ℝ) * (ω (zeroCoordIdx9 m 6).1.1 * coordWeight p (zeroCoordIdx9 m 6)) = 1 := by
    have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    simp only [zeroCoordIdx9, coordWeight, sevenSlotDepth, ↓reduceIte, h, zero_add, pow_one, Nat.cast_one, one_mul]
    exact div_self hp
  rwa [key, pow_one] at hx

variable (p K m) in
def rho2 (v : Fin 3) : CoordPolynomial K (sevenSlotDepth (m + 1)) := copyIndex p K m (wittFrobeniusSubstitution p _ K (![X 0, X 1, X 0 + X 1] v)) - X (zeroCoordIdx9 m 6)

theorem mem_exactWeight (v : Fin 3) : rho2 p K m v ∈ exactWeight p _ K 1 1 := by
  have h6 : (X (zeroCoordIdx9 m 6) : CoordPolynomial K (sevenSlotDepth (m + 1))) ∈ exactWeight p _ K 1 1 := X_last_mem_exactWeight rfl
  have hx : ∀ i : Fin 2, copyIndex p K m (wittFrobeniusSubstitution p _ K (X i)) ∈ exactWeight p _ K 1 1 := fun i => by
    rw [copyIndex_frobeniusLift_X]
    exact X_base_pow_mem_exactWeight_one (by fin_cases i <;> decide)
  fin_cases v
  · exact Submodule.sub_mem _ (hx 0) h6
  · exact Submodule.sub_mem _ (hx 1) h6
  · refine Submodule.sub_mem _ ?_ h6
    show copyIndex p K m (wittFrobeniusSubstitution p _ K (X 0 + X 1)) ∈ _
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx 0) (hx 1)

theorem translate_witt_rho_eq_self [CharP K p] (v : Fin 3) (z : Fin 2 → ℤ) :
    translateWitt _ K (integerWittPoint p K (pairSignature v z)) (rho2 p K m v) = rho2 p K m v := by
  have hx : ∀ i : Fin 2, translateWitt _ K (integerWittPoint p K (pairSignature v z)) (copyIndex p K m (wittFrobeniusSubstitution p _ K (X i))) =
      ((z i : ℤ) : CoordPolynomial K (sevenSlotDepth (m + 1))) + copyIndex p K m (wittFrobeniusSubstitution p _ K (X i)) := fun i => by
    rw [copyIndex_frobeniusLift_X, translateWitt_X_base_pow]
    congr 2
    fin_cases i <;> fin_cases v <;> rfl
  have h6 : translateWitt _ K (integerWittPoint p K (pairSignature v z)) (X (zeroCoordIdx9 m 6)) =
      ((![z 0, z 1, z 0 + z 1] v : ℤ) : CoordPolynomial K (sevenSlotDepth (m + 1))) + X (zeroCoordIdx9 m 6) := translateWitt_X_base _ 6
  unfold rho2
  rw [map_sub, h6]
  fin_cases v <;> simp at hx ⊢
  all_goals simp [hx]
  all_goals ring

theorem rho_pow_mem_pairVanishing [CharP K p] (v : Fin 3) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    rho2 p K m v ^ i ∈ pairSignatureVanishingSpace p K m v θ := by
  have h1 : (indicatorWeight2 (Finset.univ : Finset (Fin 7)) : Fin 7 → ℝ) = 1 := funext fun l => by simp [indicatorWeight2]
  rw [pairSignatureVanishingSpace]
  refine (Submodule.mem_iInf _).2 fun z => ?_
  show translateWitt _ K (integerWittPoint p K (pairSignature v z)) (rho2 p K m v ^ i) ∈ weightAbove p _ K (indicatorWeight2 Finset.univ) θ
  rw [map_pow, translate_witt_rho_eq_self, h1]
  exact mem_weightAbove_of_exact_gt (by simpa using weightedHomog_pow_mem (mem_exactWeight (p := p) (K := K) (m := m) v) i) hi

theorem pairVanishing_mul_mem {v : Fin 3} {θ : ℝ} {Q : CoordPolynomial K (sevenSlotDepth (m + 1))} (h : Q ∈ pairSignatureVanishingSpace p K m v θ)
    (R : CoordPolynomial K (sevenSlotDepth (m + 1))) : Q * R ∈ pairSignatureVanishingSpace p K m v θ := by
  rw [pairSignatureVanishingSpace] at h ⊢
  exact (Submodule.mem_iInf _).2 fun z =>
    mul_mem_vanishing_space (indicatorWeight_nonneg _) ((Submodule.mem_iInf _).1 h z) R

theorem copyIndex_pow_mul_mem_split [CharP K p] (v : Fin 3) {G : ℕ} {θ g σ N : ℝ} (hg : g + θ < G) (hN : G + σ ≤ N)
    {W : CoordPolynomial K (sevenSlotDepth (m + 1))} (hW : W ∈ weightBelow p _ K 1 σ) :
    copyIndex p K m (wittFrobeniusSubstitution p _ K (![X 0, X 1, X 0 + X 1] v)) ^ G * W ∈
      (pairSignatureVanishingSpace p K m v θ ⊓ truncatedSpace p _ K N) ⊔ (weightAbove p _ K (indicatorWeight2 {6}) g ⊓ truncatedSpace p _ K N) := by
  have hL : copyIndex p K m (wittFrobeniusSubstitution p _ K (![X 0, X 1, X 0 + X 1] v)) = rho2 p K m v + X (zeroCoordIdx9 m 6) := by
    rw [rho2, sub_add_cancel]
  have h6 : (X (zeroCoordIdx9 m 6) : CoordPolynomial K (sevenSlotDepth (m + 1))) ∈ exactWeight p _ K 1 1 := X_last_mem_exactWeight rfl
  have hXMem : (X (zeroCoordIdx9 m 6) : CoordPolynomial K (sevenSlotDepth (m + 1))) ∈ exactWeight p _ K (indicatorWeight2 {6}) 1 := X_last_mem_exactWeight (by simp [indicatorWeight2])
  rw [hL, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hiLeG : i ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show rho2 p K m v ^ i * X (zeroCoordIdx9 m 6) ^ (G - i) * (G.choose i : CoordPolynomial K (sevenSlotDepth (m + 1))) * W =
    G.choose i • (rho2 p K m v ^ i * (X (zeroCoordIdx9 m 6) ^ (G - i) * W)) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : rho2 p K m v ^ i * (X (zeroCoordIdx9 m 6) ^ (G - i) * W) ∈ truncatedSpace p _ K N := by
    have h1 := mul_mem_weight_lt_of_le_lt (mem_weight_at_most_of_exact_weight2 (weightedHomog_pow_mem (mem_exactWeight (p := p) (K := K) (m := m) v) i) le_rfl)
      (mul_mem_weight_lt_of_le_lt (mem_weight_at_most_of_exact_weight2 (weightedHomog_pow_mem h6 (G - i)) le_rfl) hW)
    refine mem_weight_lt_iff.2 fun a ha => (mem_weight_lt_iff.1 h1 a ha).trans_le ?_
    rw [Nat.cast_sub hiLeG]
    linarith
  by_cases hθ : θ < i
  · exact Submodule.mem_sup_left (Submodule.mem_inf.2 ⟨pairVanishing_mul_mem (rho_pow_mem_pairVanishing v hθ) _, hT⟩)
  ·
    replace hθ := not_lt.1 hθ
    refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨?_, hT⟩)
    rw [mul_left_comm]
    have hg' : g < ((G - i : ℕ) : ℝ) * 1 := by
      rw [Nat.cast_sub hiLeG]
      linarith
    have hR : rho2 p K m v ^ i * W ∈ weightAtLeast p _ K (indicatorWeight2 {6}) 0 :=
      mem_weightedDegGeOne.2 fun a _ => indexWeight_nonneg (indicatorWeight_nonneg _) a
    have h := mul_mem_weight_gt_of_gt_ge (mem_weightAbove_of_exact_gt (weightedHomog_pow_mem hXMem (G - i)) hg') hR
    rwa [add_zero] at h

end AuxiliaryTheory.CoordinateModels.WittPolynomials.WeightBounds
