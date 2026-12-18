/- Reading edition
Proves substitution weight bounds for the graph relation. Two upper weight bounds and
one lower weight bound are retained under substitution, using weighted homogeneity of
the relation and exact weights for its Witt coefficients.
-/

module
public import P.Roth.A.AuxiliaryVariableSubstitution
public import P.Roth.W.WeightedHomogeneityOfWittCoordinates

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {depPrime : ι' → ℕ} {K : Type} [CommRing K]

theorem index_weight_eq_sum_support (ω : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * coordWeight p v) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem indexWeight_le_of_zero_weight {ν ω ω' : ι → ℝ} (hν : ∀ l, 0 ≤ ν l) (h : ∀ l, ν l = 0 → ω l ≤ ω' l)
    {a : WittMultiIndex dep} (ha : indexWeight p ν a = 0) : indexWeight p ω a ≤ indexWeight p ω' a := by
  rw [index_weight_eq_sum_support] at ha
  rw [index_weight_eq_sum_support, index_weight_eq_sum_support]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg (a v)) (mul_nonneg (hν v.1.1) (coord_weight_pos (p := p) v).le)).1 ha
  refine Finset.sum_le_sum fun v hWitness => ?_
  have hav : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hWitness))
  have h0 : ν v.1.1 = 0 := by
    rcases mul_eq_zero.1 (hz v hWitness) with h1 | h1
    · exact absurd h1 hav.ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (coord_weight_pos (p := p) v).ne'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ h0) (coord_weight_pos (p := p) v).le) hav.le

theorem indexWeight_scale (c : ℝ) (ω : ι → ℝ) (a : WittMultiIndex dep) : indexWeight p (fun l => c * ω l) a = c * indexWeight p ω a := by
  rw [index_weight_eq_sum_support, index_weight_eq_sum_support, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem X_mem_weightAtMost2 {ω : ι → ℝ} {v : CoordIndex dep} {γ : ℝ} (h : ω v.1.1 * coordWeight p v ≤ γ) :
    (X v : CoordPolynomial K dep) ∈ weightAtMost p dep K ω γ :=
  mem_weightAtMost_iff.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, indexWeight, Finsupp.weight_single, one_smul]
    exact h

theorem X_mem_weightAtLeast {ω : ι → ℝ} {v : CoordIndex dep} {γ : ℝ} (h : γ ≤ ω v.1.1 * coordWeight p v) :
    (X v : CoordPolynomial K dep) ∈ weightAtLeast p dep K ω γ :=
  mem_weightAtLeast_iff.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, indexWeight, Finsupp.weight_single, one_smul]
    exact h

theorem aeval_mem_weight_at_most {ω : ι → ℝ} {ω' : ι' → ℝ} {g : CoordIndex dep → CoordPolynomial K depPrime}
    (hg : ∀ v, g v ∈ weightAtMost p depPrime K ω' (ω v.1.1 * coordWeight p v)) {Q : CoordPolynomial K dep} {γ : ℝ}
    (hQ : Q ∈ weightAtMost p dep K ω γ) : aeval g Q ∈ weightAtMost p depPrime K ω' γ := by
  classical
  have hProdMem : ∀ (a : WittMultiIndex dep) (s : Finset (CoordIndex dep)),
      ∏ v ∈ s, g v ^ a v ∈ weightAtMost p depPrime K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * coordWeight p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p depPrime K ω' 0)) 0
    | insert v s hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
      exact mul_mem_weightAtMost (pow_mem_weight_le (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weightAtMost_iff.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (mem_weightAtMost_iff.1 (hProdMem a a.support) b hb).trans
    ((index_weight_eq_sum_support ω a).symm.trans_le (mem_weightAtMost_iff.1 hQ a ha))

theorem aeval_mem_weightAtLeast {ω : ι → ℝ} {ω' : ι' → ℝ} {g : CoordIndex dep → CoordPolynomial K depPrime}
    (hg : ∀ v, g v ∈ weightAtLeast p depPrime K ω' (ω v.1.1 * coordWeight p v)) {Q : CoordPolynomial K dep} {γ : ℝ}
    (hQ : Q ∈ weightAtLeast p dep K ω γ) : aeval g Q ∈ weightAtLeast p depPrime K ω' γ := by
  classical
  have hProdMem : ∀ (a : WittMultiIndex dep) (s : Finset (CoordIndex dep)),
      ∏ v ∈ s, g v ^ a v ∈ weightAtLeast p depPrime K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * coordWeight p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using pow_mem_weight_ge (Submodule.zero_mem (weightAtLeast p depPrime K ω' 0)) 0
    | insert v s hWitness ih =>
      rw [Finset.prod_insert hWitness, Finset.sum_insert hWitness]
      exact mul_mem_weight_ge (pow_mem_weight_ge (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weightAtLeast_iff.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (mem_weightAtLeast_iff.1 hQ a ha).trans
    ((index_weight_eq_sum_support ω a).trans_le (mem_weightAtLeast_iff.1 (hProdMem a a.support) b hb))

theorem indexWeight_eq_four_slot_sum {n : ℕ} (ω : Option (Fin 3) → ℝ) (a : WittMultiIndex fun _ : Option (Fin 3) => n) :
    indexWeight p ω a = ω none * ((slotDegree p a none : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 0) * ((slotDegree p a (some 0) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 1) * ((slotDegree p a (some 1) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 2) * ((slotDegree p a (some 2) : ℝ) * p / (p : ℝ) ^ n) := by
  rw [indexWeight_eq_sum, Fintype.sum_option, Fin.sum_univ_three]
  ring

end Degrees

section Relation

def graphCoreWeight (d R : ℕ) : FactorSystemVar R → ℕ := fun l =>
  if l = Sum.inl 2 then d else if l = Sum.inl 0 ∨ l = Sum.inl 1 then 1 else 0

def extraFactorWeight (R : ℕ) : FactorSystemVar R → ℕ := fun l =>
  if l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 then 0 else 1

theorem core_slot_of_extraWeight_zero {R : ℕ} {l : FactorSystemVar R} (h : (extraFactorWeight R l : ℝ) = 0) :
    l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 := by
  by_contra hc
  simp only [extraFactorWeight, if_neg hc] at h
  norm_num at h

theorem rename_binary_weightedHomogeneous {R c e : ℕ} (w : FactorSystemVar R → ℕ)
    (hxy : ∀ i, w (binaryVarEmbedding R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) : IsWeightedHomogeneous w (rename (binaryVarEmbedding R) F) e := by
  classical
  have hinj : Function.Injective (binaryVarEmbedding R) := fun i j h => by
    simp only [binaryVarEmbedding, Sum.inl.injEq, Fin.castSucc_inj] at h
    exact h
  intro b hb
  have hb' : b ∈ (rename (binaryVarEmbedding R) F).support := mem_support_iff.2 hb
  rw [support_rename_of_injective hinj, Finset.mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b)) (fun b m₁ m₂ => add_smul m₁ m₂ (w b)),
    ← hF (mem_support_iff.1 ha), Finsupp.weight_apply]
  exact Finsupp.sum_congr fun i _ => by rw [hxy i]

theorem graph_weightedHomogeneous_of_rename {R c e : ℕ} (w : FactorSystemVar R → ℕ) (hm : w (Sum.inl 2) = e)
    (hxy : ∀ i, w (binaryVarEmbedding R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) :
    IsWeightedHomogeneous w (factorRelations F R (Sum.inl 0)) e := by
  have h0 : factorRelations F R (Sum.inl 0) = X (Sum.inl 2) - rename (binaryVarEmbedding R) F := rfl
  rw [h0]
  have hX : IsWeightedHomogeneous w (X (Sum.inl 2) : MvPolynomial (FactorSystemVar R) ℤ) e := by
    rw [← hm]
    exact isWeightedHomogeneous_X ℤ w _
  exact hX.sub (rename_binary_weightedHomogeneous w hxy hF)

theorem graph_coeff_support_weights {p : ℕ} [Fact p.Prime] {n d R j : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hj : j < n) {a : WittMultiIndex fun _ : FactorSystemVar R => n}
    (ha : a ∈ ((wittFactorRelations p n R F (Sum.inl 0)).coeff j).support) :
    indexWeight p (fun l => (graphCoreWeight d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
      indexWeight p (fun l => (extraFactorWeight R l : ℝ)) a = 0 := by
  have hx : ∀ i, graphCoreWeight d R (binaryVarEmbedding R i) = 1 := by
    intro i
    fin_cases i <;> simp [graphCoreWeight, binaryVarEmbedding]
  have hx0 : ∀ i, extraFactorWeight R (binaryVarEmbedding R i) = 0 := by
    intro i
    fin_cases i <;> simp [extraFactorWeight, binaryVarEmbedding]
  have hF0 : IsWeightedHomogeneous (fun _ => (0 : ℕ)) F 0 := fun b _ => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := witt_aeval_coeff_exact_weight p (FactorSystemVar R) (graphCoreWeight d R) n d j (factorRelations F R (Sum.inl 0))
    (graph_weightedHomogeneous_of_rename (graphCoreWeight d R) (by simp [graphCoreWeight]) hx hF) hj
  have h2 := witt_aeval_coeff_exact_weight p (FactorSystemVar R) (extraFactorWeight R) n 0 j (factorRelations F R (Sum.inl 0))
    (graph_weightedHomogeneous_of_rename (extraFactorWeight R) (by simp [extraFactorWeight]) hx0 hF0) hj
  refine ⟨mem_exactWeight_iff.1 h1 a ha, ?_⟩
  have := mem_exactWeight_iff.1 h2 a ha
  simpa using this

end Relation

theorem graph_substitution_weight_bounds : SubstitutionWeightBound := by
  classical
  intro p _ n d t R F Q E lam s M τ hd hF hLamBound hM hTauEstimate hTauSpec hTauBound hQ
  obtain ⟨hQEF, hg⟩ := Submodule.mem_inf.1 hQ
  obtain ⟨hE, hMemF⟩ := Submodule.mem_inf.1 hQEF
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hw0, hw1, hwSomeOne, hwSomeTwo⟩ : degreeWeights d none = d ∧ degreeWeights d (some 0) = 1 ∧ degreeWeights d (some 1) = 1 ∧
      degreeWeights d (some 2) = d := by simp [degreeWeights]
  obtain ⟨hm0, hm1, hmSomeOne, hmSomeTwo⟩ : fiberWeights none = 1 ∧ fiberWeights (some 0) = 0 ∧ fiberWeights (some 1) = 0 ∧
      fiberWeights (some 2) = 1 := by simp [fiberWeights]
  obtain ⟨hg0, hg1, hg2, hg3⟩ : auxOnlyWeight none = 1 ∧ auxOnlyWeight (some 0) = 0 ∧ auxOnlyWeight (some 1) = 0 ∧
      auxOnlyWeight (some 2) = 0 := by simp [auxOnlyWeight]
  have hr0 : (graphCoreWeight d R (Sum.inl 0) : ℝ) = 1 := by simp [graphCoreWeight]
  have hr1 : (graphCoreWeight d R (Sum.inl 1) : ℝ) = 1 := by simp [graphCoreWeight]
  have hCoreWeight : (graphCoreWeight d R (Sum.inl 2) : ℝ) = d := by simp [graphCoreWeight]
  have hWeightNonneg : ∀ l, (0 : ℝ) ≤ extraFactorWeight R l := fun l => Nat.cast_nonneg _
  have hx0 : baseCoordIndex R 0 = Sum.inl 0 := rfl
  have hx1 : baseCoordIndex R 1 = Sum.inl 1 := rfl
  have hx2 : baseCoordIndex R 2 = Sum.inl 2 := rfl
  have hMonomialBound : ∀ a ∈ Q.support, ∃ scaleA scaleB T1 scaleD : ℝ, 0 ≤ scaleA ∧ 0 ≤ scaleB ∧ 0 ≤ T1 ∧ 0 ≤ scaleD ∧
      E = d * scaleA + scaleB + T1 + d * scaleD ∧ (t : ℝ) ≤ scaleA + scaleD ∧ scaleA < 1 ∧
      ∀ ω : Option (Fin 3) → ℝ, indexWeight p ω a = ω none * scaleA + ω (some 0) * scaleB + ω (some 1) * T1 + ω (some 2) * scaleD := by
    intro a ha
    have hT : ∀ ω : Option (Fin 3) → ℝ, _ := fun ω => indexWeight_eq_four_slot_sum (p := p) ω a
    have h1 := mem_exactWeight_iff.1 hE a ha
    have h2 := mem_weightAtLeast_iff.1 hMemF a ha
    have h3 := mem_weight_lt_iff.1 hg a ha
    rw [hT, hw0, hw1, hwSomeOne, hwSomeTwo] at h1
    rw [hT, hm0, hm1, hmSomeOne, hmSomeTwo] at h2
    rw [hT, hg0, hg1, hg2, hg3] at h3
    refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, by linarith, by linarith,
      by linarith, hT⟩
  have hrel : ∀ (j : ℕ) (hj : j < n) (a : WittMultiIndex fun _ : FactorSystemVar R => n),
      a ∈ ((wittFactorRelations p n R F (Sum.inl 0)).coeff j).support →
      indexWeight p (fun l => (graphCoreWeight d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
        indexWeight p (fun l => (extraFactorWeight R l : ℝ)) a = 0 :=
    fun j hj a ha => graph_coeff_support_weights hF hj ha
  rw [substitutionHom]
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  ·
    refine aeval_mem_weight_at_most (ω := degreeWeights d) ?_ (mem_weightAtMost_iff.2 fun a ha => (mem_exactWeight_iff.1 hE a ha).le)
    rintro ⟨⟨_ | i, j⟩, hj⟩
    · refine mem_weightAtMost_iff.2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := hrel j hj a ha
      have hle := indexWeight_le_of_zero_weight (ω := 1) (ω' := fun l => (graphCoreWeight d R l : ℝ)) hWeightNonneg
        (fun l hl => by
          rcases core_slot_of_extraWeight_zero hl with rfl | rfl | rfl
          · rw [hr0]; rfl
          · rw [hr1]; rfl
          · rw [hCoreWeight]; exact hd') h2
      rw [h1] at hle
      refine hle.trans (le_of_eq ?_)
      show (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = degreeWeights d none * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
      rw [hw0]
      ring
    · refine X_mem_weightAtMost2 (mul_le_mul_of_nonneg_right ?_ (coord_weight_pos _).le)
      show (1 : ℝ) ≤ degreeWeights d (some i)
      have a2 : (1 : ℝ) ≤ degreeWeights d (some 2) := by rw [hwSomeTwo]; exact hd'
      fin_cases i <;> first | exact hw1.ge | exact hwSomeOne.ge | exact a2
  ·
    refine aeval_mem_weight_at_most (ω := fun l => (1 + s) * lam * degreeWeights d l - lam * ((1 + s) * d - M) * fiberWeights l +
      lam * ((1 + s) * d - M) * auxOnlyWeight l) ?_ (mem_weightAtMost_iff.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine mem_weightAtMost_iff.2 fun a ha => ?_
        obtain ⟨h1, h2⟩ := hrel j hj a ha
        have hle := indexWeight_le_of_zero_weight (ω := τ) (ω' := fun l => (1 + s) * lam * (graphCoreWeight d R l : ℝ)) hWeightNonneg
          (fun l hl => by
            rcases core_slot_of_extraWeight_zero hl with rfl | rfl | rfl
            · rw [hr0, mul_one]; exact hTauEstimate
            · rw [hr1, mul_one]; exact hTauSpec
            · rw [hCoreWeight]; nlinarith) h2
        rw [indexWeight_scale, h1] at hle
        refine hle.trans (le_of_eq ?_)
        show (1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
          ((1 + s) * lam * degreeWeights d none - lam * ((1 + s) * d - M) * fiberWeights none +
            lam * ((1 + s) * d - M) * auxOnlyWeight none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        rw [hw0, hm0, hg0]
        ring
      · refine X_mem_weightAtMost2 (mul_le_mul_of_nonneg_right ?_ (coord_weight_pos _).le)
        show τ (baseCoordIndex R i) ≤ (1 + s) * lam * degreeWeights d (some i) - lam * ((1 + s) * d - M) * fiberWeights (some i) +
            lam * ((1 + s) * d - M) * auxOnlyWeight (some i)
        have hTauZero : τ (baseCoordIndex R 0) ≤ (1 + s) * lam * degreeWeights d (some 0) - lam * ((1 + s) * d - M) * fiberWeights (some 0) +
            lam * ((1 + s) * d - M) * auxOnlyWeight (some 0) := by rw [hx0, hw1, hm1, hg1]; linarith
        have hTauOne : τ (baseCoordIndex R 1) ≤ (1 + s) * lam * degreeWeights d (some 1) - lam * ((1 + s) * d - M) * fiberWeights (some 1) +
            lam * ((1 + s) * d - M) * auxOnlyWeight (some 1) := by rw [hx1, hwSomeOne, hmSomeOne, hg2]; linarith
        have hTauTwo : τ (baseCoordIndex R 2) ≤ (1 + s) * lam * degreeWeights d (some 2) - lam * ((1 + s) * d - M) * fiberWeights (some 2) +
            lam * ((1 + s) * d - M) * auxOnlyWeight (some 2) := by rw [hx2, hwSomeTwo, hmSomeTwo, hg3]; linarith
        fin_cases i <;> first | exact hTauZero | exact hTauOne | exact hTauTwo
    · obtain ⟨scaleA, scaleB, T1, scaleD, hScaleANonneg, hScaleBNonneg, hT1Nonneg, hScaleDNonneg, hEEq, ht, h1, hT⟩ := hMonomialBound a ha
      rw [hT]
      simp only [hw0, hw1, hwSomeOne, hwSomeTwo, hm0, hm1, hmSomeOne, hmSomeTwo, hg0, hg1, hg2, hg3]
      have hc : 0 ≤ lam * ((1 + s) * d - M) := mul_nonneg hLamBound (by linarith)
      have hSlack : 0 ≤ scaleD - ((t : ℝ) - 1) := by linarith
      subst hEEq
      nlinarith [mul_nonneg hc hSlack]
  ·
    refine aeval_mem_weightAtLeast (ω := fun l => fiberWeights l - auxOnlyWeight l) ?_ (mem_weightAtLeast_iff.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine mem_weightAtLeast_iff.2 fun a _ => ?_
        show (fiberWeights none - auxOnlyWeight none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ _
        rw [hm0, hg0, sub_self, zero_mul]
        exact indexWeight_nonneg (fun l => by unfold valueSlotWeight; split_ifs <;> norm_num) a
      · refine X_mem_weightAtLeast (mul_le_mul_of_nonneg_right ?_ (coord_weight_pos _).le)
        show fiberWeights (some i) - auxOnlyWeight (some i) ≤ valueSlotWeight R (baseCoordIndex R i)
        have c0 : fiberWeights (some 0) - auxOnlyWeight (some 0) ≤ valueSlotWeight R (baseCoordIndex R 0) := by rw [hx0, hm1, hg1]; simp [valueSlotWeight]
        have c1 : fiberWeights (some 1) - auxOnlyWeight (some 1) ≤ valueSlotWeight R (baseCoordIndex R 1) := by rw [hx1, hmSomeOne, hg2]; simp [valueSlotWeight]
        have c2 : fiberWeights (some 2) - auxOnlyWeight (some 2) ≤ valueSlotWeight R (baseCoordIndex R 2) := by rw [hx2, hmSomeTwo, hg3]; simp [valueSlotWeight]
        fin_cases i <;> first | exact c0 | exact c1 | exact c2
    · obtain ⟨scaleA, scaleB, T1, scaleD, hScaleANonneg, hScaleBNonneg, hT1Nonneg, hScaleDNonneg, hEEq, ht, h1, hT⟩ := hMonomialBound a ha
      rw [hT]
      simp only [hm0, hm1, hmSomeOne, hmSomeTwo, hg0, hg1, hg2, hg3]
      linarith

end ArithmeticCore.Roth2
