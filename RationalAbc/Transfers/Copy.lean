import RationalAbc.Transfers.Centered
import RationalAbc.Transfers.Factor

/-!
# Transferring a polynomial to a copy of its coordinates

Write the original variables as the sum of the ith copy and the
difference from that copy. Expand C by Witt derivatives. The derivative
in each term loses exactly the weight allowance needed to multiply by
the difference monomial. Earlier tests do not see the copied variables.
At test i the difference is centred modulo p^(m+1), so high-weight
monomials vanish to the required order.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open MvPolynomial
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
open RationalAbcReading.LocalEstimate RationalAbcReading.WeightedPoint
open RationalAbcReading.WeightedCount.Support

noncomputable section

namespace RationalAbcReading.Preliminary

attribute [local instance] slotDecidableEq

-- Project 11 · P.M53202 · lines 16–259
section Substitution
variable {p : ℕ} [Fact p.Prime] {σ : Type} {m : ℕ}
  {L : Type} [DecidableEq L] {dep : L → ℕ} {K : Type} [CommRing K] {γ : ℝ}

private theorem degreeBound_sub {S : Type} [CommRing S] {Φ : Filtration S} {g : ℤ} {a b : WittVector p S}
    (ha : DegreeBound Φ g m a) (hb : DegreeBound Φ g m b) : DegreeBound Φ g m (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

omit [Fact p.Prime] in
private theorem monomial_mem_filtration [Fintype σ] [DecidableEq σ] {S : Type} [CommRing S]
    [Algebra K S] {Φ : Filtration S} (hm : Monotone Φ.F) (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0)
    {z : WittFamily p σ S} {g : ℤ} (hz : ∀ l, DegreeBound Φ g m (z l)) (I : WittMultiIndex (fun _ : σ => m + 1)) (c : K) :
    evalWitt K _ z (monomial I c) ∈ Φ.F (g * ∑ l, (slotDegree p I l : ℤ)) :=
  Membership.evalWitt_mem_filtration Φ hm hK (g := fun _ => g) (fun l j hj => hz l j (Nat.lt_succ_iff.1 hj)) fun a ha => by
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), Finset.mul_sum]

-- Convert the integer degree of a monomial back to normalized weight.
private theorem normalize_slot_sum [Fintype σ] [DecidableEq σ] (g : ℤ)
    (I : WittMultiIndex (fun _ : σ => m + 1)) :
    ((g * ∑ l, (slotDegree p I l : ℤ) : ℤ) : ℝ) * p / (p : ℝ) ^ (m + 1) = g * indexWeight p 1 I := by
  rw [indexWeight_eq_sum]
  push_cast
  simp only [Pi.one_apply, one_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem monomial_upper_bound [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : WittFamily p σ (WittCoordinatePolynomial K dep)} {g : ℤ} (hz : ∀ l, DegreeBound (Membership.digitFiltration p dep K (m + 1) T) g m (z l))
    (I : WittMultiIndex (fun _ : σ => m + 1)) (c : K) :
    evalWitt K _ z (monomial I c) ∈ weightAtMost p dep K (indicatorWeight T) (g * indexWeight p 1 I) := by
  classical
  have := Fintype.ofFinite σ
  rw [← normalize_slot_sum]
  exact Membership.weightAtMost_of_filtration hn (monomial_mem_filtration (Φ := Membership.digitFiltration p dep K (m + 1) T)
    (weightFiltration_mono _) (fun c => constant_mem _ c) hz I c)

theorem eval_upper_bound [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {z : WittFamily p σ (WittCoordinatePolynomial K dep)} {g : ℤ} (hg : 0 ≤ g)
    (hz : ∀ l, DegreeBound (Membership.digitFiltration p dep K (m + 1) T) g m (z l)) {A : WittCoordinatePolynomial K (fun _ : σ => m + 1)}
    (hA : A ∈ weightAtMost p _ K 1 γ) :
    evalWitt K _ z A ∈ weightAtMost p dep K (indicatorWeight T) (g * γ) := by
  rw [A.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => Membership.relax_weight_bound (fun _ => le_rfl) ?_
    (monomial_upper_bound hn hz a _)
  exact mul_le_mul_of_nonneg_left (mem_weightAtMost_iff.1 hA a ha) (by exact_mod_cast hg)

-- A centred input of degree −1 converts high weight to vanishing.
theorem monomial_translated_lower_bound [Finite σ] (hn : ∀ l, dep l ≤ m + 1) {T : Finset L}
    {y : WittFamily p L K} {z : WittFamily p σ (WittCoordinatePolynomial K dep)}
    (hz : ∀ l, DegreeBound (translatedFiltration dep K (m + 1) T y) (-1) m (z l)) {I : WittMultiIndex (fun _ : σ => m + 1)}
    (hI : γ < indexWeight p 1 I) :
    evalWitt K _ z (monomial I 1) ∈ translatedWeightAbove dep K y (indicatorWeight T) γ := by
  classical
  have := Fintype.ofFinite σ
  have h := monomial_mem_filtration (K := K) (Φ := translatedFiltration dep K (m + 1) T y)
    (fun _ _ hxy _ hP => weightFiltration_mono _ hxy hP)
    (fun c => by
      change translateWitt dep K y (algebraMap K _ c) ∈ (weightFiltration K _).F 0
      rw [AlgHom.commutes]
      exact constant_mem _ c) hz I 1
  rw [neg_mul] at h
  have h' := translated_lower_of_filtration hn h
  rw [normalize_slot_sum, Int.cast_one, one_mul] at h'
  exact weightAbove_of_lower h' hI

end Substitution

theorem mem_join_of_forall {L V : Type} [DecidableEq L] {p : ℕ}
    [Fact p.Prime] {dep : L → ℕ} {N : ℝ} {y : V → L → ℤ} {q : truncatedSpace p dep (PrimeFieldClosure p) N}
    (x₀ : LatticeExpression (Constraint L V)) (l : List (LatticeExpression (Constraint L V)))
    (h0 : q ∈ truncatedConstraints p dep N y x₀) (hl : ∀ w ∈ l, q ∈ truncatedConstraints p dep N y w) :
    q ∈ truncatedConstraints p dep N y (LatticeExpression.joinList x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..),
      ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

section points
variable {ι κ φ : Type} {m s : ℕ} {p : ℕ} [Fact p.Prime]

variable (p) in
def copyFamily (i : Fin s) : WittFamily p ι (WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ (m + 1) s)) :=
  fun l => slotVariables (κ := κ) (φ := φ) (n := m + 1) p (.inr (.inr (.inr (.inl (i, l)))))

variable (p) in
def originalFamily : WittFamily p ι (WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ (m + 1) s)) :=
  fun l => slotVariables (κ := κ) (φ := φ) (n := m + 1) p (.inl l)

theorem copy_add_difference (i : Fin s) :
    copyFamily (κ := κ) (φ := φ) (m := m) p i + copyDifference (κ := κ) (φ := φ) (n := m + 1) p i =
      originalFamily (ι := ι) (κ := κ) (φ := φ) (m := m) (s := s) p := by
  funext l
  simp only [Pi.add_apply, copyFamily, originalFamily, copyDifference]
  abel

theorem eval_originalFamily :
    evalWitt (PrimeFieldClosure p) (fun _ : ι => m + 1) (originalFamily (κ := κ) (φ := φ) (m := m) (s := s) p) =
      embedPolynomial (κ := κ) (φ := φ) (s := s) p (m + 1) := by
  refine algHom_ext fun v => ?_
  rw [evalWitt_X, embedPolynomial, rename_X]
  change (wittVariables p (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) (.inl v.1.1)).coeff v.1.2 = _
  simp only [wittVariables, WittVector.coeff_mk,
    show v.1.2 < slotDepth ι κ φ (m + 1) s (.inl v.1.1) from v.2, ↓reduceDIte]
  rfl

theorem eval_copyFamily (i : Fin s) :
    evalWitt (PrimeFieldClosure p) (fun _ : ι => m + 1) (copyFamily (κ := κ) (φ := φ) (m := m) p i) =
      copyPolynomial (κ := κ) (φ := φ) p i := by
  refine algHom_ext fun v => ?_
  rw [evalWitt_X, copyPolynomial, rename_X]
  change (wittVariables p (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p)
    (.inr (.inr (.inr (.inl (i, v.1.1)))))).coeff v.1.2 = _
  simp only [wittVariables, WittVector.coeff_mk,
    show v.1.2 < slotDepth ι κ φ (m + 1) s (.inr (.inr (.inr (.inl (i, v.1.1))))) from v.2,
    ↓reduceDIte]
  rfl

private theorem fullDepth_variable_bound [Finite (Slot ι κ φ s)] (T : Finset (Slot ι κ φ s))
    (t : Slot ι κ φ s) (ht : slotDepth ι κ φ (m + 1) s t = m + 1) :
    DegreeBound (Membership.digitFiltration p (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) (m + 1) T)
      (if t ∈ T then 1 else 0) m (slotVariables (κ := κ) (φ := φ) (n := m + 1) p t) :=
  have := Fintype.ofFinite (Slot ι κ φ s)
  (Membership.variableWeight T t m).congr (by rw [ht, Nat.sub_self, pow_zero])

theorem copyDifference_bound [Finite (Slot ι κ φ s)] (T : Finset (Slot ι κ φ s))
    (i : Fin s) (l : ι) :
    DegreeBound (Membership.digitFiltration p (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) (m + 1) T) 1 m
      (copyDifference (κ := κ) (φ := φ) (n := m + 1) p i l) :=
  have h t (ht : slotDepth ι κ φ (m + 1) s t = m + 1) :=
    (fullDepth_variable_bound (p := p) T t ht).mono (weightFiltration_mono _) (by split_ifs <;> norm_num)
  degreeBound_sub (h _ rfl) (h _ rfl)

variable [Fintype ι] [Fintype κ] [Fintype φ]

theorem copyFamily_bound (i : Fin s) (l : ι) :
    DegreeBound (Membership.digitFiltration p (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) (m + 1) Finset.univ) 1 m
      (copyFamily (κ := κ) (φ := φ) (m := m) p i l) :=
  (fullDepth_variable_bound Finset.univ _ rfl).congr (by simp)

-- The ith copy is outside every earlier active set.
theorem copyFamily_earlier_bound {i i' : Fin s} (hi : i' < i) (l : ι) :
    DegreeBound (Membership.digitFiltration p (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) (m + 1) (activeSlots κ i'))
      0 m (copyFamily (κ := κ) (φ := φ) (m := m) p i l) := by
  have h : (.inr (.inr (.inr (.inl (i, l)))) : Slot ι κ φ s) ∉ activeSlots κ i' := by
    simp [activeSlots, not_le.2 hi]
  exact (fullDepth_variable_bound (activeSlots κ i') _ rfl).congr (by simp [h])

theorem copyDifference_translated_bound (i : Fin s) (y : Slot ι κ φ s → ℤ)
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) ≡ y (.inl l) [ZMOD (p : ℤ) ^ (m + 1)])
    (l : ι) :
    DegreeBound (translatedFiltration (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) (m + 1) (activeSlots κ i)
      (integerWittPoint p _ y)) (-1) m (copyDifference (κ := κ) (φ := φ) (n := m + 1) p i l) := by
  set R := WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ (m + 1) s)
  set Φ := translatedFiltration (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) (m + 1) (activeSlots κ i)
    (integerWittPoint p (PrimeFieldClosure p) y)
  have hmem (t : Slot ι κ φ s) (ht : t ∈ activeSlots κ i)
      (hd : slotDepth ι κ φ (m + 1) s t = m + 1) :
      DegreeBound Φ (-1) m (wittVariables p (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) t - integerWittPoint p R y t) := by
    have h := centered_variable_bound (dep := slotDepth ι κ φ (m + 1) s) (K := PrimeFieldClosure p)
      (n := m + 1) (activeSlots κ i) (integerWittPoint p (PrimeFieldClosure p) y) t (m := m) (by omega)
    rw [ite_eq_left ht, hd, Nat.sub_self, pow_zero, mapFamily_integerWittPoint] at h
    exact h
  -- The two integer centres agree through all retained Witt digits.
  have hE :
      DegreeBound Φ (-1) m (integerWittPoint p R y (.inl l) - integerWittPoint p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    intro j hj
    have ht : WittVector.truncate (m + 1)
        (integerWittPoint p R y (.inl l) - integerWittPoint p R y (.inr (.inr (.inr (.inl (i, l)))))) = 0 := by
      rw [map_sub, truncate_integerWittPoint_eq (z' := fun _ => y (.inl l)) (hy l), sub_eq_zero]
      rfl
    have h2 := congrArg (TruncatedWittVector.coeff ⟨j, Nat.lt_succ_of_le hj⟩) ht
    rw [WittVector.coeff_truncate] at h2
    rw [h2]
    simp
  have horiginal := hmem (.inl l) (by simp [activeSlots]) rfl
  have hcopy := hmem (.inr (.inr (.inr (.inl (i, l))))) (by simp [activeSlots]) rfl
  have key : copyDifference (κ := κ) (φ := φ) (n := m + 1) p i l =
      (wittVariables p _ (PrimeFieldClosure p) (.inl l) - integerWittPoint p R y (.inl l) -
        (wittVariables p _ (PrimeFieldClosure p) (.inr (.inr (.inr (.inl (i, l))))) -
          integerWittPoint p R y (.inr (.inr (.inr (.inl (i, l))))))) +
      (integerWittPoint p R y (.inl l) - integerWittPoint p R y (.inr (.inr (.inr (.inl (i, l)))))) := by
    unfold copyDifference slotVariables
    abel
  rw [key]
  exact (degreeBound_sub horiginal hcopy).add hE

end points

theorem copy_transfer : CopyTransfer fullTests := by
  intro _ ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A weightC weightA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hdepth := depth_le (ι := ι) (κ := κ) (φ := φ) (s := s) hn
  set cutoff := 2 * slack k s * N
  set term : WittMultiIndex (fun _ : ι => m + 1) → WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ (m + 1) s) := fun J =>
    copyPolynomial (κ := κ) (φ := φ) p i (wittDerivative p (PrimeFieldClosure p) J C) *
      evalWitt (PrimeFieldClosure p) (fun _ : ι => m + 1) (copyDifference (κ := κ) (φ := φ) (n := m + 1) p i)
        (monomial J 1) with hterm
  set S := (expandAtSum p (fun _ : ι => m + 1) (PrimeFieldClosure p) C).support
  -- Expand around the ith copy, retaining only the finite support.
  have hexpand : embedPolynomial (κ := κ) (φ := φ) (s := s) p (m + 1) C = ∑ J ∈ S, term J := by
    rw [← eval_originalFamily (κ := κ) (φ := φ) (m := m) (s := s) (p := p),
      ← copy_add_difference (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      evalWitt_add _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [eval_copyFamily]
  have hdegree (J : WittMultiIndex (fun _ : ι => m + 1)) : term J ∈ weightAtMost p _ _ 1 weightC := by
    have hB := eval_upper_bound hdepth zero_le_one (copyFamily_bound (p := p) i) (derivative_weightAtMost J hC)
    have hH := monomial_upper_bound hdepth (copyDifference_bound (p := p) Finset.univ i) J 1
    rw [eval_copyFamily, Membership.indicator_univ] at hB
    rw [Membership.indicator_univ] at hH
    exact Membership.relax_weight_bound (fun _ => le_rfl) (by simp) (Membership.mul_mem_weightAtMost hB hH)
  have hoff (J : WittMultiIndex (fun _ : ι => m + 1)) (hJ : indexWeight p 1 J ≤ cutoff) (i' : Fin s) (hi' : i' < i) :
      term J ∈ weightAtMost p _ _ (indicatorWeight (activeSlots κ i')) cutoff := by
    have hB := eval_upper_bound hdepth le_rfl (copyFamily_earlier_bound (p := p) hi') (derivative_weightAtMost J hC)
    have hH := monomial_upper_bound hdepth (copyDifference_bound (p := p) (activeSlots κ i') i) J 1
    rw [eval_copyFamily] at hB
    exact Membership.relax_weight_bound (fun _ => le_rfl) (by simpa using hJ) (Membership.mul_mem_weightAtMost hB hH)
  -- Keep the terms up to the cutoff, including equality.
  refine ⟨S.filter (fun J => indexWeight p 1 J ≤ cutoff), fun J hJ => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJ).2
    exact ⟨hJ', hdegree J, hoff J hJ'⟩
  have hsplit : embedPolynomial (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
      ∑ J ∈ S.filter (fun J => indexWeight p 1 J ≤ cutoff), term J * A =
        ∑ J ∈ S.filter (fun J => ¬ indexWeight p 1 J ≤ cutoff), term J * A := by
    rw [hexpand, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not S (fun J => indexWeight p 1 J ≤ cutoff)]
    exact add_sub_cancel_left _ _
  rw [hsplit]
  -- The omitted terms must pass every point test for this stage.
  have htail (g : ι → Fin (fullGrid ι (m + 1) s k + 1)) :
      ∑ J ∈ S.filter (fun J => ¬ indexWeight p 1 J ≤ cutoff), term J * A ∈
        translatedWeightAbove (slotDepth ι κ φ (m + 1) s) (PrimeFieldClosure p) (integerWittPoint p _ (y' (.inr (.inr (i, g)))))
          (indicatorWeight (activeSlots κ i)) cutoff := by
    have hy (l : ι) : y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
        y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
      have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
      simp only [expandedPoint, le_refl, ↓reduceIte] at h2
      exact h2.trans (hcong (.inr (.inr (i, g))) (.inl l)).symm
    refine Submodule.sum_mem _ fun J hJ => ?_
    have hI := monomial_translated_lower_bound hdepth (copyDifference_translated_bound (p := p) i _ hy)
      (not_le.1 (Finset.mem_filter.1 hJ).2)
    have e : term J * A = evalWitt (PrimeFieldClosure p) (fun _ : ι => m + 1)
        (copyDifference (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) *
          (copyPolynomial (κ := κ) (φ := φ) p i (wittDerivative p (PrimeFieldClosure p) J C) * A) := by
      simp only [hterm]
      ring
    rw [e]
    exact mul_mem_translatedWeightAbove (indicatorWeight_nonneg _) hI _
  refine ⟨Submodule.sum_mem _ fun J _ => mem_weightBelow_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 (Membership.mul_mem_weightAtMost (hdegree J) hA) a ha).trans_lt hN, ?_⟩
  exact mem_join_of_forall _ _ (htail _) fun w hw => by
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact htail g

end RationalAbcReading.Preliminary
