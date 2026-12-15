import RationalAbc.Transfers.Copy

/-!
# Transferring a monomial in the relations

Split each relation as Y + (ρ(X) − Y) in the Witt ring. The false
component of Bool × κ records the independent variable Y. The true
component records the error, which vanishes at an expanded grid point.
Every monomial in the expanded sum has the original normalized weight.
We can therefore divide the support according to which component
provides the required vanishing order.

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

-- Project 11 · P.M73078 · lines 13–307
private theorem weight_neg_cast {σ : Type} (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => -(w v : ℤ)) a = -(Finsupp.weight w a : ℤ) := by
  rw [← weight_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_neg_distrib]

private theorem weight_mul_cast {σ : Type} (c : ℤ) (w : σ → ℕ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => c * (w v : ℤ)) a = c * (Finsupp.weight w a : ℤ) := by
  rw [← weight_cast]
  simp [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_left_comm]

private theorem negative_filtration_zero {σ K : Type} [CommRing K] (w : σ → ℕ) (P : MvPolynomial σ K) :
    P ∈ (weightFiltration K fun v => -(w v : ℤ)).F 0 :=
  mem_weightFiltration.2 fun a _ => by rw [weight_neg_cast]; exact neg_nonpos.2 (Int.natCast_nonneg _)

section degrees
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem indexWeight_add_indicators (ω₁ ω₂ : ι → ℝ) (a : WittMultiIndex dep) :
    indexWeight p (fun l => ω₁ l + ω₂ l) a = indexWeight p ω₁ a + indexWeight p ω₂ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [indexWeight_add, indexWeight_add, indexWeight_add, ha, hb]; ring
  | single v c => simp only [indexWeight, Finsupp.weight_single, nsmul_eq_mul]; ring

omit [Fact p.Prime] in
private theorem evaluate_monomial {S : Type} [CommRing S] [Algebra K S] (Φ : Filtration S)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) (u : WittCoordIdx dep → ℤ) (z : WittFamily p ι S)
    (hz : ∀ v : WittCoordIdx dep, (z v.1.1).coeff v.1.2 ∈ Φ.F (u v)) (a : WittMultiIndex dep) :
    evalWitt K dep z (monomial a 1) ∈ Φ.F (Finsupp.weight u a) :=
  Filtration.aeval_of_equal_weight Φ hK u _ _ _ (fun v _ => hz v) fun b hb => by
    rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

variable [DecidableEq ι] {n : ℕ}

-- This common factor converts both halves of the split to normalized weights.
theorem normalized_weight (hn : ∀ l, dep l ≤ n) (T : Finset ι) (a : WittMultiIndex dep) :
    indexWeight p (indicatorWeight T) a = Finsupp.weight (Membership.digitWeight p n T) a * ((p : ℝ) / (p : ℝ) ^ n) := by
  have hp : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  rw [mul_div_assoc', Membership.scaled_weight_eq hn T a, mul_div_cancel_right₀ _ hp]

private theorem lower_of_negative_filtration (hn : ∀ l, dep l ≤ n) (T : Finset ι) {x : ℕ} {P : WittCoordinatePolynomial K dep}
    (h : P ∈ (weightFiltration K fun v => -(Membership.digitWeight p n T v : ℤ)).F (-(x : ℤ))) :
    P ∈ weightAtLeast p dep K (indicatorWeight T) (x * ((p : ℝ) / (p : ℝ) ^ n)) :=
  mem_weightAtLeast_iff.2 fun b hb => by
    have hb' := mem_weightFiltration.1 h b hb
    rw [weight_neg_cast, neg_le_neg_iff] at hb'
    rw [normalized_weight hn]
    gcongr
    exact_mod_cast hb'

end degrees

section VariableBounds
variable (p : ℕ) [Fact p.Prime] {τ : Type} {dep : τ → ℕ} {n : ℕ}

private theorem coeff_retained (l : τ) {j : ℕ} (hj : j < dep l) :
    (wittVariables p dep (PrimeFieldClosure p) l).coeff j = X (⟨(l, j), hj⟩ : WittCoordIdx dep) := by
  simp [wittVariables, hj]
  rfl

private theorem coeff_discarded (l : τ) {j : ℕ} (hj : dep l ≤ j) :
    (wittVariables p dep (PrimeFieldClosure p) l).coeff j = 0 := by
  simp [wittVariables, not_lt.2 hj]

variable [DecidableEq τ]

private theorem translatedFiltration_mono (T : Finset τ) (y : WittFamily p τ (PrimeFieldClosure p)) :
    Monotone (translatedFiltration dep (PrimeFieldClosure p) n T y).F :=
  fun _ _ h _ hP => AddSubgroup.mem_comap.2 (weightFiltration_mono _ h (AddSubgroup.mem_comap.1 hP))

private theorem translatedFiltration_zero (T : Finset τ) (y : WittFamily p τ (PrimeFieldClosure p))
    (P : WittCoordinatePolynomial (PrimeFieldClosure p) dep) : P ∈ (translatedFiltration dep (PrimeFieldClosure p) n T y).F 0 :=
  AddSubgroup.mem_comap.2 (negative_filtration_zero _ _)

variable [Fintype τ]

private theorem variable_upper_bound (l : τ) (hl : dep l = n) (m : ℕ) :
    DegreeBound (Membership.digitFiltration p dep (PrimeFieldClosure p) n Finset.univ) 1 m (wittVariables p dep (PrimeFieldClosure p) l) := by
  simpa [hl] using Membership.variableWeight (p := p) (K := PrimeFieldClosure p) (dep := dep) (n := n) .univ l m

private theorem variable_lower_bound (l : τ) (hl : dep l = n) (m : ℕ) :
    DegreeBound (weightFiltration (PrimeFieldClosure p) fun v : WittCoordIdx dep => -(Membership.digitWeight p n Finset.univ v : ℤ)) (-1) m
      (wittVariables p dep (PrimeFieldClosure p) l) := by
  intro j _
  by_cases hj : j < dep l
  · rw [coeff_retained p l hj, show -1 * (p : ℤ) ^ j = -(Membership.digitWeight p n .univ ⟨(l, j), hj⟩ : ℤ) by
      simp [Membership.digitWeight, hl]]
    exact variable_mem _ _
  · rw [coeff_discarded p l (not_lt.1 hj)]; exact zero_mem _

end VariableBounds

section split
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] {n s : ℕ}
  (p : ℕ) [Fact p.Prime]

variable (κ n) in
def splitDepth : Bool × κ → ℕ := fun _ => n

variable (κ) in
def relationSide : Finset (Bool × κ) := Finset.univ.filter fun side => side.1 = false

variable (κ) in
def errorSide : Finset (Bool × κ) := Finset.univ.filter fun side => side.1 = true

variable (φ n s) in
def splitSubstitution (ρ : κ → MvPolynomial ι ℤ) :
    WittFamily p (Bool × κ) (WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s)) := fun side =>
  if side.1 then aeval (fun m => wittVariables p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (.inl m)) (ρ side.2) -
      wittVariables p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (.inr (.inl side.2))
  else wittVariables p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (.inr (.inl side.2))

-- At the origin only the Y digits need a positive lower bound.
private theorem relation_digit_bound (ρ : κ → MvPolynomial ι ℤ)
    (v : WittCoordIdx (splitDepth κ n)) :
    (splitSubstitution φ n s p ρ v.1.1).coeff v.1.2 ∈
      (weightFiltration (PrimeFieldClosure p) fun w : WittCoordIdx (slotDepth ι κ φ n s) =>
        -(Membership.digitWeight p n (baseSlots (ι := ι) (φ := φ) (s := s) κ) w : ℤ)).F
        (-(Membership.digitWeight p n (relationSide κ) v : ℤ)) := by
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · have hj' : j < slotDepth ι κ φ n s (.inr (.inl c)) := hj
    have hw : (Membership.digitWeight p n (relationSide κ) ⟨((false, c), j), hj⟩ : ℤ) =
        Membership.digitWeight p n (baseSlots (ι := ι) (φ := φ) (s := s) κ) ⟨(.inr (.inl c), j), hj'⟩ := by
      have h1 : (false, c) ∈ relationSide κ := by simp [relationSide]
      have h2 : (.inr (.inl c) : Slot ι κ φ s) ∈ baseSlots κ := by simp [baseSlots]
      simp only [Membership.digitWeight, h1, h2, ↓reduceIte]
      rfl
    rw [hw, show (splitSubstitution φ n s p ρ (false, c)).coeff j = X ⟨(.inr (.inl c), j), hj'⟩ from
      coeff_retained p _ hj']
    exact variable_mem _ _
  · rw [show (Membership.digitWeight p n (relationSide κ) ⟨((true, c), j), hj⟩ : ℤ) = 0 by simp [Membership.digitWeight, relationSide]]
    exact negative_filtration_zero _ _

-- At a grid point the error digits carry the vanishing estimate instead.
private theorem error_digit_bound (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (fullGrid ι n s k + 1)) (v : WittCoordIdx (splitDepth κ n)) :
    (splitSubstitution φ n s p ρ v.1.1).coeff v.1.2 ∈
      (translatedFiltration (slotDepth ι κ φ n s) (PrimeFieldClosure p) n (activeSlots κ i)
        (integerWittPoint p _ (expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))).F
        (-(Membership.digitWeight p n (errorSide κ) v : ℤ)) := by
  let y := integerWittPoint p (PrimeFieldClosure p) (expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g))))
  obtain ⟨⟨⟨b, c⟩, j⟩, hj⟩ := v
  cases b
  · rw [show (Membership.digitWeight p n (errorSide κ) ⟨((false, c), j), hj⟩ : ℤ) = 0 by simp [Membership.digitWeight, errorSide]]
    exact translatedFiltration_zero p _ _ _
  let centre := mapFamily (C : PrimeFieldClosure p →+* WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s)) y
  have hU : ∀ l ∈ activeSlots κ i, slotDepth ι κ φ n s l = n →
      DegreeBound (translatedFiltration (slotDepth ι κ φ n s) (PrimeFieldClosure p) n (activeSlots κ i) y) (-1) (n - 1)
        (wittVariables p (slotDepth ι κ φ n s) (PrimeFieldClosure p) l - centre l) := fun l hl hd => by
    exact (centered_variable_bound (p := p) (K := PrimeFieldClosure p) (dep := slotDepth ι κ φ n s) (n := n)
      (activeSlots κ i) y l (m := n - 1) (by rw [hd]; omega)).congr (by simp [hl, hd])
  have hcentre : ∀ l, centre l = ((expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l : ℤ) :
      WittVector p _) := fun l => map_intCast (WittVector.map _) _
  -- Expanded points are on the graph of ρ by definition.
  have hrelation : aeval (fun m => centre (.inl m)) (ρ c) = centre (.inr (.inl c)) := by
    rw [show (fun m => centre (.inl m)) = integerWittPoint p _ fun m =>
      expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) (.inl m) from
      funext fun m => hcentre (.inl m), eval_integerWittPoint, hcentre]
    rfl
  have hsub := degreeBound_aeval_difference (translatedFiltration_mono p (activeSlots κ i) y)
    (by norm_num : (-1 : ℤ) ≤ 0) (c := fun m => centre (.inl m))
    (u := fun m => wittVariables p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (.inl m))
    (fun m => by rw [hcentre]; exact Membership.intCast_degreeBound _)
    (fun m => hU (.inl m) (by simp [activeSlots]) rfl) (ρ c)
  have he : splitSubstitution φ n s p ρ (true, c) = (aeval (fun m => wittVariables p (slotDepth ι κ φ n s)
      (PrimeFieldClosure p) (.inl m)) (ρ c) - aeval (fun m => centre (.inl m)) (ρ c)) +
      -(wittVariables p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (.inr (.inl c)) - centre (.inr (.inl c))) := by
    rw [hrelation]; simp only [splitSubstitution, ↓reduceIte]; ring
  rw [show -(Membership.digitWeight p n (errorSide κ) ⟨((true, c), j), hj⟩ : ℤ) = -1 * (p : ℤ) ^ j by
    simp [Membership.digitWeight, errorSide, splitDepth], he]
  exact (hsub.add (hU _ (by simp [activeSlots]) rfl).neg) j (by have : j < n := hj; omega)

variable (κ n) in
def pairSum : WittFamily p κ (WittCoordinatePolynomial (PrimeFieldClosure p) (splitDepth κ n)) := fun c =>
  wittVariables p (splitDepth κ n) (PrimeFieldClosure p) (false, c) +
    wittVariables p (splitDepth κ n) (PrimeFieldClosure p) (true, c)

-- Apply both signs of the digit filtration to get equality.
theorem pairSum_preserves_weight (B : WittMultiIndex (fun _ : κ => n)) (a : WittMultiIndex (splitDepth κ n))
    (ha : a ∈ (evalWitt (PrimeFieldClosure p) (fun _ : κ => n) (pairSum κ n p) (monomial B 1)).support) :
    Finsupp.weight (Membership.digitWeight p n (.univ : Finset (Bool × κ))) a =
      Finsupp.weight (Membership.digitWeight p n (.univ : Finset κ)) B := by
  apply le_antisymm
  · have h := evaluate_monomial (Membership.digitFiltration p (splitDepth κ n) (PrimeFieldClosure p) n .univ)
      (constant_mem _) (fun v => (Membership.digitWeight p n .univ v : ℤ)) (pairSum κ n p) (fun v => by
        rw [show (Membership.digitWeight p n .univ v : ℤ) = 1 * (p : ℤ) ^ v.1.2 by simp [Membership.digitWeight]]
        exact ((variable_upper_bound p (dep := splitDepth κ n) (false, v.1.1) rfl v.1.2).add
          (variable_upper_bound p (dep := splitDepth κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := mem_weightFiltration.1 h a ha
    rw [weight_cast, weight_cast] at h2
    exact_mod_cast h2
  · have h := evaluate_monomial
      (weightFiltration (PrimeFieldClosure p) fun v : WittCoordIdx (splitDepth κ n) => -(Membership.digitWeight p n .univ v : ℤ))
      (constant_mem _) (fun v => -(Membership.digitWeight p n .univ v : ℤ)) (pairSum κ n p) (fun v => by
        rw [show -(Membership.digitWeight p n .univ v : ℤ) = -1 * (p : ℤ) ^ v.1.2 by simp [Membership.digitWeight]]
        exact ((variable_lower_bound p (dep := splitDepth κ n) (false, v.1.1) rfl v.1.2).add
          (variable_lower_bound p (dep := splitDepth κ n) (true, v.1.1) rfl v.1.2)) v.1.2 le_rfl) B
    have h2 := mem_weightFiltration.1 h a ha
    rw [weight_neg_cast, weight_neg_cast, neg_le_neg_iff] at h2
    exact_mod_cast h2

-- Substituting the two halves into their Witt sum recovers ρ(X).
omit [Fintype ι] [Fintype κ] [Fintype φ] [DecidableEq κ] in
theorem recombine_relations (ρ : κ → MvPolynomial ι ℤ) (B : WittMultiIndex (fun _ : κ => n)) :
    evalWitt (PrimeFieldClosure p) (splitDepth κ n) (splitSubstitution φ n s p ρ)
        (evalWitt (PrimeFieldClosure p) (fun _ : κ => n) (pairSum κ n p) (monomial B 1)) =
      embedPolynomial (κ := κ) (φ := φ) (s := s) p n (evalWitt (PrimeFieldClosure p) (fun _ : κ => n)
        (fun c => aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ c)) (monomial B 1)) := by
  simp only [evalWitt]
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.comp_aeval_apply]
  refine congrArg (fun f => aeval f (monomial B 1)) (funext fun v => ?_)
  obtain ⟨⟨c, j⟩, hj⟩ := v
  have hj' : j < n := hj
  let σ : WittCoordinatePolynomial (PrimeFieldClosure p) (splitDepth κ n) →+* WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s) :=
    (evalWitt (PrimeFieldClosure p) (splitDepth κ n) (splitSubstitution φ n s p ρ)).toRingHom
  let ε : WittCoordinatePolynomial (PrimeFieldClosure p) (fun _ : ι => n) →+* WittCoordinatePolynomial (PrimeFieldClosure p) (slotDepth ι κ φ n s) :=
    (embedPolynomial (κ := κ) (φ := φ) (s := s) p n).toRingHom
  have hε : ∀ m, WittVector.map ε (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p) m) =
      wittVariables p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (.inl m) := fun m => by
    refine WittVector.ext fun j => ?_
    by_cases hjm : j < n
    · rw [WittVector.map_coeff, coeff_retained p (dep := fun _ : ι => n) m hjm,
        coeff_retained p (dep := slotDepth ι κ φ n s) (.inl m) hjm]
      exact rename_X _ _
    · simp [wittVariables, hjm, ε, embedPolynomial, slotDepth]
  have hrecombine : WittVector.truncate n (WittVector.map σ (pairSum κ n p c)) =
      WittVector.truncate n
        (WittVector.map ε (aeval (wittVariables p (fun _ : ι => n) (PrimeFieldClosure p)) (ρ c))) := by
    have hb : ∀ b : Bool, WittVector.truncate n
        (WittVector.map σ (wittVariables p (splitDepth κ n) (PrimeFieldClosure p) (b, c))) =
        WittVector.truncate n (splitSubstitution φ n s p ρ (b, c)) := fun b =>
      truncate_eval_variables (dep := splitDepth κ n) (splitSubstitution φ n s p ρ) (b, c)
    rw [map_integer_aeval, funext hε, pairSum, map_add, map_add, hb, hb, ← map_add]
    congr 1
    simp [splitSubstitution]
  have h := congrArg (TruncatedWittVector.coeff ⟨j, hj'⟩) hrecombine
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    WittVector.map_coeff] at h

-- The substitution costs at most a factor of k in total weight.
theorem split_upper_bound (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k)
    (ρ : κ → MvPolynomial ι ℤ) (hρ : ∀ c, (ρ c).totalDegree ≤ k) (a : WittMultiIndex (splitDepth κ n)) :
    evalWitt (PrimeFieldClosure p) (splitDepth κ n) (splitSubstitution φ n s p ρ) (monomial a 1) ∈
      weightAtMost p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (indicatorWeight .univ) (k * indexWeight p (indicatorWeight .univ) a) := by
  have hm : Monotone (Membership.digitFiltration p (slotDepth ι κ φ n s) (PrimeFieldClosure p) n .univ).F :=
    weightFiltration_mono _
  have hw : ∀ l : Slot ι κ φ s, slotDepth ι κ φ n s l = n → ∀ m, DegreeBound
      (Membership.digitFiltration p _ (PrimeFieldClosure p) n .univ) 1 m (wittVariables p _ (PrimeFieldClosure p) l) :=
    fun l hl m => variable_upper_bound p l hl m
  have hsplit : ∀ side m, DegreeBound (Membership.digitFiltration p _ (PrimeFieldClosure p) n .univ) k m
      (splitSubstitution φ n s p ρ side) := fun ⟨b, c⟩ m => by
    have hy := (hw (.inr (.inl c)) rfl m).mono hm (by exact_mod_cast hk : (1 : ℤ) ≤ k)
    cases b
    · exact hy
    · have hr := Membership.weight_of_totalDegree hm zero_le_one (fun l => hw (.inl l) rfl m) (hρ c)
      change DegreeBound _ _ _ (_ - _)
      rw [sub_eq_add_neg]
      exact (hr.congr (by ring)).add hy.neg
  have h := evaluate_monomial (Membership.digitFiltration p (slotDepth ι κ φ n s) (PrimeFieldClosure p) n .univ)
    (constant_mem _)
    (fun v => (k : ℤ) * (Membership.digitWeight p n .univ v : ℤ)) (splitSubstitution φ n s p ρ) (fun v => by
      rw [show (k : ℤ) * (Membership.digitWeight p n .univ v : ℤ) = k * (p : ℤ) ^ v.1.2 by simp [Membership.digitWeight, splitDepth]]
      exact hsplit v.1.1 v.1.2 v.1.2 le_rfl) a
  rw [weight_mul_cast] at h
  refine mem_weightAtMost_iff.2 fun b hb => ?_
  have h2 := mem_weightFiltration.1 h b hb
  rw [weight_cast] at h2
  rw [normalized_weight (depth_le hn), normalized_weight (dep := splitDepth κ n) (fun _ => le_rfl),
    ← mul_assoc]
  gcongr
  exact_mod_cast h2

theorem relation_lower_bound (hn : 0 < n) (ρ : κ → MvPolynomial ι ℤ)
    (a : WittMultiIndex (splitDepth κ n)) :
    evalWitt (PrimeFieldClosure p) (splitDepth κ n) (splitSubstitution φ n s p ρ) (monomial a 1) ∈
      weightAtLeast p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (indicatorWeight (baseSlots κ))
        (indexWeight p (indicatorWeight (relationSide κ)) a) := by
  have h := evaluate_monomial (K := PrimeFieldClosure p) _
    (constant_mem _)
    _ (splitSubstitution φ n s p ρ) (relation_digit_bound p ρ) a
  rw [weight_neg_cast] at h
  rw [normalized_weight (dep := splitDepth κ n) (fun _ => le_rfl)]
  exact lower_of_negative_filtration (depth_le hn) _ h

theorem error_lower_bound (hn : 0 < n) {k : ℕ} (z : ι → ℤ)
    (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (fullGrid ι n s k + 1)) (a : WittMultiIndex (splitDepth κ n)) :
    translateWitt (slotDepth ι κ φ n s) (PrimeFieldClosure p)
             (integerWittPoint p _ (expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
             (evalWitt (PrimeFieldClosure p) (splitDepth κ n) (splitSubstitution φ n s p ρ) (monomial a 1)) ∈
      weightAtLeast p (slotDepth ι κ φ n s) (PrimeFieldClosure p) (indicatorWeight (activeSlots κ i))
        (indexWeight p (indicatorWeight (errorSide κ)) a) := by
  have h := evaluate_monomial (K := PrimeFieldClosure p) _ (fun _ => translatedFiltration_zero p _ _ _) _
    (splitSubstitution φ n s p ρ)
    (error_digit_bound p hn z ρ u i g) a
  rw [weight_neg_cast] at h
  rw [normalized_weight (dep := splitDepth κ n) (fun _ => le_rfl)]
  exact lower_of_negative_filtration (depth_le hn) _ (AddSubgroup.mem_comap.1 h)

end split

-- For the join in lines 309–319 use mem_join_of_forall from the copy argument.
-- Project 11 · P.M73078 · lines 321–401
theorem split_support {τ K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (σ : MvPolynomial τ K →ₐ[K] S) (G : MvPolynomial τ K) (A : S) (P : (τ →₀ ℕ) → Prop)
    [DecidablePred P] :
    σ G * A = ∑ a ∈ G.support.filter (fun a => ¬ P a), G.coeff a • σ (monomial a 1) * A +
      ∑ a ∈ G.support.filter P, G.coeff a • σ (monomial a 1) * A := by
  rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one]

theorem relation_transfer : RelationTransfer fullTests := by
  intro hmono ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A weightA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (Slot ι κ φ s)) l, 0 ≤ indicatorWeight T l := fun T l => by
    unfold indicatorWeight; split_ifs <;> norm_num
  have htrunc_cong : ∀ v l, expandedPoint (s := s) (k := k) n z ρ u v l ≡ y' v l
      [ZMOD (p : ℤ) ^ slotDepth ι κ φ n s l] := fun v l =>
    (hcong v l).symm.of_dvd (pow_dvd_pow _ (depth_le hn l))
  rw [← recombine_relations p ρ B,
    split_support _ _ A (fun a => slack k s * N < indexWeight p (indicatorWeight (relationSide κ)) a)]
  set G := evalWitt (PrimeFieldClosure p) (fun _ : κ => n) (pairSum κ n p) (monomial B 1)
  set σ := evalWitt (PrimeFieldClosure p) (splitDepth κ n) (splitSubstitution φ n s p ρ)
  have hdegree : ∀ a ∈ G.support, indexWeight p (indicatorWeight .univ) a = indexWeight p 1 B := fun a ha => by
    rw [show (1 : κ → ℝ) = indicatorWeight .univ from funext fun l => by simp [indicatorWeight],
      normalized_weight (dep := splitDepth κ n) (fun _ => le_rfl),
      normalized_weight (dep := fun _ : κ => n) (fun _ => le_rfl),
      pairSum_preserves_weight p B a ha]
  -- Every subsum stays below the ambient truncation N.
  have htruncated : ∀ S ⊆ G.support, ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈
      truncatedSpace p (slotDepth ι κ φ n s) (PrimeFieldClosure p) N := fun S hS =>
    Submodule.sum_mem _ fun a ha => by
      have h1 := split_upper_bound (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdegree a (hS ha), show (indicatorWeight .univ : Slot ι κ φ s → ℝ) = 1 from
        funext fun l => by simp [indicatorWeight]] at h1
      have h2 := Membership.mul_mem_weightAtMost (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact mem_weightBelow_iff.2 fun b hb => (mem_weightAtMost_iff.1 h2 b hb).trans_lt hBN
  -- Terms with Y-weight strictly above slack · N pass the base test.
  have hY : ∑ a ∈ G.support.filter (fun a => slack k s * N < indexWeight p (indicatorWeight (relationSide κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (slotDepth ι κ φ n s) (PrimeFieldClosure p) (integerWittPoint p _ (y' (.inl ())))
          (indicatorWeight (baseSlots κ)) (slack k s * N) := by
    refine hmono p _ (expandedPoint (s := s) (k := k) n z ρ u (.inl ())) _ _ _ _
      (fun l _ => htrunc_cong _ l) subset_rfl ?_
    rw [show integerWittPoint p (PrimeFieldClosure p) (expandedPoint (s := s) (k := k) n z ρ u (.inl ())) = 0 from
      funext fun l => by simp [integerWittPoint, expandedPoint], translatedWeightAbove_zero]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 : σ (monomial a 1) ∈ weightAbove p (slotDepth ι κ φ n s) (PrimeFieldClosure p)
        (indicatorWeight (baseSlots κ)) (slack k s * N) :=
      mem_weightAbove_iff.2 fun b hb => (Finset.mem_filter.1 ha).2.trans_le
        (mem_weightAtLeast_iff.1 (relation_lower_bound (φ := φ) (s := s) p hn ρ a) b hb)
    have h2 := mul_mem_weightAbove h1 (mem_weightAtLeast_iff.2 fun b _ => indexWeight_nonneg (hω _) b : A ∈ weightAtLeast p _ _ _ 0)
    rw [add_zero] at h2
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h2
  -- On the complementary side the error has weight strictly above 2 · slack · N.
  have hgrid : ∀ g : ι → Fin (fullGrid ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ slack k s * N < indexWeight p (indicatorWeight (relationSide κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        translatedWeightAbove (slotDepth ι κ φ n s) (PrimeFieldClosure p) (integerWittPoint p _ (y' (.inr (.inr (i, g)))))
          (indicatorWeight (activeSlots κ i)) (2 * slack k s * N) := fun g => by
    refine hmono p _ (expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) _ _ _ _
      (fun l _ => htrunc_cong _ l) subset_rfl (Submodule.sum_mem _ fun a ha => ?_)
    obtain ⟨hsupport, hsmall⟩ := Finset.mem_filter.1 ha
    have hsplit : indexWeight p (indicatorWeight .univ) a =
        indexWeight p (indicatorWeight (relationSide κ)) a + indexWeight p (indicatorWeight (errorSide κ)) a := by
      rw [← indexWeight_add_indicators]; congr 1; funext ⟨b, c⟩
      cases b <;> simp [indicatorWeight, relationSide, errorSide]
    have hE : 2 * slack k s * N < indexWeight p (indicatorWeight (errorSide κ)) a := by
      have := hdegree a hsupport; have := not_lt.1 hsmall; linarith
    have h1 : σ (monomial a 1) ∈ translatedWeightAbove (slotDepth ι κ φ n s) (PrimeFieldClosure p)
        (integerWittPoint p _ (expandedPoint (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (indicatorWeight (activeSlots κ i)) (2 * slack k s * N) :=
      Submodule.mem_comap.2 (mem_weightAbove_iff.2 fun b hb =>
        hE.trans_le (mem_weightAtLeast_iff.1 (error_lower_bound p hn z ρ u i g a) b hb))
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (mul_mem_translatedWeightAbove (hω _) h1 A)
  refine ⟨add_mem (htruncated _ (Finset.filter_subset _ _)) (htruncated _ (Finset.filter_subset _ _)), ?_⟩
  change _ ∈ truncatedConstraints p (slotDepth ι κ φ n s) N y' (fullGridTest κ n i) ⊔
    truncatedConstraints p (slotDepth ι κ φ n s) N y' (baseTest κ n)
  refine Submodule.mem_sup.2
    ⟨⟨_, htruncated _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, htruncated _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  refine mem_join_of_forall _ _ (hgrid _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hgrid g

end RationalAbcReading.Preliminary
