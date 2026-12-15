/- Reading edition
Gathers box sum and flat subcone identities, an averaged norm bound for orthogonal
perturbations, and shows controlled approximation is an equivalence relation compatible
with scaling and asymptotic distance.
-/

module

public import P.PrimeCoordinates.A.ApproximateShiftOrderAndStabilizerProjection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.DigitPartitions
open MetricCone CompleteCATZeroSpace

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X] {σ : Type}

theorem finsetBoxSum_congr {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : coneSum s u = coneSum s v := by
  rw [coneSum, coneSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem finsetBoxSum_pair [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : coneSum {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [coneSum, e, box_comm (u b)]

theorem finsetBoxSum_split_pair (u : Fin 2 → X) : coneSum Finset.univ u = u 0 ⊞₂ u 1 :=
  finsetBoxSum_pair (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem finsetBoxSum_eq_zero {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : coneSum s u = 0 :=
  IsBoxCone.coneSum (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem finsetBoxSum_eq_single {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    coneSum s u = u a := by
  classical
  have flat : FlatSubcone (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, MetricCone.zero_smul2 _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (smul_box_smul_same _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [smul_box_smul_same, inner_smul_right2, inner_smul_right2, inner_smul_right2, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, finset_box_sum_insert_of_flat flat (Finset.notMem_erase a s),
    finsetBoxSum_eq_zero fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), box_zero]
  intro i hi
  rcases eq_or_ne i a with rfl | hNonzero
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) hNonzero]; exact flat.zero

theorem FlatSubcone.box_box_comm {𝒦 : Set X} (h : FlatSubcone 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.box_assoc2 ha hb (h.box _ hc _ hd), ← h.box_assoc2 hb hc hd, box_comm b c, h.box_assoc2 hc hb hd,
    ← h.box_assoc2 ha hc (h.box _ hb _ hd)]

theorem finsetBoxSum_box {𝒦 : Set X} (h : FlatSubcone 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hWitness : ∀ i ∈ s, v i ∈ 𝒦) : coneSum s u ⊞₂ coneSum s v = coneSum s fun i => u i ⊞₂ v i := by
  classical
  have cone : IsBoxCone 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [coneSum]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hWitness i (Finset.mem_insert_of_mem hi)
    rw [finset_box_sum_insert_of_flat h ha hu, finset_box_sum_insert_of_flat h ha hWitness, finset_box_sum_insert_of_flat h ha fun i hi => h.box _ (hu i hi) _ (hWitness i hi),
      ← ih hu' hv', FlatSubcone.box_box_comm h (hu a (by simp)) (cone.coneSum hu') (hWitness a (by simp)) (cone.coneSum hv')]

theorem gram_box_self_right (ξ x : X) : pairing2 ξ (x ⊞₂ ξ) = pairing2 ξ x + norm2 ξ ^ 2 := by
  have h₁ := dist_self_box x ξ
  have h₂ := dist_self_box ξ x
  rw [box_comm ξ x] at h₂
  rw [pairing2, h₂, normOf_box_sq, inner_comm x]
  ring

theorem gram_box_zero_of_cancel {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : pairing2 x n = 0 ∧ pairing2 x n' = 0) (hy : pairing2 y n = 0 ∧ pairing2 y n' = 0) :
    pairing2 (x ⊞₂ y) n = 0 ∧ pairing2 (x ⊞₂ y) n' = 0 := by
  have h₁ := inner_box_left_of_compatible n x y
  have h₂ := inner_box_left_of_compatible n' x y
  have h₃ := inner_add_nonpos_of_box_eq_zero h (x ⊞₂ y)
  simp only [inner_comm n, inner_comm n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem norm_average_le (u : ℕ → X) (N : ℕ) : (N + 1) * norm2 (prefixBarycenter u N) ≤ norm2 (boxSum u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (inner_barycenter_bounds (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, pairing2 (u i) (prefixBarycenter u N) = norm2 (prefixBarycenter u N) ^ 2 at h₁
  simp only [inner_comm _ (prefixBarycenter u N)] at h₁
  have h₂ := (sum_inner_le_inner_sum (prefixBarycenter u N) u (N + 1)).trans (le_abs_self _ |>.trans (abs_inner_le_norm_mul_norm _ _))
  rcases (normOf_nonneg (prefixBarycenter u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact normOf_nonneg _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), pairing2 (prefixBarycenter u N) (u i) = (N + 1) * norm2 (prefixBarycenter u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem average_box_norm_bound {ξ : X} {P N : ℕ → X} (of_equiv2 : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, pairing2 ξ (N i) = 0 ∧ pairing2 ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → pairing2 (N i') (N i) = 0 ∧ pairing2 (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, norm2 (N i) ^ 2 = C)
    (n : ℕ) : norm2 (prefixBarycenter (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ norm2 ξ ^ 2 + C / (n + 1) ∧
      dist (prefixBarycenter (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, pairing2 x (N i) = 0 ∧ pairing2 x (P i) = 0 → MetricCone.Orthogonal2 (N i) (P i) x := fun hx => by
    rw [MetricCone.Orthogonal2, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, pairing2 (boxSum (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      pairing2 (boxSum (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ pairing2 ξ (boxSum (fun i => ξ ⊞₂ N i) m) = m * norm2 ξ ^ 2 ∧
      norm2 (boxSum (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * norm2 ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [boxSum]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := gram_box_zero_of_cancel (of_equiv2 m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => gram_box_zero_of_cancel (of_equiv2 i) (i₁ i (by omega)) (gram_box_zero_of_cancel (of_equiv2 i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [boxSum, ← MetricCone.Orthogonal2.box_assoc2 (of_equiv2 m) (par (i₁ m le_rfl)) (par (hξ m)),
        MetricCone.Orthogonal2.inner_box_left_of_compatible (of_equiv2 m) (par p₁) (par (hξ m)), gram_box_self_right, normOf_box_sq, normOf_box_sq, p₁.1, (hξ m).1,
        inner_comm _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : norm2 (prefixBarycenter (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ norm2 ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (normOf_nonneg _)) (norm_average_le (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (uniform_barycenter_properties (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [inner_comm _ ξ, box_comm ξ, gram_box_self_right, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [box_comm _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [dist_sq_eq_norm_sq_sub_inner, inner_comm]; linarith⟩

theorem prefix_congr {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : prefixBarycenter u N = prefixBarycenter v N := by
  refine dist_le_zero.1 (((uniform_barycenter_properties u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : FiniteRankModel.{0} K}

theorem orthogonal_of_opposite_cancels_on_steps {a a' x : M.F} (h : Filtration2.IsOpposite a a') (hx : Filtration2.CancelsOnSteps a a' x) : MetricCone.Orthogonal2 a a' x :=
  (h.compatible_iff_inner_add_eq_zero x).1 hx
theorem is_opposite_symm {a a' : M.F} (h : Filtration2.IsOpposite a a') : Filtration2.IsOpposite a' a := (box_comm a' a).trans h
theorem flat_cancels_on_steps {a a' : M.F} (h : Filtration2.IsOpposite a a') : IsBoxCone {x | Filtration2.CancelsOnSteps a a' x} where
  zero := (h.compatible_iff_inner_add_eq_zero _).2 (compatible_zero a a')
  smul c _ hx := (h.compatible_iff_inner_add_eq_zero _).2 ((orthogonal_of_opposite_cancels_on_steps h hx).smul c)
  box _ hx _ hy := (h.compatible_iff_inner_add_eq_zero _).2 (MetricCone.Orthogonal2.box h (orthogonal_of_opposite_cancels_on_steps h hx) (orthogonal_of_opposite_cancels_on_steps h hy))

theorem controlled_refl (Ξ x : M.F) : ControlledApprox Ξ x x := controlled_approx_of_translate_eq (t := 0) rfl
theorem controlled_symm {Ξ x y : M.F} (h : ControlledApprox Ξ x y) : ControlledApprox Ξ y x := (asymptotic_dist_comm Ξ y x).trans h
theorem controlled_trans {Ξ x y z : M.F} (h : ControlledApprox Ξ x y) (h' : ControlledApprox Ξ y z) : ControlledApprox Ξ x z :=
  le_antisymm ((asymptotic_dist_triangle Ξ x y z).trans_eq (by rw [h, h', add_zero])) (asymptotic_dist_nonneg Ξ x z)
theorem controlled_smul {Ξ x y : M.F} (h : ControlledApprox Ξ x y) (c : ℝ≥0) : ControlledApprox Ξ (c • x) (c • y) := by
  rw [ControlledApprox, asymptotic_dist_smul, h, mul_zero]
theorem asymptoticDist_le_of_dist_le {Ξ x y : M.F} {targetFiltration x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • targetFiltration) (y' ⊞₂ t • targetFiltration)) :
    asymptoticDist Ξ x y ≤ asymptoticDist targetFiltration x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : EquivariantModel K} {Γ Δ Θ : Type}

theorem copySupport_on_iff {I : Finset CoordSlot} {y : W.M.F} : (SignedDigitExpansion.copySupport I).On2 y ↔ SupportedOn I y := by
  rw [SignedDigitExpansion.On2, SignedDigitExpansion.copySupport, inv_one, one_smul]
theorem copySupport_adapted_iff {I : Finset CoordSlot} {y : W.M.F} : (SignedDigitExpansion.copySupport I).IsAdapted W y ↔ StepsDisjointGenerated W I y := by
  rw [SignedDigitExpansion.IsAdapted, SignedDigitExpansion.copySupport, inv_one, one_smul]
theorem copySupport_neg (I : Finset CoordSlot) : (SignedDigitExpansion.copySupport I).neg2 W = indexElement W I := one_smul _ _
theorem expansion_union_split (g : RenamingGroup) {I J : Finset CoordSlot} (h : Disjoint I J) :
    (SignedDigitExpansion.mk g (I ∪ J)).Split2 ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem smul_eq_of_on {X : Type} [MulAction RenamingGroup X] {B : SignedDigitExpansion} {y : X} (hy : B.On2 y) {γ : RenamingGroup}
    (h₁ : ∀ ω, B.coord3 (γ.1 ω) ω) (h₂ : ∀ a b, B.cast_val_of_dvd a b → B.cast_val_of_dvd (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, hIndexJ⟩ := (B.g⁻¹ * γ * B.g).2
  have hConjRenaming : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (hIndexJ.1 ω) ⟨n.1, fun hIndexJ => n.2 (Finset.mem_sdiff.2 ⟨hIndexJ, hn⟩)⟩
    · obtain ⟨hMemJ, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : SampleDomain := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
      have e₂ := congrFun (hIndexJ.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, hMemJ⟩
      exact e₁.trans e₂
  have := hy _ _ hConjRenaming Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]
theorem orthogonal_top_neg {B : SignedDigitExpansion} {y : W.M.F} (h : B.On2 y) : MetricCone.Orthogonal2 (B.top W) (B.neg2 W) y :=
  orthogonal_of_opposite_cancels_on_steps B.of_equiv2 (SignedDigitExpansion.cancelsOnSteps_of_on h)
omit [W.IsDense] in
theorem neg_box_top2 (B : SignedDigitExpansion) : B.neg2 W ⊞₂ B.top W = 0 := is_opposite_symm B.of_equiv2

theorem gram_box_indep {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : InFixedPolar x) (hx : Invariant2 Z x)
    (hy : Invariant2 Z' y) (hu : Invariant2 Z' u) : pairing2 (x ⊞₂ y) u = pairing2 y u := by
  simpa using (indep_product_formulas h hN (x' := 0) (fun p _ => (inner_zero_left2 p).le) (by simpa using hN) hx
    (stabilizer_fixed_closed_subcone Z).1.zero hy hu).2.1

theorem asymptoticDist_box_disjoint {I J : Finset CoordSlot} (hd : Disjoint J I) {Ξ otherComponent x y : W.M.F} (hN : InFixedPolar otherComponent) (h₂ : SupportedOn J otherComponent)
    (hFiltrationRelation : SupportedOn I Ξ) (hx : SupportedOn I x) (hy : SupportedOn I y) : asymptoticDist (Ξ ⊞₂ otherComponent) x y = asymptoticDist Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (SignedDigitExpansion.copySupport J).On2 (t • otherComponent) := copySupport_on_iff.2 ((supported_on_closed_subcone J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, SupportedOn I z → (SignedDigitExpansion.copySupport J).IsAdapted W z := fun hz => copySupport_adapted_iff.2 (hz.agreeOff hd)
  have hSmulMem := (supported_on_closed_subcone I).1.smul t _ hFiltrationRelation
  have e : ∀ {z : W.M.F}, SupportedOn I z → z ⊞₂ t • (Ξ ⊞₂ otherComponent) = t • otherComponent ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [box_comm z (t • Ξ), (dist_box_and_assoc_of_adapted (hN.smul t) on (off hSmulMem) (off hz)).2, smul_box, box_comm (t • Ξ), box_comm z]
  rw [e hx, e hy]
  exact (dist_box_and_assoc_of_adapted (hN.smul t) on (off ((supported_on_closed_subcone I).1.box _ hx _ hSmulMem))
    (off ((supported_on_closed_subcone I).1.box _ hy _ hSmulMem))).1
end Model

end AuxiliaryTheory.PrimeCoordinates.DigitPartitions
