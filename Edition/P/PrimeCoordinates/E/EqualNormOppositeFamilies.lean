/- Reading edition
Studies finite families of pairwise opposite filtrations with a common norm, bounding the
norm of their projective limit and characterizing the extremal case via sharp degree
witnesses.
-/

module

public import P.PrimeCoordinates.E.EquivariantFiltrationMorphisms
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimitPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → TriBits M} {n n' : ℝ} {w w' : FrobeniusProjectiveFiltration p M}

structure EqualNormOppositeFamily (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (n : ℝ) : Prop where
  of_equiv2 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → Filtration2.IsOpposite (z a) (z b)
  norm : ∀ a ∈ N, norm2 (z a) = n
omit [Infinite K] in
theorem EqualNormOppositeFamily.mono (h : EqualNormOppositeFamily N z n) (hT : T ⊆ N) : EqualNormOppositeFamily T z n :=
  ⟨fun a ha b hb hab => h.of_equiv2 a (hT ha) b (hT hb) hab, fun a ha => h.norm a (hT ha)⟩

omit [Infinite K] in
private theorem norm_nonneg_of_nonempty (h : EqualNormOppositeFamily N z n) (hN : N.Nonempty) : 0 ≤ n := by
  obtain ⟨a, ha⟩ := hN
  exact h.norm a ha ▸ normOf_nonneg _

private theorem filtrationScore_eq_sum_sub_degree (ξ : FrobeniusProjectiveFiltration p M) : ProjectiveFiltration.filtrationScore N z ξ = ∑ v ∈ N, ProjectiveFiltration.localPairing v (z v) ξ - ξ.degree4 := rfl

theorem localPairing_add_le_degree {a b : OnePoint K} (hab : a ≠ b) {x y : TriBits M} (h : Filtration2.IsOpposite x y)
    {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) : ProjectiveFiltration.localPairing a x ξ + ProjectiveFiltration.localPairing b y ξ ≤ ξ.degree4 := by
  have key := local_pairing_pair_sub_degree_le_gram p hab x y hξ
  have h0 : ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) (0 : TriBits M) = 0 := by
    rw [← normOf_eq_zero, ← ProjectiveFiltration.normFromZero_genericFiber _ OnePoint.infty, ProjectiveFiltration.genericFiber_constantLift, normOf_zero]
  rw [show x ⊞₂ y = 0 from h, h0, inner_zero_right2] at key
  linarith

theorem localPairing_le_mul_norm (s : OnePoint K) (x : TriBits M) (ξ : FrobeniusProjectiveFiltration p M) : ProjectiveFiltration.localPairing s x ξ ≤ norm2 x * norm2 ξ :=
  (ProjectiveFiltration.local_pairing_le_fiber_gram ξ s x).trans <| (le_abs_self _).trans <|
    (abs_inner_le_norm_mul_norm x (ξ.eval2 s)).trans_eq (by rw [ProjectiveFiltration.normFromZero_genericFiber])

theorem degree_smul2 (a : ℝ≥0) (ξ : FrobeniusProjectiveFiltration p M) : ProjectiveFiltration.degree4 (a • ξ) = a * ξ.degree4 := by
  unfold ProjectiveFiltration.degree4
  rw [ProjectiveFiltration.extended_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal]

private theorem EqualNormOppositeFamily.local_pairing_le_mul_norm (h : EqualNormOppositeFamily N z n) {v} (hWitness : v ∈ N) (ξ : FrobeniusProjectiveFiltration p M) :
    ProjectiveFiltration.localPairing v (z v) ξ ≤ n * norm2 ξ := h.norm v hWitness ▸ localPairing_le_mul_norm v (z v) ξ

open Classical in
private theorem EqualNormOppositeFamily.projective_limit_sq_add_deficits_le (h : EqualNormOppositeFamily N z n) {a b} (ha : a ∈ N) (hb : b ∈ N) (hab : a ≠ b) :
    norm2 (projectiveLimit p N z) ^ 2 + ∑ v ∈ (N.erase a).erase b, (n * norm2 (projectiveLimit p N z) -
      ProjectiveFiltration.localPairing v (z v) (projectiveLimit p N z)) ≤ (N.card - 2) * n * norm2 (projectiveLimit p N z) ∧
    ∀ v ∈ (N.erase a).erase b, 0 ≤ n * norm2 (projectiveLimit p N z) - ProjectiveFiltration.localPairing v (z v) (projectiveLimit p N z) := by
  have H := projective_limit_condition p N z
  have hb' : b ∈ N.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  have h1 := Finset.add_sum_erase N (fun v => ProjectiveFiltration.localPairing v (z v) (projectiveLimit p N z)) ha
  have h2 := Finset.add_sum_erase (N.erase a) (fun v => ProjectiveFiltration.localPairing v (z v) (projectiveLimit p N z)) hb'
  have h3 := localPairing_add_le_degree hab (h.of_equiv2 a ha b hb hab) H.fin
  have heq := H.eq
  refine ⟨?_, fun v hWitness => sub_nonneg.2 (h.local_pairing_le_mul_norm (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase hWitness)) _)⟩
  rw [filtrationScore_eq_sum_sub_degree] at heq
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hb',
    Finset.card_erase_of_mem ha]
  push_cast [Nat.sub_sub, Nat.cast_sub (Finset.one_lt_card.2 ⟨a, ha, b, hb, hab⟩)]
  linarith

theorem EqualNormOppositeFamily.norm_from_zero_projective_limit_le (h : EqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) :
    norm2 (projectiveLimit p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  have hn := norm_nonneg_of_nonempty h ⟨a, ha⟩
  have := h.projective_limit_sq_add_deficits_le ha hb hab
  have := Finset.sum_nonneg this.2
  have hk : (2 : ℝ) ≤ N.card := by exact_mod_cast h2
  by_contra! hc
  nlinarith [mul_lt_mul_of_pos_right hc (lt_of_le_of_lt (mul_nonneg (by linarith) hn) hc)]

structure SharpDegreeWitness (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (n : ℝ) (w : FrobeniusProjectiveFiltration p M) :
    Prop where
  fin : w.HasFiniteDegree2
  norm : norm2 w = n
  con : ∀ v ∈ N, ProjectiveFiltration.localPairing v (z v) w = n ^ 2
  dg : w.degree4 = 2 * n ^ 2
theorem SharpDegreeWitness.mono (h : SharpDegreeWitness N z n w) (hT : T ⊆ N) : SharpDegreeWitness T z n w :=
  ⟨h.fin, h.norm, fun v hWitness => h.con v (hT hWitness), h.dg⟩

theorem SharpDegreeWitness.indexWeight (h : SharpDegreeWitness N z n w) : ProjectiveFiltration.filtrationScore N z w = (N.card - 2) * n ^ 2 := by
  rw [filtrationScore_eq_sum_sub_degree, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring

theorem SharpDegreeWitness.eval2 (h : SharpDegreeWitness N z n w) {v} (hWitness : v ∈ N) (hn : norm2 (z v) = n) :
    w.eval2 v = z v := by
  have h1 : n ^ 2 ≤ pairing2 (z v) (w.eval2 v) := h.con v hWitness ▸ ProjectiveFiltration.local_pairing_le_fiber_gram w v (z v)
  have hd := dist_sq_eq_norm_sq_sub_inner (w.eval2 v) (z v)
  rw [ProjectiveFiltration.normFromZero_genericFiber, h.norm, hn, inner_comm] at hd
  exact dist_le_zero.1 (by nlinarith)

private theorem natCast_sub_two_eq {k : ℕ} (h2 : 2 ≤ k) : (((k - 2 : ℕ) : ℝ≥0) : ℝ) = k - 2 := by
  rw [NNReal.coe_natCast, Nat.cast_sub h2]
  norm_num

private theorem EqualNormOppositeFamily.ev_projective_limit (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : norm2 (projectiveLimit p N z) = (N.card - 2) * n) {v} (hWitness : v ∈ N) :
    ProjectiveFiltration.localPairing v (z v) (projectiveLimit p N z) = n * norm2 (projectiveLimit p N z) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ :=
    Finset.one_lt_card.1 (by rw [Finset.card_erase_of_mem hWitness]; omega : 1 < (N.erase v).card)
  have hVMemDoubleErase : v ∈ (N.erase a).erase b := Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hb).symm,
    Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase ha).symm, hWitness⟩⟩
  obtain ⟨h1, h2⟩ := h.projective_limit_sq_add_deficits_le (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb) hab
  have e : norm2 (projectiveLimit p N z) ^ 2 = (N.card - 2) * n * norm2 (projectiveLimit p N z) := by rw [hS]; ring
  have := (Finset.sum_eq_zero_iff_of_nonneg h2).1 (by linarith [Finset.sum_nonneg h2]) v hVMemDoubleErase
  linarith

theorem EqualNormOppositeFamily.exists_witness_of_norm_ge (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ norm2 (projectiveLimit p N z)) : ∃ w : FrobeniusProjectiveFiltration p M, SharpDegreeWitness N z n w := by
  have H := projective_limit_condition p N z
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  have hnorm := le_antisymm (h.norm_from_zero_projective_limit_le (by omega)) hS
  have hLimitComponentEq : (projectiveLimit p N z).degree4 = 2 * (n * norm2 (projectiveLimit p N z)) := by
    have heq := H.eq
    rw [filtrationScore_eq_sum_sub_degree, Finset.sum_congr rfl fun v hWitness => h.ev_projective_limit h3 hnorm hWitness, Finset.sum_const,
      nsmul_eq_mul, hnorm] at heq
    rw [hnorm]
    nlinarith
  have hc : (N.card : ℝ) - 2 ≠ 0 := by linarith
  refine ⟨((N.card - 2 : ℕ) : ℝ≥0)⁻¹ • projectiveLimit p N z, H.fin.smul _, ?_, fun v hWitness => ?_, ?_⟩
  on_goal 1 => rw [normOf_smul]
  on_goal 2 => rw [ProjectiveFiltration.local_pairing_smul_right, h.ev_projective_limit h3 hnorm hWitness]
  on_goal 3 => rw [degree_smul2, hLimitComponentEq]
  all_goals rw [hnorm, NNReal.coe_inv, natCast_sub_two_eq (by omega)]; field_simp

theorem sq_mul_le_norm_limit_sq_of_score {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) (c : ℝ≥0) {r : ℝ} (h₁ : norm2 ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ ProjectiveFiltration.filtrationScore N z ξ) : c ^ 2 * r ≤ norm2 (projectiveLimit p N z) ^ 2 := by
  have H := (projective_limit_condition p N z).twice_score_sub_norm_sq_le (hξ.smul c)
  rw [ProjectiveFiltration.filtrationScore_smul, normOf_smul] at H
  nlinarith [sq_nonneg (dist (c • ξ) (projectiveLimit p N z)), mul_le_mul_of_nonneg_left h₂ c.2,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ))]

theorem SharpDegreeWitness.limit_eq_smul_witness (hw : SharpDegreeWitness N z n w) (h : EqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) :
    projectiveLimit p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  refine ((projective_limit_condition p N z).eq_of_bound (hw.fin.smul _) ?_).symm
  rw [ProjectiveFiltration.filtrationScore_smul, normOf_smul, hw.indexWeight, hw.norm, natCast_sub_two_eq h2]
  nlinarith [pow_le_pow_left₀ (normOf_nonneg _) (h.norm_from_zero_projective_limit_le h2) 2]

theorem SharpDegreeWitness.upperRay (hw : SharpDegreeWitness N z n w) {v} (hWitness : v ∈ N) (hn : norm2 (z v) = n) (h0 : 0 < n)
    {θ : ℝ≥0} (hθ : θ ≤ 1) (η : FrobeniusProjectiveFiltration p M) :
    (1 - θ) * pairing2 w η ≤ ProjectiveFiltration.localPairing v (z v) η - ProjectiveFiltration.localPairing v (θ • z v) η := by
  have hThetaLeOne : (θ : ℝ) ≤ 1 := by exact_mod_cast hθ
  have hdist : dist (θ • z v) (z v) = (1 - θ) * n := by
    have hd := dist_sq_eq_norm_sq_sub_inner (θ • z v) (z v)
    rw [normOf_smul, hn, inner_smul_left2, inner_self, hn] at hd
    exact (pow_left_inj₀ dist_nonneg (by nlinarith [θ.2]) two_ne_zero).1 (by rw [hd]; ring)
  have hScaledValueLeThetaNSq : ProjectiveFiltration.localPairing v (θ • z v) w ≤ θ * n ^ 2 := (ProjectiveFiltration.local_pairing_le_fiber_gram w v _).trans_eq <| by
    rw [hw.eval2 hWitness hn, inner_smul_left2, inner_self, hn]
  have hScaledComparison := ProjectiveFiltration.local_pairing_difference_lower_bound (ξ := w) (η := η) (s := v) (z := θ • z v) (z' := z v) (by
    rw [hdist, hw.norm, hw.con v hWitness]
    nlinarith)
  rw [hdist, hw.norm] at hScaledComparison
  exact le_of_mul_le_mul_left (by linarith) h0

theorem SharpDegreeWitness.score_smul_le_gram (hw : SharpDegreeWitness N z n w) (h : EqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card)
    (h0 : 0 < n) {θ : ℝ≥0} (hθ : θ ≤ 1) {η : FrobeniusProjectiveFiltration p M} (hη : η.HasFiniteDegree2) :
    ProjectiveFiltration.filtrationScore N (fun v => θ • z v) η ≤ (N.card * θ - 2) * pairing2 w η := by
  have hle := (projective_limit_condition p N z).le η hη
  rw [hw.limit_eq_smul_witness h h2, inner_smul_right2, natCast_sub_two_eq h2, inner_comm] at hle
  have hsum := Finset.sum_le_sum fun v (hWitness : v ∈ N) => hw.upperRay hWitness (h.norm v hWitness) h0 hθ η
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  rw [filtrationScore_eq_sum_sub_degree] at hle ⊢
  nlinarith

theorem EqualNormOppositeFamily.norm_limit_eq_zero_at_critical_scale (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (hS : (N.card - 2) * n ≤ norm2 (projectiveLimit p N z)) {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) :
    norm2 (projectiveLimit p N fun v => θ • z v) = 0 := by
  have H := projective_limit_condition p N fun v => θ • z v
  have hScaledLimitNonpos : ProjectiveFiltration.filtrationScore N (fun v => θ • z v) (projectiveLimit p N fun v => θ • z v) ≤ 0 := by
    rcases (norm_nonneg_of_nonempty h (Finset.card_pos.1 (by omega))).lt_or_eq with hpos | hZeroTerm
    · obtain ⟨w, hw⟩ := h.exists_witness_of_norm_ge h3 hS
      have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
      have := hw.score_smul_le_gram h (by omega) hpos (θ := θ)
        (by rw [← NNReal.coe_le_coe]; push_cast; nlinarith [θ.2]) H.fin
      rwa [hθ, sub_self, zero_mul] at this
    · rw [filtrationScore_eq_sum_sub_degree, sub_nonpos]
      exact (Finset.sum_nonpos fun v hWitness => by
        simpa [normOf_smul, h.norm v hWitness, ← hZeroTerm] using
          localPairing_le_mul_norm v (θ • z v) (projectiveLimit p N fun v => θ • z v)).trans
        ENNReal.toReal_nonneg
  rw [H.eq] at hScaledLimitNonpos
  nlinarith [normOf_nonneg (projectiveLimit p N fun v => θ • z v)]

theorem SharpDegreeWitness.gram_constantLift_nonneg (hw : SharpDegreeWitness N z n w) (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    {y : TriBits M} (hy : 0 ≤ ∑ v ∈ N, pairing2 (z v) y) : 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ y) w := by
  have hle := (projective_limit_condition p N z).le (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) y) (by simp [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift])
  rw [ProjectiveFiltration.filtrationScore_constantLift, hw.limit_eq_smul_witness h (by omega), inner_smul_right2, natCast_sub_two_eq (by omega)] at hle
  have hk : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
  nlinarith

private theorem SharpDegreeWitness.score_orthogonal_box_ge (hw : SharpDegreeWitness N z n w) (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, pairing2 (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ ProjectiveFiltration.filtrationScore N (fun v => z v ⊞₂ z' v) w := by
  have hsum : ∑ v ∈ N, n ^ 2 ≤ ∑ v ∈ N, ProjectiveFiltration.localPairing v (z v ⊞₂ z' v) w :=
    Finset.sum_le_sum fun v hWitness => by
      linarith [hw.con v hWitness, ProjectiveFiltration.local_pairing_add_limit_le (ξ := w) (s := v) (z := z v) (z' := z' v),
        hw.gram_constantLift_nonneg h h3 (Finset.sum_eq_zero fun a ha => h0 a ha v hWitness).ge]
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  rw [filtrationScore_eq_sum_sub_degree, hw.dg]
  linarith

theorem SharpDegreeWitness.norm_limit_sq_orthogonal_box_ge (hw : SharpDegreeWitness N z n w) (hw' : SharpDegreeWitness N z' n' w') (h : EqualNormOppositeFamily N z n)
    (h' : EqualNormOppositeFamily N z' n') (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, pairing2 (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ norm2 (projectiveLimit p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  have hd := hw.score_orthogonal_box_ge h h3 h0
  have hd' := hw'.score_orthogonal_box_ge (z' := z) h' h3 fun a ha b hb =>
    (inner_comm _ _).trans (h0 b hb a ha)
  simp only [box_comm (z' _)] at hd'
  have hsup := ProjectiveFiltration.finiteDegree_box_and_score_le N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin
  have hip : pairing2 w w' ≤ 0 := by
    have := ProjectiveFiltration.gram_le_gram_genericFiber w w' a
    rwa [hw.eval2 ha (h.norm a ha), hw'.eval2 ha (h'.norm a ha), h0 a ha a ha] at this
  have hnorm : norm2 (w ⊞₂ w') ^ 2 ≤ n ^ 2 + n' ^ 2 := by
    rw [normOf_box_sq, hw.norm, hw'.norm]
    linarith
  have key := sq_mul_le_norm_limit_sq_of_score (hw.fin.box hw'.fin) ((N.card - 2 : ℕ) : ℝ≥0) hnorm
    (by rw [natCast_sub_two_eq (by omega)]; linarith)
  rwa [natCast_sub_two_eq (by omega)] at key

end AuxiliaryTheory.PrimeCoordinates
