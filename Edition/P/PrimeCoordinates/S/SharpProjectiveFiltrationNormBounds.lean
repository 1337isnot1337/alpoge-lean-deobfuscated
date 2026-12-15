/- Reading edition
Bounds the projective limit norm for pairwise opposite filtrations of equal norm,
constructs witnesses in the equality case, and derives estimates for scaling and
orthogonal sums.
-/

module

public import P.PrimeCoordinates.E.EquivariantDimensionMapsAndFiltrations
public import P.PrimeCoordinates.F.FrobeniusProjectiveFiltrationLimit

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N T : Finset (OnePoint K)} {z z' : OnePoint K → TriBits M} {n n' : ℝ} {w w' : FrobeniusProjectiveFiltration p M}

structure EqualNormOppositeFamily (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (n : ℝ) : Prop where
  of_equiv2 : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → Filtration2.IsOpposite (z a) (z b)
  norm : ∀ a ∈ N, norm2 (z a) = n
omit [Infinite K] in
theorem EqualNormOppositeFamily.mono (h : EqualNormOppositeFamily N z n) (hT : T ⊆ N) : EqualNormOppositeFamily T z n :=
  ⟨fun a ha b hb => h.of_equiv2 a (hT ha) b (hT hb), fun a ha => h.norm a (hT ha)⟩

theorem EqualNormOppositeFamily.norm_limit_le (h : EqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) : norm2 (projectiveLimit p N z) ≤ (N.card - 2) * n := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < N.card from h2)
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, ha, hb]
  set u : OnePoint K → TriBits M := fun v => if v ∈ ({a, b} : Finset (OnePoint K)) then z v else 0 with hu
  have zero : supportFiberLimit p N u a = 0 := by
    rw [supportFiberLimit_subset_zero p u a sub fun v _ hWitness => ite_eq_right hWitness, supportFiberLimit_pair p u a hab]
    simpa [hu, Filtration2.IsOpposite] using h.of_equiv2 a ha b hb hab
  have profile_le_add_abs := dist_supportFiberLimit_le p N z u a
  rw [zero, ← Finset.sum_sdiff sub] at profile_le_add_abs
  have h₁ : ∑ v ∈ N \ {a, b}, dist (z v) (u v) = (N.card - 2) * n := by
    rw [Finset.sum_congr rfl (g := fun _ => n) fun v hWitness => ?_, Finset.sum_const, Finset.card_sdiff_of_subset sub,
      Finset.card_pair hab, nsmul_eq_mul, Nat.cast_sub h2, Nat.cast_ofNat]
    rw [Finset.mem_sdiff] at hWitness
    rw [hu]
    exact (congrArg (dist (z v)) (ite_eq_right hWitness.2)).trans (h.norm v hWitness.1)
  have h₂ : ∑ v ∈ ({a, b} : Finset (OnePoint K)), dist (z v) (u v) = 0 :=
    Finset.sum_eq_zero fun v hWitness => dist_eq_zero.2 (ite_eq_left hWitness).symm
  rw [norm_projective_limit_eq_fiber p N z a]
  change dist _ _ ≤ _
  linarith

theorem localPairing_add_le_degree {a b : OnePoint K} (hab : a ≠ b) {x y : TriBits M} (h : Filtration2.IsOpposite x y) {ξ : FrobeniusProjectiveFiltration p M}
    (hξ : ξ.HasFiniteDegree2) : ProjectiveFiltration.localPairing a x ξ + ProjectiveFiltration.localPairing b y ξ ≤ ξ.degree4 := by
  have h₁ := local_pairing_pair_sub_degree_le_gram p hab x y hξ
  have h₀ : ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 K p) (0 : TriBits M) = 0 := by
    simpa using ProjectiveFiltration.constantLift_smul (Λ := FrobeniusData.iterateFrobenius2 K p) (0 : TriBits M) 0
  rw [show x ⊞₂ y = 0 from h, h₀, inner_zero_right2] at h₁
  linarith

theorem localPairing_le_mul_norm (s : OnePoint K) (x : TriBits M) (ξ : FrobeniusProjectiveFiltration p M) : ProjectiveFiltration.localPairing s x ξ ≤ norm2 x * norm2 ξ :=
  (ProjectiveFiltration.local_pairing_le_fiber_gram ξ s x).trans ((le_abs_self _).trans (ProjectiveFiltration.normFromZero_genericFiber ξ s ▸ abs_inner_le_norm_mul_norm _ _))

theorem degree_smul2 (a : ℝ≥0) (ξ : FrobeniusProjectiveFiltration p M) : ProjectiveFiltration.degree4 (a • ξ) = a * ξ.degree4 := by
  rw [ProjectiveFiltration.degree4, ProjectiveFiltration.extended_degree_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, ProjectiveFiltration.degree4]

structure SharpDegreeWitness (N : Finset (OnePoint K)) (z : OnePoint K → TriBits M) (n : ℝ) (w : FrobeniusProjectiveFiltration p M) : Prop where
  fin : w.HasFiniteDegree2
  norm : norm2 w = n
  con : ∀ v ∈ N, ProjectiveFiltration.localPairing v (z v) w = n ^ 2
  dg : w.degree4 = 2 * n ^ 2
theorem SharpDegreeWitness.mono (h : SharpDegreeWitness N z n w) (hT : T ⊆ N) : SharpDegreeWitness T z n w :=
  ⟨h.fin, h.norm, fun v hWitness => h.con v (hT hWitness), h.dg⟩
theorem SharpDegreeWitness.indexWeight (h : SharpDegreeWitness N z n w) : ProjectiveFiltration.filtrationScore N z w = (N.card - 2) * n ^ 2 := by
  rw [ProjectiveFiltration.filtrationScore, Finset.sum_congr rfl h.con, Finset.sum_const, nsmul_eq_mul, h.dg]
  ring
theorem SharpDegreeWitness.eval2 (h : SharpDegreeWitness N z n w) {v} (hWitness : v ∈ N) (hn : norm2 (z v) = n) : w.eval2 v = z v := by
  have h₁ := ProjectiveFiltration.local_pairing_le_fiber_gram w v (z v)
  have h₂ := dist_sq_eq_norm_sq_sub_inner (z v) (w.eval2 v)
  rw [h.con v hWitness] at h₁
  rw [ProjectiveFiltration.normFromZero_genericFiber, hn, h.norm] at h₂
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := z v) (y := w.eval2 v)])).symm

private theorem EqualNormOppositeFamily.local_pairing_root_chart (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card) (hS : norm2 (projectiveLimit p N z) = (N.card - 2) * n)
    {v} (hWitness : v ∈ N) : ProjectiveFiltration.localPairing v (z v) (projectiveLimit p N z) = n * norm2 (projectiveLimit p N z) := by
  classical
  have H := projective_limit_condition p N z
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (show 1 < (N.erase v).card by
    rw [Finset.card_erase_of_mem hWitness]; omega)
  have haN := Finset.mem_of_mem_erase ha
  have hbAux := Finset.mem_of_mem_erase hb
  have sub : ({a, b} : Finset (OnePoint K)) ⊆ N := by simp [Finset.insert_subset_iff, haN, hbAux]
  have le : ∀ u ∈ N \ {a, b}, ProjectiveFiltration.localPairing u (z u) (projectiveLimit p N z) ≤ n * norm2 (projectiveLimit p N z) := fun u hu =>
    h.norm u (Finset.mem_sdiff.1 hu).1 ▸ localPairing_le_mul_norm u (z u) _
  have pair := localPairing_add_le_degree hab (h.of_equiv2 a haN b hbAux hab) H.fin
  have eq := H.eq
  rw [ProjectiveFiltration.filtrationScore, ← Finset.sum_sdiff sub, Finset.sum_pair hab] at eq
  have card : ((N \ {a, b}).card : ℝ) = N.card - 2 := by
    rw [Finset.card_sdiff_of_subset sub, Finset.card_pair hab, Nat.cast_sub (by omega), Nat.cast_ofNat]
  refine (Finset.sum_eq_sum_iff_of_le le).1 (le_antisymm (Finset.sum_le_sum le) ?_) v ?_
  · rw [Finset.sum_const, nsmul_eq_mul, card, ← mul_assoc, ← hS]
    nlinarith
  · simp [hWitness, (Finset.ne_of_mem_erase ha).symm, (Finset.ne_of_mem_erase hb).symm]

theorem EqualNormOppositeFamily.exists_witness_of_norm_ge (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ norm2 (projectiveLimit p N z)) :
    ∃ w : FrobeniusProjectiveFiltration p M, SharpDegreeWitness N z n w := by
  have H := projective_limit_condition p N z
  have hEqS := le_antisymm (h.norm_limit_le (p := p) (by omega)) hS
  have pos : (0 : ℝ) < N.card - 2 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    linarith
  have con := fun v hWitness => h.local_pairing_root_chart h3 hEqS (v := v) hWitness
  have dg : (projectiveLimit p N z).degree4 = 2 * n * norm2 (projectiveLimit p N z) := by
    have eq := H.eq
    rw [ProjectiveFiltration.filtrationScore, Finset.sum_congr rfl con, Finset.sum_const, nsmul_eq_mul, hEqS] at eq
    rw [hEqS]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, (c : ℝ) = ((N.card : ℝ) - 2)⁻¹ := ⟨⟨_, inv_nonneg.2 pos.le⟩, rfl⟩
  refine ⟨c • projectiveLimit p N z, H.fin.smul c, ?_, fun v hWitness => ?_, ?_⟩
  · rw [normOf_smul, hEqS, hc]; field_simp
  · rw [ProjectiveFiltration.local_pairing_smul_right, con v hWitness, hEqS, hc]; field_simp
  · rw [degree_smul2, dg, hEqS, hc]; field_simp

theorem sq_mul_le_norm_limit_sq_of_score {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) (c : ℝ≥0) {r : ℝ} (h₁ : norm2 ξ ^ 2 ≤ r)
    (h₂ : c * r ≤ ProjectiveFiltration.filtrationScore N z ξ) : c ^ 2 * r ≤ norm2 (projectiveLimit p N z) ^ 2 := by
  have h := (projective_limit_condition p N z).twice_score_sub_norm_sq_le (hξ.smul c)
  rw [ProjectiveFiltration.filtrationScore_smul, normOf_smul] at h
  nlinarith [mul_le_mul_of_nonneg_left h₂ c.2, mul_le_mul_of_nonneg_left h₁ (sq_nonneg (c : ℝ)),
    sq_nonneg (dist (c • ξ) (projectiveLimit p N z))]

theorem SharpDegreeWitness.limit_eq_smul_witness (hw : SharpDegreeWitness N z n w) (h : EqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) :
    projectiveLimit p N z = ((N.card - 2 : ℕ) : ℝ≥0) • w := by
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by rw [NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat]
  refine ((projective_limit_condition p N z).eq_of_le_of_growth_rate_ge (hw.fin.smul _) ?_).symm
  rw [ProjectiveFiltration.filtrationScore_smul, normOf_smul, hc, hw.indexWeight, hw.norm]
  nlinarith [h.norm_limit_le (p := p) h2, normOf_nonneg (projectiveLimit p N z)]

theorem SharpDegreeWitness.upperRay (hw : SharpDegreeWitness N z n w) {v} (hWitness : v ∈ N) (hn : norm2 (z v) = n) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : FrobeniusProjectiveFiltration p M) : (1 - θ) * pairing2 w η ≤ ProjectiveFiltration.localPairing v (z v) η - ProjectiveFiltration.localPairing v (θ • z v) η := by
  have hInt2 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (θ • z v) (z v) = (1 - θ) * n := by
    have := dist_scale θ 1 (z v)
    rwa [one_smul, NNReal.coe_one, abs_sub_comm, abs_of_nonneg (by linarith), ← norm2, hn] at this
  have h₁ := localPairing_le_mul_norm v (θ • z v) w
  rw [normOf_smul, hn, hw.norm] at h₁
  have h₂ := ProjectiveFiltration.local_pairing_diff_lower_bound w η v (θ • z v) (z v) (by rw [hd, hw.norm, hw.con v hWitness]; linarith)
  rw [hd, hw.norm] at h₂
  exact le_of_mul_le_mul_left (by linarith) h0

theorem SharpDegreeWitness.score_smul_le_gram (hw : SharpDegreeWitness N z n w) (h : EqualNormOppositeFamily N z n) (h2 : 2 ≤ N.card) (h0 : 0 < n) {θ : ℝ≥0}
    (hθ : θ ≤ 1) {η : FrobeniusProjectiveFiltration p M} (hη : η.HasFiniteDegree2) :
    ProjectiveFiltration.filtrationScore N (fun v => θ • z v) η ≤ (N.card * θ - 2) * pairing2 w η := by
  have h₁ := (projective_limit_condition p N z).le η hη
  rw [hw.limit_eq_smul_witness h h2, inner_smul_right2, NNReal.coe_natCast, Nat.cast_sub h2, Nat.cast_ofNat, inner_comm] at h₁
  have h₂ := Finset.sum_le_sum fun v hWitness => hw.upperRay hWitness (h.norm v hWitness) h0 hθ η
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at h₂
  rw [ProjectiveFiltration.filtrationScore] at h₁ ⊢
  linarith

theorem EqualNormOppositeFamily.norm_limit_eq_zero_at_critical_scale (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card) (hS : (N.card - 2) * n ≤ norm2 (projectiveLimit p N z))
    {θ : ℝ≥0} (hθ : (N.card : ℝ) * θ = 2) : norm2 (projectiveLimit p N fun v => θ • z v) = 0 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  rcases (h.norm a ha ▸ normOf_nonneg (z a) : 0 ≤ n).eq_or_lt with h0 | h0
  · refine le_antisymm ?_ (normOf_nonneg _)
    rw [norm_projective_limit_eq_fiber p N _ a]
    refine (norm_supportFiberLimit_le p N _ a).trans (Finset.sum_eq_zero fun v hWitness => ?_).le
    rw [normOf_smul, h.norm v hWitness, ← h0, mul_zero]
  obtain ⟨w, hw⟩ := h.exists_witness_of_norm_ge h3 hS
  have hThetaLe : θ ≤ 1 := by
    have : (3 : ℝ) ≤ N.card := by exact_mod_cast h3
    have : (θ : ℝ) ≤ 1 := by nlinarith [θ.2]
    exact_mod_cast this
  have H := projective_limit_condition p N fun v => θ • z v
  have h₁ := hw.score_smul_le_gram h (by omega) h0 hThetaLe H.fin
  rw [H.eq, hθ, sub_self, zero_mul] at h₁
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h₁ (sq_nonneg _))

theorem SharpDegreeWitness.gram_constantLift_nonneg (hw : SharpDegreeWitness N z n w) (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card) {y : TriBits M}
    (hy : 0 ≤ ∑ v ∈ N, pairing2 (z v) y) : 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ y) w := by
  have h₁ := (projective_limit_condition p N z).le (ProjectiveFiltration.constantLift _ y) (by rw [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift]; exact ENNReal.zero_ne_top)
  rw [ProjectiveFiltration.filtrationScore_constantLift, hw.limit_eq_smul_witness h (by omega), inner_smul_right2] at h₁
  have pos : (0 : ℝ) < ((N.card - 2 : ℕ) : ℝ≥0) := by
    rw [NNReal.coe_natCast]; exact Nat.cast_pos.2 (by omega)
  exact nonneg_of_mul_nonneg_right (hy.trans h₁) pos

private theorem SharpDegreeWitness.score_orthogonal_box_ge (hw : SharpDegreeWitness N z n w) (h : EqualNormOppositeFamily N z n) (h3 : 3 ≤ N.card)
    (h0 : ∀ a ∈ N, ∀ b ∈ N, pairing2 (z a) (z' b) = 0) :
    (N.card - 2) * n ^ 2 ≤ ProjectiveFiltration.filtrationScore N (fun v => z v ⊞₂ z' v) w := by
  rw [← hw.indexWeight, ProjectiveFiltration.filtrationScore, ProjectiveFiltration.filtrationScore]
  refine sub_le_sub_right (Finset.sum_le_sum fun v hWitness => ?_) _
  have h₁ := hw.gram_constantLift_nonneg h h3 (y := z' v) (Finset.sum_eq_zero fun a ha => h0 a ha v hWitness).ge
  linarith [ProjectiveFiltration.local_pairing_add_limit_le w v (z v) (z' v)]

theorem SharpDegreeWitness.norm_limit_sq_orthogonal_box_ge (hw : SharpDegreeWitness N z n w) (hw' : SharpDegreeWitness N z' n' w') (h : EqualNormOppositeFamily N z n) (h' : EqualNormOppositeFamily N z' n')
    (h3 : 3 ≤ N.card) (h0 : ∀ a ∈ N, ∀ b ∈ N, pairing2 (z a) (z' b) = 0) :
    ((N.card : ℝ) - 2) ^ 2 * (n ^ 2 + n' ^ 2) ≤ norm2 (projectiveLimit p N fun v => z v ⊞₂ z' v) ^ 2 := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (show 0 < N.card by omega)
  have hc : (((N.card - 2 : ℕ) : ℝ≥0) : ℝ) = N.card - 2 := by
    rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_ofNat]
  rw [← hc]
  refine sq_mul_le_norm_limit_sq_of_score (hw.fin.box hw'.fin) _ ?_ ?_
  · have h₁ := ProjectiveFiltration.gram_le_gram_genericFiber w w' a
    rw [hw.eval2 ha (h.norm a ha), hw'.eval2 ha (h'.norm a ha), h0 a ha a ha] at h₁
    rw [normOf_box_sq, hw.norm, hw'.norm]
    linarith
  · have h₁ := hw.score_orthogonal_box_ge h h3 h0
    have h₂ := hw'.score_orthogonal_box_ge h' h3 fun a ha b hb => (inner_comm _ _).trans (h0 b hb a ha)
    simp only [box_comm (z' _)] at h₂
    rw [hc]
    linarith [ProjectiveFiltration.finiteDegree_box_and_score_le N (fun v => z v ⊞₂ z' v) hw.fin hw'.fin]

end AuxiliaryTheory.PrimeCoordinates
