/- Reading edition
Proves congruence modulo p^(m+1) of Witt coordinate vectors is an equivalence compatible
with addition and scaling, expands Witt vectors as finite Teichmüller sums, and shows
lifted generator actions respect congruence.
-/

module
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.CoordinateModels.W.WeightedLevelFunctionSchemes
public import P.PrimeCoordinates.A.AsymptoticEquivalenceProperties
public import P.PrimeCoordinates.W.WeightedSupportSystemProperties
public import P.CoordinateModels.C.CoordinateGradingsAndEquivariance
public import P.CoordinateModels.T.TorusConjugatedTransvectionsPart2
public import P.CoordinateModels.T.TorusOrbitPointProducts
public import P.CoordinateModels.C.CoefficientChainsAndTorusOrbits

@[expose] public section

open Filter
noncomputable section
namespace ZetaTheory.WittFrameConstruction
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector)
namespace OrbitPointsOfWordEstimates
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem pow_dvd_val_sub_nat_cast {N : ℕ} {x : ZMod (p ^ (m + 1))} (h : (N : ZMod (p ^ (m + 1))) = x) :
    (p : WittRing2 p) ^ (m + 1) ∣ (x.val : WittRing2 p) - N := by
  have e : x.val ≡ N [MOD p ^ (m + 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, h]
  have d := map_dvd (Int.castRingHom (WittRing2 p)) e.symm.dvd
  simpa using d

theorem p_dvd_of_constant_coeff_eq_zero (z : WittRing2 p) (h : z.coeff 0 = 0) : (p : WittRing2 p) ∣ z := by
  by_cases hz : z = 0
  · exact hz ▸ dvd_zero _
  obtain ⟨n, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul z hz
  cases n with
  | zero => exact absurd (by simpa using h) hb
  | succ n => exact ⟨(p : WittRing2 p) ^ n * b, by ring⟩

theorem exists_pow_two_decay_bound (x : WittRing2 p) (n : ℕ) : ∃ L : List (ℕ × PrimeFieldClosure p),
    (p : WittRing2 p) ^ n ∣ x - (L.map fun d => (p : WittRing2 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨L, z, hz⟩ := ih
    obtain ⟨y, hy⟩ := p_dvd_of_constant_coeff_eq_zero (z - WittVector.teichmuller p (z.coeff 0)) (by
      rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply,
        WittVector.teichmuller_coeff_zero, sub_self])
    refine ⟨L ++ [(n, z.coeff 0)], y, ?_⟩
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    linear_combination hz + (p : WittRing2 p) ^ n * hy

theorem compatible_order_refl (v : WittCoordinateVector p) : v.CompatibleOrder (m + 1) v := fun l => by simp

theorem compatible_order_symm {v v' : WittCoordinateVector p} (h : v.CompatibleOrder (m + 1) v') : v'.CompatibleOrder (m + 1) v := fun l => by
  rw [← neg_sub]
  exact dvd_neg.2 (h l)

theorem compatible_order_trans2 {v v' v'' : WittCoordinateVector p} (h : v.CompatibleOrder (m + 1) v') (h' : v'.CompatibleOrder (m + 1) v'') :
    v.CompatibleOrder (m + 1) v'' := fun l => by
  rw [← sub_add_sub_cancel _ (v' l)]
  exact dvd_add (h l) (h' l)

theorem compatible_order_add {v v' w w' : WittCoordinateVector p} (h : v.CompatibleOrder (m + 1) v') (h' : w.CompatibleOrder (m + 1) w') :
    (v + w).CompatibleOrder (m + 1) (v' + w') := fun l => by
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm]
  exact dvd_add (h l) (h' l)

theorem compatible_order_smul2 (c : WittRing2 p) {v v' : WittCoordinateVector p} (h : v.CompatibleOrder (m + 1) v') : (c • v).CompatibleOrder (m + 1) (c • v') :=
  fun l => by
    rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub]
    exact dvd_mul_of_dvd_right (h l) c

theorem lift_level_vector_apply2 (a : LevelVector p m) (l : ℕ) : liftLevelVector a l = ((a l).val : WittRing2 p) := rfl

theorem word_sum_nil : wordSum ([] : List (LevelVector p m × PrimeFieldClosure p)) = 0 := rfl

theorem word_sum_cons (x : LevelVector p m × PrimeFieldClosure p) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    wordSum (x :: u) = WittVector.teichmuller p x.2 • liftLevelVector x.1 + wordSum u := by
  simp [wordSum]

theorem word_sum_append (u u' : List (LevelVector p m × PrimeFieldClosure p)) : wordSum (u ++ u') = wordSum u + wordSum u' := by
  simp [wordSum]


def coordinateDigitWord (l : ℕ) (L : List (ℕ × PrimeFieldClosure p)) : List (LevelVector p m × PrimeFieldClosure p) :=
  L.map fun d => ((p : ZMod (p ^ (m + 1))) ^ d.1 • basisVector l, d.2)

theorem word_sum_coordinate_digit_word (l : ℕ) (L : List (ℕ × PrimeFieldClosure p)) : wordSum (coordinateDigitWord (m := m) l L) =
    Finsupp.single l (L.map fun d =>
      WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittRing2 p)).sum := by
  induction L with
  | nil => simp [coordinateDigitWord, word_sum_nil]
  | cons d L ih =>
    rw [coordinateDigitWord, List.map_cons, word_sum_cons, ← coordinateDigitWord, ih, List.map_cons, List.sum_cons, Finsupp.single_add]
    congr 1
    simp only [liftLevelVector, Finsupp.mapRange_single, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem coordinate_digit_word_zero_at_origin {l : ℕ} (hl : l ≠ 0) (L : List (ℕ × PrimeFieldClosure p)) : ∀ y ∈ coordinateDigitWord (m := m) l L, y.1 0 = 0 := by
  intro y hy
  obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
  simp [hl]

theorem pow_dvd_digit_sum_sub_teichmuller_sum (L : List (ℕ × PrimeFieldClosure p)) : (p : WittRing2 p) ^ (m + 1) ∣
    (L.map fun d => WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittRing2 p)).sum -
      (L.map fun d => (p : WittRing2 p) ^ d.1 * WittVector.teichmuller p d.2).sum := by
  induction L with
  | nil => simp
  | cons d L ih =>
    simp only [List.map_cons, List.sum_cons]
    have h := pow_dvd_val_sub_nat_cast (m := m) (N := p ^ d.1) (x := (p : ZMod (p ^ (m + 1))) ^ d.1) (by push_cast; rfl)
    push_cast at h
    have e : ∀ a b c e : WittRing2 p, a + b - (c + e) = (a - c) + (b - e) := fun _ _ _ _ => by ring
    rw [e]
    refine dvd_add ?_ ih
    have e' : WittVector.teichmuller p d.2 * (((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittRing2 p) -
        (p : WittRing2 p) ^ d.1 * WittVector.teichmuller p d.2 =
        WittVector.teichmuller p d.2 * ((((p : ZMod (p ^ (m + 1))) ^ d.1).val : WittRing2 p) - (p : WittRing2 p) ^ d.1) := by
      ring
    rw [e']
    exact dvd_mul_of_dvd_right h _

theorem exists_coordinate_digit_word_congr_single (l : ℕ) (x : WittRing2 p) : ∃ L : List (ℕ × PrimeFieldClosure p),
    (wordSum (coordinateDigitWord (m := m) l L)).CompatibleOrder (m + 1) (Finsupp.single l x) := by
  obtain ⟨L, hL⟩ := exists_pow_two_decay_bound x (m + 1)
  refine ⟨L, fun l' => ?_⟩
  rw [word_sum_coordinate_digit_word]
  by_cases e : l' = l
  · subst e
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same]
    have h := dvd_sub (pow_dvd_digit_sum_sub_teichmuller_sum (m := m) L) hL
    rwa [sub_sub_sub_cancel_right] at h
  · simp [Ne.symm e]

theorem exists_generated_preimage (w : WittCoordinateVector p) (hw : w 0 = 0) : ∃ u : List (LevelVector p m × PrimeFieldClosure p), (∀ y ∈ u, y.1 0 = 0) ∧
    (wordSum u).CompatibleOrder (m + 1) w := by
  revert hw
  refine Finsupp.induction w (fun _ => ⟨[], by simp, by rw [word_sum_nil]; exact compatible_order_refl _⟩) ?_
  intro l x f hl hx ih hw
  have hFZeroOrLZero : f 0 = 0 ∨ l = 0 := by
    by_cases h : l = 0
    · exact .inr h
    · left
      simpa [Finsupp.single_apply, Ne.symm h] using hw
  have hLNeZero : l ≠ 0 := by
    rintro rfl
    apply hx
    simpa [Finsupp.notMem_support_iff.1 hl] using hw
  obtain ⟨u, hu, hc⟩ := ih (hFZeroOrLZero.resolve_right hLNeZero)
  obtain ⟨L, hL⟩ := exists_coordinate_digit_word_congr_single (m := m) l x
  refine ⟨coordinateDigitWord l L ++ u, fun y hy => ?_, ?_⟩
  · rcases List.mem_append.1 hy with h | h
    · exact coordinate_digit_word_zero_at_origin hLNeZero L y h
    · exact hu y h
  · rw [word_sum_append]
    exact compatible_order_add hL hc

theorem lifted_generator_action_add (g : LinearGroup p m) (v v' : WittCoordinateVector p) : liftedGeneratorAction g (v + v') = liftedGeneratorAction g v + liftedGeneratorAction g v' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

theorem lifted_generator_action_smul2 (g : LinearGroup p m) (c : WittRing2 p) (v : WittCoordinateVector p) : liftedGeneratorAction g (c • v) = c • liftedGeneratorAction g v := by
  rw [liftedGeneratorAction, Finsupp.sum_smul_index' fun k => zero_smul (WittRing2 p) (liftLevelVector (g.1 (basisVector k))), liftedGeneratorAction, Finsupp.smul_sum]
  simp only [smul_eq_mul, mul_smul]

theorem lifted_generator_action_sub (g : LinearGroup p m) (v v' : WittCoordinateVector p) : liftedGeneratorAction g (v - v') = liftedGeneratorAction g v - liftedGeneratorAction g v' :=
  Finsupp.sum_sub_index fun _ _ _ => sub_smul _ _ _

theorem lifted_generator_action_apply (g : LinearGroup p m) (v : WittCoordinateVector p) (l : ℕ) :
    liftedGeneratorAction g v l = v.sum fun k x => x * liftLevelVector (g.1 (basisVector k)) l := by
  rw [liftedGeneratorAction, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, smul_eq_mul]

theorem lifted_generator_action_congr (g : LinearGroup p m) {v v' : WittCoordinateVector p} (h : v.CompatibleOrder (m + 1) v') :
    (liftedGeneratorAction g v).CompatibleOrder (m + 1) (liftedGeneratorAction g v') := fun l => by
  rw [← Finsupp.sub_apply, ← lifted_generator_action_sub, lifted_generator_action_apply, Finsupp.sum]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (by rw [Finsupp.sub_apply]; exact h k) _

theorem lifted_action_lift_level_vector_congr (g : LinearGroup p m) (a : LevelVector p m) : (liftedGeneratorAction g (liftLevelVector a)).CompatibleOrder (m + 1) (liftLevelVector (g.1 a)) :=
  fun l => by
    have hs : (liftLevelVector a).support ⊆ a.support := Finsupp.support_mapRange
    rw [lifted_generator_action_apply, Finsupp.sum_of_support_subset _ hs _ fun k _ => zero_mul (liftLevelVector (g.1 (basisVector k)) l), lift_level_vector_apply2]
    simp only [lift_level_vector_apply2]
    have key : ((∑ k ∈ a.support, (a k).val * (g.1 (basisVector k) l).val : ℕ) : ZMod (p ^ (m + 1))) = g.1 a l := by
      conv_rhs => rw [← Finsupp.sum_single a]
      rw [map_finsuppSum, Finsupp.sum_apply, Finsupp.sum]
      push_cast [ZMod.natCast_zmod_val]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
    have h := pow_dvd_val_sub_nat_cast key
    push_cast at h
    rw [← dvd_neg, neg_sub]
    exact h

theorem lifted_action_word_sum_congr (g : LinearGroup p m) (u : List (LevelVector p m × PrimeFieldClosure p)) :
    (liftedGeneratorAction g (wordSum u)).CompatibleOrder (m + 1) (wordSum (u.map fun x => (g.1 x.1, x.2))) := by
  induction u with
  | nil =>
    rw [word_sum_nil, List.map_nil, word_sum_nil, liftedGeneratorAction, Finsupp.sum_zero_index]
    exact compatible_order_refl _
  | cons x u ih =>
    rw [word_sum_cons, lifted_generator_action_add, lifted_generator_action_smul2, List.map_cons, word_sum_cons]
    exact compatible_order_add (compatible_order_smul2 _ (lifted_action_lift_level_vector_congr g x.1)) ih

end OrbitPointsOfWordEstimates
end ZetaTheory.WittFrameConstruction
