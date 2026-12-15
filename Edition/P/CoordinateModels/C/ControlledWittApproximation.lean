/- Reading edition
Defines approximate equality of Witt vectors under a degree filtration, proves closure
under ring operations, and bounds degrees of signature coordinates and their differences
after embedding into seven slots.
-/

module
public import P.CoordinateModels.L.LocalJetVanishingAndAuxiliarySpaces
public import P.CoordinateModels.W.WeightFiltrationDegreeCalculus

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
open MvPolynomial WittAuxiliary

section controlled_approx_of_same_point
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ}
  {a a' b b' : WittVector p S}

structure ControlledApprox (Φ : WittAuxiliary.Filtration2 S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : HasWittDegreeBound Φ 0 m b
  diff : HasWittDegreeBound Φ (-1) m (a - b)

theorem ControlledApprox.left (hm : Monotone Φ.F) (h : ControlledApprox Φ m a b) : HasWittDegreeBound Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem ControlledApprox.sub2 (h : ControlledApprox Φ m a b) (h' : ControlledApprox Φ m a' b') : ControlledApprox Φ m (a - a') (b - b') :=
  ⟨by convert h.base.add h'.base.neg2 using 1; abel,
    by convert h.diff.add h'.diff.neg2 using 1; abel⟩

theorem ControlledApprox.mul (hm : Monotone Φ.F) (h : ControlledApprox Φ m a b) (h' : ControlledApprox Φ m a' b') :
    ControlledApprox Φ m (a * a') (b * b') :=
  ⟨(h.base.mul h'.base).of_eq2 (by norm_num), by
    rw [show a * a' - b * b' = (a - b) * a' + b * (a' - b') by ring1]
    exact ((h.diff.mul (h'.left hm)).add (h.base.mul h'.diff)).of_eq2 (by norm_num)⟩

theorem ControlledApprox.pow (hm : Monotone Φ.F) (h : ControlledApprox Φ m a b) (e : ℕ) : ControlledApprox Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using HasWittDegreeBound.one2, by simpa using HasWittDegreeBound.topPath⟩
  | succ e ih => simpa only [pow_succ] using ih.mul hm h

end controlled_approx_of_same_point

def admissible_of_choice (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def selectedCoordinates : Fin 2 → Fin 7 := ![0, 1]

theorem choice_ne_six (v k : Fin 3) : admissible_of_choice v k ≠ 6 := by revert v k; decide

theorem rootSlot_ne_six (k : Fin 2) : selectedCoordinates k ≠ 6 := by revert k; decide

theorem choice_mem_active (v k : Fin 3) : admissible_of_choice v k ∈ one2 := by revert v k; decide

theorem rootSlot_mem_active (k : Fin 2) : selectedCoordinates k ∈ one2 := by revert k; decide

theorem sevenSlotDepth_of_ne_six {n : ℕ} {l : Fin 7} (h : l ≠ 6) : sevenSlotDepth n l = n := by simp [sevenSlotDepth, h]

theorem seven_slot_depth_le (m : ℕ) (l : Fin 7) : sevenSlotDepth (m + 1) l ≤ m + 1 := by unfold sevenSlotDepth; split_ifs <;> omega

theorem constantDepth_eq_choice (n : ℕ) (v k : Fin 3) : constantDepth 3 n k = sevenSlotDepth n (admissible_of_choice v k) :=
  (sevenSlotDepth_of_ne_six (choice_ne_six v k)).symm

theorem constantDepth_eq_rootSlot (n : ℕ) (k : Fin 2) : constantDepth 2 n k = sevenSlotDepth n (selectedCoordinates k) := (sevenSlotDepth_of_ne_six (rootSlot_ne_six k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def pulledSignature (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (admissible_of_choice v i)) (selectedCoordinates k)

private theorem sig_admissible_eq (z : Fin 3 → A) (i : Fin 3) : sig v e z (admissible_of_choice v i) = z i := by
  fin_cases v <;> fin_cases i <;> rfl

theorem map_sig (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (selectedCoordinates k)) = sig v e (fun i => f (z i)) (selectedCoordinates k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, selectedCoordinates]

theorem map_pulledSignature (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) :
    f (pulledSignature v e w k) = pulledSignature v e (fun l => f (w l)) k := map_sig v e f _ k

theorem pulledSignature_sig (z : Fin 3 → A) (k : Fin 2) : pulledSignature v e (sig v e z) k = sig v e z (selectedCoordinates k) := by
  simp only [pulledSignature, sig_admissible_eq]

end ring

section toFiltration3
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} (v : Fin 3)
  (e : ℕ)

theorem sig_rootSlot_degree_bound (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i, HasWittDegreeBound Φ 1 m (z i))
    (k : Fin 2) : HasWittDegreeBound Φ (e + 1 : ℕ) m (sig v e z (selectedCoordinates k)) := by
  have h0 : HasWittDegreeBound Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : HasWittDegreeBound Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).of_eq2 (by simp)
  have h2 : HasWittDegreeBound Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]; exact h1.add h0.neg2
  fin_cases v <;> fin_cases k <;> first | exact h0 | exact h1 | exact h2

theorem sig_rootSlot_controlled (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S}
    (hz : ∀ i, ControlledApprox Φ m (z i) (z' i)) (k : Fin 2) :
    ControlledApprox Φ m (sig v e z (selectedCoordinates k)) (sig v e z' (selectedCoordinates k)) := by
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  fin_cases v <;> fin_cases k <;> first | exact hz 0 | exact h1 | exact h1.sub2 (hz 0)

end toFiltration3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def etaOfScale : CoordinateFamily p (Fin 2) (CoordPolynomial K (sevenSlotDepth (m + 1))) :=
  fun k => wittVariables p (sevenSlotDepth (m + 1)) K (selectedCoordinates k) - pulledSignature v e (wittVariables p (sevenSlotDepth (m + 1)) K) k

variable (K m) in
def coordLevel : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] CoordPolynomial K (sevenSlotDepth (m + 1)) := rename (mapCoordIndex (admissible_of_choice v) (constantDepth_eq_choice (m + 1) v))

theorem embed_ev_localJet (Q : CoordPolynomial K (constantDepth 2 (m + 1))) :
    coordLevel K m v (ev K _ (localJetTuple p K m v e) Q) = ev K _ (pulledSignature v e (wittVariables p (sevenSlotDepth (m + 1)) K)) Q := by
  refine (ev_map_eq _ _ Q).trans (congrArg (ev K _ · Q) (funext fun k => ?_))
  have hk : localJetTuple p K m v e k = sig v e (wittVariables p (constantDepth 3 (m + 1)) K) (selectedCoordinates k) := by fin_cases k <;> rfl
  rw [CoordinateFamily.map, hk, map_sig]
  exact congrArg (sig v e · (selectedCoordinates k)) (funext (wittMap_rename_genericWitt (constantDepth_eq_choice (m + 1) v)))

theorem witt_variable_degree_bound {l : Fin 7} (hl : l ≠ 6) :
    HasWittDegreeBound (weightFiltration p (sevenSlotDepth (m + 1)) K (m + 1) Finset.univ) 1 m (wittVariables p (sevenSlotDepth (m + 1)) K l) := by
  simpa [sevenSlotDepth_of_ne_six hl] using genericWitt_degreeBound (p := p) (K := K) (dep := sevenSlotDepth (m + 1)) (n := m + 1)
    Finset.univ l m

theorem pulledSignature_degree_bound (k : Fin 2) : HasWittDegreeBound (weightFiltration p (sevenSlotDepth (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (pulledSignature v e (wittVariables p (sevenSlotDepth (m + 1)) K) k) :=
  sig_rootSlot_degree_bound v e filtration_mono (fun i => witt_variable_degree_bound (choice_ne_six v i)) k

theorem scaleEta_degree_bound (k : Fin 2) :
    HasWittDegreeBound (weightFiltration p (sevenSlotDepth (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (etaOfScale p K m v e k) := by
  show HasWittDegreeBound _ _ m (wittVariables p (sevenSlotDepth (m + 1)) K (selectedCoordinates k) - pulledSignature v e (wittVariables p (sevenSlotDepth (m + 1)) K) k)
  rw [sub_eq_add_neg]
  exact ((witt_variable_degree_bound (rootSlot_ne_six k)).mono filtration_mono (by omega)).add (pulledSignature_degree_bound v e k).neg2

theorem witt_variable_degree_bound_of_mem (y : CoordinateFamily p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ one2) :
    ControlledApprox (vanishingFiltration (sevenSlotDepth (m + 1)) K (m + 1) one2 y) m (wittVariables p (sevenSlotDepth (m + 1)) K l)
      (CoordinateFamily.map (C : K →+* CoordPolynomial K (sevenSlotDepth (m + 1))) y l) where
  base j _ := by simpa [CoordinateFamily.map] using algebraMap_mem_translateFiltration_zero y ((y l).coeff j)
  diff := by
    have hd : sevenSlotDepth (m + 1) l = m + 1 := sevenSlotDepth_of_ne_six hl
    simpa [hl', hd] using sub_const_vanishing_degree_bound (dep := sevenSlotDepth (m + 1)) (n := m + 1) one2 y l (m := m)
      (by rw [hd]; omega)

theorem scaleEta_translated_bound (z : Fin 3 → ℤ) (k : Fin 2) :
    HasWittDegreeBound (vanishingFiltration (sevenSlotDepth (m + 1)) K (m + 1) one2 (integerWittPoint p K (sig v e z))) (-1) m (etaOfScale p K m v e k) := by
  have h := (witt_variable_degree_bound_of_mem (m := m) (integerWittPoint p K (sig v e z)) (rootSlot_ne_six k) (rootSlot_mem_active k)).sub2
    (sig_rootSlot_controlled v e (translateFiltration_monotone _) (fun i => witt_variable_degree_bound_of_mem (m := m) _ (choice_ne_six v i) (choice_mem_active v i)) k)
  have h0 := map_sig v e (Int.castRingHom (WittVector p (CoordPolynomial K (sevenSlotDepth (m + 1))))) z k
  simp only [CoordinateFamily.map_integer_family, integerWittPoint, sig_admissible_eq, eq_intCast] at h h0
  simp only [h0, sub_self] at h
  have hd := h.diff
  rwa [sub_zero] at hd

theorem ev_eq_sum_deriv_mul (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    ev K _ (fun k => wittVariables p (sevenSlotDepth (m + 1)) K (selectedCoordinates k)) P = ∑ I ∈ (wittAdditionPullback p _ K P).support,
      coordLevel K m v (ev K _ (localJetTuple p K m v e) (D p K I P)) * ev K _ (etaOfScale p K m v e) (monomial I 1) := by
  rw [show (fun k => wittVariables p (sevenSlotDepth (m + 1)) K (selectedCoordinates k)) = pulledSignature v e (wittVariables p _ K) + etaOfScale p K m v e from
    funext fun k => (add_sub_cancel _ _).symm, ev_add_taylor _ _ P subset_rfl]
  simp only [embed_ev_localJet]

theorem deriv_term_mem_weightAtMost {P : CoordPolynomial K (constantDepth 2 (m + 1))} {δ : ℝ} (hδ : P ∈ weightAtMost p _ K 1 δ)
    (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    coordLevel K m v (ev K _ (localJetTuple p K m v e) (D p K I P)) * ev K _ (etaOfScale p K m v e) (monomial I 1) ∈
      weightAtMost p (sevenSlotDepth (m + 1)) K 1 ((e + 1) * δ) := by
  have hI : (monomial I 1 : CoordPolynomial K (constantDepth 2 (m + 1))) ∈ weightAtMost p _ K 1 (indexWeight p 1 I) :=
    mem_weightAtMost_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  rw [embed_ev_localJet]
  convert mul_mem_weightAtMost (ev_mem_degreeSubmodule (seven_slot_depth_le m) (pulledSignature_degree_bound v e) (deriv_mem_weightedDegLe I hδ))
    (ev_mem_degreeSubmodule (seven_slot_depth_le m) (scaleEta_degree_bound v e) hI) using 2
  push_cast; ring1

theorem scaleEta_monomial_mem_translatedAbove (z : Fin 3 → ℤ) {θ : ℝ} {I : WittMultiIndex (constantDepth 2 (m + 1))} (hI : θ < indexWeight p 1 I) :
    ev K _ (etaOfScale p K m v e) (monomial I 1) ∈ translatedWeightAbove _ K (integerWittPoint p K (sig v e z)) (indicatorWeight2 one2) θ :=
  mem_weightAbove_of_atLeast (translate_ev_monomial_mem_weightAtLeast (seven_slot_depth_le m) (scaleEta_translated_bound v e z) I) hI

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
