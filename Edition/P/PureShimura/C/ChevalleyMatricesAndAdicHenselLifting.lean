/- Reading edition
Develops torus elements built from unit powers, unipotent root subgroups, matrices with
entries in an ideal, and truncated exponentials. Uses adic fixed-point iteration and
Killing-form traces to conjugate near-torus elements into the torus.
-/

import Mathlib
import P.PureShimura.C.ChevalleyGroupStructureStatements
import P.PureShimura.W.WeightDiagonalAndCorootData
set_option autoImplicit false
noncomputable section

namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

variable (H R) in
structure AdmissibleRing : Prop extends TaggedIndex H R where
  standard_statement : Std H
  coordStepRel_spec : ∀ i j, H.wt i ≠ 0 → H.wt i + H.wt j = 0 → ∃ m ν, LocalPowers H i j m ν ∧ IsUnit (m : R)
  sep : ∀ a b k, H.wt a k - H.wt b k ≠ 0 → IsUnit ((H.wt a k - H.wt b k : ℤ) : R)
  str : ∀ i a b, H.L.c i a b ≠ 0 → IsUnit ((H.L.c i a b : ℤ) : R)
theorem eventually_of_factorial_isUnit (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → AdmissibleRing H R := by
  choose m ν hc using fun p : {p : Fin n × Fin n // H.wt p.1 ≠ 0 ∧ H.wt p.1 + H.wt p.2 = 0} => σ.coordStepRel_spec p.2.1 p.2.2
  obtain ⟨c1, h1⟩ := Finite.exists_le fun p => (m p).natAbs
  obtain ⟨c2, h2⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin l => (H.wt p.1 p.2.2 - H.wt p.2.1 p.2.2).natAbs
  obtain ⟨coeffBound, h3⟩ := Finite.exists_le fun p : Fin n × Fin n × Fin n => (H.L.c p.1 p.2.1 p.2.2).natAbs
  exact ⟨(PureShimura2.killingMatrix2 H.L ℤ).det.natAbs + 3 + c1 + c2 + coeffBound, fun c hk R _ h => ⟨σ.hRelation3 (by omega) h, σ,
    fun i j a b => ⟨_, _, hc ⟨(i, j), a, b⟩, det_unit_and_eq_inv_mul_vec h (hc _).ne ((h1 _).trans (by omega))⟩,
    fun a b k e => det_unit_and_eq_inv_mul_vec h e ((h2 (a, b, k)).trans (by omega)), fun i a b e => det_unit_and_eq_inv_mul_vec h e ((h3 (i, a, b)).trans (by omega))⟩⟩
theorem AdmissibleRing.map (γ : AdmissibleRing H R) {R' : Type} [CommRing R'] (φ : R →+* R') : AdmissibleRing H R' := by
  have k : ∀ {z : ℤ}, IsUnit (z : R) → IsUnit (z : R') := fun h => by simpa using h.map φ
  refine ⟨⟨map_ofNat φ 2 ▸ γ.two.map φ, map_ofNat φ 3 ▸ γ.three.map φ, ?_, fun i hi => ?_⟩, γ.standard_statement,
    fun i j a b => let ⟨m, ν, c, d⟩ := γ.coordStepRel_spec i j a b; ⟨m, ν, c, k d⟩, fun a b s e => k (γ.sep a b s e), fun a b s e => k (γ.str a b s e)⟩
  · rw [killing_det_cast]; exact k (killing_det_cast (H := H) (R := R) ▸ γ.killingMatrix2)
  · have := congrArg (Int.castRingHom R').mapMatrix (γ.standard_statement.ResidueVector i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from coeff_operator_eigen_eq i] at this
    rw [coeff_operator_eigen_eq]; exact this
theorem of_equiv2 (σ : Std H) (i) : ∃ j, H.wt i + H.wt j = 0 := (σ.of_equiv2 i).imp fun _ h => h.1
theorem dot_opposite_eq_neg (e : H.wt i + H.wt j = 0) (ν) : H.wt j ⬝ᵥ ν = -(H.wt i ⬝ᵥ ν) := by rw [eq_neg_of_add_eq_zero_right e, neg_dotProduct]
theorem opposite_mem_lattice (e : H.wt i + H.wt j = 0) (h : H.wt i ∈ Λ) : H.wt j ∈ Λ := by rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem h
theorem opposite_ne_zero (e : H.wt i + H.wt j = 0) (h : H.wt i ≠ 0) : H.wt j ≠ 0 := fun a => h (by simpa [a] using e)
theorem wt_ne_zero_of_dot_ne_zero (h : H.wt i ⬝ᵥ ν ≠ 0) : H.wt i ≠ 0 := fun a => h (by rw [a, zero_dotProduct])
theorem dropUnit (c : LocalPowers H i j m ν) {a} (h : 0 < H.wt a ⬝ᵥ ν) : ∃ b, H.L.c i a b ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.monoElt a) a
  have z : ∀ b, H.L.c i b a = 0 := fun b => by_contra fun f => by
    have := (c.rowSchedule b).2; rw [H.inducedMap _ _ _ f, add_dotProduct, c.two] at this; omega
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply_eq] at this
  simp [e, z, c.ne, h.ne'] at this
theorem mid (c : LocalPowers H i j m ν) : ∃ a, H.L.c i a j ≠ 0 := by
  by_contra! e
  have := congrFun (congrFun c.monoElt i) i
  rw [H.L.jac, Finset.sum_eq_zero fun k _ => by rw [e, zero_smul], Matrix.smul_apply, Matrix.smul_apply, diagonal_apply_eq,
    c.two] at this
  simp [c.ne] at this
theorem zero_weight_bracket_diag (hi : H.wt i = 0) {a b} (h : H.L.c i a b ≠ 0) : a = b ∧ H.wt a ≠ 0 := by
  have k : ∀ {i a b}, H.wt i = 0 → H.L.c i a b ≠ 0 → a = b := fun {i a b} hi h => by_contra fun e => h (by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (H.isCartan i b hi)
    simpa [coeff_operator_eigen_eq, e, eq_comm] using congrFun ht a)
  obtain rfl := k hi h
  refine ⟨rfl, fun e => ?_⟩
  obtain rfl := k e (a := a) (b := i) fun f => h (by rw [H.L.alt, f, neg_zero])
  have := H.L.alt a a a
  omega
theorem ad_single_mulVec_self (i) : ad H.L R (Pi.single i 1) *ᵥ Pi.single i 1 = 0 := funext fun a => by
  have := H.L.alt i i a
  simp [coeff_operator_eigen_eq, show H.L.c i a i = 0 by omega]
theorem mapVector (h : ∀ a, a ≠ i → g a j = 0) : g *ᵥ Pi.single j 1 = g i j • (Pi.single i 1 : Vec2 n R) := funext fun a => by
  by_cases e : a = i
  · simp [e]
  · simp [e, h a e]
theorem diagonal_mulVec_single2 (d : Fin n → R) (i) : diagonal d *ᵥ Pi.single i 1 = d i • (Pi.single i 1 : Vec2 n R) := by
  rw [mapVector (g := diagonal d) (i := i) fun a h => diagonal_apply_ne _ h, diagonal_apply_eq]

def selectCoordinateBlock (u : Fin l → Rˣ) (v : Fin l → ℤ) : Rˣ := ∏ k, u k ^ v k
variable {u : Fin l → Rˣ}
theorem unitPow_add (u : Fin l → Rˣ) (v w) : selectCoordinateBlock u (v + w) = selectCoordinateBlock u v * selectCoordinateBlock u w := by simp [selectCoordinateBlock, _root_.zpow_add, Finset.prod_mul_distrib]
theorem unitPow_zero (u : Fin l → Rˣ) : selectCoordinateBlock u 0 = 1 := by simp [selectCoordinateBlock]
theorem unitPow_mul (u u' : Fin l → Rˣ) (v) : selectCoordinateBlock (u * u') v = selectCoordinateBlock u v * selectCoordinateBlock u' v := by simp [selectCoordinateBlock, mul_zpow, Finset.prod_mul_distrib]
theorem unitPow_single (u : Fin l → Rˣ) (k) : selectCoordinateBlock u (Pi.single k 1) = u k := by
  rw [selectCoordinateBlock, Finset.prod_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
theorem unitPow_mem {S : Subgroup Rˣ} (h : ∀ k, u k ∈ S) (v) : selectCoordinateBlock u v ∈ S := prod_mem fun k _ => zpow_mem (h k) _
theorem unitPow_const_pow (ν v : Fin l → ℤ) (w : Rˣ) : selectCoordinateBlock (fun k => w ^ ν k) v = w ^ (v ⬝ᵥ ν) := by
  have : ∀ (s : Finset (Fin l)) (f : Fin l → ℤ), w ^ (∑ k ∈ s, f k) = ∏ k ∈ s, w ^ f k := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]
  simp only [selectCoordinateBlock, dotProduct, this, ← _root_.zpow_mul, mul_comm]
variable (H) in
def torusElement2 (u : Fin l → Rˣ) : SquareMatrix n R := diagonal fun a => (selectCoordinateBlock u (H.wt a) : R)
theorem torusElem_mul (u u' : Fin l → Rˣ) : torusElement2 H u * torusElement2 H u' = torusElement2 H (u * u') := by simp [torusElement2, unitPow_mul]
theorem torusElem_one : torusElement2 H (1 : Fin l → Rˣ) = 1 := by simp [torusElement2, selectCoordinateBlock]
theorem torusElem_mul_inv (u : Fin l → Rˣ) : torusElement2 H u * torusElement2 H u⁻¹ = 1 := by rw [torusElem_mul, mul_inv_cancel, torusElem_one]
theorem tensorPow_eq_torusElt (ν) (w : Rˣ) : H.scale2 ν w = torusElement2 H fun k => w ^ ν k := by simp only [WeightedLieData.scale2, torusElement2, unitPow_const_pow]
theorem mem_torus_iff : g ∈ T H A ↔ ∃ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) ∧ g = torusElement2 H u := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold T at h
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨ν, w, a, b, rfl⟩ := h
      exact ⟨_, fun k => zpow_mem (show w ∈ A.toSubmonoid.units from ⟨a, b⟩) _, tensorPow_eq_torusElt ν w⟩
    | one => exact ⟨1, fun _ => one_mem _, torusElem_one.symm⟩
    | mul _ _ _ _ a b =>
      obtain ⟨u, a, rfl⟩ := a
      obtain ⟨v, b, rfl⟩ := b
      exact ⟨u * v, fun k => mul_mem (a k) (b k), torusElem_mul u v⟩
  · rintro ⟨u, h, rfl⟩
    have : ∀ s : Finset (Fin l), (diagonal fun a => ((∏ k ∈ s, u k ^ H.wt a k : Rˣ) : R)) ∈ T H A := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using one_mem _
      | cons k s _ ih =>
        have m : H.scale2 (Pi.single k 1) (u k) ∈ T H A := Submonoid.subset_closure ⟨Pi.single k 1, u k, (h k).1, (h k).2, rfl⟩
        convert mul_mem m ih using 1
        simp only [WeightedLieData.scale2, diagonal_mul_diagonal, Finset.prod_cons, Units.val_mul, dotProduct_single, mul_one]
    exact this _
theorem torusElt_mem_torus (u : Fin l → Rˣ) : torusElement2 H u ∈ T H (⊤ : Subring R) := mem_torus_iff.2 ⟨u, fun _ => ⟨trivial, trivial⟩, rfl⟩
theorem torusElt_mul_ad_single (u : Fin l → Rˣ) (i) : torusElement2 H u * ad H.L R (Pi.single i 1) = (selectCoordinateBlock u (H.wt i) : R) • (ad H.L R (Pi.single i 1) * torusElement2 H u) := by
  rw [coeff_operator_eigen_eq]; ext a b
  by_cases e : H.L.c i a b = 0
  · simp [torusElement2, e]
  · simp only [torusElement2, diagonal_mul, mul_diagonal, Matrix.smul_apply, H.inducedMap _ _ _ e, unitPow_add, Units.val_mul, smul_eq_mul]; ring
theorem torusElt_homogeneous (u : Fin l → Rˣ) : harm H.L (torusElement2 H u) := homogeneous_trans fun i => by
  rw [torusElt_mul_ad_single, torusElement2, diagonal_mulVec_single2, ad_smul, smul_mul_assoc]

theorem rootElem_mem_unipotent {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Ψ) (ha : a ∈ A) : x H i a ∈ U H A Ψ := Submonoid.subset_closure ⟨i, h, h', a, ha, rfl⟩
theorem mem_unipotent_of_weights_subset (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ PsiSub) : g ∈ U H A PsiSub :=
  (show U H A Ψ ≤ U H A PsiSub from Submonoid.closure_mono fun _ ⟨i, a, b, c⟩ => ⟨i, a, h i a b, c⟩) hg
theorem mem_upper_of_mem_unipotent (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) : g ∈ Upper H Λ A ν := mem_unipotent_of_weights_subset hg h
theorem T_le_G (h : g ∈ T H A) : g ∈ G H Λ A := (le_sup_left : T H A ≤ T H A ⊔ U H A Λ) h
theorem rootElem_mem_group {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Λ) (ha : a ∈ A) : x H i a ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (rootElem_mem_unipotent h h' ha)
theorem mem_group_of_mem_upper (h : g ∈ Upper H Λ A ν) : g ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (mem_unipotent_of_weights_subset h fun _ _ a => a.1)
theorem rootElt_mem_upper {a : R} (h' : H.wt i ∈ Λ) (h : 0 < H.wt i ⬝ᵥ ν) (ha : a ∈ A) : x H i a ∈ Upper H Λ A ν :=
  rootElem_mem_unipotent (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) (wt_ne_zero_of_dot_ne_zero h.ne') ⟨h', h⟩ ha
theorem unipotent_induction {P : SquareMatrix n R → Prop} (o : P 1) (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, P (x H i a))
    (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ U H A Ψ) : P g := by
  let S : Submonoid (SquareMatrix n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, o⟩
  have : U H A Ψ ≤ S := Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d)
  exact this h
theorem induction_on_generators {P : SquareMatrix n R → Prop} (t : ∀ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) → P (torusElement2 H u))
    (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, P (x H i a)) (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ G H Λ A) : P g := by
  let S : Submonoid (SquareMatrix n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, by
    show P 1; rw [← torusElem_one (H := H)]; exact t 1 fun _ => one_mem _⟩
  have : G H Λ A ≤ S := sup_le (fun _ h => by obtain ⟨u, a, rfl⟩ := mem_torus_iff.1 h; exact t u a)
    (Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d))
  exact this h
theorem mem_group_of_subring_le {A' : Subring R} (k : A ≤ A') (h : g ∈ G H Λ A) : g ∈ G H Λ A' :=
  induction_on_generators (P := (· ∈ G H Λ A')) (fun u a => T_le_G (mem_torus_iff.2 ⟨u, fun s => ⟨k (a s).1, k (a s).2⟩, rfl⟩)) (fun _ a b _ c => rootElem_mem_group a b (k c))
    (fun _ _ => mul_mem) h
theorem conj_unipotent_mem (S : Submonoid (SquareMatrix n R)) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, ∃ y ∈ S, g * x H i a = y * g)
    (hu : g' ∈ U H A Ψ) : ∃ y ∈ S, g * g' = y * g :=
  unipotent_induction (P := fun u => ∃ y ∈ S, g * u = y * g) ⟨1, one_mem _, by simp⟩ h (fun a b ⟨y, hyMem, y2⟩ ⟨z, hzMem, hzConj⟩ =>
    ⟨y * z, mul_mem hyMem hzMem, by rw [← mul_assoc, y2, mul_assoc, hzConj, mul_assoc]⟩) hu
theorem T_le_units (h : g ∈ T H A) : ∃ g' ∈ T H A, g * g' = 1 := by
  obtain ⟨u, a, rfl⟩ := mem_torus_iff.1 h
  exact ⟨_, mem_torus_iff.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩, torusElem_mul_inv u⟩
theorem rootElt_mul_neg (γ : TaggedIndex H R) (h : H.wt i ≠ 0) (a : R) : x H i a * x H i (-a) = 1 := by rw [γ.root_mul_root h, add_neg_cancel, rootElt_zero]
theorem mul_inv_pair {a b a' b' : SquareMatrix n R} (h : a * a' = 1) (h' : b * b' = 1) : a * b * (b' * a') = 1 := by
  rw [mul_assoc, ← mul_assoc b, h', one_mul, h]
theorem exists_mul_eq_one_of_mem_unipotent (γ : TaggedIndex H R) (h : g ∈ U H A Ψ) : ∃ g' ∈ U H A Ψ, g * g' = 1 :=
  unipotent_induction (P := fun g => ∃ g' ∈ U H A Ψ, g * g' = 1) ⟨1, one_mem _, one_mul _⟩ (fun _ a b c d => ⟨_, rootElem_mem_unipotent a b (neg_mem d), rootElt_mul_neg γ a c⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, mul_inv_pair b d⟩) h
theorem G_le_units (γ : TaggedIndex H R) (h : g ∈ G H Λ A) : ∃ g' ∈ G H Λ A, g * g' = 1 :=
  induction_on_generators (P := fun g => ∃ g' ∈ G H Λ A, g * g' = 1) (fun u a => ⟨_, T_le_G (mem_torus_iff.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), torusElem_mul_inv u⟩)
    (fun _ a b c d => ⟨_, rootElem_mem_group a b (neg_mem d), rootElt_mul_neg γ a c⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, mul_inv_pair b d⟩) h
theorem homogeneous_of_mem (γ : TaggedIndex H R) (h : g ∈ G H Λ A) : harm H.L g :=
  induction_on_generators (fun u _ => torusElt_homogeneous u) (fun _ a _ c _ => γ.rootElt_preserves_bracket a c) (fun _ _ => harm.mul) h
theorem diagonal_mem_weightSpace (h : 0 ∈ Ψ) (d : Fin n → R) : diagonal d ∈ TaggedSlotIndex H R Ψ := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e] using h)
theorem mem_weightSpace_of_mem (h : g ∈ G H Λ A) : g ∈ TaggedSlotIndex H R Λ :=
  induction_on_generators (P := (· ∈ TaggedSlotIndex H R Λ)) (fun _ _ => diagonal_mem_weightSpace (zero_mem Λ) _) (fun i _ b c _ => by
    show x H i c ∈ _
    rw [x, pow_two (ad H.L R (Pi.single i 1))]
    exact add_mem (add_mem (diagonal_mem_weightSpace (zero_mem Λ) _) (Submodule.smul_mem _ _ (ad_single_mem_graded b)))
      (Submodule.smul_mem _ _ (mul_mem_graded_of_add_mem (ad_single_mem_graded b) (ad_single_mem_graded b) fun _ a _ b => add_mem a b)))
    (fun _ _ a b => mul_mem_graded_of_add_mem a b fun _ a _ b => add_mem a b) h
theorem G_entries_mem (h2 : IsUnit (2 : A)) (h : g ∈ G H Λ A) (a b) : g a b ∈ A := by
  obtain ⟨g, -, rfl⟩ := (exists_unit_preimage_of_mem_G A h2 Λ).ge h
  exact (g a b).2

theorem AdmissibleRing.tor (γ : AdmissibleRing H R) (h : harm H.L g) (e : g * g' = 1) (s : g ∈ TaggedSlotIndex H R {0}) (ha : ∀ i, g i i ∈ A) : g ∈ T H A := by
  have s1 : ∀ a b, H.wt a ≠ H.wt b → g a b = 0 := fun a b f => s a b (sub_ne_zero.2 f)
  have s2 : ∀ a b, H.wt a ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one a b z f)
  have hOffDiagZero : ∀ a b, H.wt b ≠ 0 → a ≠ b → g a b = 0 := fun a b f k => s1 a b fun z => k (H.one b a z.symm f).symm
  have c0 : ∀ i, H.wt i = 0 → g *ᵥ Pi.single i 1 = Pi.single i 1 := fun i hi => sub_eq_zero.1 (γ.inj (by
    have d : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
      rw [coeff_operator_eigen_eq]; ext a b
      by_cases f : a = b
      · simp [f]
      · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (zero_weight_bracket_diag hi z).1]
    have z : ∀ a, H.wt a = 0 → H.L.c i a a = 0 := fun a f => by_contra fun z => (zero_weight_bracket_diag hi z).2 f
    rw [ad_sub, h.ad_mulVec_eq_conj e, show g * ad H.L R (Pi.single i 1) = ad H.L R (Pi.single i 1) * g from ?_, mul_assoc, e, mul_one, sub_self]
    rw [d]; ext a b
    rw [mul_diagonal, diagonal_mul]
    by_cases f : a = b
    · rw [f, mul_comm]
    by_cases f1 : H.wt a = 0
    · by_cases f2 : H.wt b = 0
      · simp [z a f1, z b f2]
      · simp [hOffDiagZero a b f2 f]
    · simp [s2 a b f1 f]))
  have d0 : ∀ a b, a ≠ b → g a b = 0 := fun a b f => by
    by_cases f2 : H.wt b = 0
    · simpa [f] using congrFun (c0 b f2) a
    · exact hOffDiagZero a b f2 f
  have d1 : ∀ a, H.wt a = 0 → g a a = 1 := fun a f => by simpa using congrFun (c0 a f) a
  obtain ⟨d, rfl⟩ : ∃ d, g = diagonal d := ⟨fun a => g a a, Matrix.ext fun a b => by
    by_cases f : a = b
    · simp [f]
    · simp [f, d0 a b f]⟩
  simp only [diagonal_apply_eq] at d1 ha
  have mu : ∀ {i a b}, H.L.c i a b ≠ 0 → d a = d i * d b := fun {i a b} f => (γ.str _ _ _ f).mul_left_cancel (by
    have := h (Pi.single i 1)
    rw [diagonal_mulVec_single2, ad_smul, coeff_operator_eigen_eq] at this
    have := congrFun (congrFun this a) b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, map_apply, diagonal_apply_eq, smul_eq_mul] at this
    linear_combination this)
  have op : ∀ {i j}, H.wt i + H.wt j = 0 → d i * d j = 1 := fun {i j} f => by
    by_cases z : H.wt i = 0
    · rw [d1 i z, d1 j (by simpa [z] using f), one_mul]
    obtain ⟨_, _, c, -⟩ := γ.coordStepRel_spec i j z f
    obtain ⟨a, k⟩ := mid c
    rw [← mu k, d1 a ((H.inducedMap _ _ _ k).trans f)]
  choose b hb using γ.standard_statement.base.1
  choose o ho using of_equiv2 γ.standard_statement
  let u : Fin l → Rˣ := fun k => ⟨d (b k), d (o (b k)), op (ho _), (mul_comm _ _).trans (op (ho _))⟩
  have hDiagCompat : ∀ {i j}, H.wt i + H.wt j = 0 → d i = selectCoordinateBlock u (H.wt i) → d j = selectCoordinateBlock u (H.wt j) := fun {i j} f k =>
    (selectCoordinateBlock u (H.wt i)).isUnit.mul_left_cancel (by rw [← Units.val_mul, ← unitPow_add, f, unitPow_zero, ← k, op f, Units.val_one])
  have key : ∀ N : ℕ, ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 < N → d i = selectCoordinateBlock u (H.wt i) := fun N => by
    induction N with
    | zero => exact fun i a c => (c.not_ge (dotProduct_nonneg_of_nonneg a zero_le_one)).elim
    | succ N ih =>
      intro i a c
      by_cases z : H.wt i = 0
      · rw [d1 i z, z, unitPow_zero, Units.val_one]
      obtain ⟨_, ν, cr, -⟩ := γ.coordStepRel_spec i _ z (ho i)
      obtain ⟨k, hk⟩ : ∃ k, 0 < H.wt i k * ν k := by
        by_contra! f
        have : H.wt i ⬝ᵥ ν ≤ 0 := Finset.sum_nonpos fun k _ => f k
        rw [cr.two] at this; omega
      have hNuPos : 0 < ν k := pos_of_mul_pos_right hk (a k)
      have k2 : 0 < H.wt i k := pos_of_mul_pos_left hk hNuPos.le
      obtain ⟨s, hs⟩ := dropUnit cr (a := b k) (by rw [hb]; simpa using hNuPos)
      have e1 := H.inducedMap _ _ _ hs
      have e2 : H.wt (o s) = H.wt i - Pi.single k 1 := by rw [eq_neg_of_add_eq_zero_right (ho s), ← hb, e1]; abel
      have := hDiagCompat ((add_comm _ _).trans (ho s)) (ih (o s) (fun t => by
        have : 0 ≤ H.wt i t := a t
        rw [e2]
        show (0 : ℤ) ≤ H.wt i t - (Pi.single k 1 : Fin l → ℤ) t
        rw [Pi.single_apply]
        split_ifs with f
        · subst f; omega
        · omega) (by rw [e2, sub_dotProduct, single_dotProduct]; simp only [Pi.one_apply]; omega))
      exact (selectCoordinateBlock u (H.wt s)).isUnit.mul_right_cancel (by rw [← Units.val_mul, ← unitPow_add, ← e1, hb, unitPow_single, ← this, ← mu hs])
  have k2 : ∀ i, 0 ≤ H.wt i → d i = selectCoordinateBlock u (H.wt i) := fun i a => key ((H.wt i ⬝ᵥ 1).toNat + 1) i a (by omega)
  refine mem_torus_iff.2 ⟨u, fun k => ⟨ha _, ha _⟩, congrArg _ (funext fun i => (γ.standard_statement.base.2 i).elim (k2 i) fun a => ?_)⟩
  exact hDiagCompat ((add_comm _ _).trans (ho i)) (k2 _ (by rw [eq_neg_of_add_eq_zero_right (ho i)]; exact neg_nonneg.2 a))

end PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel

namespace PureShimura2.FiniteGrowthAlgebra
open Matrix
open Transfer4 (WeightedLieData)

variable {n l : ℕ} {O : Type} [CommRing O]

def matEntriesIn (J : Ideal O) (M : SquareMatrix n O) : Prop := ∀ i j, M i j ∈ J
def vecEntriesIn (J : Ideal O) (v : Vec2 n O) : Prop := ∀ i, v i ∈ J

section IndexSet2
variable {J J' : Ideal O} {M N : SquareMatrix n O}
theorem matEntriesIn_add (h : matEntriesIn J M) (h' : matEntriesIn J N) : matEntriesIn J (M + N) := fun i j => by
  rw [Matrix.add_apply]; exact J.add_mem (h i j) (h' i j)
theorem matEntriesIn_sub (h : matEntriesIn J M) (h' : matEntriesIn J N) : matEntriesIn J (M - N) := fun i j => by
  rw [Matrix.sub_apply]; exact J.sub_mem (h i j) (h' i j)
theorem matEntriesIn_zero : matEntriesIn J (0 : SquareMatrix n O) := fun i j => by rw [Matrix.zero_apply]; exact J.zero_mem
theorem matEntriesIn_mono (hIndexJ : J ≤ J') (h : matEntriesIn J M) : matEntriesIn J' M := fun i j => hIndexJ (h i j)
theorem matEntriesIn_mul_mul (h : matEntriesIn J M) (h' : matEntriesIn J' N) : matEntriesIn (J * J') (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k j)
theorem matEntriesIn_mul_left (h' : matEntriesIn J N) : matEntriesIn J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h' k j)
theorem matEntriesIn_mul_right (h : matEntriesIn J M) : matEntriesIn J (M * N) := fun i j => by
  rw [Matrix.mul_apply]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem matEntriesIn_smul {a : O} (ha : a ∈ J) (M : SquareMatrix n O) : matEntriesIn J (a • M) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul]; exact J.mul_mem_right _ ha
theorem matEntriesIn_list_sum {L : List (SquareMatrix n O)} (h : ∀ M ∈ L, matEntriesIn J M) : matEntriesIn J L.sum := by
  induction L with
  | nil => exact matEntriesIn_zero
  | cons M L ih =>
    rw [List.sum_cons]
    exact matEntriesIn_add (h M List.mem_cons_self) (ih fun N hN => h N (List.mem_cons_of_mem _ hN))
theorem matEntriesIn_mulVec (h : matEntriesIn J M) (v : Vec2 n O) : vecEntriesIn J (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h i k)
theorem matEntriesIn_mulVec_mul {v : Vec2 n O} (h : matEntriesIn J M) (h' : vecEntriesIn J' v) : vecEntriesIn (J * J') (M *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_mul (h i k) (h' k)
end IndexSet2

section X
variable (H : WeightedLieData n l)

def truncExp (h2 : O) (i : Fin n) (a : O) : SquareMatrix n O :=
  1 + a • ad H.L O (Pi.single i 1) + (h2 * a ^ 2) • ad H.L O (Pi.single i 1) ^ 2
def truncExpProd (h2 : O) (L : List (Fin n)) (a : Fin n → O) : SquareMatrix n O := (L.map fun i => truncExp H h2 i (a i)).prod

variable {H} {I : Ideal O} {h2 : O}

theorem truncExp_sub_one_mem {a : O} (ha : a ∈ I) (i : Fin n) : matEntriesIn I (truncExp H h2 i a - 1) := by
  rw [truncExp, add_assoc, add_sub_cancel_left]
  exact matEntriesIn_add (matEntriesIn_smul ha _) (matEntriesIn_smul (I.mul_mem_left _ (I.pow_mem_of_mem ha 2 two_pos)) _)

theorem truncExpProd_sub_one_mem (L : List (Fin n)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) : matEntriesIn I (truncExpProd H h2 L a - 1) := by
  induction L with
  | nil => simp only [truncExpProd, List.map_nil, List.prod_nil, sub_self]; exact matEntriesIn_zero
  | cons i L ih =>
    simp only [truncExpProd, List.map_cons, List.prod_cons] at ih ⊢
    rw [show truncExp H h2 i (a i) * (L.map fun i => truncExp H h2 i (a i)).prod - 1 =
      (truncExp H h2 i (a i) - 1) * (L.map fun i => truncExp H h2 i (a i)).prod + ((L.map fun i => truncExp H h2 i (a i)).prod - 1) by noncomm_ring]
    exact matEntriesIn_add (matEntriesIn_mul_right (truncExp_sub_one_mem (ha i) i)) ih

theorem truncExp_sub_linear {a b : O} {m : ℕ} (ha : a ∈ I) (hb : b ∈ I) (hab : a - b ∈ I ^ m) (i : Fin n) :
    matEntriesIn (I ^ (m + 1)) (truncExp H h2 i a - truncExp H h2 i b - (a - b) • ad H.L O (Pi.single i 1)) := by
  have e : truncExp H h2 i a - truncExp H h2 i b - (a - b) • ad H.L O (Pi.single i 1) =
      (h2 * (a + b) * (a - b)) • ad H.L O (Pi.single i 1) ^ 2 := by
    simp only [truncExp]; module
  rw [e]
  refine matEntriesIn_smul ?_ _
  rw [pow_succ, mul_comm (h2 * (a + b)) (a - b)]
  exact Ideal.mul_mem_mul hab (I.mul_mem_left _ (I.add_mem ha hb))

theorem truncExpProd_sub_linear (L : List (Fin n)) {a b : Fin n → O} {m : ℕ} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) : matEntriesIn (I ^ (m + 1)) (truncExpProd H h2 L a - truncExpProd H h2 L b -
      (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum) := by
  induction L with
  | nil => simp only [truncExpProd, List.map_nil, List.prod_nil, List.sum_nil, sub_self]; exact matEntriesIn_zero
  | cons i L ih =>
    simp only [truncExpProd, List.map_cons, List.prod_cons, List.sum_cons] at ih ⊢
    set P := (L.map fun i => truncExp H h2 i (a i)).prod
    set Q := (L.map fun i => truncExp H h2 i (b i)).prod
    set S := (L.map fun i => (a i - b i) • ad H.L O (Pi.single i 1)).sum
    set X := truncExp H h2 i (a i)
    set Y := truncExp H h2 i (b i)
    set D := (a i - b i) • ad H.L O (Pi.single i 1)
    have hS : matEntriesIn (I ^ m) S := matEntriesIn_list_sum fun M hM => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
      exact matEntriesIn_smul (hab j) _
    have hPQ : matEntriesIn (I ^ m) (P - Q) := by
      rw [show P - Q = (P - Q - S) + S by abel]
      exact matEntriesIn_add (matEntriesIn_mono (Ideal.pow_le_pow_right m.le_succ) ih) hS
    rw [show X * P - Y * Q - (D + S) = (X - Y - D) * P + D * (P - 1) + (Y - 1) * (P - Q) + (P - Q - S) by noncomm_ring]
    refine matEntriesIn_add (matEntriesIn_add (matEntriesIn_add (matEntriesIn_mul_right (truncExp_sub_linear (ha i) (hb i) (hab i) i)) ?_) ?_) ih
    · rw [smul_mul_assoc, pow_succ]
      intro r s
      rw [Matrix.smul_apply, smul_eq_mul]
      exact Ideal.mul_mem_mul (hab i) (matEntriesIn_mul_left (truncExpProd_sub_one_mem L ha) r s)
    · rw [pow_succ']
      exact matEntriesIn_mul_mul (truncExp_sub_one_mem (hb i) i) hPQ
end X

section IsZeroWeightSupported
variable {H : WeightedLieData n l}

theorem zero_weight_bracket_offdiag {k m i : Fin n} (hk : H.wt k = 0) (hm : m ≠ i) : H.L.c k m i = 0 := by
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 (H.isCartan k i hk)
  have := congrFun hr m
  simp [ad, Pi.single_apply, hm, mulVec, dotProduct] at this
  simpa [eq_comm] using this

theorem ad_mulVec_antisymm (x y : Vec2 n O) : ad H.L O x *ᵥ y = -(ad H.L O y *ᵥ x) := by
  ext m
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Pi.neg_apply,
    Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [H.L.alt j k m]; push_cast; ring

theorem ad_apply4 (y : Vec2 n O) (m i : Fin n) : ad H.L O y m i = ∑ k, y k * (H.L.c k m i : O) := by
  simp [ad, Matrix.sum_apply]

theorem ad_cartan_mulVec_single {y₀ : Vec2 n O} (hy : IsZeroWeightSupported H y₀) (i : Fin n) :
    ad H.L O y₀ *ᵥ Pi.single i 1 = ad H.L O y₀ i i • Pi.single i 1 := by
  ext m
  rw [mulVec_single_one]
  by_cases hm : m = i
  · subst hm; simp
  · simp only [Pi.smul_apply, Pi.single_apply, hm, if_false, smul_eq_mul, mul_zero, transpose_apply]
    show ad H.L O y₀ m i = 0
    rw [ad_apply4]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : H.wt k = 0
    · rw [zero_weight_bracket_offdiag hk hm]; simp
    · rw [hy k hk, zero_mul]

theorem ad_single_mulVec_cartan {y₀ : Vec2 n O} (hy : IsZeroWeightSupported H y₀) (i : Fin n) :
    ad H.L O (Pi.single i 1) *ᵥ y₀ = -(ad H.L O y₀ i i • Pi.single i 1) := by
  rw [ad_mulVec_antisymm, ad_cartan_mulVec_single hy]
end IsZeroWeightSupported

section HasBoundedAnnihilatingPolynomial
variable (H : WeightedLieData n l)
def nonzeroWeightIdx : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0).toList
def truncExpAction (h2 : O) (y : Vec2 n O) (a : Fin n → O) : Vec2 n O := truncExpProd H h2 (nonzeroWeightIdx H) a *ᵥ y
def henselStep (h2 : O) (y₀ y : Vec2 n O) (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 then a i + Ring.inverse (ad H.L O y₀ i i) * truncExpAction H h2 y a i else 0
variable {H}

theorem list_sum_mulVec (L : List (Fin n)) (f : Fin n → SquareMatrix n O) (v : Vec2 n O) :
    (L.map f).sum *ᵥ v = (L.map fun j => f j *ᵥ v).sum := by
  induction L with
  | nil => simp
  | cons j L ih => simp [add_mulVec, ih]

theorem smul_mulVec2 (d : O) (M : SquareMatrix n O) (v : Vec2 n O) : (d • M) *ᵥ v = d • (M *ᵥ v) := by
  ext m; simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

theorem ad_sum_mulVec_cartan {y₀ : Vec2 n O} (hy : IsZeroWeightSupported H y₀) (d : Fin n → O) :
    ((nonzeroWeightIdx H).map fun j => d j • ad H.L O (Pi.single j 1)).sum *ᵥ y₀ = fun i =>
      if H.wt i ≠ 0 then -(d i * ad H.L O y₀ i i) else 0 := by
  rw [list_sum_mulVec]
  simp only [smul_mulVec2, ad_single_mulVec_cartan hy, nonzeroWeightIdx, Finset.sum_toList]
  ext m
  simp [Finset.sum_apply, Pi.single_apply]
  split_ifs <;> simp

theorem exists_conj_into_cartan (I : Ideal O) [IsAdicComplete I O] {h2 : O} (h2s : 2 * h2 = 1) (y₀ y : Vec2 n O) (hy0 : IsZeroWeightSupported H y₀)
    (hu : ∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) (hy : ∀ i, (y - y₀) i ∈ I) :
    ∃ k ∈ H.K (⊤ : Subring O), EntrywiseCongrMod I k 1 ∧ IsZeroWeightSupported H (k *ᵥ y) := by
  classical
  have hMemIdeal5 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, henselStep H h2 y₀ y a i ∈ I := by
    intro a ha i
    simp only [henselStep]
    split_ifs with hi
    · refine I.add_mem (ha i) (I.mul_mem_left _ ?_)
      have e : truncExpAction H h2 y a = (truncExpProd H h2 (nonzeroWeightIdx H) a - 1) *ᵥ y + (y - y₀) + y₀ := by
        simp only [truncExpAction, sub_mulVec, one_mulVec]; abel
      rw [e, Pi.add_apply, Pi.add_apply, hy0 i hi, add_zero]
      exact I.add_mem (matEntriesIn_mulVec (truncExpProd_sub_one_mem _ ha) y i) (hy i)
    · exact I.zero_mem
  have hDiffPow : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, henselStep H h2 y₀ y a i - henselStep H h2 y₀ y b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [henselStep]
    split_ifs with hi
    · set S := ((nonzeroWeightIdx H).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum with hS4
      have hS : matEntriesIn (I ^ m) S := matEntriesIn_list_sum fun M hM => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
        exact matEntriesIn_smul (hab j) _
      have e : truncExpAction H h2 y a - truncExpAction H h2 y b = (truncExpProd H h2 (nonzeroWeightIdx H) a - truncExpProd H h2 (nonzeroWeightIdx H) b - S) *ᵥ y +
          S *ᵥ (y - y₀) + S *ᵥ y₀ := by
        simp only [truncExpAction, sub_mulVec, mulVec_sub]; abel
      have e' := congrFun e i
      simp only [Pi.sub_apply, Pi.add_apply] at e'
      have hR : ((truncExpProd H h2 (nonzeroWeightIdx H) a - truncExpProd H h2 (nonzeroWeightIdx H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i ∈ I ^ (m + 1) :=
        Ideal.add_mem _ (matEntriesIn_mulVec (truncExpProd_sub_linear _ ha hb hab) y i) (by rw [pow_succ]; exact matEntriesIn_mulVec_mul hS hy i)
      have hSMulVecDiag : (S *ᵥ y₀) i = -((a i - b i) * ad H.L O y₀ i i) := by
        rw [hS4, ad_sum_mulVec_cartan hy0]; simp [hi]
      have hinv : Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i = 1 := Ring.inverse_mul_cancel _ (hu i hi)
      have : a i + Ring.inverse (ad H.L O y₀ i i) * truncExpAction H h2 y a i - (b i + Ring.inverse (ad H.L O y₀ i i) * truncExpAction H h2 y b i) =
          Ring.inverse (ad H.L O y₀ i i) * (((truncExpProd H h2 (nonzeroWeightIdx H) a - truncExpProd H h2 (nonzeroWeightIdx H) b - S) *ᵥ y) i + (S *ᵥ (y - y₀)) i) +
          (a i - b i) * (1 - Ring.inverse (ad H.L O y₀ i i) * ad H.L O y₀ i i) := by
        have e2 : truncExpAction H h2 y a i = truncExpAction H h2 y b i + (((truncExpProd H h2 (nonzeroWeightIdx H) a - truncExpProd H h2 (nonzeroWeightIdx H) b - S) *ᵥ y) i +
          (S *ᵥ (y - y₀)) i) + -((a i - b i) * ad H.L O y₀ i i) := by rw [← hSMulVecDiag]; linear_combination e'
        rw [e2]; ring
      rw [this, hinv, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hR
    · simp
  let sq : ℕ → Fin n → O := fun k => (henselStep H h2 y₀ y)^[k] 0
  have hSqSucc : ∀ k, sq (k + 1) = henselStep H h2 y₀ y (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hSqMem : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [hSqSucc]; exact hMemIdeal5 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [hSqSucc, zero_add, pow_one]; exact I.sub_mem (hMemIdeal5 _ (hSqMem 0) i) (hSqMem 0 i)
    | succ k ih =>
      intro i
      have := hDiffPow (k + 1) (sq (k + 1)) (sq k) (hSqMem _) (hSqMem _) ih i
      rwa [← hSqSucc (k + 1), ← hSqSucc k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have hSmodIff : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} hLe25 => by
      rw [hSmodIff]; rw [← neg_sub]; exact neg_mem (hc m k hLe25 i))
    exact ⟨L, fun k => (hSmodIff _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have hLMem6 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (hSqMem 1 i) this
  have hfix : ∀ i, henselStep H h2 y₀ y L i = L i := by
    intro i
    rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := I) _ fun k => (hSmodIff _ _ _).2 ?_
    rw [sub_zero, show henselStep H h2 y₀ y L i - L i = (henselStep H h2 y₀ y L i - henselStep H h2 y₀ y (sq k) i) + (sq (k + 1) i - L i) by
      rw [hSqSucc]; ring]
    refine add_mem (Ideal.pow_le_pow_right k.le_succ (hDiffPow k L (sq k) hLMem6 (hSqMem k) (fun j => ?_) i))
      (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
    rw [← neg_sub]; exact neg_mem (hL j k)
  refine ⟨truncExpProd H h2 (nonzeroWeightIdx H) L, ?_, fun i j => truncExpProd_sub_one_mem _ hLMem6 i j, fun i hi => ?_⟩
  · refine Submonoid.list_prod_mem _ fun g hg => ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
    have hj' : H.wt j ≠ 0 := by simpa [nonzeroWeightIdx] using hj
    exact Submonoid.subset_closure (Or.inr ⟨j, hj', L j, trivial, h2, h2s, rfl⟩)
  · have h := hfix i
    simp only [henselStep, hi, ne_eq, not_false_eq_true, if_true, add_eq_left] at h
    have h' := congrArg (ad H.L O y₀ i i * ·) h
    simp only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hu i hi), one_mul] at h'
    exact h'
end HasBoundedAnnihilatingPolynomial

section AdjointAction
open PureShimura2.L PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel
variable {H : WeightedLieData n l}

theorem exists_adic_fixed_point (I : Ideal O) [IsAdicComplete I O] (Φ : (Fin n → O) → Fin n → O)
    (hMemIdeal5 : ∀ a, (∀ i, a i ∈ I) → ∀ i, Φ a i ∈ I)
    (hDiffPow : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, Φ a i - Φ b i ∈ I ^ (m + 1)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ Φ L = L := by
  let sq : ℕ → Fin n → O := fun k => Φ^[k] 0
  have hSqSucc : ∀ k, sq (k + 1) = Φ (sq k) := fun k => Function.iterate_succ_apply' _ _ _
  have hSqMem : ∀ k i, sq k i ∈ I := by
    intro k
    induction k with
    | zero => intro i; exact I.zero_mem
    | succ k ih => intro i; rw [hSqSucc]; exact hMemIdeal5 _ ih i
  have hd : ∀ k i, sq (k + 1) i - sq k i ∈ I ^ (k + 1) := by
    intro k
    induction k with
    | zero => intro i; rw [hSqSucc, zero_add, pow_one]; exact I.sub_mem (hMemIdeal5 _ (hSqMem 0) i) (hSqMem 0 i)
    | succ k ih =>
      intro i
      have := hDiffPow (k + 1) (sq (k + 1)) (sq k) (hSqMem _) (hSqMem _) ih i
      rwa [← hSqSucc (k + 1), ← hSqSucc k] at this
  have hc : ∀ m k, m ≤ k → ∀ i, sq k i - sq m i ∈ I ^ m := by
    intro m k hk
    induction k, hk using Nat.le_induction with
    | base => intro i; rw [sub_self]; exact zero_mem _
    | succ k hk ih =>
      intro i
      rw [show sq (k + 1) i - sq m i = (sq (k + 1) i - sq k i) + (sq k i - sq m i) by ring]
      exact add_mem (Ideal.pow_le_pow_right (by omega) (hd k i)) (ih i)
  have hSmodIff : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hlim : ∀ i, ∃ L : O, ∀ k, sq k i - L ∈ I ^ k := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec' (I := I) (fun k => sq k i) (fun {m k} hLe25 => by
      rw [hSmodIff]; rw [← neg_sub]; exact neg_mem (hc m k hLe25 i))
    exact ⟨L, fun k => (hSmodIff _ _ _).1 (hL k)⟩
  choose L hL using hlim
  have hLMem6 : ∀ i, L i ∈ I := fun i => by
    have := hL i 1
    rw [pow_one] at this
    rw [show L i = sq 1 i - (sq 1 i - L i) by ring]
    exact I.sub_mem (hSqMem 1 i) this
  refine ⟨L, hLMem6, funext fun i => ?_⟩
  rw [← sub_eq_zero]
  refine IsHausdorff.haus' (I := I) _ fun k => (hSmodIff _ _ _).2 ?_
  rw [sub_zero, show Φ L i - L i = (Φ L i - Φ (sq k) i) + (sq (k + 1) i - L i) by rw [hSqSucc]; ring]
  refine add_mem (Ideal.pow_le_pow_right k.le_succ (hDiffPow k L (sq k) hLMem6 (hSqMem k) (fun j => ?_) i))
    (Ideal.pow_le_pow_right k.le_succ (hL i (k + 1)))
  rw [← neg_sub]; exact neg_mem (hL j k)

theorem truncExpProd_mul_reverse_neg (γ : TaggedIndex H O) (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0) (a : Fin n → O) :
    truncExpProd H (Ring.inverse 2) L a * truncExpProd H (Ring.inverse 2) L.reverse (-a) = 1 := by
  induction L with
  | nil => simp [truncExpProd]
  | cons i L ih =>
    have hx : truncExp H (Ring.inverse 2) i (a i) * truncExp H (Ring.inverse 2) i ((-a) i) = 1 :=
      rootElt_mul_neg γ (hL i List.mem_cons_self) (a i)
    have ih' := ih fun j hj => hL j (List.mem_cons_of_mem _ hj)
    simp only [truncExpProd, List.reverse_cons, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at ih' ⊢
    rw [mul_assoc, ← mul_assoc (List.prod _), ih', one_mul, hx]

theorem truncExpProd_mem {Λ : AuxVar2 l} (L : List (Fin n)) (hL : ∀ i ∈ L, H.wt i ≠ 0 ∧ H.wt i ∈ Λ) (a : Fin n → O) :
    truncExpProd H (Ring.inverse 2) L a ∈ G H Λ (⊤ : Subring O) := by
  refine Submonoid.list_prod_mem _ fun g hg => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hg
  exact rootElem_mem_group (hL j hj).1 (hL j hj).2 (Subring.mem_top _)

theorem killing_eq_zero_of_not_opposite {j k : Fin n} (h : H.wt j + H.wt k ≠ 0) : PureShimura2.killingMatrix2 H.L O j k = 0 := by
  have : (H.L.c j * H.L.c k).trace = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra hNonzero
    have h1 := H.inducedMap j b a (left_ne_zero_of_mul hNonzero)
    have h2 := H.inducedMap k a b (right_ne_zero_of_mul hNonzero)
    exact h (funext fun t => by
      have e1 := congrFun h1 t
      have e2 := congrFun h2 t
      simp only [Pi.add_apply, Pi.zero_apply] at e1 e2 ⊢
      omega)
  simp [PureShimura2.killingMatrix2, this]

theorem trace_ad_single_mul (j k : Fin n) : (ad H.L O (Pi.single j 1) * ad H.L O (Pi.single k 1)).trace = PureShimura2.killingMatrix2 H.L O j k := by
  rw [← killing_eq_trace_ad_mul, single_one_dotProduct, mulVec_single_one]; rfl

theorem trace_diagonal_mul_ad {k : Fin n} (hk : H.wt k ≠ 0) (v : Fin n → O) : (diagonal v * ad H.L O (Pi.single k 1)).trace = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Matrix.diag_apply, diagonal_mul, coeff_operator_eigen_eq, Matrix.map_apply]
  by_cases h : H.L.c k a a = 0
  · rw [h, Int.cast_zero, mul_zero]
  · exact absurd (by have := congrFun (H.inducedMap k a a h); funext t; have := congrFun (H.inducedMap k a a h) t; simp only [Pi.add_apply] at this; simp only [Pi.zero_apply]; omega) hk

theorem vecEntriesIn_mulVec {J : Ideal O} {v : Vec2 n O} (h : vecEntriesIn J v) (A : SquareMatrix n O) : vecEntriesIn J (A *ᵥ v) := fun i => by
  simp only [mulVec, dotProduct]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_left _ (h k)

theorem ad_entriesIn {J : Ideal O} {v : Vec2 n O} (h : vecEntriesIn J v) : matEntriesIn J (ad H.L O v) := fun i j => by
  rw [ad_apply4]; exact Ideal.sum_mem _ fun k _ => J.mul_mem_right _ (h k)

theorem trace_mem {J : Ideal O} {M : SquareMatrix n O} (h : matEntriesIn J M) : M.trace ∈ J :=
  Ideal.sum_mem _ fun a _ => h a a

theorem exists_ad_approx_of_derivation (γ : TaggedIndex H O) {J J' : Ideal O} {Y : SquareMatrix n O} (hY : matEntriesIn J Y)
    (hd : ∀ j, matEntriesIn J' (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y))) :
    ∃ w : Vec2 n O, vecEntriesIn J w ∧ matEntriesIn J' (Y - ad H.L O w) := by
  have hDetUnit : IsUnit (PureShimura2.killingMatrix2 H.L O).det := γ.killingMatrix2
  set v : Vec2 n O := fun j => (ad H.L O (Pi.single j 1) * Y).trace
  set y := (PureShimura2.killingMatrix2 H.L O)⁻¹ *ᵥ v
  have hy : PureShimura2.killingMatrix2 H.L O *ᵥ y = v := by rw [mulVec_mulVec, mul_nonsing_inv _ hDetUnit, one_mulVec]
  have hEntriesMem : vecEntriesIn J v := fun j => trace_mem (matEntriesIn_mul_left hY)
  refine ⟨y, vecEntriesIn_mulVec hEntriesMem _, ?_⟩
  have h1 : ∀ w, (ad H.L O w * (Y - ad H.L O y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← killing_eq_trace_ad_mul, hy, ad_mulVec_eq_conj, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  set D := Y - ad H.L O y
  intro a i
  have hcol : vecEntriesIn J' (PureShimura2.killingMatrix2 H.L O *ᵥ (D *ᵥ Pi.single i 1)) := fun j => by
    have key : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D)).trace = 0 := by
      have := h1 (ad H.L O (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [ad_bracket_eq_commutator] at this
      have e1 : (ad H.L O (Pi.single j 1) * (D * ad H.L O (Pi.single i 1))).trace =
          (ad H.L O (Pi.single i 1) * ad H.L O (Pi.single j 1) * D).trace := by
        rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
      rw [mul_sub, trace_sub, e1, ← mul_assoc, ← trace_sub, ← sub_mul]
      exact this
    have e2 : ad H.L O (D *ᵥ Pi.single i 1) = (ad H.L O (Y *ᵥ Pi.single i 1) - (Y * ad H.L O (Pi.single i 1) -
        ad H.L O (Pi.single i 1) * Y)) + (D * ad H.L O (Pi.single i 1) - ad H.L O (Pi.single i 1) * D) := by
      simp only [D, sub_mulVec, ad_sub, ad_bracket_eq_commutator]; noncomm_ring
    rw [← single_one_dotProduct j (_ *ᵥ _), killing_eq_trace_ad_mul, e2, mul_add, trace_add, key, add_zero]
    exact trace_mem (matEntriesIn_mul_left (hd i))
  have : D *ᵥ Pi.single i 1 = (PureShimura2.killingMatrix2 H.L O)⁻¹ *ᵥ (PureShimura2.killingMatrix2 H.L O *ᵥ (D *ᵥ Pi.single i 1)) := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hDetUnit, one_mulVec]
  have h2 := vecEntriesIn_mulVec hcol (PureShimura2.killingMatrix2 H.L O)⁻¹ a
  rw [← this, mulVec_single_one] at h2
  exact h2
end AdjointAction

section MatrixReduction
open PureShimura2.L PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel
variable (H : WeightedLieData n l) (Λ : AuxVar2 l)

open Classical in
def rootIdxIn : List (Fin n) := (Finset.univ.filter fun i => H.wt i ≠ 0 ∧ H.wt i ∈ Λ).toList

theorem mem_rootIdxIn (i : Fin n) : i ∈ rootIdxIn H Λ ↔ H.wt i ≠ 0 ∧ H.wt i ∈ Λ := by
  classical
  simp [rootIdxIn]

variable (u₀ : Fin l → Oˣ) (g : SquareMatrix n O) (op : Fin n → Fin n)
def conjByExp (a : Fin n → O) : SquareMatrix n O :=
  truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ) a * g * truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ).reverse (-a)
def rootCoeff2 (M : SquareMatrix n O) (i : Fin n) : O :=
  Ring.inverse (PureShimura2.killingMatrix2 H.L O i (op i)) * ((torusElement2 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace
open Classical in
def torusConjStep (a : Fin n → O) : Fin n → O := fun i =>
  if H.wt i ≠ 0 ∧ H.wt i ∈ Λ then
    a i - Ring.inverse (((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * rootCoeff2 H u₀ op (conjByExp H Λ g a) i else 0

variable {H Λ u₀ g op} {I : Ideal O}

theorem sum_neg_sub_smul (L : List (Fin n)) (a b : Fin n → O) :
    (L.map fun j => ((-a) j - (-b) j) • ad H.L O (Pi.single j 1)).sum = -(L.map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum := by
  induction L with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.sum_cons, ih, Pi.neg_apply, neg_add]
    congr 1
    rw [← neg_smul]; congr 1; ring

theorem torusElt_inv_mul (u : Fin l → Oˣ) : torusElement2 H u⁻¹ * torusElement2 H u = 1 := by
  rw [torusElem_mul, inv_mul_cancel, torusElem_one]

theorem conjByExp_close (hg : matEntriesIn I (g - torusElement2 H u₀)) {a : Fin n → O} (ha : ∀ i, a i ∈ I) :
    matEntriesIn I (conjByExp H Λ g a - torusElement2 H u₀) := by
  set k := truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ) a
  set k' := truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ).reverse (-a)
  have h1 : matEntriesIn I (k - 1) := truncExpProd_sub_one_mem _ ha
  have h2 : matEntriesIn I (k' - 1) := truncExpProd_sub_one_mem _ fun i => neg_mem (ha i)
  rw [conjByExp, show k * g * k' - torusElement2 H u₀ = (k - 1) * g * k' + (g - torusElement2 H u₀) * k' + torusElement2 H u₀ * (k' - 1) by noncomm_ring]
  exact matEntriesIn_add (matEntriesIn_add (matEntriesIn_mul_right (matEntriesIn_mul_right h1)) (matEntriesIn_mul_right hg)) (matEntriesIn_mul_left h2)

theorem conjByExp_sub_linear (hg : matEntriesIn I (g - torusElement2 H u₀)) {m : ℕ} {a b : Fin n → O} (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i - b i ∈ I ^ m) :
    matEntriesIn (I ^ (m + 1)) (conjByExp H Λ g a - conjByExp H Λ g b - (((rootIdxIn H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * torusElement2 H u₀ -
      torusElement2 H u₀ * ((rootIdxIn H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum)) := by
  set S := ((rootIdxIn H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum
  set ka2 := truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ) a
  set kb2 := truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ) b
  set ka' := truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ).reverse (-a)
  set kb' := truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ).reverse (-b)
  set t₀ := torusElement2 H u₀
  have hS : matEntriesIn (I ^ m) S := matEntriesIn_list_sum fun M hM => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hM
    exact matEntriesIn_smul (hab j) _
  have d1 : matEntriesIn (I ^ (m + 1)) (ka2 - kb2 - S) := truncExpProd_sub_linear _ ha hb hab
  have d2 : matEntriesIn (I ^ (m + 1)) (ka' - kb' - -S) := by
    have := truncExpProd_sub_linear (h2 := Ring.inverse 2) (H := H) (rootIdxIn H Λ).reverse (a := -a) (b := -b) (fun i => neg_mem (ha i))
      (fun i => neg_mem (hb i)) (fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg]; rw [← neg_sub]; exact neg_mem (hab i))
    rwa [sum_neg_sub_smul, List.map_reverse, List.sum_reverse] at this
  have hD : matEntriesIn (I ^ m) (ka' - kb') := by
    rw [show ka' - kb' = (ka' - kb' - -S) + -S by abel]
    exact matEntriesIn_add (matEntriesIn_mono (Ideal.pow_le_pow_right m.le_succ) d2) (by
      rw [← zero_sub]; exact matEntriesIn_sub matEntriesIn_zero hS)
  have hKaCong : matEntriesIn I (ka' - 1) := truncExpProd_sub_one_mem _ fun i => neg_mem (ha i)
  have hKbCong : matEntriesIn I (kb2 - 1) := truncExpProd_sub_one_mem _ hb
  rw [conjByExp, conjByExp]
  rw [show ka2 * g * ka' - kb2 * g * kb' - (S * t₀ - t₀ * S) = (ka2 - kb2 - S) * g * ka' + S * (g - t₀) * ka' +
      S * t₀ * (ka' - 1) + (kb2 - 1) * g * (ka' - kb') + (g - t₀) * (ka' - kb') + t₀ * (ka' - kb' - -S) by noncomm_ring]
  refine matEntriesIn_add (matEntriesIn_add (matEntriesIn_add (matEntriesIn_add (matEntriesIn_add ?_ ?_) ?_) ?_) ?_) (matEntriesIn_mul_left d2)
  · exact matEntriesIn_mul_right (matEntriesIn_mul_right d1)
  · rw [pow_succ]; exact matEntriesIn_mul_right (matEntriesIn_mul_mul hS hg)
  · rw [pow_succ]; exact matEntriesIn_mul_mul (matEntriesIn_mul_right hS) hKaCong
  · rw [pow_succ']; exact matEntriesIn_mul_mul (matEntriesIn_mul_right hKbCong) hD
  · rw [pow_succ']; exact matEntriesIn_mul_mul hg hD

theorem eq_of_opposite {i j : Fin n} (hi : H.wt i ≠ 0) (h : H.wt j + H.wt (op i) = 0) (hab2 : H.wt i + H.wt (op i) = 0) : j = i :=
  H.one j i (by rw [eq_neg_of_add_eq_zero_left h, eq_neg_of_add_eq_zero_left hab2]) (by
    rw [eq_neg_of_add_eq_zero_left h, ← eq_neg_of_add_eq_zero_left hab2]; exact hi)

theorem trace_commutator_coeff (hab2 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n}
    (d : Fin n → O) (hiMem2 : i ∈ rootIdxIn H Λ) :
    ((torusElement2 H u₀⁻¹ * (((rootIdxIn H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum * torusElement2 H u₀ -
      torusElement2 H u₀ * ((rootIdxIn H Λ).map fun j => d j • ad H.L O (Pi.single j 1)).sum)) * ad H.L O (Pi.single (op i) 1)).trace =
      d i * ((((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * PureShimura2.killingMatrix2 H.L O i (op i)) := by
  classical
  have hWtNe : H.wt i ≠ 0 := ((mem_rootIdxIn H Λ i).1 hiMem2).1
  have e1 : ∀ j, torusElement2 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * torusElement2 H u₀) = ((selectCoordinateBlock u₀⁻¹ (H.wt j) : Oˣ) : O) • ad H.L O (Pi.single j 1) := by
    intro j
    rw [← mul_assoc, torusElt_mul_ad_single, smul_mul_assoc, mul_assoc, torusElt_inv_mul, mul_one]
  have e2 : ∀ j, ((torusElement2 H u₀⁻¹ * (ad H.L O (Pi.single j 1) * torusElement2 H u₀ - torusElement2 H u₀ * ad H.L O (Pi.single j 1))) *
      ad H.L O (Pi.single (op i) 1)).trace = (((selectCoordinateBlock u₀⁻¹ (H.wt j) : Oˣ) : O) - 1) * PureShimura2.killingMatrix2 H.L O j (op i) := by
    intro j
    rw [mul_sub, e1, ← mul_assoc, torusElt_inv_mul, one_mul, sub_mul, trace_sub, smul_mul_assoc, trace_smul, trace_ad_single_mul,
      smul_eq_mul]
    ring
  simp only [rootIdxIn, Finset.sum_map_toList]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul, trace_sum]
  rw [Finset.sum_eq_single i]
  · rw [show d i • ad H.L O (Pi.single i 1) * torusElement2 H u₀ - torusElement2 H u₀ * (d i • ad H.L O (Pi.single i 1)) =
      d i • (ad H.L O (Pi.single i 1) * torusElement2 H u₀ - torusElement2 H u₀ * ad H.L O (Pi.single i 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul]
  · intro j _ hj
    rw [show d j • ad H.L O (Pi.single j 1) * torusElement2 H u₀ - torusElement2 H u₀ * (d j • ad H.L O (Pi.single j 1)) =
      d j • (ad H.L O (Pi.single j 1) * torusElement2 H u₀ - torusElement2 H u₀ * ad H.L O (Pi.single j 1)) by
        rw [smul_sub, smul_mul_assoc, mul_smul_comm], mul_smul_comm, smul_mul_assoc, trace_smul, e2, smul_eq_mul,
      killing_eq_zero_of_not_opposite (fun h => hj (eq_of_opposite hWtNe h (hab2 i))), mul_zero, mul_zero]
  · intro h; exact absurd (by simpa using (mem_rootIdxIn H Λ i).1 hiMem2) h
end MatrixReduction

section LieAlgebraBounds
open PureShimura2.L PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel
variable {H : WeightedLieData n l} {Λ : AuxVar2 l} {u₀ : Fin l → Oˣ} {g : SquareMatrix n O} {op : Fin n → Fin n} {I : Ideal O}

theorem exists_conj_trace_vanish [IsAdicComplete I O] (hab2 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura2.killingMatrix2 H.L O i (op i)))
    (hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O) - 1))
    (hg : matEntriesIn I (g - torusElement2 H u₀)) :
    ∃ L : Fin n → O, (∀ i, L i ∈ I) ∧ ∀ i ∈ rootIdxIn H Λ,
      ((torusElement2 H u₀⁻¹ * conjByExp H Λ g L - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0 := by
  classical
  have hz : ∀ M : SquareMatrix n O, torusElement2 H u₀⁻¹ * M - 1 = torusElement2 H u₀⁻¹ * (M - torusElement2 H u₀) := fun M => by rw [mul_sub, torusElt_inv_mul]
  have hMemIdeal5 : ∀ a : Fin n → O, (∀ i, a i ∈ I) → ∀ i, torusConjStep H Λ u₀ g op a i ∈ I := by
    intro a ha i
    simp only [torusConjStep]
    split_ifs with hi
    · refine I.sub_mem (ha i) (I.mul_mem_left _ (I.mul_mem_left _ ?_))
      rw [hz]
      exact trace_mem (matEntriesIn_mul_right (matEntriesIn_mul_left (conjByExp_close hg ha)))
    · exact I.zero_mem
  have hDiffPow : ∀ (m : ℕ) (a b : Fin n → O), (∀ i, a i ∈ I) → (∀ i, b i ∈ I) → (∀ i, a i - b i ∈ I ^ m) →
      ∀ i, torusConjStep H Λ u₀ g op a i - torusConjStep H Λ u₀ g op b i ∈ I ^ (m + 1) := by
    intro m a b ha hb hab i
    simp only [torusConjStep]
    split_ifs with hi
    · have hR := conjByExp_sub_linear (Λ := Λ) hg ha hb hab
      have hApprox := trace_commutator_coeff (Λ := Λ) (u₀ := u₀) hab2 (fun j => a j - b j) ((mem_rootIdxIn H Λ i).2 hi)
      beta_reduce at hApprox
      have hr := trace_mem (matEntriesIn_mul_right (N := ad H.L O (Pi.single (op i) 1)) (matEntriesIn_mul_left (M := torusElement2 H u₀⁻¹) hR))
      set χ := ((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O)
      set κ := PureShimura2.killingMatrix2 H.L O i (op i)
      have key : rootCoeff2 H u₀ op (conjByExp H Λ g a) i - rootCoeff2 H u₀ op (conjByExp H Λ g b) i = Ring.inverse κ *
          (((torusElement2 H u₀⁻¹ * (conjByExp H Λ g a - conjByExp H Λ g b - (((rootIdxIn H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * torusElement2 H u₀ -
            torusElement2 H u₀ * ((rootIdxIn H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
            (a i - b i) * ((χ - 1) * κ)) := by
        rw [← hApprox]
        simp only [rootCoeff2, mul_sub, sub_mul, trace_sub]
        ring
      have e : a i - Ring.inverse (χ - 1) * rootCoeff2 H u₀ op (conjByExp H Λ g a) i -
          (b i - Ring.inverse (χ - 1) * rootCoeff2 H u₀ op (conjByExp H Λ g b) i) =
          -(Ring.inverse (χ - 1) * Ring.inverse κ) * ((torusElement2 H u₀⁻¹ * (conjByExp H Λ g a - conjByExp H Λ g b -
            (((rootIdxIn H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum * torusElement2 H u₀ -
            torusElement2 H u₀ * ((rootIdxIn H Λ).map fun j => (a j - b j) • ad H.L O (Pi.single j 1)).sum))) * ad H.L O (Pi.single (op i) 1)).trace +
          (a i - b i) * (1 - (Ring.inverse (χ - 1) * (χ - 1)) * (Ring.inverse κ * κ)) := by
        linear_combination (-Ring.inverse (χ - 1)) * key
      rw [e, Ring.inverse_mul_cancel _ (hχ i hi.1 hi.2), Ring.inverse_mul_cancel _ (hκ i hi.1), mul_one, sub_self, mul_zero, add_zero]
      exact Ideal.mul_mem_left _ _ hr
    · simp
  obtain ⟨L, hL, hfix⟩ := exists_adic_fixed_point I (torusConjStep H Λ u₀ g op) hMemIdeal5 hDiffPow
  refine ⟨L, hL, fun i hi => ?_⟩
  have hi' := (mem_rootIdxIn H Λ i).1 hi
  have h0 := congrFun hfix i
  simp only [torusConjStep, hi', ne_eq, not_false_eq_true, and_self, if_true, sub_eq_self] at h0
  have h1 : rootCoeff2 H u₀ op (conjByExp H Λ g L) i = 0 := by
    have := congrArg ((((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) * ·) h0
    simpa only [mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hχ i hi'.1 hi'.2), one_mul] using this
  have h2 := congrArg (PureShimura2.killingMatrix2 H.L O i (op i) * ·) h1
  simpa only [rootCoeff2, mul_zero, ← mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi'.1), one_mul] using h2
end LieAlgebraBounds

section PointFiltration
open PureShimura2.L PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel
variable {H : WeightedLieData n l} {Λ : AuxVar2 l} {I : Ideal O}

theorem exists_cartan_coweights (σ : Std H) : ∃ weightCoeffs : Fin n → Fin l → ℤ, ∀ j, H.wt j = 0 → ∀ a, H.L.c j a a = H.wt a ⬝ᵥ weightCoeffs j := by
  choose b hb using σ.base.1
  refine ⟨fun j k => H.L.c j (b k) (b k), fun j hj a => ?_⟩
  obtain ⟨t, ht⟩ := σ.ratio_scalar_descends (y := (Pi.single j 1 : Vec2 n ℝ)) (fun i hi => by
    rw [Pi.single_apply, if_neg (fun e : i = j => hi (by rw [e]; exact hj))])
  have hd : ∀ a, ((H.L.c j a a : ℤ) : ℝ) = ∑ k, (H.wt a k : ℝ) * t k := fun a => by
    have := congrFun (congrFun ht a) a
    rw [coeff_operator_eigen_eq, Matrix.map_apply] at this
    rw [this]; simp [degree4, dotProduct]
  have htEq : ∀ k, t k = ((H.L.c j (b k) (b k) : ℤ) : ℝ) := fun k => by
    rw [hd, hb]; simp [Pi.single_apply]
  apply Int.cast_injective (α := ℝ)
  rw [hd]; simp [dotProduct, htEq]

theorem unit_zpow_linear_approx {J : Ideal O} {τ : O} (hτ : τ ∈ J) (v : Oˣ) (hWitness : (v : O) = 1 + τ) (z : ℤ) :
    ((v ^ z : Oˣ) : O) - (1 + (z : O) * τ) ∈ J * J := by
  have hB : ((v⁻¹ : Oˣ) : O) * (1 + τ) = 1 := by rw [← hWitness, Units.inv_mul]
  have hInvSub : ((v⁻¹ : Oˣ) : O) - (1 - τ) = ((v⁻¹ : Oˣ) : O) * (τ * τ) := by linear_combination (1 - τ) * hB
  have hTauSq : τ * τ ∈ J * J := Ideal.mul_mem_mul hτ hτ
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [_root_.zpow_add_one, Units.val_mul, hWitness]
    convert_to (((v ^ (k : ℤ) : Oˣ) : O) - (1 + ((k : ℤ) : O) * τ)) * (1 + τ) + ((k : ℤ) : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    exact add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ hTauSq)
  | pred k ih =>
    rw [_root_.zpow_sub_one, Units.val_mul]
    convert_to (((v ^ (-(k : ℤ)) : Oˣ) : O) - (1 + ((-(k : ℤ) : ℤ) : O) * τ)) * ((v⁻¹ : Oˣ) : O) +
      (1 - (k : O) * τ) * (((v⁻¹ : Oˣ) : O) - (1 - τ)) + (k : O) * (τ * τ) ∈ J * J using 1
    · push_cast; ring
    rw [hInvSub]
    exact add_mem (add_mem (Ideal.mul_mem_right _ _ ih) (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ hTauSq)))
      (Ideal.mul_mem_left _ _ hTauSq)

theorem unitPow_linear_approx {J : Ideal O} {τ : Fin l → O} (hτ : ∀ k, τ k ∈ J) (v : Fin l → Oˣ) (hWitness : ∀ k, (v k : O) = 1 + τ k)
    (z : Fin l → ℤ) : ((selectCoordinateBlock v z : Oˣ) : O) - (1 + ∑ k, (z k : O) * τ k) ∈ J * J := by
  classical
  have : ∀ s : Finset (Fin l), ((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k) ∈ J * J := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk, Units.val_mul]
      have hb : ∑ k ∈ s, (z k : O) * τ k ∈ J := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hτ k)
      convert_to (((v k ^ z k : Oˣ) : O) - (1 + (z k : O) * τ k)) * ((∏ k ∈ s, v k ^ z k : Oˣ) : O) +
        (1 + (z k : O) * τ k) * (((∏ k ∈ s, v k ^ z k : Oˣ) : O) - (1 + ∑ k ∈ s, (z k : O) * τ k)) +
        ((z k : O) * τ k) * (∑ k ∈ s, (z k : O) * τ k) ∈ J * J using 1
      · ring
      exact add_mem (add_mem (Ideal.mul_mem_right _ _ (unit_zpow_linear_approx (hτ k) (v k) (hWitness k) (z k))) (Ideal.mul_mem_left _ _ ih))
        (Ideal.mul_mem_mul (Ideal.mul_mem_left _ _ (hτ k)) hb)
  exact this Finset.univ

theorem torusElt_sub_one (v : Fin l → Oˣ) : torusElement2 H v - 1 = diagonal fun a => ((selectCoordinateBlock v (H.wt a) : Oˣ) : O) - 1 := by
  rw [torusElement2, ← diagonal_one, diagonal_sub]

theorem trace_ad_mul_single_opposite {op : Fin n → Fin n} (hab2 : ∀ i, H.wt i + H.wt (op i) = 0) {i : Fin n} (hi : H.wt i ≠ 0) (w : Vec2 n O) :
    (ad H.L O w * ad H.L O (Pi.single (op i) 1)).trace = w i * PureShimura2.killingMatrix2 H.L O i (op i) := by
  classical
  rw [ad_mulVec_eq_conj, Finset.sum_mul, trace_sum, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, trace_smul, trace_ad_single_mul, smul_eq_mul]
  · intro j _ hj
    rw [smul_mul_assoc, trace_smul, trace_ad_single_mul, killing_eq_zero_of_not_opposite (fun h => hj (eq_of_opposite hi h (hab2 i))), smul_zero]
  · simp

theorem torus_approx_step [IsAdicComplete I O] (γ : AdmissibleRing H O) {op : Fin n → Fin n} (hab2 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura2.killingMatrix2 H.L O i (op i))) {u₀ : Fin l → Oˣ} {M : SquareMatrix n O}
    (hM : M ∈ G H Λ (⊤ : Subring O))
    (hTraceZero6 : ∀ i ∈ rootIdxIn H Λ, ((torusElement2 H u₀⁻¹ * M - 1) * ad H.L O (Pi.single (op i) 1)).trace = 0)
    {m : ℕ} {u₁ : Fin l → Oˣ} (h1 : matEntriesIn I (torusElement2 H u₁ - torusElement2 H u₀)) (h2 : matEntriesIn (I ^ (m + 1)) (M - torusElement2 H u₁)) :
    ∃ secondSeq : Fin l → Oˣ, matEntriesIn I (torusElement2 H secondSeq - torusElement2 H u₀) ∧ matEntriesIn (I ^ (m + 1 + 1)) (M - torusElement2 H secondSeq) := by
  classical
  set J := I ^ (m + 1) with hIndexJ
  have hJI : J ≤ I := Ideal.pow_le_self (Nat.succ_ne_zero m)
  have hJSqLe : J * J ≤ I ^ (m + 1 + 1) := by rw [hIndexJ, ← pow_add]; exact Ideal.pow_le_pow_right (by omega)
  set N := torusElement2 H u₁⁻¹ * M with hN
  set Y := N - 1 with hYDef
  have hMN : M = torusElement2 H u₁ * N := by rw [hN, ← mul_assoc, torusElem_mul_inv, one_mul]
  have hNEq : N = 1 + Y := by rw [hYDef]; abel
  have hNMem : N ∈ G H Λ (⊤ : Subring O) := mul_mem (T_le_G (torusElt_mem_torus _)) hM
  have hY : matEntriesIn J Y := by
    rw [show Y = torusElement2 H u₁⁻¹ * (M - torusElement2 H u₁) by rw [hYDef, hN, mul_sub, torusElt_inv_mul]]
    exact matEntriesIn_mul_left h2
  have hNProp : harm H.L N := homogeneous_of_mem γ.toTaggedIndex hNMem
  have hd : ∀ j, matEntriesIn (J * J) (ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y)) := by
    intro j
    have hN1 := hNProp (Pi.single j 1)
    rw [hNEq, add_mulVec, one_mulVec, ad_add] at hN1
    rw [show ad H.L O (Y *ᵥ Pi.single j 1) - (Y * ad H.L O (Pi.single j 1) - ad H.L O (Pi.single j 1) * Y) =
      -((1 + Y) * ad H.L O (Pi.single j 1) - (ad H.L O (Pi.single j 1) + ad H.L O (Y *ᵥ Pi.single j 1)) * (1 + Y)) -
        ad H.L O (Y *ᵥ Pi.single j 1) * Y by noncomm_ring, hN1, sub_self, neg_zero, zero_sub, ← zero_sub]
    exact matEntriesIn_sub matEntriesIn_zero (matEntriesIn_mul_mul (ad_entriesIn (matEntriesIn_mulVec hY _)) hY)
  obtain ⟨w, hw, hwCong⟩ := exists_ad_approx_of_derivation γ.toTaggedIndex hY hd
  have hAdDifference : matEntriesIn (I ^ (m + 1 + 1)) (Y - ad H.L O w) := matEntriesIn_mono hJSqLe hwCong
  have hUCong : matEntriesIn I (torusElement2 H (u₀⁻¹ * u₁) - 1) := by
    rw [show torusElement2 H (u₀⁻¹ * u₁) - 1 = torusElement2 H u₀⁻¹ * (torusElement2 H u₁ - torusElement2 H u₀) by rw [mul_sub, torusElt_inv_mul, torusElem_mul]]
    exact matEntriesIn_mul_left h1
  have hwr : ∀ i, H.wt i ≠ 0 → w i ∈ I ^ (m + 1 + 1) := by
    intro i hi
    have hWtOpNe : H.wt (op i) ≠ 0 := fun e => hi (by simpa [e] using hab2 i)
    by_cases hΛ : H.wt i ∈ Λ
    · have h0 := hTraceZero6 i ((mem_rootIdxIn H Λ i).2 ⟨hi, hΛ⟩)
      set E := ad H.L O (Pi.single (op i) 1)
      have e1 : torusElement2 H u₀⁻¹ * M - 1 = (torusElement2 H (u₀⁻¹ * u₁) - 1) + (torusElement2 H (u₀⁻¹ * u₁) - 1) * Y + (Y - ad H.L O w) + ad H.L O w := by
        rw [hMN, hNEq, ← torusElem_mul]; noncomm_ring
      rw [e1, add_mul, add_mul, add_mul, trace_add, trace_add, trace_add, trace_ad_mul_single_opposite hab2 hi] at h0
      rw [torusElt_sub_one (H := H) (u₀⁻¹ * u₁), trace_diagonal_mul_ad hWtOpNe, zero_add] at h0
      rw [← torusElt_sub_one (H := H) (u₀⁻¹ * u₁)] at h0
      have hx : w i * PureShimura2.killingMatrix2 H.L O i (op i) ∈ I ^ (m + 1 + 1) := by
        rw [show w i * PureShimura2.killingMatrix2 H.L O i (op i) = -(((torusElement2 H (u₀⁻¹ * u₁) - 1) * Y * E).trace + ((Y - ad H.L O w) * E).trace) by
          linear_combination h0]
        refine neg_mem (add_mem ?_ (trace_mem (matEntriesIn_mul_right hAdDifference)))
        rw [show m + 1 + 1 = 1 + (m + 1) by omega, pow_add, pow_one]
        exact trace_mem (matEntriesIn_mul_right (matEntriesIn_mul_mul hUCong hY))
      rw [show w i = w i * PureShimura2.killingMatrix2 H.L O i (op i) * Ring.inverse (PureShimura2.killingMatrix2 H.L O i (op i)) by
        rw [mul_assoc, Ring.mul_inverse_cancel _ (hκ i hi), mul_one]]
      exact Ideal.mul_mem_right _ _ hx
    · obtain ⟨mm, ν, cr⟩ := γ.standard_statement.coordStepRel_spec hi (hab2 i)
      obtain ⟨a, ha⟩ := mid cr
      have hwa : H.wt a = H.wt i + H.wt (op i) := H.inducedMap i (op i) a ha
      have hYMem14 : Y ∈ TaggedSlotIndex H O Λ := sub_mem (mem_weightSpace_of_mem hNMem) (by rw [← diagonal_one]; exact diagonal_mem_weightSpace (zero_mem Λ) _)
      have hYZero : Y a (op i) = 0 := hYMem14 a (op i) (by rw [hwa, add_sub_cancel_right]; exact hΛ)
      have hAdEntry : ad H.L O w a (op i) = w i * (H.L.c i a (op i) : O) := by
        rw [ad_apply4, Finset.sum_eq_single i]
        · intro k _ hk
          have : H.L.c k a (op i) = 0 := by
            by_contra hc
            have e := H.inducedMap k (op i) a hc
            rw [hwa] at e
            exact hk (H.one k i (add_right_cancel e).symm (by rw [(add_right_cancel e).symm]; exact hi))
          rw [this, Int.cast_zero, mul_zero]
        · simp
      have hx := hAdDifference a (op i)
      rw [Matrix.sub_apply, hYZero, hAdEntry, zero_sub] at hx
      have hu := γ.str i a (op i) ha
      rw [show w i = -(-(w i * (H.L.c i a (op i) : O))) * Ring.inverse ((H.L.c i a (op i) : ℤ) : O) by
        rw [neg_neg, mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]]
      exact Ideal.mul_mem_right _ _ (neg_mem hx)
  obtain ⟨weightCoeffs, hPart⟩ := exists_cartan_coweights γ.standard_statement
  set zeroWeightPart : Vec2 n O := fun j => if H.wt j = 0 then w j else 0 with hHtBound
  have hPointFiltration : vecEntriesIn J zeroWeightPart := fun j => by
    simp only [hHtBound]; split_ifs
    · exact hw j
    · exact J.zero_mem
  have hDiffMem : vecEntriesIn (I ^ (m + 1 + 1)) (w - zeroWeightPart) := fun j => by
    simp only [hHtBound, Pi.sub_apply]; split_ifs with hj
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact hwr j hj
  set τ : Fin l → O := fun k => ∑ j, zeroWeightPart j * (weightCoeffs j k : O) with hTauDef2
  have hτ : ∀ k, τ k ∈ J := fun k => Ideal.sum_mem _ fun j _ => J.mul_mem_right _ (hPointFiltration j)
  have hAdDiag : ad H.L O zeroWeightPart = diagonal fun a => ∑ k, (H.wt a k : O) * τ k := by
    ext a b
    rw [ad_apply4, diagonal_apply]
    split_ifs with hab
    · subst hab
      have : ∀ j, zeroWeightPart j * (H.L.c j a a : O) = ∑ k, (H.wt a k : O) * (zeroWeightPart j * (weightCoeffs j k : O)) := fun j => by
        by_cases hj : H.wt j = 0
        · rw [hPart j hj a]; simp only [dotProduct]; push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        · simp [hHtBound, hj]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
      simp only [hTauDef2, Finset.mul_sum]
    · refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : H.wt j = 0
      · rw [zero_weight_bracket_offdiag hj hab, Int.cast_zero, mul_zero]
      · simp [hHtBound, hj]
  have hLeJacobson : I ≤ (⊥ : Ideal O).jacobson := IsAdicComplete.le_jacobson_bot I
  let v : Fin l → Oˣ := fun k => (Ideal.mem_jacobson_bot.1 (hLeJacobson (hJI (hτ k))) 1).unit
  have hWitness : ∀ k, (v k : O) = 1 + τ k := fun k => by simp [v, add_comm]
  have hApproxCong : matEntriesIn (J * J) (torusElement2 H v - (1 + ad H.L O zeroWeightPart)) := by
    rw [hAdDiag, ← diagonal_one, diagonal_add, torusElement2, diagonal_sub]
    intro a b
    rw [diagonal_apply]
    split_ifs with hab
    · exact unitPow_linear_approx hτ v hWitness (H.wt a)
    · exact (J * J).zero_mem
  refine ⟨u₁ * v, ?_, ?_⟩
  · rw [← torusElem_mul, show torusElement2 H u₁ * torusElement2 H v - torusElement2 H u₀ = torusElement2 H u₁ * ((torusElement2 H v - (1 + ad H.L O zeroWeightPart)) + ad H.L O zeroWeightPart) + (torusElement2 H u₁ - torusElement2 H u₀) by
      noncomm_ring]
    exact matEntriesIn_add (matEntriesIn_mul_left (matEntriesIn_add (matEntriesIn_mono (le_trans Ideal.mul_le_right hJI) hApproxCong)
      (matEntriesIn_mono hJI (ad_entriesIn hPointFiltration)))) h1
  · rw [← torusElem_mul, hMN, hNEq]
    rw [show torusElement2 H u₁ * (1 + Y) - torusElement2 H u₁ * torusElement2 H v = torusElement2 H u₁ * ((Y - ad H.L O w) + ad H.L O (w - zeroWeightPart) - (torusElement2 H v - (1 + ad H.L O zeroWeightPart))) by
      rw [ad_sub]; noncomm_ring]
    exact matEntriesIn_mul_left (matEntriesIn_sub (matEntriesIn_add hAdDifference (ad_entriesIn hDiffMem)) (matEntriesIn_mono hJSqLe hApproxCong))
end PointFiltration

section GradedEstimates
open PureShimura2.L PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel
variable {H : WeightedLieData n l} {Λ : AuxVar2 l} {I : Ideal O}

theorem exists_conj_to_torus_of_regular [IsAdicComplete I O] (γ : AdmissibleRing H O) {op : Fin n → Fin n} (hab2 : ∀ i, H.wt i + H.wt (op i) = 0)
    (hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura2.killingMatrix2 H.L O i (op i))) (t₀ : SquareMatrix n O) (ht₀ : t₀ ∈ T H (⊤ : Subring O))
    (hreg : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) (g : SquareMatrix n O) (hgMem4 : g ∈ G H Λ (⊤ : Subring O))
    (hcg : EntrywiseCongrMod I g t₀) : ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), EntrywiseCongrMod I k 1 ∧ k * g = t * k := by
  classical
  obtain ⟨u₀, -, rfl⟩ := mem_torus_iff.1 ht₀
  have hχ : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O) - 1) := by
    intro i hi hΛ
    have h := hreg i hi hΛ
    simp only [torusElement2, diagonal_apply_eq] at h
    have e : ((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O) * ((selectCoordinateBlock u₀ (H.wt i) : Oˣ) : O) = 1 := by
      rw [← Units.val_mul, ← unitPow_mul, inv_mul_cancel]; simp [selectCoordinateBlock]
    rw [show ((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O) - 1 = -(((selectCoordinateBlock u₀⁻¹ (H.wt i) : Oˣ) : O) * (((selectCoordinateBlock u₀ (H.wt i) : Oˣ) : O) - 1)) by
      linear_combination e]
    exact ((Units.isUnit _).mul h).neg
  have hg : matEntriesIn I (g - torusElement2 H u₀) := hcg
  obtain ⟨L, hL, hTraceZero6⟩ := exists_conj_trace_vanish (Λ := Λ) hab2 hκ hχ hg
  have hsL : ∀ i ∈ rootIdxIn H Λ, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => (mem_rootIdxIn H Λ i).1 hi
  have hRevSpec : ∀ i ∈ (rootIdxIn H Λ).reverse, H.wt i ≠ 0 ∧ H.wt i ∈ Λ := fun i hi => hsL i (List.mem_reverse.1 hi)
  set k := truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ) L
  set k' := truncExpProd H (Ring.inverse 2) (rootIdxIn H Λ).reverse (-L)
  have hMulInv : k * k' = 1 := truncExpProd_mul_reverse_neg γ.toTaggedIndex _ (fun i hi => (hsL i hi).1) L
  have hInvMul : k' * k = 1 := by
    have := truncExpProd_mul_reverse_neg γ.toTaggedIndex (rootIdxIn H Λ).reverse (fun i hi => (hRevSpec i hi).1) (-L)
    rwa [List.reverse_reverse, neg_neg] at this
  have hM : conjByExp H Λ g L ∈ G H Λ (⊤ : Subring O) := mul_mem (mul_mem (truncExpProd_mem _ hsL L) hgMem4) (truncExpProd_mem _ hRevSpec (-L))
  have hApproxSeq : ∀ m : ℕ, ∃ u₁ : Fin l → Oˣ, matEntriesIn I (torusElement2 H u₁ - torusElement2 H u₀) ∧ matEntriesIn (I ^ (m + 1)) (conjByExp H Λ g L - torusElement2 H u₁) := by
    intro m
    induction m with
    | zero => exact ⟨u₀, by rw [sub_self]; exact matEntriesIn_zero, by rw [zero_add, pow_one]; exact conjByExp_close hg hL⟩
    | succ m ih =>
      obtain ⟨u₁, h1, h2⟩ := ih
      exact torus_approx_step γ hab2 hκ hM hTraceZero6 h1 h2
  have hSmodIff : ∀ (J : Ideal O) (x z : O), x ≡ z [SMOD (J • ⊤ : Submodule O O)] ↔ x - z ∈ J := by
    intro J x z
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  have hoff : ∀ a b, a ≠ b → conjByExp H Λ g L a b = 0 := by
    intro a b hab
    refine IsHausdorff.haus' (I := I) _ fun m => (hSmodIff _ _ _).2 ?_
    obtain ⟨u₁, -, h2⟩ := hApproxSeq m
    have := h2 a b
    rw [Matrix.sub_apply, torusElement2, diagonal_apply_ne _ hab, sub_zero] at this
    rw [sub_zero]
    exact Ideal.pow_le_pow_right m.le_succ this
  have hDiagEq : conjByExp H Λ g L = diagonal fun a => conjByExp H Λ g L a a := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp
    · rw [diagonal_apply_ne _ hab, hoff a b hab]
  obtain ⟨M', -, hMM'⟩ := G_le_units γ.toTaggedIndex hM
  have hYMem14 : conjByExp H Λ g L ∈ TaggedSlotIndex H O {0} := by rw [hDiagEq]; exact diagonal_mem_weightSpace (Set.mem_singleton 0) _
  have hMemTorus : conjByExp H Λ g L ∈ T H (⊤ : Subring O) := γ.tor (homogeneous_of_mem γ.toTaggedIndex hM) hMM' hYMem14 fun _ => Subring.mem_top _
  refine ⟨k, truncExpProd_mem _ hsL L, _, hMemTorus, fun i j => truncExpProd_sub_one_mem _ hL i j, ?_⟩
  rw [conjByExp, mul_assoc, hInvMul, mul_one]
end GradedEstimates

open PureShimura2.L PureShimura2.FiniteGrowthAlgebra.ChevalleyHensel in
theorem gram_generation_bounds : GramDeterminantAndGenerationBounds := by
  intro n l H σ
  obtain ⟨c₀, hc₀⟩ := eventually_of_factorial_isUnit σ
  choose op hab2 hKillingNe using σ.of_equiv2
  have hKillingNe2 : ∀ i, PureShimura2.killingMatrix2 H.L ℤ i (op i) ≠ 0 := fun i h => hKillingNe i (by
    have : PureShimura2.killingMatrix2 H.L ℝ i (op i) = ((PureShimura2.killingMatrix2 H.L ℤ i (op i) : ℤ) : ℝ) := by simp [PureShimura2.killingMatrix2]
    rw [this, h, Int.cast_zero])
  obtain ⟨c1, hc1⟩ := Finite.exists_le fun i : Fin n => (PureShimura2.killingMatrix2 H.L ℤ i (op i)).natAbs
  refine ⟨c₀ + c1 + 2, by omega, fun Λ O _ I _ _ ok => ?_⟩
  have hu : IsUnit (((c₀ + c1 + 2).factorial : ℕ) : O) := ok.unit'
  have γ : AdmissibleRing H O := hc₀ _ (by omega) O hu
  have hκ : ∀ i, H.wt i ≠ 0 → IsUnit (PureShimura2.killingMatrix2 H.L O i (op i)) := fun i _ => by
    have : PureShimura2.killingMatrix2 H.L O i (op i) = ((PureShimura2.killingMatrix2 H.L ℤ i (op i) : ℤ) : O) := by simp [PureShimura2.killingMatrix2]
    rw [this]
    exact det_unit_and_eq_inv_mul_vec hu (hKillingNe2 i) ((hc1 i).trans (by omega))
  refine ⟨fun t₀ ht₀ hreg g hg hcg => exists_conj_to_torus_of_regular γ hab2 hκ t₀ ht₀ hreg g hg hcg, fun y₀ y hy0 hu' hy => ?_⟩
  exact exists_conj_into_cartan I (Ring.mul_inverse_cancel _ γ.two) y₀ y hy0 hu' hy

end PureShimura2.FiniteGrowthAlgebra
