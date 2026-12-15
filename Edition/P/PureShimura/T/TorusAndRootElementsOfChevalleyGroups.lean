/- Reading edition
Defines torus elements as diagonal unit powers along weights and proves their
multiplicativity, commutation with root elements, normalization of unipotent subgroups,
inverses in G, and induction principles over generators.
-/

import P.PureShimura.T.TorusAndRootElementCommutation
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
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
theorem exists_factorial_threshold (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → AdmissibleRing H R := by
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
theorem dotProduct_neg_of_add_eq_zero (e : H.wt i + H.wt j = 0) (ν) : H.wt j ⬝ᵥ ν = -(H.wt i ⬝ᵥ ν) := by rw [eq_neg_of_add_eq_zero_right e, neg_dotProduct]
theorem mem_of_add_eq_zero (e : H.wt i + H.wt j = 0) (h : H.wt i ∈ Λ) : H.wt j ∈ Λ := by rw [eq_neg_of_add_eq_zero_right e]; exact neg_mem h
theorem wt_ne_zero_of_add_eq_zero (e : H.wt i + H.wt j = 0) (h : H.wt i ≠ 0) : H.wt j ≠ 0 := fun a => h (by simpa [a] using e)
theorem wt_ne_zero_of_dotProduct_ne_zero (h : H.wt i ⬝ᵥ ν ≠ 0) : H.wt i ≠ 0 := fun a => h (by rw [a, zero_dotProduct])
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
theorem eq_and_wt_ne_zero_of_structureConst (hi : H.wt i = 0) {a b} (h : H.L.c i a b ≠ 0) : a = b ∧ H.wt a ≠ 0 := by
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
theorem selectCoordinateBlock_add (u : Fin l → Rˣ) (v w) : selectCoordinateBlock u (v + w) = selectCoordinateBlock u v * selectCoordinateBlock u w := by simp [selectCoordinateBlock, _root_.zpow_add, Finset.prod_mul_distrib]
theorem selectCoordinateBlock_zero (u : Fin l → Rˣ) : selectCoordinateBlock u 0 = 1 := by simp [selectCoordinateBlock]
theorem selectCoordinateBlock_mul (u u' : Fin l → Rˣ) (v) : selectCoordinateBlock (u * u') v = selectCoordinateBlock u v * selectCoordinateBlock u' v := by simp [selectCoordinateBlock, mul_zpow, Finset.prod_mul_distrib]
theorem unitPow_single (u : Fin l → Rˣ) (k) : selectCoordinateBlock u (Pi.single k 1) = u k := by
  rw [selectCoordinateBlock, Finset.prod_eq_single k (fun b _ h => by simp [h]) (by simp)]; simp
theorem selectCoordinateBlock_mem {S : Subgroup Rˣ} (h : ∀ k, u k ∈ S) (v) : selectCoordinateBlock u v ∈ S := prod_mem fun k _ => zpow_mem (h k) _
theorem selectCoordinateBlock_zpow (ν v : Fin l → ℤ) (w : Rˣ) : selectCoordinateBlock (fun k => w ^ ν k) v = w ^ (v ⬝ᵥ ν) := by
  have : ∀ (s : Finset (Fin l)) (f : Fin l → ℤ), w ^ (∑ k ∈ s, f k) = ∏ k ∈ s, w ^ f k := fun s f => by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s h ih => rw [Finset.sum_cons, Finset.prod_cons, _root_.zpow_add, ih]
  simp only [selectCoordinateBlock, dotProduct, this, ← _root_.zpow_mul, mul_comm]
variable (H) in
def torusElement2 (u : Fin l → Rˣ) : SquareMatrix n R := diagonal fun a => (selectCoordinateBlock u (H.wt a) : R)
theorem torusElement_mul (u u' : Fin l → Rˣ) : torusElement2 H u * torusElement2 H u' = torusElement2 H (u * u') := by simp [torusElement2, selectCoordinateBlock_mul]
theorem torusElement_one : torusElement2 H (1 : Fin l → Rˣ) = 1 := by simp [torusElement2, selectCoordinateBlock]
theorem torusElement_mul_inv (u : Fin l → Rˣ) : torusElement2 H u * torusElement2 H u⁻¹ = 1 := by rw [torusElement_mul, mul_inv_cancel, torusElement_one]
theorem tensorPow_eq_torusElt (ν) (w : Rˣ) : H.scale2 ν w = torusElement2 H fun k => w ^ ν k := by simp only [WeightedLieData.scale2, torusElement2, selectCoordinateBlock_zpow]
theorem mem_torus_iff : g ∈ T H A ↔ ∃ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) ∧ g = torusElement2 H u := by
  refine ⟨fun h => ?_, ?_⟩
  · unfold T at h
    induction h using Submonoid.closure_induction with
    | mem _ h =>
      obtain ⟨ν, w, a, b, rfl⟩ := h
      exact ⟨_, fun k => zpow_mem (show w ∈ A.toSubmonoid.units from ⟨a, b⟩) _, tensorPow_eq_torusElt ν w⟩
    | one => exact ⟨1, fun _ => one_mem _, torusElement_one.symm⟩
    | mul _ _ _ _ a b =>
      obtain ⟨u, a, rfl⟩ := a
      obtain ⟨v, b, rfl⟩ := b
      exact ⟨u * v, fun k => mul_mem (a k) (b k), torusElement_mul u v⟩
  · rintro ⟨u, h, rfl⟩
    have : ∀ s : Finset (Fin l), (diagonal fun a => ((∏ k ∈ s, u k ^ H.wt a k : Rˣ) : R)) ∈ T H A := fun s => by
      induction s using Finset.cons_induction with
      | empty => simpa using one_mem _
      | cons k s _ ih =>
        have m : H.scale2 (Pi.single k 1) (u k) ∈ T H A := Submonoid.subset_closure ⟨Pi.single k 1, u k, (h k).1, (h k).2, rfl⟩
        convert mul_mem m ih using 1
        simp only [WeightedLieData.scale2, diagonal_mul_diagonal, Finset.prod_cons, Units.val_mul, dotProduct_single, mul_one]
    exact this _
theorem torusElement_mem_torus (u : Fin l → Rˣ) : torusElement2 H u ∈ T H (⊤ : Subring R) := mem_torus_iff.2 ⟨u, fun _ => ⟨trivial, trivial⟩, rfl⟩
theorem torusElement_mul_ad (u : Fin l → Rˣ) (i) : torusElement2 H u * ad H.L R (Pi.single i 1) = (selectCoordinateBlock u (H.wt i) : R) • (ad H.L R (Pi.single i 1) * torusElement2 H u) := by
  rw [coeff_operator_eigen_eq]; ext a b
  by_cases e : H.L.c i a b = 0
  · simp [torusElement2, e]
  · simp only [torusElement2, diagonal_mul, mul_diagonal, Matrix.smul_apply, H.inducedMap _ _ _ e, selectCoordinateBlock_add, Units.val_mul, smul_eq_mul]; ring
theorem torus_mul_root_elt (u : Fin l → Rˣ) (i) (a : R) : torusElement2 H u * x H i a = x H i (selectCoordinateBlock u (H.wt i) * a) * torusElement2 H u := mul_rootElt_of_mul_ad (torusElement_mul_ad u i) a
theorem root_elt_mul_torus (u : Fin l → Rˣ) (i) (a : R) : x H i a * torusElement2 H u = torusElement2 H u * x H i ((selectCoordinateBlock u (H.wt i))⁻¹.1 * a) := by
  rw [torus_mul_root_elt, Units.mul_inv_cancel_left]
theorem torusElement_isHomogeneous (u : Fin l → Rˣ) : harm H.L (torusElement2 H u) := homogeneous_trans fun i => by
  rw [torusElement_mul_ad, torusElement2, diagonal_mulVec_single2, ad_smul, smul_mul_assoc]

theorem rootElt_mem_U {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Ψ) (ha : a ∈ A) : x H i a ∈ U H A Ψ := Submonoid.subset_closure ⟨i, h, h', a, ha, rfl⟩
theorem U_mono (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ PsiSub) : g ∈ U H A PsiSub :=
  (show U H A Ψ ≤ U H A PsiSub from Submonoid.closure_mono fun _ ⟨i, a, b, c⟩ => ⟨i, a, h i a b, c⟩) hg
theorem mem_upper_of_unipotent (hg : g ∈ U H A Ψ) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ 0 < H.wt i ⬝ᵥ ν) : g ∈ Upper H Λ A ν := U_mono hg h
theorem T_le_G (h : g ∈ T H A) : g ∈ G H Λ A := (le_sup_left : T H A ≤ T H A ⊔ U H A Λ) h
theorem rootElt_mem_G {a : R} (h : H.wt i ≠ 0) (h' : H.wt i ∈ Λ) (ha : a ∈ A) : x H i a ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (rootElt_mem_U h h' ha)
theorem upper_le_G (h : g ∈ Upper H Λ A ν) : g ∈ G H Λ A := (le_sup_right : U H A Λ ≤ T H A ⊔ U H A Λ) (U_mono h fun _ _ a => a.1)
theorem rootElt_mem_upper {a : R} (h' : H.wt i ∈ Λ) (h : 0 < H.wt i ⬝ᵥ ν) (ha : a ∈ A) : x H i a ∈ Upper H Λ A ν :=
  rootElt_mem_U (Ψ := {v | v ∈ Λ ∧ 0 < v ⬝ᵥ ν}) (wt_ne_zero_of_dotProduct_ne_zero h.ne') ⟨h', h⟩ ha
theorem unipotent_induction {P : SquareMatrix n R → Prop} (o : P 1) (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, P (x H i a))
    (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ U H A Ψ) : P g := by
  let S : Submonoid (SquareMatrix n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, o⟩
  have : U H A Ψ ≤ S := Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d)
  exact this h
theorem G_induction {P : SquareMatrix n R → Prop} (t : ∀ u : Fin l → Rˣ, (∀ k, u k ∈ A.toSubmonoid.units) → P (torusElement2 H u))
    (r : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a ∈ A, P (x H i a)) (m : ∀ a b, P a → P b → P (a * b)) (h : g ∈ G H Λ A) : P g := by
  let S : Submonoid (SquareMatrix n R) := ⟨⟨{g | P g}, fun a b => m _ _ a b⟩, by
    show P 1; rw [← torusElement_one (H := H)]; exact t 1 fun _ => one_mem _⟩
  have : G H Λ A ≤ S := sup_le (fun _ h => by obtain ⟨u, a, rfl⟩ := mem_torus_iff.1 h; exact t u a)
    (Submonoid.closure_le.2 (by rintro _ ⟨i, a, b, c, d, rfl⟩; exact r i a b c d))
  exact this h
theorem mem_G_of_le {A' : Subring R} (k : A ≤ A') (h : g ∈ G H Λ A) : g ∈ G H Λ A' :=
  G_induction (P := (· ∈ G H Λ A')) (fun u a => T_le_G (mem_torus_iff.2 ⟨u, fun s => ⟨k (a s).1, k (a s).2⟩, rfl⟩)) (fun _ a b _ c => rootElt_mem_G a b (k c))
    (fun _ _ => mul_mem) h
theorem exists_mul_comm_of_unipotent (S : Submonoid (SquareMatrix n R)) (h : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → ∀ a ∈ A, ∃ y ∈ S, g * x H i a = y * g)
    (hu : g' ∈ U H A Ψ) : ∃ y ∈ S, g * g' = y * g :=
  unipotent_induction (P := fun u => ∃ y ∈ S, g * u = y * g) ⟨1, one_mem _, by simp⟩ h (fun a b ⟨y, hyMem, y2⟩ ⟨z, hzMem, hzConj⟩ =>
    ⟨y * z, mul_mem hyMem hzMem, by rw [← mul_assoc, y2, mul_assoc, hzConj, mul_assoc]⟩) hu
theorem torus_mul_unipotent_eq (h : g ∈ T H A) (hu : g' ∈ U H A Ψ) : ∃ y ∈ U H A Ψ, g * g' = y * g := by
  obtain ⟨u, a, rfl⟩ := mem_torus_iff.1 h
  exact exists_mul_comm_of_unipotent _ (fun i b c d e => ⟨_, rootElt_mem_U b c (mul_mem (selectCoordinateBlock_mem a _).1 e), torus_mul_root_elt u i d⟩) hu
theorem T_le_units (h : g ∈ T H A) : ∃ g' ∈ T H A, g * g' = 1 := by
  obtain ⟨u, a, rfl⟩ := mem_torus_iff.1 h
  exact ⟨_, mem_torus_iff.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩, torusElement_mul_inv u⟩
theorem root_mul_neg (γ : TaggedIndex H R) (h : H.wt i ≠ 0) (a : R) : x H i a * x H i (-a) = 1 := by rw [γ.root_mul_root h, add_neg_cancel, rootElt_zero]
theorem mul_inv_pair {a b a' b' : SquareMatrix n R} (h : a * a' = 1) (h' : b * b' = 1) : a * b * (b' * a') = 1 := by
  rw [mul_assoc, ← mul_assoc b, h', one_mul, h]
theorem exists_inv_mem (γ : TaggedIndex H R) (h : g ∈ U H A Ψ) : ∃ g' ∈ U H A Ψ, g * g' = 1 :=
  unipotent_induction (P := fun g => ∃ g' ∈ U H A Ψ, g * g' = 1) ⟨1, one_mem _, one_mul _⟩ (fun _ a b c d => ⟨_, rootElt_mem_U a b (neg_mem d), root_mul_neg γ a c⟩)
    (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, mul_inv_pair b d⟩) h
theorem G_le_units (γ : TaggedIndex H R) (h : g ∈ G H Λ A) : ∃ g' ∈ G H Λ A, g * g' = 1 :=
  G_induction (P := fun g => ∃ g' ∈ G H Λ A, g * g' = 1) (fun u a => ⟨_, T_le_G (mem_torus_iff.2 ⟨u⁻¹, fun k => inv_mem (a k), rfl⟩), torusElement_mul_inv u⟩)
    (fun _ a b c d => ⟨_, rootElt_mem_G a b (neg_mem d), root_mul_neg γ a c⟩) (fun _ _ ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem c a, mul_inv_pair b d⟩) h
theorem isHomogeneous_of_mem (γ : TaggedIndex H R) (h : g ∈ G H Λ A) : harm H.L g :=
  G_induction (fun u _ => torusElement_isHomogeneous u) (fun _ a _ c _ => γ.rootElt_preserves_bracket a c) (fun _ _ => harm.mul) h
theorem diagonal_mem (h : 0 ∈ Ψ) (d : Fin n → R) : diagonal d ∈ TaggedSlotIndex H R Ψ := fun _ _ a => diagonal_apply_ne _ fun e => a (by simpa [e] using h)
theorem mem_weightSpace_of_mem (h : g ∈ G H Λ A) : g ∈ TaggedSlotIndex H R Λ :=
  G_induction (P := (· ∈ TaggedSlotIndex H R Λ)) (fun _ _ => diagonal_mem (zero_mem Λ) _) (fun i _ b c _ => by
    show x H i c ∈ _
    rw [x, pow_two (ad H.L R (Pi.single i 1))]
    exact add_mem (add_mem (diagonal_mem (zero_mem Λ) _) (Submodule.smul_mem _ _ (ad_single_mem_graded b)))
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
      · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (eq_and_wt_ne_zero_of_structureConst hi z).1]
    have z : ∀ a, H.wt a = 0 → H.L.c i a a = 0 := fun a f => by_contra fun z => (eq_and_wt_ne_zero_of_structureConst hi z).2 f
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
    (selectCoordinateBlock u (H.wt i)).isUnit.mul_left_cancel (by rw [← Units.val_mul, ← selectCoordinateBlock_add, f, selectCoordinateBlock_zero, ← k, op f, Units.val_one])
  have key : ∀ N : ℕ, ∀ i, 0 ≤ H.wt i → H.wt i ⬝ᵥ 1 < N → d i = selectCoordinateBlock u (H.wt i) := fun N => by
    induction N with
    | zero => exact fun i a c => (c.not_ge (dotProduct_nonneg_of_nonneg a zero_le_one)).elim
    | succ N ih =>
      intro i a c
      by_cases z : H.wt i = 0
      · rw [d1 i z, z, selectCoordinateBlock_zero, Units.val_one]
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
      exact (selectCoordinateBlock u (H.wt s)).isUnit.mul_right_cancel (by rw [← Units.val_mul, ← selectCoordinateBlock_add, ← e1, hb, unitPow_single, ← this, ← mu hs])
  have k2 : ∀ i, 0 ≤ H.wt i → d i = selectCoordinateBlock u (H.wt i) := fun i a => key ((H.wt i ⬝ᵥ 1).toNat + 1) i a (by omega)
  refine mem_torus_iff.2 ⟨u, fun k => ⟨ha _, ha _⟩, congrArg _ (funext fun i => (γ.standard_statement.base.2 i).elim (k2 i) fun a => ?_)⟩
  exact hDiagCompat ((add_comm _ _).trans (ho i)) (k2 _ (by rw [eq_neg_of_add_eq_zero_right (ho i)]; exact neg_nonneg.2 a))

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
