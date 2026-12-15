/- Reading edition
Uses the cocharacter filtration to show ordered products of positive root elements give
unique coordinates on the unipotent subgroup, with factorial invertibility controlling
denominators, and transfers torus and unipotent subgroups along subring inclusions.
-/

import P.PureShimura.A.AdjointMatricesAndWeightGrading
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
variable {S : Set (Fin l → ℤ)} {ν : Fin l → ℤ} {j k : ℕ} {M M' g : SquareMatrix n R}

variable (H) in
def F (s : List (Fin n)) (a : Vec2 n R) : SquareMatrix n R := (s.map fun i => x H i (a i)).prod
theorem mem_affineLineGrading_of_le (h : M ∈ TaggedSlotIndex H R (affineLineGrading S ν k)) (e : j ≤ k) : M ∈ TaggedSlotIndex H R (affineLineGrading S ν j) :=
  mem_of_subset2 h fun _ a => ⟨a.1, (Int.ofNat_le.2 e).trans_lt a.2⟩
theorem ne_zero_of_mem_level {v} (h : v ∈ affineLineGrading S ν k) : v ≠ 0 := fun e => by have := h.2; rw [e, zero_dotProduct] at this; omega
theorem eq_zero_of_mem_all_levels (h : ∀ k, M ∈ TaggedSlotIndex H R (affineLineGrading S ν k)) : M = 0 := Matrix.ext fun i j =>
  h ((H.wt i - H.wt j) ⬝ᵥ ν).toNat i j fun a => a.2.not_ge (Int.self_le_toNat _)
theorem limMatrix_const_one : harm H.L (1 : SquareMatrix n R) := fun y => by simp
section
variable (hS : ∀ v ∈ S, ∀ w ∈ S, v + w ∈ S)
include hS
theorem mul_mem_affineLineGrading (h : M ∈ TaggedSlotIndex H R (affineLineGrading S ν j)) (h' : M' ∈ TaggedSlotIndex H R (affineLineGrading S ν k)) : M * M' ∈ TaggedSlotIndex H R (affineLineGrading S ν (j + k + 1)) :=
  mul_mem_graded_of_add_mem h h' fun v a w b => ⟨hS v a.1 w b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩
variable (H R ν) in
def unipotentRadical : Submonoid (SquareMatrix n R) where
  carrier := {g | harm H.L g ∧ g - 1 ∈ TaggedSlotIndex H R (affineLineGrading S ν 0)}
  one_mem' := ⟨limMatrix_const_one, by simp⟩
  mul_mem' := fun {a b} x y => ⟨x.1.mul y.1, by
    rw [show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by noncomm_ring]
    exact add_mem (add_mem (mem_affineLineGrading_of_le (mul_mem_affineLineGrading hS x.2 y.2) (by omega)) x.2) y.2⟩
theorem TaggedIndex.rootElt_mem_unipotentFiltration (γ : TaggedIndex H R) {i} (h : H.wt i ∈ affineLineGrading S ν 0) (a : R) : x H i a ∈ unipotentRadical H R ν hS := ⟨γ.rootElt_preserves_bracket (ne_zero_of_mem_level h) a, by
  rw [x, add_assoc, add_sub_cancel_left, pow_two (ad H.L R (Pi.single i 1))]
  exact add_mem (Submodule.smul_mem _ _ (ad_single_mem_graded h)) (Submodule.smul_mem _ _ (mem_affineLineGrading_of_le (mul_mem_affineLineGrading hS (ad_single_mem_graded h) (ad_single_mem_graded h)) (by omega)))⟩
variable (γ : TaggedIndex H R) {s : List (Fin n)}
include γ
theorem TaggedIndex.product_mem_and_invertible (h : ∀ i ∈ s, H.wt i ∈ affineLineGrading S ν 0) (a : Vec2 n R) :
    F H s a ∈ unipotentRadical H R ν hS ∧ ∃ g ∈ unipotentRadical H R ν hS, g * F H s a = 1 := by
  induction s with
  | nil => exact ⟨one_mem _, 1, one_mem _, one_mul _⟩
  | cons i s ih =>
    obtain ⟨h1, g, h2, h3⟩ := ih fun j b => h j (List.mem_cons_of_mem _ b)
    have hi := h i List.mem_cons_self
    refine ⟨mul_mem (γ.rootElt_mem_unipotentFiltration hS hi _) h1, _, mul_mem h2 (γ.rootElt_mem_unipotentFiltration hS hi (-a i)), ?_⟩
    show _ * (x H i (a i) * F H s a) = 1
    rw [mul_assoc, ← mul_assoc (x H i _), γ.root_mul_root (ne_zero_of_mem_level hi), neg_add_cancel, rootElt_zero, one_mul, h3]
theorem TaggedIndex.product_increment_mem_level (h : ∀ i ∈ s, H.wt i ∈ affineLineGrading S ν 0) (a : Vec2 n R) {y : Vec2 n R} (hy : ∀ i, H.wt i ∉ affineLineGrading S ν k → y i = 0) :
    F H s (a + y) - F H s a ∈ TaggedSlotIndex H R (affineLineGrading S ν k) ∧
      F H s (a + y) - F H s a - (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum ∈ TaggedSlotIndex H R (affineLineGrading S ν (k + 1)) := by
  induction s with
  | nil => simp [F]
  | cons i s ih =>
    have hs := fun j b => h j (List.mem_cons_of_mem _ b)
    obtain ⟨h1, h2⟩ := ih hs
    have hi := h i List.mem_cons_self
    obtain ⟨h3, h4⟩ : y i • ad H.L R (Pi.single i 1) ∈ TaggedSlotIndex H R (affineLineGrading S ν k) ∧
        x H i (a i + y i) - x H i (a i) - y i • ad H.L R (Pi.single i 1) ∈ TaggedSlotIndex H R (affineLineGrading S ν (k + 1)) := by
      by_cases b : H.wt i ∈ affineLineGrading S ν k
      · refine ⟨Submodule.smul_mem _ _ (ad_single_mem_graded b), ?_⟩
        rw [show x H i (a i + y i) - x H i (a i) - y i • ad H.L R (Pi.single i 1) =
          (Ring.inverse 2 * ((a i + y i) ^ 2 - a i ^ 2)) • (ad H.L R (Pi.single i 1) * ad H.L R (Pi.single i 1)) by
            rw [x, x, pow_two (ad H.L R (Pi.single i 1))]; generalize ad H.L R (Pi.single i 1) * ad H.L R (Pi.single i 1) = Q; generalize ad H.L R (Pi.single i 1) = P; module]
        exact Submodule.smul_mem _ _ (mem_affineLineGrading_of_le (mul_mem_affineLineGrading hS (ad_single_mem_graded b) (ad_single_mem_graded hi)) (by omega))
      · simp [hy i b]
    have h5 := add_mem (mem_affineLineGrading_of_le h4 k.le_succ) h3
    rw [sub_add_cancel] at h5
    have hAddMem := add_mem (mul_mem_affineLineGrading hS h5 (γ.product_mem_and_invertible hS hs (a + y)).1.2) (mem_affineLineGrading_of_le (mul_mem_affineLineGrading hS (γ.rootElt_mem_unipotentFiltration hS hi (a i)).2 h1) (show k + 0 + 1 ≤ _ by omega))
    simp only [F, List.map_cons, List.prod_cons, List.sum_cons, Pi.add_apply] at *
    exact ⟨by convert add_mem (add_mem (mem_affineLineGrading_of_le hAddMem (by omega)) h5) h1 using 1; noncomm_ring,
      by convert add_mem (add_mem (mem_affineLineGrading_of_le hAddMem (by omega)) h4) h2 using 1; noncomm_ring⟩
theorem TaggedIndex.change_support_weight_bound (nd : s.Nodup) (h : ∀ i, i ∈ s ↔ H.wt i ∈ affineLineGrading S ν 0) (hg : g ∈ unipotentRadical H R ν hS) :
    ∃! a : Vec2 n R, (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  have h1 := fun i => (h i).1
  have hSumAd : ∀ y : Vec2 n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, ad_mulVec_eq_conj]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  refine existsUnique_of_exists_of_unique ?_ fun a b ⟨a1, a2⟩ ⟨hbFirst, hbSecond⟩ => ?_
  · have : ∀ k, ∃ a : Vec2 n R, (∀ i, i ∉ s → a i = 0) ∧ g - F H s a ∈ TaggedSlotIndex H R (affineLineGrading S ν k) := fun k => by
      induction k with
      | zero => exact ⟨0, fun _ _ => rfl, sub_sub_sub_cancel_right g _ 1 ▸ sub_mem hg.2 (γ.product_mem_and_invertible hS h1 0).1.2⟩
      | succ k ih =>
        obtain ⟨a, a1, a2⟩ := ih
        obtain ⟨-, u, u1, hUSpec⟩ := γ.product_mem_and_invertible hS h1 a
        have hIterMem := mem_affineLineGrading_of_le (mul_mem_affineLineGrading hS u1.2 a2) (show k + 1 ≤ _ by omega)
        obtain ⟨y, hYMem, y2⟩ := exists_ad_approx_of_automorphism γ (by
          rw [sub_mul, one_mul, sub_add_cancel, mul_sub, hUSpec, add_sub_cancel]; exact u1.1.mul hg.1)
          (add_mem (mem_affineLineGrading_of_le hIterMem k.le_succ) a2)
        have hDimSplit : ∀ i, i ∉ s → y i = 0 := fun i b => γ.apply_eq_zero_of_ad_mem (mem_affineLineGrading_of_le hYMem k.zero_le) (mt (h i).2 b)
        refine ⟨a + y, fun i b => by simp [a1 i b, hDimSplit i b], ?_⟩
        convert sub_mem (sub_mem y2 hIterMem) (γ.product_increment_mem_level hS h1 a fun i => γ.apply_eq_zero_of_ad_mem hYMem).2 using 1
        rw [hSumAd y hDimSplit]; abel
    obtain ⟨a, a1, a2⟩ := this (Finset.univ.sup fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ν).toNat)
    exact ⟨a, a1, sub_eq_zero.1 (Matrix.ext fun i j => a2 i j fun c => c.2.not_ge ((Int.self_le_toNat _).trans
      (Int.ofNat_le.2 (Finset.le_sup (f := fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ν).toNat) (Finset.mem_univ (i, j))))))⟩
  · obtain ⟨y, rfl⟩ : ∃ y, b = a + y := ⟨b - a, by simp⟩
    have hDimSplit : ∀ i, i ∉ s → y i = 0 := fun i c => by simpa [a1 i c] using hbFirst i c
    rw [γ.inj (y := y) (eq_zero_of_mem_all_levels (H := H) (S := S) (ν := ν) ?_), add_zero]
    intro k
    induction k with
    | zero => exact ad_mem_graded_of_support fun i c => hDimSplit i (mt (h i).1 c)
    | succ k ih =>
      have := (γ.product_increment_mem_level hS h1 a fun i => γ.apply_eq_zero_of_ad_mem ih).2
      rwa [← a2, ← hbSecond, sub_self, zero_sub, hSumAd y hDimSplit, neg_mem_iff] at this
theorem TaggedIndex.unipotentRadical_eq_closure : unipotentRadical H R ν hS = U H ⊤ (affineLineGrading S ν 0) := by
  classical
  refine le_antisymm (fun g hg => ?_) (Submonoid.closure_le.2 (by rintro _ ⟨i, -, b, a, -, rfl⟩; exact γ.rootElt_mem_unipotentFiltration hS b a))
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.change_support_weight_bound hS (Finset.univ.filter fun i => H.wt i ∈ affineLineGrading S ν 0).nodup_toList (by simp) hg
  refine list_prod_mem fun _ b => ?_
  obtain ⟨i, c, rfl⟩ := List.mem_map.1 b
  have d := (Finset.mem_filter.1 (Finset.mem_toList.1 c)).2
  exact Submonoid.subset_closure ⟨i, ne_zero_of_mem_level d, d, _, trivial, rfl⟩
end

theorem det_unit_and_eq_inv_mul_vec {c : ℕ} (h : IsUnit (c.factorial : R)) {m : ℤ} (m0 : m ≠ 0) (hm : m.natAbs ≤ c) : IsUnit (m : R) :=
  isUnit_of_dvd_unit (by exact_mod_cast Int.cast_dvd_cast (α := R) _ _ (Int.natAbs_dvd.1
    (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 m0) hm)))) h
theorem killing_det_cast : (killingMatrix2 H.L R).det = ((killingMatrix2 H.L ℤ).det : R) := by
  rw [Int.cast_det]; rfl
theorem Std.hRelation3 (σ : Std H) {c : ℕ} (hc : (PureShimura2.killingMatrix2 H.L ℤ).det.natAbs + 3 ≤ c) (h : IsUnit (c.factorial : R)) : TaggedIndex H R :=
  ⟨by exact_mod_cast det_unit_and_eq_inv_mul_vec h (m := 2) (by norm_num) (by omega), by exact_mod_cast det_unit_and_eq_inv_mul_vec h (m := 3) (by norm_num) (by omega),
    killing_det_cast (H := H) (R := R) ▸ det_unit_and_eq_inv_mul_vec h (fun e => σ.killingMatrix2 (by rw [killing_det_cast, e, Int.cast_zero])) (by omega), fun i hi => by
      have := congrArg (Int.castRingHom R).mapMatrix (σ.ResidueVector i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from coeff_operator_eigen_eq i] at this
      rw [coeff_operator_eigen_eq]; exact this⟩
theorem withinBounds.scaleParameter {c : ℕ} {A : Subring R} (h : withinBounds c A) : IsUnit (c.factorial : A) :=
  let ⟨b, h1, h2⟩ := h; IsUnit.of_mul_eq_one_right ⟨b, h1⟩ (Subtype.ext (by simpa using h2))
theorem withinBounds.unit' {c : ℕ} {A : Subring R} (h : withinBounds c A) : IsUnit (c.factorial : R) :=
  let ⟨b, _, h2⟩ := h; IsUnit.of_mul_eq_one_right b h2

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem mapMatrix_root (h : IsUnit (2 : R)) (i) (a : R) : φ.mapMatrix (x H i a) = x H i (φ a) := by
  have e : φ.mapMatrix (ad H.L R (Pi.single i 1)) = ad H.L R' (Pi.single i 1) := by rw [coeff_operator_eigen_eq, coeff_operator_eigen_eq]; ext; simp
  have s : ∀ (b : R) (M : SquareMatrix n R), φ.mapMatrix (b • M) = φ b • φ.mapMatrix M := fun b M => by ext; simp
  rw [x, x, map_add, map_add, map_one, s, s, map_pow, e, map_mul, map_pow, show φ (Ring.inverse 2) = Ring.inverse 2 from
    (Ring.eq_mul_inverse_iff_mul_eq _ 1 _ (map_ofNat φ 2 ▸ h.map φ)).2 (by
      rw [← map_ofNat φ 2, ← map_mul, Ring.inverse_mul_cancel _ h, map_one]) |>.trans (one_mul _)]
theorem mapMatrix_tensorPow (ν) (u : Rˣ) : φ.mapMatrix (H.scale2 ν u) = H.scale2 ν (Units.map φ u) := by
  rw [RingHom.mapMatrix_apply, WeightedLieData.scale2, diagonal_map (map_zero φ), WeightedLieData.scale2]
  simp only [← map_zpow]; rfl
end
theorem unipotent_map_subtype (A : Subring R) (h : IsUnit (2 : A)) (Ψ) : (U H (⊤ : Subring A) Ψ).map A.subtype.mapMatrix = U H A Ψ := by
  refine (MonoidHom.map_mclosure _ _).trans (congrArg _ (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨i, a1, a2, a, -, rfl⟩, rfl⟩; exact ⟨i, a1, a2, a, a.2, mapMatrix_root _ h i a⟩
  · rintro ⟨i, a1, a2, a, a3, rfl⟩; exact ⟨_, ⟨i, a1, a2, ⟨a, a3⟩, trivial, rfl⟩, mapMatrix_root _ h i _⟩
theorem torus_map_subtype (A : Subring R) : (T H (⊤ : Subring A)).map A.subtype.mapMatrix = T H A := by
  refine (MonoidHom.map_mclosure _ _).trans (congrArg _ (Set.ext fun g => ⟨?_, ?_⟩))
  · rintro ⟨_, ⟨ν, u, -, -, rfl⟩, rfl⟩; exact ⟨ν, _, u.1.2, u⁻¹.1.2, mapMatrix_tensorPow _ ν u⟩
  · rintro ⟨ν, u, a1, a2, rfl⟩
    exact ⟨_, ⟨ν, ⟨⟨_, a1⟩, ⟨_, a2⟩, Subtype.ext u.3, Subtype.ext u.4⟩, trivial, trivial, rfl⟩, mapMatrix_tensorPow _ ν _⟩
theorem exists_unit_preimage_of_mem_G (A : Subring R) (h : IsUnit (2 : A)) (Λ) : (G H Λ (⊤ : Subring A)).map A.subtype.mapMatrix = G H Λ A := by
  rw [G, Submonoid.map_sup, torus_map_subtype, unipotent_map_subtype A h, G]

theorem unipotent_unique_factorization : HyperbolicityFromHeightBounds := fun n l H σ => ⟨_, Nat.succ_pos _, fun Λ R _ A ok ν s nd hs g hg => by
  have γ := σ.hRelation3 le_rfl ok.scaleParameter
  have γ' := σ.hRelation3 le_rfl ok.unit'
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  obtain ⟨g, h0, rfl⟩ := (unipotent_map_subtype A γ.two _).ge hg
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.change_support_weight_bound hS nd hs ((γ.unipotentRadical_eq_closure hS).ge h0)
  have e : A.subtype.mapMatrix (F H s a) = F H s fun i => (a i : R) := by
    rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrix_root _ γ.two i _)
  have a2 : ∀ i, i ∉ s → (a i : R) = 0 := fun i b => congrArg Subtype.val (a1 i b)
  exact ⟨_, ⟨fun i => (a i).2, a2, e⟩, fun b hb => (γ'.change_support_weight_bound hS nd hs (γ'.product_mem_and_invertible hS (fun i => (hs i).1) _).1).unique
    ⟨hb.2.1, e.symm.trans hb.2.2⟩ ⟨a2, rfl⟩⟩⟩

end PureShimura2.FiniteGrowthAlgebra
