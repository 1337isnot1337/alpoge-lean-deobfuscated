/- Reading edition
Builds canonical ordered-product representatives with coefficients fixed by a section of R
modulo A, proves their uniqueness, and factors elements of a residue-reduction submonoid
into upper, Levi and opposite parts.
-/

import P.PureShimura.B.BoundedWordLengthsInChevalleyGroups
import P.PureShimura.U.UniformizerDataAndCoweightUniqueness
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

open IsLocalRing
variable {s : List (Fin n)} {a b y z : Vec2 n R}
theorem unipotentProduct_zero (s : List (Fin n)) : F H s (0 : Vec2 n R) = 1 := by simp [F, rootElt_zero]
theorem not_mem_grading_succ {S : Set (Fin l → ℤ)} {k : ℕ} {v} (h : v ∉ affineLineGrading S ν k) : v ∉ affineLineGrading S ν (k + 1) := fun c => h ⟨c.1, by have := c.2; omega⟩
theorem ordered_product_filter (p : Fin n → Bool) (h : ∀ i ∈ s, p i = false → a i = 0) : F H (s.filter p) a = F H s a := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have := ih fun j q => h j (List.mem_cons_of_mem _ q)
    simp only [F] at this ⊢
    cases e : p i
    · rw [List.filter_cons_of_neg (by simp [e]), this, List.map_cons, List.prod_cons, h i List.mem_cons_self e, rootElt_zero, one_mul]
    · rw [List.filter_cons_of_pos e, List.map_cons, List.prod_cons, this, List.map_cons, List.prod_cons]
theorem mapMatrix_unipotentProduct2 {R' : Type} [CommRing R'] (φ : R →+* R') (h : IsUnit (2 : R)) (s) (a : Vec2 n R) :
    φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrix_root _ h i _)
variable (A) in
structure coefficientSpace (ρ : R → R) : Prop where
  sub : ∀ z, ρ z - z ∈ A
  eq : ∀ z z', z - z' ∈ A → ρ z = ρ z'
  zero : ρ 0 = 0
theorem filteredWindow (A : Subring R) : ∃ ρ, coefficientSpace A ρ := by
  let o : R → R := fun z => (QuotientAddGroup.mk z : R ⧸ A.toAddSubgroup).out
  have h : ∀ z, o z - z ∈ A := fun z => (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).1 (QuotientAddGroup.out_eq' _)
  refine ⟨fun z => o z - o 0, fun z => ?_, fun z z' e => ?_, sub_self _⟩
  · convert sub_mem (h z) (h 0) using 1; ring
  · simp only [o, (QuotientAddGroup.eq_iff_sub_mem (N := A.toAddSubgroup)).2 e]
section
variable (γ : TaggedIndex H R) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ affineLineGrading Λ ν 0)
include γ nd hs
theorem composeLeft (hy : ∀ i, i ∉ s → y i = 0) (hzZero2 : ∀ i, i ∉ s → z i = 0) (e : F H s (a + y) = F H s a * F H s z) (k : ℕ)
    (hz : ∀ i, H.wt i ∉ affineLineGrading Λ ν k → z i = 0) : ∀ i, H.wt i ∉ affineLineGrading Λ ν (k + 1) → y i = z i := by
  have h1 := fun i => (hs i).1
  have hSumAd : ∀ y : Vec2 n R, (∀ i, i ∉ s → y i = 0) → (s.map fun i => y i • ad H.L R (Pi.single i 1)).sum = ad H.L R y := fun y b => by
    rw [← List.sum_toFinset _ nd, ad_mulVec_eq_conj]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ c => by rw [b i (mt List.mem_toFinset.2 c), zero_smul]
  have C : ∀ k, (∀ i, H.wt i ∉ affineLineGrading Λ ν k → y i = 0) → (∀ i, H.wt i ∉ affineLineGrading Λ ν k → z i = 0) → ∀ i, H.wt i ∉ affineLineGrading Λ ν (k + 1) → y i = z i :=
    fun k p q i r => by
      have d1 := (γ.product_increment_mem_level (lattice_add_mem2 Λ) h1 a p).2
      obtain ⟨d2, d3⟩ := γ.product_increment_mem_level (lattice_add_mem2 Λ) h1 0 q
      rw [zero_add, unipotentProduct_zero] at d2 d3
      rw [hSumAd y hy, e] at d1
      rw [hSumAd z hzZero2] at d3
      have hBoundApplied := mem_affineLineGrading_of_le (mul_mem_affineLineGrading (lattice_add_mem2 Λ) (γ.product_mem_and_invertible (lattice_add_mem2 Λ) h1 a).1.2 d2) (show k + 1 ≤ _ by omega)
      exact sub_eq_zero.1 (γ.apply_eq_zero_of_ad_mem (y := y - z) (by rw [ad_sub]; convert sub_mem (add_mem hBoundApplied d3) d1 using 1; noncomm_ring) r)
  induction k with
  | zero => exact C 0 (fun i r => hy i (mt (hs i).1 r)) hz
  | succ k ih => exact C (k + 1) (fun i r => (ih (fun j t => hz j (not_mem_grading_succ t)) i r).trans (hz i r)) hz
theorem coeff_eq_zero_of_nonpos_height (h : ∀ i, i ∉ s → a i = 0) (hg : F H s a ∈ Upper H Λ ⊤ μ) (hi : H.wt i ⬝ᵥ μ ≤ 0) : a i = 0 := by
  have p := (γ.product_mem_and_invertible (lattice_add_mem2 Λ) (fun i => (hs i).1) a).1
  have hS : ∀ v ∈ affineLineGrading Λ μ 0, ∀ w ∈ affineLineGrading Λ μ 0, v + w ∈ affineLineGrading Λ μ 0 := fun v c w d =>
    ⟨add_mem c.1 d.1, by have := c.2; have := d.2; rw [add_dotProduct]; omega⟩
  have m : ∀ j, j ∈ s.filter (fun j => 0 < H.wt j ⬝ᵥ μ) ↔ j ∈ s ∧ 0 < H.wt j ⬝ᵥ μ := by simp
  obtain ⟨b, ⟨b1, b2⟩, -⟩ := γ.change_support_weight_bound (ν := ν) (g := F H s a) hS (nd.filter fun j => 0 < H.wt j ⬝ᵥ μ) (fun j => by
    rw [m, hs]; exact ⟨fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩, fun c => ⟨⟨c.1.1, c.2⟩, c.1.2⟩⟩) ⟨p.1, fun c d f =>
      (em (H.wt c - H.wt d ∈ affineLineGrading Λ μ 0)).elim (fun r => p.2 c d fun t => f ⟨r, t.2⟩) (((mem_upper_iff_homogeneous γ).1 hg).2 c d)⟩
  rw [ordered_product_filter _ fun j _ c => b1 j fun d => by simp [((m j).1 d).2] at c] at b2
  rw [(γ.change_support_weight_bound (lattice_add_mem2 Λ) nd hs p).unique ⟨h, rfl⟩ ⟨fun j c => b1 j fun d => c ((m j).1 d).1, b2⟩]
  exact b1 i fun d => hi.not_gt ((m i).1 d).2
variable {ρ : R → R} (σ : coefficientSpace A ρ)
include σ
theorem exists_unipotent_factorization_fixed (hg : g ∈ Upper H Λ ⊤ ν) : ∃ a : Vec2 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, ρ (a i) = a i) ∧ ∃ v ∈ Upper H Λ A ν, F H s a = g * v := by
  have h1 := fun i => (hs i).1
  have : ∀ k, ∃ a : Vec2 n R, (∀ i, i ∉ s → a i = 0) ∧ (∀ i, H.wt i ∉ affineLineGrading Λ ν k → ρ (a i) = a i) ∧ ∃ v ∈ Upper H Λ A ν, F H s a = g * v := fun k => by
    induction k with
    | zero =>
      obtain ⟨a, ⟨a1, a2⟩, -⟩ := γ.change_support_weight_bound (lattice_add_mem2 Λ) nd hs ((mem_upper_iff_homogeneous γ).1 hg)
      exact ⟨a, a1, fun i r => by rw [a1 i (mt (h1 i) r), σ.zero], 1, one_mem _, by rw [a2, mul_one]⟩
    | succ k ih =>
      obtain ⟨a, a1, a2, v, v1, v2⟩ := ih
      obtain ⟨b, ⟨b1, b2⟩, -⟩ := γ.change_support_weight_bound (lattice_add_mem2 Λ) nd hs (mul_mem (γ.product_mem_and_invertible (lattice_add_mem2 Λ) h1 a).1 (γ.product_mem_and_invertible (lattice_add_mem2 Λ) h1 fun i => ρ (a i) - a i).1)
      have := composeLeft γ nd hs (a := a) (y := b - a) (z := fun i => ρ (a i) - a i) (fun i r => by simp [a1 i r, b1 i r])
        (fun i r => by simp [a1 i r, σ.zero]) (by rw [add_sub_cancel, b2]) k fun i r => sub_eq_zero.2 (a2 i r)
      refine ⟨b, b1, fun i r => ?_, _, mul_mem v1 (ordered_product_mem (s := s) (a := fun i => ρ (a i) - a i) fun i r =>
        rootElt_mem_upper (h1 i r).1 (h1 i r).2 (σ.sub _)), by rw [← b2, v2, mul_assoc]⟩
      rw [show b i = ρ (a i) from sub_left_inj.1 (this i r)]
      exact σ.eq _ _ (σ.sub _)
  obtain ⟨k, hk⟩ := Finite.exists_le fun i => (H.wt i ⬝ᵥ ν).toNat
  obtain ⟨a, a1, a2, r⟩ := this k
  exact ⟨a, a1, fun i => a2 i fun c => by have := c.2; have := hk i; omega, r⟩
theorem canonical_coeffs_unique (γ' : TaggedIndex H A) (a1 : ∀ i, i ∉ s → a i = 0) (b1 : ∀ i, i ∉ s → b i = 0) (a2 : ∀ i, ρ (a i) = a i) (b2 : ∀ i, ρ (b i) = b i)
    (h : SameCoset H Λ A (F H s b) (F H s a)) : b = a := by
  have h1 := fun i => (hs i).1
  obtain ⟨v, v1, e⟩ := h
  obtain ⟨-, u, u1, hLeMul3⟩ := γ.product_mem_and_invertible (lattice_add_mem2 Λ) h1 a
  have p := mul_mem u1 (γ.product_mem_and_invertible (lattice_add_mem2 Λ) h1 b).1
  rw [e, ← mul_assoc, hLeMul3, one_mul] at p
  obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero, rfl⟩ := upper_eq_ordered_product γ' nd hs (upper_mem_of_entries_mem γ γ' ((mem_upper_iff_homogeneous γ).2 p) (G_entries_mem γ'.two v1))
  have : ∀ k i, H.wt i ∉ affineLineGrading Λ ν k → z i = 0 := fun k => by
    induction k with
    | zero => exact fun i r => dvd_of_hat_eq_zero i (mt (h1 i) r)
    | succ k ih =>
      intro i r
      have q := composeLeft γ nd hs (a := a) (y := b - a) (fun i r => by simp [a1 i r, b1 i r]) dvd_of_hat_eq_zero (by rw [add_sub_cancel, e]) k ih i r
      rw [← q, Pi.sub_apply, ← a2, ← b2, σ.eq (b i) (a i) (by rw [← Pi.sub_apply, q]; exact hOneLeZ2 i), sub_self]
  rw [show z = 0 from funext fun i => this (H.wt i ⬝ᵥ ν).toNat i fun c => by have := c.2; omega, unipotentProduct_zero, mul_one] at e
  exact (γ.change_support_weight_bound (lattice_add_mem2 Λ) nd hs (γ.product_mem_and_invertible (lattice_add_mem2 Λ) h1 b).1).unique ⟨b1, rfl⟩ ⟨a1, e⟩
end
theorem exists_split_unipotent (γ : TaggedIndex H R) (ν) (hg : g ∈ Upper H Λ ⊤ μ) : ∃ u ∈ U H ⊤ {v | v ∈ affineLineGrading Λ μ 0 ∧ 0 < v ⬝ᵥ ν},
    ∃ u' ∈ U H ⊤ {v | v ∈ affineLineGrading Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}, g = u * u' := by
  obtain ⟨s, nd, -, hs⟩ := exists_list_nodup_mem_iff (H := H) {v | v ∈ affineLineGrading Λ μ 0 ∧ 0 < v ⬝ᵥ ν}
  obtain ⟨s', hSubS, -, hs'⟩ := exists_list_nodup_mem_iff (H := H) {v | v ∈ affineLineGrading Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0}
  obtain ⟨a, ⟨-, rfl⟩, -⟩ := γ.change_support_weight_bound (lattice_add_mem2 Λ) (nd.append hSubS fun i p q => ((hs i).1 p).2.not_ge ((hs' i).1 q).2) (fun i => by
    rw [List.mem_append, hs, hs']
    exact ⟨fun c => c.elim And.left And.left, fun c => (lt_or_ge 0 _).imp (And.intro c) (And.intro c)⟩) ((mem_upper_iff_homogeneous γ).1 hg)
  exact ⟨F H s a, ordered_product_mem fun i p => rootElt_mem_U (ne_zero_of_mem_level ((hs i).1 p).1) ((hs i).1 p) trivial, F H s' a,
    ordered_product_mem fun i p => rootElt_mem_U (ne_zero_of_mem_level ((hs' i).1 p).1) ((hs' i).1 p) trivial, by simp [F]⟩
theorem refine (σ : Std H) (ν : Fin l → ℤ) : ∃ μ, IsRegularCoweight H Λ μ ∧ ∀ i, 0 < H.wt i ⬝ᵥ μ → 0 ≤ H.wt i ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun i => |H.wt i ⬝ᵥ 1|
  have k : ∀ i, H.wt i ⬝ᵥ ν < 0 → H.wt i ⬝ᵥ ((M + 1) • ν + 1) < 0 := fun i h => by
    have := abs_le.1 (hM i)
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith
  refine ⟨(M + 1) • ν + 1, fun i p q e => ?_, fun i h => not_lt.1 fun c => (k i c).not_gt h⟩
  obtain ⟨j, f⟩ := of_equiv2 σ i
  have k1_2 := k i
  have k2 := k j
  rw [dotProduct_neg_of_add_eq_zero f, dotProduct_neg_of_add_eq_zero f] at k2
  have z : H.wt i ⬝ᵥ ν = 0 := by omega
  rw [dotProduct_add, dotProduct_smul, z, smul_zero, zero_add] at e
  exact ones_coweight_regular σ i p q e
variable (ν) in
def natSmulCancels : AddSubmonoid (Fin l → ℤ) := ⟨⟨{v | v ⬝ᵥ ν ≤ 0}, fun {a b} p q => by
  show (a + b) ⬝ᵥ ν ≤ 0; rw [add_dotProduct]; exact add_nonpos p q⟩, (zero_dotProduct ν).le⟩
theorem map_mem_unipotent {R' : Type} [CommRing R'] (φ : R →+* R') (h2 : IsUnit (2 : R)) (h : g ∈ U H A Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  unipotent_induction (P := fun g => φ.mapMatrix g ∈ U H ⊤ Ψ) (by rw [map_one]; exact one_mem _) (fun i p q a _ => by
    rw [mapMatrix_root _ h2]; exact rootElt_mem_U p q trivial) (fun _ _ p q => by rw [map_mul]; exact mul_mem p q) h
theorem map_mem_weightSpace2 {R' : Type} [CommRing R'] (φ : R →+* R') (h : g ∈ TaggedSlotIndex H R Ψ) : φ.mapMatrix g ∈ TaggedSlotIndex H R' Ψ := fun a b f => by
  rw [RingHom.mapMatrix_apply, map_apply, h a b f, map_zero]
section
variable [IsLocalRing R] (γ : AdmissibleRing H R)
variable (H R Λ ν) in
def reductionTriangularSubmonoid : Submonoid (SquareMatrix n R) where
  carrier := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ TaggedSlotIndex H _ (natSmulCancels ν)}
  one_mem' := ⟨one_mem _, map_mem_weightSpace2 _ (diagonal_mem (zero_mem _) _)⟩
  mul_mem' := fun p q => ⟨mul_mem p.1 q.1, by rw [map_mul]; exact mul_mem_graded_of_add_mem p.2 q.2 fun _ c _ d => add_mem c d⟩
include γ
theorem AdmissibleRing.mem_reduction_submonoid_of_nonpos (h : g ∈ U H ⊤ Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) : g ∈ reductionTriangularSubmonoid H R Λ ν :=
  ⟨U_le_G (U_mono h fun i p q => (k i p q).1), map_mem_weightSpace2 _ (γ.toTaggedIndex.U_le_heightSubmodule (C := natSmulCancels ν) (fun i p q => (k i p q).2) h).2⟩
theorem AdmissibleRing.reduction_submonoid_factorization (hundred_le_lam : leviDecompProperty H R Λ) (h : g ∈ reductionTriangularSubmonoid H R Λ ν) : ∃ v ∈ Upper H Λ ⊤ ν, (residue R).mapMatrix v = 1 ∧
    ∃ m ∈ G H (hPrimeCase Λ (-ν)) ⊤, ∃ v' ∈ Upper H Λ ⊤ (-ν), g = v * m * v' := by
  obtain ⟨g', -, e⟩ := G_le_units γ.toTaggedIndex h.1
  obtain ⟨v, v1, v', v2, m, m1, rfl⟩ := hundred_le_lam (-ν) g h.1 (isUnit_lead e fun a b f => (residue_eq_zero_iff _).1
    (h.2 a b fun c => by have c : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 := c; rw [dotProduct_neg] at f; omega))
  rw [neg_neg] at v1
  refine ⟨v, v1, ?_, m, m1, v', v2, rfl⟩
  obtain ⟨u, u1, hLeMul3⟩ := exists_inv_mem γ.toTaggedIndex v2
  obtain ⟨m', p1, p2⟩ := G_le_units γ.toTaggedIndex m1
  have := mul_mem (mul_mem h (γ.mem_reduction_submonoid_of_nonpos u1 fun i _ q => ⟨q.1, by have := q.2; rw [dotProduct_neg] at this; omega⟩))
    (show m' ∈ reductionTriangularSubmonoid H R Λ ν from ⟨G_mono inf_le_left p1, map_mem_weightSpace2 _ (mem_of_subset2 (mem_weightSpace_of_mem p1) fun v c =>
      (neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (mem_kernel_lattice_iff.1 c).2)).le)⟩)
  rw [mul_assoc _ v', hLeMul3, mul_one, mul_assoc, p2, mul_one] at this
  have o : (1 : SquareMatrix n (ResidueField R)) ∈ TaggedSlotIndex H _ (natSmulCancels ν) := diagonal_mem (zero_mem (natSmulCancels ν)) _
  exact sub_eq_zero.1 (eq_zero_of_mem_disjoint ((mem_upper_iff_homogeneous (Λ := Λ) (ν := ν) (γ.map (residue R)).toTaggedIndex).1 (map_mem_unipotent _ γ.two v1)).2 (sub_mem this.2 o)
    fun v c d => c.2.not_ge d)
theorem AdmissibleRing.leadingCoefficientSpace {ι : Type} {r : ι → SquareMatrix n R} (r1 : ∀ f, r f ∈ weylRepresentativeSet H Λ ⊤) (r2 : ∀ g ∈ weylRepresentativeSet H Λ ⊤, ∃ f, ∃ t ∈ T H ⊤, g = r f * t) (ν)
    (hg : g ∈ G H Λ ⊤) : ∃ μ, ∃ u ∈ U H ⊤ {v | v ∈ affineLineGrading Λ μ 0 ∧ 0 < v ⬝ᵥ ν}, ∃ y ∈ reductionTriangularSubmonoid H R Λ ν,
      g = u * y ∨ ∃ f i, H.wt i ∈ affineLineGrading Λ ν 0 ∧ H.wt i ⬝ᵥ μ ≤ 0 ∧ g = r f * (u * y) := by
  have σ := γ.standard_statement
  obtain ⟨μ, m1, hRefine⟩ := refine (Λ := Λ) σ ν
  have lo : ∀ {μ} {u : SquareMatrix n R}, u ∈ U H ⊤ {v | v ∈ affineLineGrading Λ μ 0 ∧ v ⬝ᵥ ν ≤ 0} → u ∈ reductionTriangularSubmonoid H R Λ ν := fun h => γ.mem_reduction_submonoid_of_nonpos h fun _ _ q => ⟨q.1.1, q.2⟩
  obtain ⟨u, a1, s, a2, y, a3, rfl⟩ := γ.exists_bruhat_factor_into_set m1 m1.neg2 (J := {y | y ∈ reductionTriangularSubmonoid H R Λ ν}) (one_mem (reductionTriangularSubmonoid H R Λ ν)) (fun i a p q c y hy =>
    mul_mem (show x H i a ∈ reductionTriangularSubmonoid H R Λ ν from c.elim (fun c => γ.mem_reduction_submonoid_of_nonpos (rootElt_mem_U (Ψ := {H.wt i}) p rfl trivial) fun j _ e => by
        obtain ⟨k, f⟩ := of_equiv2 σ i
        have := hRefine k
        rw [dotProduct_neg_of_add_eq_zero f, dotProduct_neg_of_add_eq_zero f, ← dotProduct_neg] at this
        rw [show H.wt j = H.wt i from e]
        exact ⟨q, by omega⟩)
      fun c => ⟨rootElt_mem_G p q trivial, by
        rw [mapMatrix_root _ γ.two, (residue_eq_zero_iff _).2 c, rootElt_zero]; exact diagonal_mem (zero_mem _) _⟩) hy) hg
  obtain ⟨f, t, t1, rfl⟩ := r2 s a2
  have hMulMem : t * y ∈ reductionTriangularSubmonoid H R Λ ν := mul_mem ⟨T_le_G t1, map_mem_weightSpace2 _ (T_le_heightSubmodule (natSmulCancels ν) t1).2⟩ a3
  obtain ⟨c1, w, c2, ω, hOmegaMem, hFactorEq⟩ := r1 f
  obtain ⟨μ', d1⟩ := exists_dual_of_addEquiv w.symm μ
  by_cases h : ∃ i, H.wt i ∈ affineLineGrading Λ ν 0 ∧ H.wt i ⬝ᵥ μ' ≤ 0
  · obtain ⟨i, h1, h2⟩ := h
    obtain ⟨u1, b1, b2⟩ : ∃ y ∈ Upper H Λ ⊤ μ', u * r f = r f * y :=
      unipotent_induction (P := fun u => ∃ y ∈ Upper H Λ ⊤ μ', u * r f = r f * y) ⟨1, one_mem _, by simp⟩ (fun i p q a _ =>
        let ⟨_, _, e1, _, e3, hPass⟩ := c2.pass γ.toTaggedIndex c1 p q.1
        ⟨_, rootElt_mem_upper (A := ⊤) e3 (by rw [e1, d1]; exact q.2) trivial, hPass a⟩) (fun a b ⟨y, hyMem, y2⟩ ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ =>
          ⟨y * z, mul_mem hyMem hOneLeZ2, by rw [mul_assoc, dvd_of_hat_eq_zero, ← mul_assoc, y2, mul_assoc]⟩) a1
    obtain ⟨v, v1, v', v2, rfl⟩ := exists_split_unipotent γ.toTaggedIndex ν b1
    exact ⟨μ', v, v1, _, mul_mem (lo v2) hMulMem, Or.inr ⟨f, i, h1, h2, by rw [← mul_assoc u, b2]; simp only [mul_assoc]⟩⟩
  obtain ⟨ν', d2⟩ := exists_dual_of_addEquiv w.symm ν
  have d3 : ∀ v, w v ⬝ᵥ ν = v ⬝ᵥ ν' := fun v => by rw [← d2, w.symm_apply_apply]
  have k1_2 : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν → 0 ≤ H.wt i ⬝ᵥ ν' := fun i p q => by
    obtain ⟨j, e, -⟩ := c2.ex γ.toTaggedIndex c1 i
    rw [← d3, ← e]
    exact hRefine j (by rw [e, ← d1, w.symm_apply_apply]; exact not_le.1 fun c => h ⟨i, ⟨p, q⟩, c⟩)
  obtain ⟨τ, e1, e2⟩ := refine (Λ := Λ) σ (ν + ν')
  have k2 : ∀ v, SlotIndex H τ Λ v → 0 ≤ v ⬝ᵥ ν' ∧ 0 ≤ v ⬝ᵥ ν := by
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    obtain ⟨j, e⟩ := of_equiv2 σ i
    have hE2Inst := e2 i q
    have hAdjointI := k1_2 i p
    have hAdjointJ := k1_2 j (mem_of_add_eq_zero e p)
    rw [dotProduct_neg_of_add_eq_zero e, dotProduct_neg_of_add_eq_zero e] at hAdjointJ
    rw [dotProduct_add] at hE2Inst
    omega
  obtain rfl := σ.eq_of_weyl_pairing e1 (fun v p => (k2 v p).1) (fun v p => (k2 v p).2) hOmegaMem fun v => hFactorEq v ▸ d3 v
  obtain ⟨v, v1, v', v2, rfl⟩ := exists_split_unipotent γ.toTaggedIndex ν a1
  exact ⟨μ, v, v1, _, mul_mem (lo v2) (mul_mem ⟨c1, map_mem_weightSpace2 _ fun a b c => c2 a b fun e => c (show (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0 by
    rw [sub_dotProduct, e, d3, sub_self])⟩ hMulMem), Or.inl (by simp only [mul_assoc])⟩
end

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
